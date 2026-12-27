import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s32100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 64328208916533) (lf 7674701293364533772296) (lf 57349)) (node (lf 10551960965571011592206) (lf 918841536031588368) (lf 855780693471903792) (lf 10551960965571011592206)) (node (lf 134702322573461) (lf 1008889885857382424) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 9371846801737359360040) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 40134926082057) (lf 1148553160883421374) (lf 1044912086612508684) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 927848736225869854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1126004372998013082) (lf 7600923333064909127704) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 7379535394676855488558) (lf 2023575) (lf 2023575))) (node (node (lf 113810124972175) (lf 3162407) (lf 8781587009179482718228) (lf 113810124972175)) (node (lf 59926403964965) (lf 1008913531129298998) (lf 59926403964965) (lf 59926403964965)) (node (lf 1441187619047702576) (lf 1144013269854748700) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709622460577) (lf 7379562422871689527354) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 83418980840614172431630340) (lf 3490127) (lf 855774093315112996) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 6862900443329807499280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 9371756724247253647390) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 950373882396278832) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1597575) (lf 16443416757) (lf 7010429357724455305228) (lf 1597575)) (node (lf 106113677910169) (lf 864780748853870616) (lf 1044942872669356092) (lf 106113677910169)) (node (lf 16577388723) (lf 6715371531134182948888) (lf 16577388723) (lf 16577388723)) (node (lf 123709085524113) (lf 7379508371979579588652) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1138699) (lf 3178761) (lf 765690006005432334) (lf 1138699)) (node (lf 97318121824421) (lf 878301994438541356) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244535) (lf 9371954879332323426328) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 9371954891426951331886) (lf 14564270233) (lf 14564270233))) (node (node (lf 26939175837705) (lf 3522863) (lf 1071947981517602854) (lf 26939175837705)) (node (lf 95119232770189) (lf 918839888039215168) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115943859833552900) (lf 954868679756480540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 9371954898024021098554) (lf 1876163) (lf 1876163))) (node (node (lf 10671562903) (lf 3375457) (lf 792724797909237798) (lf 10671562903)) (node (lf 4362477585) (lf 7822194185559232315408) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 7379562407478526738462) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 639585917903945736) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 4630683653) (lf 2007273) (lf 7674584201973245181964) (lf 4630683653)) (node (lf 352291) (lf 107213926793244) (lf 352291) (lf 352291)) (node (lf 1499289) (lf 6641611576436974796824) (lf 1499289) (lf 1499289)) (node (lf 102762089264516544363790356) (lf 8264979109117012951084) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 24740957921293) (lf 3457297) (lf 882793497827508244) (lf 24740957921293)) (node (lf 11879653513) (lf 864786790463569966) (lf 11879653513) (lf 11879653513)) (node (lf 34638307647519) (lf 810740295393411100) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 9371810779537410097204) (lf 2056415) (lf 2056415))) (node (node (lf 88520417976457) (lf 3424567) (lf 104464342564924) (lf 88520417976457)) (node (lf 61027123585067) (lf 1144026468625399884) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893181639) (lf 6420223629252828135454) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 7600977402648716738632) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268893333) (lf 3277173) (lf 8560145025396877279270) (lf 10268893333)) (node (lf 864788446778294416) (lf 7822239221555506102288) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1695823) (lf 6641602578033813061672) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 936836692550746120) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 2617368583) (lf 16779215068) (lf 7231916387398939181068) (lf 2617368583)) (node (lf 99517413499013) (lf 123158389325852) (lf 99517413499013) (lf 99517413499013)) (node (lf 67624193450035) (lf 9371756720948718764056) (lf 67624193450035) (lf 67624193450035)) (node (lf 680007) (lf 9371900847131911159852) (lf 680007) (lf 680007))) (node (node (lf 918828891648401546) (lf 3440925) (lf 7010555462912068419604) (lf 918828891648401546)) (node (lf 102815948431499) (lf 918841538447507508) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551866543) (lf 954857684640038940) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843421) (lf 9371783759039157452854) (lf 1843421) (lf 1843421))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 6494019616045590200356) (lf 82814444134824463330082835)) (node (lf 131404458762415) (lf 9371630615761105649680) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614661) (lf 8264916051025648255006) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 9371954912317672259668) (lf 7449927719) (lf 7449927719))) (node (node (lf 3959660571) (lf 89619861569552) (lf 1071950177185005610) (lf 3959660571)) (node (lf 33538661834789) (lf 7600977371862391160848) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 7084360464600666636328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893033) (lf 8781397851398063046664) (lf 893033) (lf 893033))))) (node (node (node (node (lf 90119) (lf 1675403389523623988) (lf 936823496532164616) (lf 90119)) (node (lf 86441664369572064459407374) (lf 1144021517400522768) (lf 1044931877821808688) (lf 86441664369572064459407374)) (node (lf 134702322458773) (lf 6715326495137909162008) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 9371954888128416448552) (lf 6510223433) (lf 6510223433))) (node (node (lf 84122371432583) (lf 8523620417) (lf 6493920524759159963662) (lf 84122371432583)) (node (lf 26940786663461) (lf 1144021518340046878) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222026781) (lf 7600959361861928157208) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385241) (lf 9371783754641110941742) (lf 5973385241) (lf 5973385241))) (node (node (lf 7600770206283894702214) (lf 3309863) (lf 792723705108496420) (lf 7600770206283894702214)) (node (lf 33538393350181) (lf 878307492936286266) (lf 33538393350181) (lf 33538393350181)) (node (lf 12953460897) (lf 1008906378532012060) (lf 12953460897) (lf 12953460897)) (node (lf 1013431976714698912) (lf 8265006138411358617658) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 117110136316053) (lf 3424597) (lf 1071946878650122276) (lf 117110136316053)) (node (lf 3288719401) (lf 9371657637358869921808) (lf 3288719401) (lf 3288719401)) (node (lf 5302231115) (lf 7527091324072197799966) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 127558314950716) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1335443) (lf 2023667) (lf 666609717912698892) (lf 1335443)) (node (lf 123708011454623) (lf 918841536568459288) (lf 1071971067906097212) (lf 123708011454623)) (node (lf 12282290327) (lf 9371702677753190219800) (lf 12282290327) (lf 12282290327)) (node (lf 1008921229322158224) (lf 8264952087519248678956) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 2885804043) (lf 3326217) (lf 8781442890692871716878) (lf 2885804043)) (node (lf 11879653543) (lf 954857689941966892) (lf 11879653543) (lf 11879653543)) (node (lf 35738356211759) (lf 810734797835190300) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007709) (lf 7822239241346715402292) (lf 1007709) (lf 1007709))) (node (node (lf 10035389090457605750796) (lf 3309873) (lf 882798996190953514) (lf 10035389090457605750796)) (node (lf 96768634470540) (lf 954870336271843392) (lf 96768634470540) (lf 96768634470540)) (node (lf 125908377247941) (lf 1144024264971190300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 8265042170506912530496) (lf 1892547) (lf 1892547))) (node (node (lf 12282159251) (lf 3514795) (lf 8560081975002093977638) (lf 12282159251)) (node (lf 97318524526737) (lf 6862972500923845558288) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827939109294114947084) (lf 8265006123018195828766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 6493920521460625080328) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 11074084997) (lf 2056315) (lf 6494001588452941152268) (lf 11074084997)) (node (lf 1400995) (lf 107214597963804) (lf 1400995) (lf 1400995)) (node (lf 1482905) (lf 7527055291976643887128) (lf 1482905) (lf 1482905)) (node (lf 119311307415701) (lf 7600923344060025405484) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 42334217805837) (lf 3178773) (lf 6493992585651732906004) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 954870335063883822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405495) (lf 900812289282998300) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 8265060178308352278580) (lf 1663131) (lf 1663131))) (node (node (lf 114909770817677) (lf 3506491) (lf 134151156957244) (lf 114909770817677)) (node (lf 61026049777679) (lf 1008922877850550356) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893165191) (lf 7084306415907579953182) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 8265069196502723313736) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520954912905) (lf 3187075) (lf 1044926380263669798) (lf 88520954912905)) (node (lf 32439284424723) (lf 7527109330774125920272) (lf 32439284424723) (lf 32439284424723)) (node (lf 100948774286038799349235726) (lf 7379472340983537303592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712428351662) (lf 738665109706276872) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 11208302727) (lf 16779215068) (lf 801717703512834060) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 774708756708950046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94905178124558541550665754) (lf 7527091320773662916632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 7084360467899201519662) (lf 974871) (lf 974871))) (node (node (lf 25840603766799) (lf 3359007) (lf 792714905525813268) (lf 25840603766799)) (node (lf 6862972516324592599178) (lf 1008905283517022260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551833759) (lf 819750793317302300) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 7822284278442500816950) (lf 794719) (lf 794719))) (node (node (lf 12013723795) (lf 3408201) (lf 7674611236765148987428) (lf 12013723795)) (node (lf 131403384971431) (lf 783705503086903312) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147913) (lf 7379481342685233922078) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 950349691261059092) (lf 15638257863) (lf 15638257863))) (node (node (lf 12550660251) (lf 711647910458277904) (lf 1044928579286925354) (lf 12550660251)) (node (lf 64324987412517) (lf 9371900831738748370960) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 6863008542915004121128) (lf 1712209) (lf 1712209)) (node (lf 860241) (lf 765686710691774472) (lf 860241) (lf 860241))))) (node (node (node (node (lf 1106053) (lf 2007269) (lf 8781695088973470040072) (lf 1106053)) (node (lf 105014166282391) (lf 774708756306296856) (lf 855781789896507442) (lf 105014166282391)) (node (lf 65425170161703) (lf 7526983234382605828120) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085573325) (lf 7527055302971760164908) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 110512261177481) (lf 3195139) (lf 792721504877281294) (lf 110512261177481)) (node (lf 57727649128487) (lf 864783498371137576) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738221977645) (lf 7822338305145354944536) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272277) (lf 8265006131814288850990) (lf 15101272277) (lf 15101272277))) (node (node (lf 7600842271574514024582) (lf 3522857) (lf 936838893184614436) (lf 7600842271574514024582)) (node (lf 59927477755949) (lf 954870335869190202) (lf 59927477755949) (lf 59927477755949)) (node (lf 1614019) (lf 918836583665713180) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 7822338323837052616762) (lf 942181) (lf 942181))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 8781505953182282924068) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 7822176171160722800656) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772262603) (lf 9371765731446508404766) (lf 15772262603) (lf 15772262603)) (node (lf 8255266859) (lf 5460866824533992112136) (lf 8255266859) (lf 8255266859)))) (node (node (node (lf 872488965) (lf 17114783987) (lf 792721504743063564) (lf 872488965)) (node (lf 123708011454609) (lf 1008889885857439768) (lf 134148204101692) (lf 123708011454609)) (node (lf 12953510069) (lf 6862963498122637312024) (lf 12953510069) (lf 12953510069)) (node (lf 679955) (lf 7527091331768779194412) (lf 679955) (lf 679955))) (node (node (lf 13624254603) (lf 3293453) (lf 8781505941087655018510) (lf 13624254603)) (node (lf 15637749927) (lf 1144008874291871788) (lf 15637749927) (lf 15637749927)) (node (lf 69823350956079) (lf 900806791724777500) (lf 69823350956079) (lf 69823350956079)) (node (lf 614427) (lf 7822257255745224917044) (lf 614427) (lf 614427))) (node (node (lf 88520417992845) (lf 3277107) (lf 96767761154096) (lf 88520417992845)) (node (lf 26941189349415) (lf 1144021520621748288) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412634141899923931268) (lf 1144026463994478620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 8265060184905422045248) (lf 1925283) (lf 1925283))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 7674647266661679644710) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 8264925050528321617936) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724033677) (lf 7822338308443889827870) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 7231790284410349322248) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 13221601413) (lf 2089211) (lf 6567806579146423091212) (lf 13221601413)) (node (lf 55528894308389) (lf 107215269134364) (lf 55528894308389) (lf 55528894308389)) (node (lf 864791196094234776) (lf 6715425574329711493144) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 8117540287063797563540) (lf 7822320301741961707564) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 81000834017453136196747268) (lf 3375385) (lf 9002749779680795328532) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 1144021519413788718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691372703) (lf 783720896249823260) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 9371873829932193398836) (lf 6510321749) (lf 6510321749))) (node (node (lf 114910844559497) (lf 3408193) (lf 130852622024812) (lf 114910844559497)) (node (lf 97318524510375) (lf 684626310076760080) (lf 97318524510375) (lf 97318524510375)) (node (lf 40136939708425) (lf 6641602572536254922782) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7822347340931912024140) (lf 15638241445) (lf 15638241445))) (node (node (lf 10805780617) (lf 3383707) (lf 7674638261661448142890) (lf 10805780617)) (node (lf 102816619602099) (lf 7379562399781945344016) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300559) (lf 9371720700947792756776) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976913) (lf 8781388844198808289288) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 11208417415) (lf 8523800639) (lf 936825693676208140) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 810737553727979550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911276699) (lf 7084387477402337886232) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777815) (lf 7822230230848925761582) (lf 1777815) (lf 1777815))) (node (node (lf 43432789794823) (lf 3490079) (lf 9002812830075578630164) (lf 43432789794823)) (node (lf 8633913991695749628042) (lf 837769597188259894) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9371810785588751548574) (lf 954858784151683100) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843423) (lf 9371846809433940754486) (lf 1843423) (lf 1843423))) (node (node (lf 29139004465171) (lf 3244363) (lf 792723698397610020) (lf 29139004465171)) (node (lf 105015105872015) (lf 864770297587531792) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 9371729702649489375262) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 116008409333780) (lf 16040911015) (lf 16040911015))) (node (node (lf 51129237020685) (lf 878300893047848976) (lf 855780690384879664) (lf 51129237020685)) (node (lf 64325524299797) (lf 774702701744455704) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523155985) (lf 7527109343968265453608) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 8560081958509419560968) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1597573) (lf 16443547829) (lf 6051198665889813790732) (lf 1597573)) (node (lf 8191210140627843104910) (lf 878301993096364056) (lf 855781792983531570) (lf 8191210140627843104910)) (node (lf 11437512784544503480342) (lf 9371657641756916432920) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085573265) (lf 9371729710346070769708) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 747675607495917582) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 1144021519011135528) (lf 57727112224777) (lf 57727112224777)) (node (lf 11658630518499585720364) (lf 8265069170114444247064) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15101272265) (lf 9371864819434403758126) (lf 15101272265) (lf 15101272265))) (node (node (lf 44531361898509) (lf 3260715) (lf 801732003874881574) (lf 44531361898509)) (node (lf 59926403915789) (lf 1144016570873266234) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412161093) (lf 1144016568389681180) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 8265069188806141919290) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2080579607) (lf 3359067) (lf 1071946878650515492) (lf 2080579607)) (node (lf 3288702993) (lf 6715389541134645952528) (lf 3288702993) (lf 3288702993)) (node (lf 1679437) (lf 7600896314765679738910) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 6493884492663606050824) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1409392645) (lf 16577896681) (lf 6493992581253686394892) (lf 1409392645)) (node (lf 1008911880453079184) (lf 89620801110044) (lf 8781695121958818873412) (lf 1008911880453079184)) (node (lf 12953510041) (lf 7600833261072361553944) (lf 12953510041) (lf 12953510041)) (node (lf 1728659) (lf 9371765739143089799212) (lf 1728659) (lf 1728659))) (node (node (lf 13624500363) (lf 3293455) (lf 792721505279934484) (lf 13624500363)) (node (lf 128104984289445) (lf 837765199141748782) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705591) (lf 1008893184392282140) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 7527136372163099492404) (lf 1810643) (lf 1810643))) (node (node (lf 114908697059465) (lf 3424565) (lf 97867272781874) (lf 114908697059465)) (node (lf 34637770743847) (lf 927853686511222860) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302198343) (lf 1008922871206674460) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 9371873836529263165504) (lf 1876069) (lf 1876069))) (node (node (lf 1261056275853262868) (lf 3285391) (lf 1044926379994873894) (lf 1261056275853262868)) (node (lf 864788446912544936) (lf 8264952072126085890064) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 936861435992506508) (lf 9371873817837565493278) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452495) (lf 765699906710355976) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1105927) (lf 17114816755) (lf 8560054939110678544396) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 113262784528412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064487979) (lf 7527082313574408159256) (lf 33539064487979) (lf 33539064487979)) (node (lf 778329) (lf 9371864818334892130348) (lf 778329) (lf 778329))) (node (node (lf 112711552835717) (lf 3490073) (lf 8781397857995132813332) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 864790095440904244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200686117023) (lf 864785690750451740) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 7084387493895012302902) (lf 6241820701) (lf 6241820701))) (node (node (lf 7674638247921714299016) (lf 3178821) (lf 7010510435711887654948) (lf 7674638247921714299016)) (node (lf 105015240155303) (lf 6862873421732043227152) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485877828) (lf 7379472335485979164702) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1099005867796758692) (lf 9371954907919625748556) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 855777391849996330) (lf 7969714099905612644488)) (node (lf 8929043885775664726162) (lf 8265006115321614434320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113813078204559) (lf 8264925063722461151272) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944113) (lf 7010510420318724866056) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 22541129293831) (lf 140204310388927) (lf 1098955282677465100) (lf 22541129293831)) (node (lf 88859811120685952352403462) (lf 864780749256523806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138001260109995) (lf 8264979098121896673304) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 7822239238048180518958) (lf 2023647) (lf 2023647))) (node (node (lf 81605370723245044522893318) (lf 3227941) (lf 1071938082557100052) (lf 81605370723245044522893318)) (node (lf 26941055131661) (lf 927848737836482614) (lf 26941055131661) (lf 26941055131661)) (node (lf 1581121) (lf 837768490630152220) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9371873831031705026614) (lf 1843297) (lf 1843297))) (node (node (lf 46732801155093) (lf 3359055) (lf 792723701618835492) (lf 46732801155093)) (node (lf 7010555477762724118670) (lf 1008885487810871312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 7379508364282998194206) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 950356289538883622) (lf 7047028777) (lf 7047028777))) (node (node (lf 10478164998020038606860) (lf 878304191582781456) (lf 96764271493168) (lf 10478164998020038606860)) (node (lf 12148170901) (lf 837753097467166744) (lf 12148170901) (lf 12148170901)) (node (lf 6510223439) (lf 7527136365566029725736) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 936823494652952584) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 90117) (lf 1675403390463279156) (lf 8560145008904202862600) (lf 90117)) (node (lf 10551960982613777399830) (lf 1008885487811190800) (lf 8781505959779352690736) (lf 10551960982613777399830)) (node (lf 12148056213) (lf 1143997876691763224) (lf 12148056213) (lf 12148056213)) (node (lf 6510223437) (lf 7822338313941447966760) (lf 6510223437) (lf 6510223437))) (node (node (lf 79790579942186610048679940) (lf 9408965512754617893054) (lf 1071933684510982156) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 954852741804097566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1126002723126591642) (lf 7822284261949826400280) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 7527109347266800336942) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 113811198713999) (lf 3211559) (lf 8781695095570539806740) (lf 113811198713999)) (node (lf 33538124898317) (lf 1144014371850010678) (lf 33538124898317) (lf 33538124898317)) (node (lf 12953575601) (lf 837769590141796380) (lf 12953575601) (lf 12953575601)) (node (lf 1013431976714764496) (lf 7527136375461634375738) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 83418980840616371454885892) (lf 3539279) (lf 936838887815741476) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 7084261372214724771856) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 6863008537417445982238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 1044951123838697520) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 1204363) (lf 134705544077493) (lf 7231790286609372577804) (lf 1204363)) (node (lf 123705863954585) (lf 864774695835664408) (lf 107759387836476) (lf 123705863954585)) (node (lf 12819292327) (lf 6862945483724127797272) (lf 12819292327) (lf 12819292327)) (node (lf 8265082710607389065360) (lf 7527082324569524437036) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 1006739467) (lf 3211529) (lf 7010528438015769264142) (lf 1006739467)) (node (lf 11342766245) (lf 837764099630121004) (lf 11342766245) (lf 11342766245)) (node (lf 35738356244527) (lf 756691601501437980) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777817) (lf 6863008549512073887796) (lf 1777817) (lf 1777817))) (node (node (lf 44531361882121) (lf 3178801) (lf 792727003643379754) (lf 44531361882121)) (node (lf 97318390243469) (lf 918841539252813888) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747322053) (lf 1008911876090232860) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 7527172407557188288576) (lf 1876131) (lf 1876131))) (node (node (lf 10268893319) (lf 3408225) (lf 7010555472807673069606) (lf 10268893319)) (node (lf 91880723694654925561987088) (lf 9371720687753653223440) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939109294114947140) (lf 7527136360068471586846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 7674485120582419595272) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630814725) (lf 2007257) (lf 8560027917512914272268) (lf 4630814725)) (node (lf 417827) (lf 107214061027356) (lf 417827) (lf 417827)) (node (lf 12953493673) (lf 6862972505321892069400) (lf 12953493673) (lf 12953493673)) (node (lf 102762974726248130400632852) (lf 9371783753541599313964) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 42333143965709) (lf 3522833) (lf 1044923084413141012) (lf 42333143965709)) (node (lf 15637815465) (lf 878307492130979886) (lf 15637815465) (lf 15637815465)) (node (lf 69823216672815) (lf 819747494782369820) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056403) (lf 7822320306140008218676) (lf 2056403) (lf 2056403))) (node (node (lf 97316510998665) (lf 3506487) (lf 107762877497404) (lf 97316510998665)) (node (lf 61026049810447) (lf 954876383787122766) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503794375) (lf 6641584558137745408030) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 7822338331533634011208) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520954929289) (lf 3309941) (lf 855775195913764902) (lf 88520954929289)) (node (lf 1466419) (lf 8264961079325340647440) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 6715389554328785485864) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 6125057697579801018376) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4765048839) (lf 2048244) (lf 8560081960708442816524) (lf 4765048839)) (node (lf 125906229436549) (lf 139648916504604) (lf 125906229436549) (lf 125906229436549)) (node (lf 67623924949035) (lf 6863008534118911098904) (lf 67623924949035) (lf 67623924949035)) (node (lf 974931) (lf 9371954890327439704108) (lf 974931) (lf 974931))) (node (node (lf 918828891447050372) (lf 3473693) (lf 7231916391796985692180) (lf 918828891447050372)) (node (lf 129205167038635) (lf 927840490224205876) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866527) (lf 1008900880973791260) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 7379562420672666271798) (lf 14832804045) (lf 14832804045))) (node (node (lf 10134659219) (lf 3342661) (lf 6567806592340562624548) (lf 10134659219)) (node (lf 131403519221903) (lf 711647907975233552) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 9371720695450234617886) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 950373879711924232) (lf 6912794663) (lf 6912794663))) (node (node (lf 3959676955) (lf 79169333723152) (lf 855777394937020458) (lf 3959676955)) (node (lf 33538661834773) (lf 8265060158517142978576) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 7379508369780556333096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 765686707470549000) (lf 7315726417) (lf 7315726417))))) (node (node (node (node (lf 155659) (lf 2007283) (lf 8781587002582412951560) (lf 155659)) (node (lf 88521357615247) (lf 89620398440472) (lf 8781695110963702595632) (lf 88521357615247)) (node (lf 1098977826827436180) (lf 6862900447727854010392) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5436416017) (lf 6641611587432091074604) (lf 5436416017) (lf 5436416017))) (node (node (lf 110511187370119) (lf 794689) (lf 7010429358823966933006) (lf 110511187370119)) (node (lf 22542605918217) (lf 774711505823563816) (lf 22542605918217) (lf 22542605918217)) (node (lf 33539064504365) (lf 7822320290746845429784) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288969) (lf 7527136368864564609070) (lf 6510288969) (lf 6510288969))) (node (node (lf 7600842263877932630150) (lf 3326247) (lf 801730904363253796) (lf 7600842263877932630150)) (node (lf 26941055082509) (lf 900827140340645946) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115624206496) (lf 1144014369366392860) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 9371810782835944980538) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 810731505810817156) (lf 3473749) (lf 1098968476816998436) (lf 810731505810817156)) (node (lf 35737416622097) (lf 6346436645261274316816) (lf 35737416622097) (lf 35737416622097)) (node (lf 5302214667) (lf 7600878300367170224158) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 7248437308) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597587) (lf 2089207) (lf 738678309214519308) (lf 1597587)) (node (lf 106113677861009) (lf 927848735823216664) (lf 127550597431356) (lf 106113677861009)) (node (lf 16577388711) (lf 6420241640352802766872) (lf 16577388711) (lf 16577388711)) (node (lf 1008921229187940496) (lf 9371756731943835041836) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 9597722763) (lf 3178765) (lf 855761998687207438) (lf 9597722763)) (node (lf 97318121824393) (lf 954870334929666092) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356211743) (lf 819741997224149020) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 8264961099116549947444) (lf 761883) (lf 761883))) (node (node (lf 10035389090457605750792) (lf 3162419) (lf 1044928582776586282) (lf 10035389090457605750792)) (node (lf 95119165653132) (lf 1008911880586788928) (lf 95119165653132) (lf 95119165653132)) (node (lf 117111747289221) (lf 927853678659469340) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 9371846814931498893376) (lf 1892515) (lf 1892515))) (node (node (lf 10671546503) (lf 3162467) (lf 8781442903887011250214) (lf 10671546503)) (node (lf 106114751783081) (lf 7084333429808762830864) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114897932) (lf 9371810767442782191646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 6567707497755597504520) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 13221568645) (lf 8523833403) (lf 747674507984289804) (lf 13221568645)) (node (lf 1466531) (lf 102265520603164) (lf 1466531) (lf 1466531)) (node (lf 1581225) (lf 7822203197156533583896) (lf 1581225) (lf 1581225)) (node (lf 121510330671253) (lf 7822284272944942678060) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 80999653353768227677749252) (lf 3227925) (lf 6567779561946705330196) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 1008901984982138926) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691405487) (lf 918826688060915740) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056347) (lf 9371864822732938641460) (lf 2056347) (lf 2056347))) (node (node (lf 114910844559501) (lf 3244349) (lf 1044949473497514064) (lf 114910844559501)) (node (lf 91277957943850287122169894) (lf 1144030866671910996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15503777927) (lf 8264898036627138740254) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 8265096218100487585864) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805780629) (lf 3219847) (lf 8781695105466144456742) (lf 10805780629)) (node (lf 63225878470707) (lf 7822257235954015617040) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465358) (lf 7527046293573482151976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372022478413690945710) (lf 7010501413119470108680) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 13355786375) (lf 1999068) (lf 8560090967907697573900) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 774706001822973982) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 94905178124558541550600218) (lf 7822239225953552613400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 7379508373079091216430) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 43432789811215) (lf 3408159) (lf 8781442893991406600212) (lf 43432789811215)) (node (lf 8633913991695816810658) (lf 1008913530995081268) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551768223) (lf 837765192095219740) (lf 140200551768223) (lf 140200551768223)) (node (lf 778319) (lf 8265006136212335362102) (lf 778319) (lf 778319))) (node (node (lf 7748434236364146507923) (lf 3424585) (lf 8560054952304818077732) (lf 7748434236364146507923)) (node (lf 105015105904783) (lf 810727101253779472) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311039013061) (lf 7600842271570151194654) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 950356288330924052) (lf 15638257831) (lf 15638257831))) (node (node (lf 12550627475) (lf 878288798419763216) (lf 1071950177185398826) (lf 12550627475)) (node (lf 64324987412501) (lf 9371954874934276915216) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 8264961092519480180776) (lf 44535523156041) (lf 44535523156041)) (node (lf 860209) (lf 792708305234821128) (lf 860209) (lf 860209))))) (node (node (node (node (lf 1138821) (lf 2007253) (lf 1071931485487726600) (lf 1138821)) (node (lf 105014166282383) (lf 878296495538143256) (lf 882803388063383602) (lf 105014166282383)) (node (lf 11437260579116744491030) (lf 7600770210677578252312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 114912858316945) (lf 7600842279266732589100) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 110512261243017) (lf 3227907) (lf 801728704132038670) (lf 110512261243017)) (node (lf 57727112241161) (lf 878307491728326696) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738221977629) (lf 8265060162915189489688) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564368585) (lf 9371810776238875213870) (lf 14564368585) (lf 14564368585))) (node (node (lf 1187857) (lf 3162411) (lf 90170691780644) (lf 1187857)) (node (lf 59926672416781) (lf 1008908582051905594) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630403) (lf 927843783054671900) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 8265060181606887161914) (lf 876647) (lf 876647))) (node (node (lf 954862087049461892) (lf 3408215) (lf 936838889694953508) (lf 954862087049461892)) (node (lf 3288703017) (lf 9371702673355143708688) (lf 3288703017) (lf 3288703017)) (node (lf 15772278987) (lf 7084387480700872769566) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 720652915320127496) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1409359877) (lf 17114783975) (lf 87970325954572) (lf 1409359877)) (node (lf 864779649745617040) (lf 1008889885857701912) (lf 1044939574403203134) (lf 864779649745617040)) (node (lf 12282405033) (lf 7084324427007554584600) (lf 12282405033) (lf 12282405033)) (node (lf 1745107) (lf 7600878308063751618604) (lf 1745107) (lf 1745107))) (node (node (lf 10403045515) (lf 3162383) (lf 738678309751390228) (lf 10403045515)) (node (lf 128104447402121) (lf 1144021519279570988) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823350956063) (lf 918821190502694940) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 8264979113515059462196) (lf 1007643) (lf 1007643))) (node (node (lf 97316511015053) (lf 3309875) (lf 936845490254381104) (lf 97316511015053)) (node (lf 26941189316623) (lf 954873083104755784) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670170696942895236) (lf 954876376337989660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 9371864829330008408128) (lf 1990851) (lf 1990851))) (node (node (lf 1253401) (lf 3342697) (lf 8560090982201348735014) (lf 1253401)) (node (lf 97318390276241) (lf 9371729694952907980816) (lf 97318390276241) (lf 97318390276241)) (node (lf 121509793800333) (lf 8265060166213724373022) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485263) (lf 7674512142180183867400) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 11074183301) (lf 2056435) (lf 765688906493804556) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 109964249595932) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1531963) (lf 6862999526919656341528) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 8265042159511796252716) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 81000834017453136398098436) (lf 3408153) (lf 6494001592850987663380) (lf 81000834017453136398098436)) (node (lf 90068884532267570048622626) (lf 878301994975412276) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117047) (lf 810742494416699420) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 8265096207105371308084) (lf 6510321741) (lf 6510321741))) (node (node (lf 114910844690577) (lf 3440961) (lf 6272640672762163413028) (lf 114910844690577)) (node (lf 105015240155307) (lf 6346364587667236257808) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535120437257) (lf 6715389548831227346974) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 8265069198701746569292) (lf 16443547845) (lf 16443547845))) (node (node (lf 119307817394313) (lf 3408255) (lf 792727000153718826) (lf 119307817394313)) (node (lf 102816619585683) (lf 7527136352371890192400) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967751) (lf 6715398561528040243240) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976881) (lf 6272640657369000624136) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 13356032135) (lf 8523735103) (lf 1044912086343712780) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 878300893987373086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911211163) (lf 7379535382582227583000) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 8264952088618760306734) (lf 1728711) (lf 1728711))) (node (node (lf 43433863667727) (lf 3522847) (lf 855765297222090772) (lf 43433863667727)) (node (lf 1417261) (lf 878304194132918326) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751483038) (lf 1008901980485435420) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1827023) (lf 7822338321638029361206) (lf 1827023) (lf 1827023))) (node (node (lf 46731190509587) (lf 3375437) (lf 7010555471708161441828) (lf 46731190509587)) (node (lf 131404458746023) (lf 900799095143366672) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 6715425577628246376478) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 950356289404665892) (lf 15503777959) (lf 15503777959))) (node (node (lf 10478020865789331144716) (lf 819744752043212816) (lf 882802288551755824) (lf 10478020865789331144716)) (node (lf 64324987297813) (lf 783709901133414424) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 8264979106917989695528) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 8781442887394336833544) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1138823) (lf 16443416757) (lf 6493920523659648335884) (lf 1138823)) (node (lf 8191210140627843072142) (lf 837759151089598488) (lf 1044939574134423612) (lf 8191210140627843072142)) (node (lf 12819292339) (lf 6346436649659320827928) (lf 12819292339) (lf 12819292339)) (node (lf 123709085556937) (lf 6715425585324827770924) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 7379454317793297612932) (lf 3326211) (lf 7010510423617259749390) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 810742501865848876) (lf 57727649128457) (lf 57727649128457)) (node (lf 11658617006051033448476) (lf 9371873814539030609944) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1843417) (lf 9371873826633658515502) (lf 1843417) (lf 1843417))) (node (node (lf 26939175854089) (lf 3309867) (lf 91270203015206) (lf 26939175854089)) (node (lf 59927477723149) (lf 1144021520219095098) (lf 59927477723149) (lf 59927477723149)) (node (lf 55530505183301) (lf 900825483422728220) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 9371873833230728282170) (lf 1892581) (lf 1892581))) (node (node (lf 1677910023) (lf 3391835) (lf 765703200144965670) (lf 1677910023)) (node (lf 35737416572945) (lf 6862963493724590800912) (lf 35737416572945) (lf 35737416572945)) (node (lf 42336231399437) (lf 7822257243650597011486) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 630578718649188360) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 2483134469) (lf 2023669) (lf 6567779557548658819084) (lf 2483134469)) (node (lf 1008911880453030032) (lf 107212987154460) (lf 1071964470836559940) (lf 1008911880453030032)) (node (lf 1581239) (lf 7822194189957278826520) (lf 1581239) (lf 1581239)) (node (lf 1744981) (lf 7084387488397454164012) (lf 1744981) (lf 1744981))) (node (node (lf 1155085) (lf 3375377) (lf 801728704534691860) (lf 1155085)) (node (lf 11342749833) (lf 837765192699297838) (lf 11342749833) (lf 11342749833)) (node (lf 34638576082975) (lf 1144001175226662940) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 7600923348458071916596) (lf 1810635) (lf 1810635))) (node (node (lf 97317584773263) (lf 3506485) (lf 855781796473192498) (lf 97317584773263)) (node (lf 25841409253391) (lf 954875282128011340) (lf 25841409253391) (lf 25841409253391)) (node (lf 6912811079) (lf 1144030862041055260) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 8265096213702441074752) (lf 7315726437) (lf 7315726437))) (node (node (lf 10330573011789929414664) (lf 3482023) (lf 91266713354278) (lf 10330573011789929414664)) (node (lf 797232803100295312) (lf 9371756716550672252944) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 990906280989769868) (lf 8265096195010743402526) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 792721504474628104) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1006706695) (lf 17114816699) (lf 765688909715030028) (lf 1006706695)) (node (lf 99517413531813) (lf 116559171977244) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064422427) (lf 7600869289869380583448) (lf 33539064422427) (lf 33539064422427)) (node (lf 729159) (lf 7822347323339725979692) (lf 729159) (lf 729159))) (node (node (lf 774698310208405636) (lf 3522841) (lf 765693304540315668) (lf 774698310208405636)) (node (lf 102816082665643) (lf 878307492533633076) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309471) (lf 900814488306286620) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 7527109351664846848054) (lf 6241755165) (lf 6241755165))) (node (node (lf 7674638256168252833928) (lf 3195205) (lf 7674593222366639472676) (lf 7674638256168252833928)) (node (lf 97318524477583) (lf 7084234350616960499728) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135164195684672269221896) (lf 7527046288075924013086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 8265096221399022469198) (lf 1892455) (lf 1892455))) (node (node (lf 1269787) (lf 3539327) (lf 936842186350624810) (lf 1269787)) (node (lf 8929061900174174208146) (lf 9371810759746200797200) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405532717199) (lf 9371729708147047514152) (lf 131405532717199) (lf 131405532717199)) (node (lf 909393) (lf 7674593206973476683784) (lf 909393) (lf 909393)))) (node (node (node (lf 22541666230281) (lf 1148555360443678942) (lf 7674701295563557027852) (lf 22541666230281)) (node (lf 127005875364007) (lf 878307491057238046) (lf 127005875364007) (lf 127005875364007)) (node (lf 855786745484361882) (lf 9371783742546483036184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 8264961095818015064110) (lf 1826967) (lf 1826967))) (node (node (lf 87420906365067) (lf 3260709) (lf 1098959680723976212) (lf 87420906365067)) (node (lf 59926672416811) (lf 954863187500105782) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356260913) (lf 864790088797028380) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510288977) (lf 8265096208204882935862) (lf 6510288977) (lf 6510288977))) (node (node (lf 46731190509573) (lf 3408207) (lf 801730897652367396) (lf 46731190509573)) (node (lf 8781505959783715651750) (lf 1143993478645252112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906121) (lf 7527082316872943042590) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 116009617293350) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 85837127663780156267462668) (lf 864780748316999696) (lf 1071953475719888944) (lf 85837127663780156267462668)) (node (lf 16443154611) (lf 864774695634042904) (lf 16443154611) (lf 16443154611)) (node (lf 5436465169) (lf 7822284270745919422504) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 155653) (lf 13724904574675183108148) (lf 7674728314962298044424) (lf 155653)) (node (lf 10551960982613777399822) (lf 1008913528579162128) (lf 882802291236175920) (lf 10551960982613777399822)) (node (lf 16443154597) (lf 6346391613663047041048) (lf 16443154597) (lf 16443154597)) (node (lf 53331750395921) (lf 8265096200508301541416) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 79791760533807327459983364) (lf 1040481) (lf 1098955282677858316) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 954870333990141982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738222026805) (lf 8265006119719660945432) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510288981) (lf 7822257252446690033710) (lf 6510288981) (lf 6510288981))) (node (node (lf 113811198828687) (lf 3227943) (lf 1071938082557493268) (lf 113811198828687)) (node (lf 59927477723179) (lf 1144021519950659638) (lf 59927477723179) (lf 59927477723179)) (node (lf 12953575585) (lf 864791188308672540) (lf 12953575585) (lf 12953575585)) (node (lf 8302034753247350751392) (lf 7600923351756606799930) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 117108257235091) (lf 3375445) (lf 1044925280483246116) (lf 117108257235091)) (node (lf 3288719405) (lf 7822131135164449013776) (lf 3288719405) (lf 3288719405)) (node (lf 8560262142083443769480) (lf 7084369466302363254814) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 116010422599730) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 1335435) (lf 2023543) (lf 7674512144379207122956) (lf 1335435)) (node (lf 106113677910161) (lf 878307490654584856) (lf 1044949469739221052) (lf 106113677910161)) (node (lf 12819292311) (lf 7084306412609045069848) (lf 12819292311) (lf 12819292311)) (node (lf 941365585509941392) (lf 7600869300864496861228) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 2885787659) (lf 3227913) (lf 8781415869095107444750) (lf 2885787659)) (node (lf 92919941079177) (lf 878304193461829676) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356244511) (lf 774706000279355420) (lf 35738356244511) (lf 35738356244511)) (node (lf 778333) (lf 7084369478396991160372) (lf 778333) (lf 778333))) (node (node (lf 44533509398541) (lf 3211569) (lf 801734202898137130) (lf 44533509398541)) (node (lf 792728653582860428) (lf 927848738507571264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 125907840344261) (lf 1144019866924613660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 7600959383852160712768) (lf 1925351) (lf 1925351))) (node (node (lf 12282175639) (lf 3440993) (lf 7231916401692590342182) (lf 12282175639)) (node (lf 97318524526761) (lf 6641611572038928285712) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344237589254090412032012) (lf 7600923336363444011038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 720657313366704136) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 1908953) (lf 738667311950757900) (lf 9463472261)) (node (lf 1351843) (lf 98966985670684) (lf 1351843) (lf 1351843)) (node (lf 1581237) (lf 7084333434206809341976) (lf 1581237) (lf 1581237)) (node (lf 102762974726246480931749908) (lf 7379562415175108132908) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 42334217707533) (lf 3358995) (lf 87970863218708) (lf 42334217707533)) (node (lf 128104984289417) (lf 900827139535339566) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216672799) (lf 837761893560287260) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 9371846808334429126708) (lf 1728667) (lf 1728667))) (node (node (lf 114908697043081) (lf 3359035) (lf 127554087092284) (lf 114908697043081)) (node (lf 34637770711055) (lf 1008919579315667022) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512007) (lf 6715371534432717832222) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 8265060189303468556360) (lf 7315693605) (lf 7315693605))) (node (node (lf 10805780631) (lf 3252619) (lf 8781587019075087368230) (lf 10805780631)) (node (lf 32439284441139) (lf 9371765723749927010320) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197523471) (lf 6862963506918730334248) (lf 61028197523471) (lf 61028197523471)) (node (lf 1076488969238724782) (lf 6272631650169745866760) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 9597689991) (lf 16779215068) (lf 792710507479302156) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 139651063988252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 94902964506261946789871642) (lf 7084369463003828371480) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974919) (lf 6715425586424339398702) (lf 974919) (lf 974919))) (node (node (lf 918828891648401540) (lf 3490077) (lf 7674638249566820237332) (lf 918828891648401540)) (node (lf 102816082649227) (lf 927848737702264884) (lf 102816082649227) (lf 102816082649227)) (node (lf 105015642808479) (lf 1144008871808172060) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810645) (lf 7527136373262611120182) (lf 1810645) (lf 1810645))) (node (node (lf 10403094675) (lf 3227975) (lf 765702100633337892) (lf 10403094675)) (node (lf 105015105904807) (lf 756683904920027152) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107132035271) (lf 6641611579735509680158) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1004417075240370184) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671579283) (lf 107212047613968) (lf 8781505956480817807402) (lf 10671579283)) (node (lf 64325524299827) (lf 9371864802941729341456) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125265038) (lf 8264952085320225423400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 893009) (lf 7674611221371986198536) (lf 893009) (lf 893009))))) (node (node (node (node (lf 548883) (lf 16443662517) (lf 9002947931467330224136) (lf 548883)) (node (lf 105014166282395) (lf 107212584484888) (lf 1071953475720282160) (lf 105014166282395)) (node (lf 1499191) (lf 7084261376612771282968) (lf 1499191) (lf 1499191)) (node (lf 6510223377) (lf 7084333445201925619756) (lf 6510223377) (lf 6510223377))) (node (node (lf 84122371432581) (lf 3162371) (lf 747685508603494414) (lf 84122371432581)) (node (lf 57727112241189) (lf 837761900606865448) (lf 57727112241189) (lf 57727112241189)) (node (lf 33539064504349) (lf 9371846792941266337816) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288921) (lf 7600923345159537033262) (lf 6510288921) (lf 6510288921))) (node (node (lf 7600842271574581174410) (lf 3424553) (lf 90170691387428) (lf 7600842271574581174410)) (node (lf 59926672416805) (lf 918841538850160698) (lf 59926672416805) (lf 59926672416805)) (node (lf 565315) (lf 864793387331960860) (lf 565315) (lf 565315)) (node (lf 843877) (lf 7822320309438543102010) (lf 843877) (lf 843877))) (node (node (lf 954846693886673028) (lf 3490133) (lf 8560145024297365651492) (lf 954846693886673028)) (node (lf 4362477615) (lf 6862945479326081286160) (lf 4362477615) (lf 4362477615)) (node (lf 99740291179273090748661770) (lf 7822239229252087496734) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 14160855100) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 7158066364012550996100) (lf 2023655) (lf 747685508469276684) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 954852741401444376) (lf 1071984262045827132) (lf 123705863905425)) (node (lf 105015642742935) (lf 6641602569237720039448) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 7084369473998944649260) (lf 696403) (lf 696403))) (node (node (lf 10403029131) (lf 3195149) (lf 1044913185855340558) (lf 10403029131)) (node (lf 128104984289447) (lf 1008900885470511148) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956087) (lf 837756396002066460) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 9371765743541136310324) (lf 679963) (lf 679963))) (node (node (lf 10035389090457605734408) (lf 3195187) (lf 93469226663978) (lf 10035389090457605734408)) (node (lf 96768634421388) (lf 1008913531800387648) (lf 96768634421388) (lf 96768634421388)) (node (lf 8412670172896167502018) (lf 954875276826345500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 7600977398250670227520) (lf 1990891) (lf 1990891))) (node (node (lf 12282224791) (lf 3228003) (lf 9002803832771928522790) (lf 12282224791)) (node (lf 97318524493969) (lf 7600842263873569800208) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912724082829) (lf 7822320294045380313118) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 666607515668217864) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 10000375941) (lf 8255332411) (lf 7010510422517748121612) (lf 10000375941)) (node (lf 1351717) (lf 107214866432028) (lf 1351717) (lf 1351717)) (node (lf 1581209) (lf 8264925054926368129048) (lf 1581209) (lf 1581209)) (node (lf 134704470204565) (lf 8265006130714777223212) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 81000833945388945089052676) (lf 3277077) (lf 738671706776043540) (lf 81000833945388945089052676)) (node (lf 32438747488267) (lf 1008913530592428078) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691405471) (lf 1008898681950502940) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 7822347327737772490804) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 97317584773257) (lf 3350935) (lf 114359947591760) (lf 97317584773257)) (node (lf 91277957943850287122169870) (lf 1144037461594194016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8486430125394151096454) (lf 9371702681051725103134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 9371900862525073948744) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268876937) (lf 3416479) (lf 792726996932493354) (lf 10268876937)) (node (lf 92487031319406406334308386) (lf 8264979093723850162192) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929432590) (lf 7822194198753371848744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 7674584199774221926408) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 11208351879) (lf 2089087) (lf 855760899175579660) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 878296495940796446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94905178124557991190806554) (lf 8264961083723387158552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777863) (lf 7527082325669036064814) (lf 1777863) (lf 1777863))) (node (node (lf 43433863553039) (lf 3440927) (lf 801722101559345172) (lf 43433863553039)) (node (lf 8633859947400709554314) (lf 1144013272338382900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7084410014100092207262) (lf 864786790262095900) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1040479) (lf 9371810780636921724982) (lf 1040479) (lf 1040479))) (node (node (lf 1220629) (lf 3457353) (lf 765702103854563364) (lf 1220629)) (node (lf 131404458746027) (lf 819734300642738192) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035269) (lf 7822203200455068467230) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 792714904653398036) (lf 16577847527) (lf 16577847527))) (node (node (lf 837756402512576650) (lf 810737552788455440) (lf 801737494722134064) (lf 837756402512576650)) (node (lf 33538661720085) (lf 711652306021744664) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412365) (lf 9371765736944066543656) (lf 53331750412365) (lf 53331750412365)) (node (lf 7047094321) (lf 7010555456314998652936) (lf 7047094321) (lf 7047094321))))) (node (node (node (node (lf 1204357) (lf 2007221) (lf 720654015100207116) (lf 1204357)) (node (lf 8191075032088930599054) (lf 810737553325326360) (lf 97863783120946) (lf 8191075032088930599054)) (node (lf 11437512784544503578662) (lf 7822131139562495524888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573321) (lf 7822203208151649861676) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 1071944681774759950) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 1008913530189774888) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738221912093) (lf 9371864807339775852568) (lf 35738221912093) (lf 35738221912093)) (node (lf 1777877) (lf 9371846805035894243374) (lf 1777877) (lf 1777877))) (node (node (lf 9346855575561) (lf 3195179) (lf 1098968479770247204) (lf 9346855575561)) (node (lf 33538124849165) (lf 1008913531397734458) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663171) (lf 954865381221548060) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 9371864826031473524794) (lf 876611) (lf 876611))) (node (node (lf 954862087250813060) (lf 3424599) (lf 1044925280752042020) (lf 954862087250813060)) (node (lf 35737416605713) (lf 6420241635954756255760) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893197963) (lf 7379535385880762466334) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 6051162634893771505672) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483101701) (lf 17114783927) (lf 87970326347788) (lf 2483101701)) (node (lf 1008894837821472912) (lf 1008913529116033048) (lf 8781695118660283990078) (lf 1008894837821472912)) (node (lf 1499317) (lf 7379472332187444281368) (lf 1499317) (lf 1499317)) (node (lf 1728707) (lf 7822239236948668891180) (lf 1728707) (lf 1728707))) (node (node (lf 11476787339) (lf 3211535) (lf 747685509006147604) (lf 11476787339)) (node (lf 11879653541) (lf 810743601377476654) (lf 11879653541) (lf 11879653541)) (node (lf 34638576148527) (lf 927828389891653660) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 9371783757939645825076) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 114908697059469) (lf 3375413) (lf 96767761547312) (lf 114908697059469)) (node (lf 61026184060967) (lf 1008916280780783688) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670172895966150788) (lf 1008919572671741980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 7822347334334842257472) (lf 1597603) (lf 1597603))) (node (node (lf 1261021641035644936) (lf 3178861) (lf 801732000385220646) (lf 1261021641035644936)) (node (lf 106114751766673) (lf 7084360451406527102992) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989769924) (lf 9371864810638310735902) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485231) (lf 8559955857719852957704) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 13221666949) (lf 2056427) (lf 7010528436916257636364) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 112161125400604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638710399027) (lf 7084360455804573614104) (lf 34638710399027) (lf 34638710399027)) (node (lf 9002984002601856041108) (lf 9371846803936382615596) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 112711552835723) (lf 3424537) (lf 6567788569145960087572) (lf 112711552835723)) (node (lf 90068884478223274941366282) (lf 837768497676632116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691307167) (lf 819749693805658140) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321693) (lf 9371900851529957670964) (lf 6510321693) (lf 6510321693))) (node (node (lf 6493974569610265067656) (lf 3506497) (lf 6494001601647080685604) (lf 6493974569610265067656)) (node (lf 97318524510351) (lf 6420151563962208682000) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259970569) (lf 6862963501421172195358) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 8265096220299510841420) (lf 16443547813) (lf 16443547813))) (node (node (lf 14563942553) (lf 3441023) (lf 801734196187250730) (lf 14563942553)) (node (lf 6863008549520194945170) (lf 7600923328666862616592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858267791) (lf 6862972514117985091624) (lf 114912858267791) (lf 114912858267791)) (node (lf 909417) (lf 6494001586253917896712) (lf 909417) (lf 909417)))) (node (node (node (lf 1122313) (lf 115457101795695841518534718) (lf 76973062193164) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 837759151492251678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138001528610987) (lf 7527109335172172431384) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 9371756733043346669614) (lf 2023635) (lf 2023635))) (node (node (lf 81604190059559036492267526) (lf 3178789) (lf 1044916484390223892) (lf 81604190059559036492267526)) (node (lf 26941055131685) (lf 864791194952532022) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588483047582) (lf 1144009971319816220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2089183) (lf 9371864823832450269238) (lf 2089183) (lf 2089183))) (node (node (lf 29139004497941) (lf 3391821) (lf 7674638258362913259556) (lf 29139004497941)) (node (lf 131403384938639) (lf 927820693310242832) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668971721) (lf 6862999530218191224862) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 950357388916310052) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10478164980977407000588) (lf 819734301515366416) (lf 936845484885508144) (lf 10478164980977407000588)) (node (lf 11363716799950764785684) (lf 810731499300290584) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5436465225) (lf 9371783751342576058408) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 801715504489578504) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204359) (lf 16443547861) (lf 6567707499954620760076) (lf 1204359)) (node (lf 8191210140077751713934) (lf 878304192119652376) (lf 104460852903996) (lf 8191210140077751713934)) (node (lf 12282388647) (lf 6420223625954293252120) (lf 12282388647) (lf 12282388647)) (node (lf 114912724066449) (lf 6862999537914772619308) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 8781397854696597929998) (lf 7379454317793767399558)) (node (lf 10920940892388331929636) (lf 878300894926897196) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 11658630518499183001628) (lf 8265096191712208519192) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 15101272217) (lf 8265096203806836424750) (lf 15101272217) (lf 15101272217))) (node (node (lf 44531361898505) (lf 3359023) (lf 855775199403425830) (lf 44531361898505)) (node (lf 97318390292645) (lf 900825489529700416) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681079912863791333380) (lf 918839882200645660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 8265096210403906191418) (lf 1925349) (lf 1925349))) (node (node (lf 3691192343) (lf 3539291) (lf 8560054953404329705510) (lf 3691192343)) (node (lf 4362477609) (lf 7084324422609508073488) (lf 4362477609) (lf 4362477609)) (node (lf 44535388872717) (lf 8264979101420431556638) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126030764498567338) (lf 7674476113383164837896) (lf 1126030764498567338) (lf 1126030764498567338)))) (node (node (node (lf 4630618117) (lf 2023657) (lf 738667308729532428) (lf 4630618117)) (node (lf 303139) (lf 107213658325020) (lf 1098986069003436100) (lf 303139)) (node (lf 12282306713) (lf 8264916047727113371672) (lf 12282306713) (lf 12282306713)) (node (lf 64327135043605) (lf 7379535393577343860780) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 15944059559947) (lf 3408145) (lf 87970862825492) (lf 15944059559947)) (node (lf 15637749925) (lf 878304193596047406) (lf 15637749925) (lf 15637749925)) (node (lf 69823216705583) (lf 774711497837576220) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 7822284277342989189172) (lf 2056413) (lf 2056413))) (node (node (lf 114909770817679) (lf 3359031) (lf 936846589766008882) (lf 114909770817679)) (node (lf 61026049810471) (lf 954875284275494988) (lf 61026049810471) (lf 61026049810471)) (node (lf 4899528711) (lf 1144037459110920220) (lf 4899528711) (lf 4899528711)) (node (lf 7852597349) (lf 9371900858127027437632) (lf 7852597349) (lf 7852597349))) (node (node (lf 1261056275853262856) (lf 3178869) (lf 1071947978161750054) (lf 1261056275853262856)) (node (lf 864788446912544912) (lf 6863008529720864587792) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990904631520952460) (lf 9371900839435329765406) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407143362735) (lf 801728703729385480) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 2617319431) (lf 16846315707) (lf 8781415867995595816972) (lf 2617319431)) (node (lf 95119098552453) (lf 116561319460892) (lf 95119098552453) (lf 95119098552453)) (node (lf 67624059232299) (lf 7822230218754297856024) (lf 67624059232299) (lf 67624059232299)) (node (lf 974937) (lf 9371873825534146887724) (lf 974937) (lf 974937))) (node (node (lf 918813498284261508) (lf 3375389) (lf 6567833605142233874452) (lf 918813498284261508)) (node (lf 96218878664843) (lf 900818892459933748) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200551866551) (lf 918828887084204060) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 7822257256844736544822) (lf 15101305045) (lf 15101305045))) (node (node (lf 1204243) (lf 3227973) (lf 8560036937906308562980) (lf 1204243)) (node (lf 131403519221927) (lf 7822104113566684741648) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877768) (lf 7600833264370896437278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 9371900865823608832078) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080612379) (lf 684626312694005776) (lf 1044928579018129450) (lf 2080612379)) (node (lf 8929061901273685835922) (lf 7527172381168909221904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532684431) (lf 6715425583125804515368) (lf 131405532684431) (lf 131405532684431)) (node (lf 909361) (lf 8560036922513145774088) (lf 909361) (lf 909361)))) (node (node (node (lf 40133852274697) (lf 1148555360443547838) (lf 882782500026875916) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 900827138461597726) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1126004372998078634) (lf 7379562404179991855128) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 9371765740242601426990) (lf 2023623) (lf 2023623))) (node (node (lf 87420906365063) (lf 3309861) (lf 8781532965983954173972) (lf 87420906365063)) (node (lf 33538124898341) (lf 954870335600754742) (lf 33538124898341) (lf 33538124898341)) (node (lf 4362592317) (lf 918833285130780700) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 9371900852629469298742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801187861) (lf 3440975) (lf 7010564478907416199204) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 6346391609265000529936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443769540) (lf 7822230222052832739358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 950367284655325222) (lf 15638257865) (lf 15638257865))) (node (node (lf 10478164998020038557708) (lf 864770297789153296) (lf 1098975073886765104) (lf 10478164998020038557708)) (node (lf 99517816152213) (lf 900803493189877784) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 8265006128515753967656) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 74774038937608) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 548869) (lf 13724904574675183108148) (lf 8560226073697495678984) (lf 548869)) (node (lf 10551960982613777367054) (lf 1143993478645571600) (lf 936845486764720176) (lf 10551960982613777367054)) (node (lf 16443154581) (lf 6641539518842936737816) (lf 16443154581) (lf 16443154581)) (node (lf 5436448785) (lf 9371900844932887904296) (lf 5436448785) (lf 5436448785))) (node (node (lf 79791760605864921497911300) (lf 1040449) (lf 720657313769357326) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 1008913529518686238) (lf 1384489) (lf 1384489)) (node (lf 35738222026797) (lf 9371810764144247308312) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385289) (lf 8264979110216524578862) (lf 5973385289) (lf 5973385289))) (node (node (lf 6420178585566483398790) (lf 3260711) (lf 765702107344224292) (lf 6420178585566483398790)) (node (lf 59926403964941) (lf 864793393975787578) (lf 59926403964941) (lf 59926403964941)) (node (lf 106115691323553) (lf 954863182198259740) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 7822284280641524072506) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 117108257235077) (lf 3391829) (lf 90167201726500) (lf 117108257235077)) (node (lf 26941189333009) (lf 8264852992934283558928) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443753096) (lf 7379517371482252951582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 127557509644348) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1597579) (lf 8523800631) (lf 8559955859918876213260) (lf 1597579)) (node (lf 123705863954577) (lf 900827138058944536) (lf 114356457701436) (lf 123705863954577)) (node (lf 16577454263) (lf 8264898033328603856920) (lf 16577454263) (lf 16577454263)) (node (lf 1008921229322190992) (lf 7822230229749414133804) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 5033271307) (lf 3293449) (lf 7010555459613533536270) (lf 5033271307)) (node (lf 128104447402149) (lf 864785697394393132) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956091) (lf 783713199668314140) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 7527091336166825705524) (lf 761931) (lf 761931))) (node (node (lf 44533509398537) (lf 3244337) (lf 93469226270762) (lf 44533509398537)) (node (lf 96768634470564) (lf 954868685058244672) (lf 96768634470564) (lf 96768634470564)) (node (lf 125908377215173) (lf 954873077803057180) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 7822320312737077985344) (lf 1990887) (lf 1990887))) (node (node (lf 10671546515) (lf 3473761) (lf 7674638259462424887334) (lf 10671546515)) (node (lf 106114751783085) (lf 6715398548333900709904) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827885064449117683724) (lf 7822284265248361283614) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735147) (lf 6051198663690790535176) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 10000343173) (lf 135256306680024) (lf 8781388846397831544844) (lf 10000343173)) (node (lf 1368227) (lf 100066497314844) (lf 1368227) (lf 1368227)) (node (lf 1482921) (lf 7379481339386699038744) (lf 1482921) (lf 1482921)) (node (lf 134704738771141) (lf 7527136367765052981292) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 42333143932933) (lf 3391763) (lf 1071944682177413140) (lf 42333143932933)) (node (lf 15637749897) (lf 918841538044854318) (lf 15637749897) (lf 15637749897)) (node (lf 69823216607263) (lf 864783491727163420) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056395) (lf 7822338320538517733428) (lf 2056395) (lf 2056395))) (node (node (lf 97317584773261) (lf 3391803) (lf 10738303036) (lf 97317584773261)) (node (lf 61027123585063) (lf 1144027568137027662) (lf 61027123585063) (lf 61027123585063)) (node (lf 15503843527) (lf 6862945487022662680606) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 7822347338732888768584) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268893321) (lf 3449251) (lf 9002947947960004640806) (lf 10268893321)) (node (lf 32439150206995) (lf 7084387473004291375120) (lf 32439150206995) (lf 32439150206995)) (node (lf 100949364644900102929465414) (lf 7084324435803647606824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696787118) (lf 6493992579054663139336) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 10134560903) (lf 2048220) (lf 9002803818478277361676) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 774706000279396382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 94905178124558541550665770) (lf 7379517368183718068248) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 581655) (lf 6862999539014284247086) (lf 581655) (lf 581655))) (node (node (lf 1171471) (lf 3522845) (lf 8560081965106489327636) (lf 1171471)) (node (lf 129205167055019) (lf 954870335466537012) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551833775) (lf 810743593928343580) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810637) (lf 7600923349557583544374) (lf 1810637) (lf 1810637))) (node (node (lf 12013707411) (lf 3375433) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 96218744414351) (lf 774698303697944592) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 7084333437505344225310) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 950340894765252622) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671579275) (lf 734173610343907344) (lf 936842188229836842) (lf 10671579275)) (node (lf 29140480991253) (lf 8265096187314162008080) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 9371756729744811786280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 892977) (lf 8560054936911655288840) (lf 892977) (lf 892977))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443662517) (lf 1044909887589253128) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 878288798956634136) (lf 1098975073887158320) (lf 88521357582479)) (node (lf 34638307680295) (lf 7379409281792660979736) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 7379481350381815316524) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 110511187435657) (lf 3187075) (lf 765699907113009166) (lf 110511187435657)) (node (lf 26940786663433) (lf 878304193193394216) (lf 26940786663433) (lf 26940786663433)) (node (lf 33539064438813) (lf 7600977376260437671960) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973286937) (lf 7822284274044454305838) (lf 5973286937) (lf 5973286937))) (node (node (lf 7600842271574581174406) (lf 3457321) (lf 855774099891798052) (lf 7600842271574581174406)) (node (lf 33538393350157) (lf 927848738104918074) (lf 33538393350157) (lf 33538393350157)) (node (lf 581699) (lf 900822184887795740) (lf 581699) (lf 581699)) (node (lf 876645) (lf 9371846811632964010042) (lf 876645) (lf 876645))) (node (node (lf 954862087250813074) (lf 3539285) (lf 855774096402137124) (lf 954862087250813074)) (node (lf 3288719377) (lf 7084306408210998558736) (lf 3288719377) (lf 3288719377)) (node (lf 13893214411) (lf 8264961087021922041886) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 14966161468) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1089541) (lf 2023607) (lf 765699906978791436) (lf 1089541)) (node (lf 123708011454617) (lf 954870333587488792) (lf 130849266565180) (lf 123708011454617)) (node (lf 9076653868811560468630) (lf 6715389545532692463640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680003) (lf 7379517379178834346028) (lf 680003) (lf 680003))) (node (node (lf 11476770955) (lf 3244301) (lf 78072573820942) (lf 11476770955)) (node (lf 11342766217) (lf 1008913530458210348) (lf 11342766217) (lf 11342766217)) (node (lf 35738356146207) (lf 864777994168942620) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 7084387492795500675124) (lf 1007691) (lf 1007691))) (node (node (lf 79724190736521) (lf 3227955) (lf 1098971778305130538) (lf 79724190736521)) (node (lf 1433647) (lf 1144019869408149568) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 1008918473160097820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 7822338327135587500096) (lf 1925315) (lf 1925315))) (node (node (lf 12282159239) (lf 3309923) (lf 801731997163995174) (lf 12282159239)) (node (lf 106114751783057) (lf 7822203192758487072784) (lf 106114751783057) (lf 106114751783057)) (node (lf 112713566560397) (lf 9371846796239801221150) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7010429355525432049672) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 11074117765) (lf 8255266875) (lf 6494019602851450667020) (lf 11074117765)) (node (lf 29140078370853) (lf 105564055535644) (lf 29140078370853) (lf 29140078370853)) (node (lf 1384601) (lf 9371729699350954491928) (lf 1384601) (lf 1384601)) (node (lf 9003002018649834406084) (lf 9371810775139363586092) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 81000834017446539126980612) (lf 3293461) (lf 7010501419716539875348) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 1144009973803499566) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200686117051) (lf 1144006672784883740) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 8265069185507607035956) (lf 1810525) (lf 1810525))) (node (node (lf 114909770817673) (lf 3375425) (lf 1071971071261786192) (lf 114909770817673)) (node (lf 91277957943850287122137102) (lf 1144037463741677664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 6420241643651337650206) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 9371954905720602493000) (lf 15638241477) (lf 15638241477))) (node (node (lf 14563877013) (lf 3359103) (lf 7010555475006696325162) (lf 14563877013)) (node (lf 92487031319405306755432466) (lf 9371783738148436525072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644899552838074382) (lf 8264916056523206393896) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909421) (lf 8560027915313891016712) (lf 909421) (lf 909421)))) (node (node (node (lf 13355835527) (lf 8523833407) (lf 882782497342455820) (lf 13355835527)) (node (lf 30239724216359) (lf 878297595452440606) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911276715) (lf 9371765728147973521432) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023641) (lf 7600869301964008489006) (lf 2023641) (lf 2023641))) (node (node (lf 43432789794827) (lf 3473695) (lf 7010564470111323176980) (lf 43432789794827)) (node (lf 8633913990596238000266) (lf 1144021519816441908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9371810785588751548590) (lf 927837185984806940) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 778271) (lf 8265042165009354391606) (lf 778271) (lf 778271))) (node (node (lf 29138736029715) (lf 3539273) (lf 8781415881189735350308) (lf 29138736029715)) (node (lf 131403384971407) (lf 837748699420655632) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 8264925058224903012382) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 950357387842568212) (lf 16040911047) (lf 16040911047))) (node (node (lf 33537050976269) (lf 810727102260609040) (lf 7674647272159237783600) (lf 33537050976269)) (node (lf 64325524299813) (lf 756688302966538264) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 7084387486198430908456) (lf 5436465229) (lf 5436465229)) (node (lf 663601) (lf 7674638242969750470664) (lf 663601) (lf 663601))))) (node (node (node (node (lf 1335429) (lf 16443547861) (lf 720657313635139596) (lf 1335429)) (node (lf 8191210140627843104918) (lf 878300893584719896) (lf 1098976173398392882) (lf 8191210140627843104918)) (node (lf 11437512784544503578646) (lf 8264852997332330070040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912858284177) (lf 8264925065921484406828) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 7379382255801213173892) (lf 3293443) (lf 6494001589552452780046) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 1144006675268616232) (lf 57727649128485) (lf 57727649128485)) (node (lf 33538661785629) (lf 7822347312344609701912) (lf 33538661785629) (lf 33538661785629)) (node (lf 14564368537) (lf 7822338317239982850094) (lf 14564368537) (lf 14564368537))) (node (node (lf 26939175854093) (lf 3244331) (lf 792724804620124198) (lf 26939175854093)) (node (lf 59927477723173) (lf 1144016568389681187) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613893) (lf 1008908577555300380) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 7822347331036307374138) (lf 942115) (lf 942115))) (node (node (lf 1237015) (lf 3539287) (lf 8781695104366632828964) (lf 1237015)) (node (lf 4362477613) (lf 6641602564839673528336) (lf 4362477613) (lf 4362477613)) (node (lf 8634004080183119200394) (lf 7527109338470707314718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 6272523563778688778248) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 6272631652368769122316) (lf 4630585349)) (node (lf 1008911880453079192) (lf 1144021517937393688) (lf 1071961172301676606) (lf 1008911880453079192)) (node (lf 12953510057) (lf 7527046284777389129752) (lf 12953510057) (lf 12953510057)) (node (lf 1990867) (lf 8264961094718503436332) (lf 1990867) (lf 1990867))) (node (node (lf 13624270987) (lf 3244303) (lf 765699907515662356) (lf 13624270987)) (node (lf 97318121808009) (lf 878300895061114926) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638576148511) (lf 954849988058529820) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 7379562419573154644020) (lf 1827037) (lf 1827037))) (node (node (lf 97316511015049) (lf 3391797) (lf 1071953479075741744) (lf 97316511015049)) (node (lf 61026184060943) (lf 1144024269602144328) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630279) (lf 1144027563506122780) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 8265069192104676802624) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10330573011789929414664) (lf 3244397) (lf 855775192826740774) (lf 10330573011789929414664)) (node (lf 7084346957107568115856) (lf 7822230214356251344912) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8117504253868195217548) (lf 7822347315643144585246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411798191) (lf 8781316786604770230280) (lf 131407411798191) (lf 131407411798191)))) (node (node (node (lf 13221798021) (lf 2056379) (lf 7674611223571009454092) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 112163272884252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638710399019) (lf 7379508360984463310872) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002017000365523092) (lf 7822338316140471222316) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 112711552868493) (lf 3473689) (lf 7674593213570546450452) (lf 112711552868493)) (node (lf 90068884532266470469812234) (lf 878304193998700596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117039) (lf 837764092583575580) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820749) (lf 9371954894725486215220) (lf 6241820749) (lf 6241820749))) (node (node (lf 7674566190327676371080) (lf 3547567) (lf 747687702123823140) (lf 7674566190327676371080)) (node (lf 131403519221931) (lf 6641512492847125954576) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 7084324430306089467934) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 9371900864724097204300) (lf 15369543845) (lf 15369543845))) (node (node (lf 14563877001) (lf 3473791) (lf 801734199408476202) (lf 14563877001)) (node (lf 8929061901273753084066) (lf 7822284257551779889168) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967695) (lf 7084333443002902364200) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944145) (lf 747672308961034248) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 13745036271623) (lf 140204578889919) (lf 1071933684510588940) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 878304192522305566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102816351084699) (lf 7822257240352062128152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 7084369475098456277038) (lf 1728663) (lf 1728663))) (node (node (lf 81605370723237347941498886) (lf 3195173) (lf 81371108704276) (lf 81605370723237347941498886)) (node (lf 33538393350187) (lf 878307492667850806) (lf 33538393350187) (lf 33538393350187)) (node (lf 9371806279240076607646) (lf 819754091852234780) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826975) (lf 8265069186607118663734) (lf 1826975) (lf 1826975))) (node (node (lf 46731190542357) (lf 3457357) (lf 8560081973902582349860) (lf 46731190542357)) (node (lf 131404458745999) (lf 954842291477118992) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311039013001) (lf 7084360459103108497438) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 116009483075620) (lf 1908841) (lf 1908841))) (node (node (lf 10478164998020038606868) (lf 837759150552727568) (lf 1044931877553012784) (lf 10478164998020038606868)) (node (lf 12148170917) (lf 819738698689249304) (lf 12148170917) (lf 12148170917)) (node (lf 44535523123217) (lf 7379562412976084877352) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 7674647250169005228040) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335431) (lf 16443547829) (lf 666609714691473420) (lf 1335431)) (node (lf 88521357598865) (lf 864774695634100248) (lf 1071961172301299772) (lf 88521357598865)) (node (lf 12282388631) (lf 6641584554839210524696) (lf 12282388631) (lf 12282388631)) (node (lf 123709085556881) (lf 7084360466799689891884) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 6494019603950962294798) (lf 7379454317793767399556)) (node (lf 10920940892388331913224) (lf 819749701120606252) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1564735) (lf 9371900836136794882072) (lf 1564735) (lf 1564735)) (node (lf 1777865) (lf 9371900848231422787630) (lf 1777865) (lf 1777865))) (node (node (lf 44533509398543) (lf 3506479) (lf 936839992696242214) (lf 44533509398543)) (node (lf 97318390292621) (lf 900827140743299136) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681115941660810297348) (lf 927847081589604380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9371900854828492554298) (lf 1990885) (lf 1990885))) (node (node (lf 3691241495) (lf 3318163) (lf 6567833615037838524454) (lf 3691241495)) (node (lf 3288670225) (lf 7600833256674315042832) (lf 3288670225) (lf 3288670225)) (node (lf 59928820162573) (lf 9371783745845017919518) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 720654014831771656) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 2483200005) (lf 16443580633) (lf 7010501415318493364236) (lf 2483200005)) (node (lf 319523) (lf 94568939094044) (lf 1071984262045859944) (lf 319523)) (node (lf 1499305) (lf 9371720692151699734552) (lf 1499305) (lf 1499305)) (node (lf 102762974726248130400632900) (lf 7822257251347178405932) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 15944059559941) (lf 3440913) (lf 855771900063236116) (lf 15944059559941)) (node (lf 128104447385737) (lf 864786796906020910) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705567) (lf 783718697226534940) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 8265006135112823734324) (lf 1810587) (lf 1810587))) (node (node (lf 114910844559503) (lf 3408183) (lf 1098976176351641650) (lf 114910844559503)) (node (lf 34637770743823) (lf 1008918479804039244) (lf 34637770743823) (lf 34637770743823)) (node (lf 98531217785703672605851654) (lf 6346436652957855711262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 9371954901322555981888) (lf 7047258181) (lf 7047258181))) (node (node (lf 1261056275853246472) (lf 3228021) (lf 7231979452087373643814) (lf 1261056275853246472)) (node (lf 864788446912512144) (lf 7084369458605781860368) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 990906280989720716) (lf 9371954882630858309662) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773255855) (lf 87970057519112) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 4764803079) (lf 16846250171) (lf 792710504258076684) (lf 4764803079)) (node (lf 125905692598437) (lf 123156241842204) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576115755) (lf 8264952076524132401176) (lf 34638576115755) (lf 34638576115755)) (node (lf 729111) (lf 8265096202707324796972) (lf 729111) (lf 729111))) (node (node (lf 7527046280383705464964) (lf 3391773) (lf 792714902304587796) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 918833290969448500) (lf 129204361732267) (lf 129204361732267)) (node (lf 105015911243935) (lf 927836086473162780) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101305037) (lf 8264979114614571089974) (lf 15101305037) (lf 15101305037))) (node (node (lf 3422724115) (lf 3260741) (lf 8781397866791225835556) (lf 3422724115)) (node (lf 105015240155279) (lf 8264825971336519286800) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485861384) (lf 7822194193255813709854) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 9371954909019137376334) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946378259) (lf 878285499884830736) (lf 93465736609834) (lf 1946378259)) (node (lf 1482805) (lf 9371846788543219826704) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 6862999535715749363752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449747505) (lf 747672312182259720) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 40134926016521) (lf 1148555359906676926) (lf 936825695555420172) (lf 40134926016521)) (node (lf 8486322024707362447522) (lf 918841536971112478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1126004372998078618) (lf 7527136356769936703512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 7084387489496965791790) (lf 1630359) (lf 1630359))) (node (node (lf 96217938927759) (lf 3326245) (lf 8560226080294565445652) (lf 96217938927759)) (node (lf 24741897609229) (lf 1008906383028650038) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362592305) (lf 1008905279020367900) (lf 4362592305) (lf 4362592305)) (node (lf 123709890896033) (lf 9371954895824997842998) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 83417800140907063963435012) (lf 3457359) (lf 9002812838871671652388) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 6715326490739862650896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7969930299079227113608) (lf 8264952079822667284510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 116010288382000) (lf 15638257833) (lf 15638257833))) (node (node (lf 1302559) (lf 878307490117713936) (lf 8560145030894435418160) (lf 1302559)) (node (lf 134702322573477) (lf 954846689523630104) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 9371810772940340330536) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1071931485487333384) (lf 2007157) (lf 2007157)))))))
set_option maxRecDepth 524288 in
private def p32100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xede28183be80173e7421983f91f663fe40f7930304c23f3411e83fb201a1d241ef803f04b223ec4dc88cd11f227144a588af136e23d44e4891312024a9c3c489b10b32002c0658113093a3f9416a832f06724004281832b076d127624e84f907820b7c1df400b8e5e1c741308fcd007e092c11e8009001602940c18fe50c7618f43cb9005201614d43b0801504ee10341ee49b18f1209847e68749259d10ce1fc8fb31ff207bc98182611f9a08f41fd900d0e920f7c01f825911f626e446688f7139626c4953824b050e0b0c1548433200e3f6c1ee875f002a00ac0ae81830c7618f480292810e3a14cc3bdc54f0ef54a0631e90050c761d7c0f782611f9a08f43a4803f04b223e44e288af11ee272c4d888f51392240498080d10b3214bc2a79280a6070fec80683df07f24bf47d9530184c23f3411e80a10012029413a8fe5065e0bc297fc31f05dd4bf63f882611f9a08f43a4803f04b223ec4dc89c110054bee286863d0a3d4be61b492f78fba402a97ac0a925d549163c79244a5e7028c08b80caa5e3244c48082d305a21c4c0048274a5df0c247fc52ed91f227144a58498a5d708f417a82d0a5d30964973c7490e824b9680692e39082401a970c6930d054b7e4228682a5bb210480652db80e60a0a96cc7730d054a0e02a9282a5af0f7c12382611f9a3fe494983e107de3fdc806841d0fee490a96ac7f707ad4b4e1208901122609d400482d4915b272c45652d18dce2192967c7a320114b3648b889525314b2e3728534a593215c24152c78f1e402a446c88d001d2246448800ea58b1fdc80652c384263f021b5c23f065e09cc13a840f00c240041b58fa2a58314343a3863d0a41236e3498652913f06f4435c89f11b5218e43186bd10d54afe0378682a57b144429a52bb8eca1e1a95cc807256f257c95ac9b913814ace0368280a56309f413f801b0e4a0bc2957c755048a101413352ad88b23fe2955c9c912014aa612280570eae09aa130c261254f40243f38feea53f09d40308fa2912b2254482529d83963f022eec51300de17743b7854c937b1e34169426392022724491426184c2098a4dac903139624521ffc2a1048a0d444da82690e361c741ff49b58022004c140872505d926ae19c8fe5065e0d1c1a2929c925b144402b87570a61233e28880570eae14ca44cc899119d16fe4e489128b73240c4e5892c87ff0a0400d82ec87fb16fc35d85b884c30914191831d20123fe47ce8fe504c20ff4802875707fe0ad413548b1803a15140c886a10b090ffe1fe90050eae40247fc83231f3a0c747f282610f1a0bcc1ef84031f660ffc1fb8ff6911f267c45843ff807207bc28880a5048211640af82d71226223c45588c901a2060c2cc863b0a690ff61918f9d063a3f9405290090f1a09047fc82f30e8616844d583fd1fee116416b8913111e26d43d143fd807a14341fe83ff1f6640340f7863d01a21484457895d938a25724d5c3231f3a00f480485a10e8614347fc831d1fca0984052878d04820bcc12282b504d61c7c3aa900d0f4626d44db888f112a244c4ae82d70a42114c22c863d1fee4a7c7d94261814a1e3412082f3048a0054017805704c2014c8028fb30a1a1d0c2d081ef01a222ac457888f112a244c4ae82d70a42114c22c863d1fee4034495c7f707b5098e15a8245254a40144de8013005e013c0298f9d1f66098c13383df07ee10147fb900d1ff2090c0af87f30c7a07bc0c188c9111e24ac1e7845308b211547f2900106a60ba2131c0531f66013c7ce802f002a004c28682450e3a1c7c39c87510eaa098c8039009201a168431e852112b225744478895120226ac4db92a71fca1e3418387a2a54f0bb4197835706aa0d448058fa31fb61e2c3ae8061047e1c6413c87f3081a0f647fb49bd856a4a94802824504ca09a41ef840307ee101438e87391f663fdc8068ff902be18f412187f3100e26f4447892b079e114c22c84551fca40041a982eaa54b091402b875704d14a8e4e288f8a5431d1401f8258a53f059c1ed529d9f46402c05a929b8f2e0bb294cc24100c20cec13a529791764a564e888e8821f19ac47689c713290436086801b021d4a4e7e68ff907da3eca948c05d0ebe09d20ddc66703754a3e4dd896c9f9f0a441448fcea51b1bc434d8706a5171bc4308858f0bc149a63799268a51302bc18f80da8ae30da494345638ae2158c34152878f2e1f12942c79905d9217e93f87c090bb217c42e87368b0f079c01645818b0e19b42c052838a2219343a98534a5031cf43bd527f8f2a1e4c366527d934649ee4e689869d9f3cdc2498ecea4f31b6432081f524ef262493ac9c711c149ce46f89cd134549c637a868310ee1b3244ec89d130149be1178cae8c1f1bcc2a0858f0c1e1782936c85724d70b6c24052698a821792933c5410de218542f0526590b621fa931c6f10c361b7c381526190ae21a23e4c79705e11f1e3e487250f8d497e0de925d91d22744468525b906a13ca92cc8f11352276223ec1e1091a11a223dc47d0d9611ea92bc1a703ca087292ac3a10c0e030c09452538dde07743e8525183d2085a927c4a1249b0f1420b524b833a05e40dd5249878a12141fa47d18956491a352c7d70fa248aa32cc62d0cb21a943215247833e080a058c0ad01621b32922c2410682115c169524382ce0f62920c23d04a9) (ReplayFast.packedGroup 6 0x1b414242d38f1e0b4a24cd00b1f4610ce3c7834301520b52210c35b0ed60ab495943f980c20cec11e83f904ea1c34389825326120b5a1fcc23d1202240c4e489cb11ea2454129870f05ad0f4e40a82e990a2219216bc0a906760b52169c33d0ec24b4a069c23b0dbe0372050c6dd0ca500be0398280801702d49824003a54e4b3c7fc8003083a3f6c20d900100160f4420692a7049609847e6802f05d202847f2826125263ecc7fc84531f9a08f406988f511f227244e2890112960b4c4d58e0b06ae2332169c31f1f3a07bc24d427784c24b9c7e640d384c23f347d9803f252608f497440a184c23f347d9803f25263fe411e82fd0142272447a92e881a31b9443240a19202244c24e402f9ff2000c20e8fdb0836400400583d307a21034953824b04c23f3411e90090e8a0c5c16988f511f227244e28901122626dc017849d1f3a3f9423c80a11356034480283fd0b4238441ab900b0f161e8a068c2d7086502861308fcd0496002c00183d1083e106c1e9841d1fb6402416988f5139224040178f9d007608f42068ff9062e244c800849d1fca23f44cf89610e8a10847b18f6505c20fe41a28fa301a218ec05090050a22015432492bf005903461308fcd047a000c2068ff9062e0b4c47a89c9122610747ed841b2002240424e8fe500160b6c170824b254e0f441e9802f1f3a23e44e288af1f8203442cc85a1200a144402a85350a5e00b43a788b081a309847e6803b047a034406980090226126413b8287077d12663af900705860efa1fcc2611f9a08f4001840d1ff2402418b82d311ea2724489841d1fb6106c8008901093a3f94005847907a20f4c0178f9d007623f44cf896111f2271445789b70e8a0fe47e08433200a168406880090f4611c63898278886701540c943f984c23f3401d90090e8a18ec050900505af1934325886885a709847e6800300160f4c1e882d3007600bc7ce42d39ff209847e683170e8a08f412c92d707de4b92050c50d0b421482017c04d253a062a001c2611f9a402400183171ff1000e7fc82611f9a000c7ce803b08664c1c80687490016114c125823d258a096447c88fb138a26e44a589c1093607bc7e08fb30c760fe492187f1100d000e80482611f9a10cc983900d0e92002c22992a7049608f4017831f1ff23f94962878d0006096447a88f91392271448989b7137a0b5c3d1832f25fa0284054859920023e8c09980dd00224b0c0834003a0124a9c017831f1fca1e342199307201a3fe496282611f9a1d240058453049608f4001803f05ae3ecc48b83f9248627143f889be805f10cc983824b04c23f34169802f008600fc8028fb30a220fe4921871f0ff621a437392ca85a710cc983900d049609847e68f631eca0b4c23883df07e60f647d987fb009a064c0c581cf0dca1b34058864f0b5e038a238c2611f9a10cc983900d0e92002c229823d04b223e44e2894b08e23f942378ff9200213f424c447191ea2724489900904c23f340058453254e092c11e878d137a0b5c19792fd015240047d1850302660ef2169d00904c23f342199307201a1d240058453254e092c11e847708e23fe47f29001258a1e3497e825905a64c262df88f4a60f092c1fd87f707b14bf619f833925fa3e8c0368fdaa60b0d541764fc183de3ecc7e083f90396063a981c1cb04654b1612582611f9a0f7c1f792c507b126fe4df8802a6034aac47a52d784c23f343a0823d04b2095496b9300886710cc804816704c24a4c7fc8fb3002a008c0058453254e3f3411e8745254223e44e289b71296126c0f78fc11f3a051c94480dd1fca16640ae5301851a3f6a97ec32f06723f6c154827ca48b0aa4141400b84c23f34005824b248a0f5c3fb900d07aa059c7d983f308664bf2922c41d1fb6106c800840d0866002c12582611f9a3fe497f900d1256008c0b38fb3252600fc97182611f9a08f43a0875f051a096492289c911e94bfe3ff8862a5e337846ef848919814b3e2848fc0a53f059c940c04d031549161308fcd047a24044898273093a0cbc1a38fe50f92402a4d8c2fd1ff110ce7fc826105d23f32005c2611f9a3fe400582e9862e4022005c2611f9a0fec806874907f23ecc01f8ff907be4a9c125823d04b223d44e4890112264c0c005843307ba103420d841d20023f6c24e8fe5063e02bc97f82e913561e5c466c35520163e8c3b0806104f1127619c845705a60b44389800904f110ce1308fcd047a1d241ef803f04b223e44e289b7004600547e08147251203747f28599201205763c687a280174c0c1308fcd047a0fec806874907be0fe47d9803f04b223ec4dc88cd11f227144db88f51392244c7fc824b1ec63d947ce81ef086612747ed800b051a401c21a83dd002a00ac0ae8169030618ec31e900513621d3c29985630ece1cda4d8c71d1362166429a449da54e092c20e83dd003a09f41ae835906a2402c80092451fc9002e7ce843307f23ecc7fc81ef260609847e6823d07f640343a483df007e096447c89c5115e23d44e48901254e092c005849d25021d84805835705e2008c21a83dca503092c1308fcd047a4a041788023016a0f747d1840d00c209da940c2611f9a08f41978355253d12767ce891312023fe41308fcd047a3f9405280cb0226127416a92f10e26115c94c90011f46140c1af83be893b3f9419783392002)) (q (ReplayFast.packedGroup 6 0x20ac37a88cd137e34fa466ccbd124619246e887111b8a233449281e30dde24543ff894b1b9e1a1447c864a9b9705dc325c62d0c95233624688cc9b93078c377849f09a6370c92383c511e211f44d48948922b19246e886f5122a1c346e74915922a127c3248dd1137b20ac4dcc6f5137924563248dd1122a34fc6e48dc7102a37044dc9141092632f24dccdc1151613a42718dc31b8a0f1424289b89b9319246e88b8b9056270637a89bf89b226f6428887c93734b5489c49158c92374448a8dc70e22371441586f51516202c40a88511b8221f42698dc307ae0f1465e848d22710f461e8847e922b248c48a81dd197924564668685122a18b43ff8cbd092605f432548b193a226823b9c8e90405192665e89250ee6306c4588dc503c21ffc40988151b9a3704316817d0d12190c2468648924b1b644914773997a22c46e286a3102a3704246844d1b8e204c6e68773111234fc6e786f704461262489c6f11249079e0f380fb042922c64668cbd1226371c4588d3f1026373424987728f471a2431687a293631e2c32149ad935225524b0c62d0d1206640bc81b911a2234c4e889cd11d2261c10186ab0c85244e65e8961110a244a4d5c4451b8126264e889ce9297077436c862d046223e44a54961916234fc0ee88131b9a1b6431686ed0ffe20546e0817d110a373c118894b845e2e2c60d86890332190c4c38989139a271c47588d311c208040de8931822a07d2458c9311162371c11488851b9d22c649886f7102637343ff88891b9e32f440a86e11b82124c45849318dee2a2c42b880b102a1c346e7892f099a22246e3492f83d21bdc928847f034e06b41ec492789b606b492849258d2a1b7438349239026373248cc4dd01c9245636889139b9e241e378870c920b1bbc25281e3040524062af88fb930e27344b448f982ee113460d48d9938e2622466c8151b811dce2598772916305f436c862d1112373c34d87030446089c60d8b8b0d12190c4c38989139a271c46988e1037e07f403e80c31b92186c6e547f1939a274a3d1c64303721e2e4c389cd11a51dce37686d90c5a1ffc0ee88151b8205f40fb88df11c227344e388eb1312080c32f86428e23216c41586f5099e21f2387c987139a23aa386c69b0931192e32186499312271c47081f68b7303ac09545af9016204439b453592aa1f4427fc9a911e113ee4e688de89331b84383447191d227444a743cd83ba494c1b5c1f706a723a44e888dc85a7068492842778d1a1bf212ac04304a909ce057836925350986043890113922282129c7970f85039642d802f906a21f2006c2470ee64b6a003c247000e10ac3418773005d001e123827f000b20b496c400384c23f340068fef25de00347f780050006001c1cf8252800f000c0039001001a3fbc7fc84fb01ca4bb2131c9a911b1094605780da8007000c7fb82610a6a3f32002c00d1fde001c80084ff01ca00347f7800720020cbc0018ff704c23f340028fa304a23f6c1ba92f684a3103c14483a3124e27141288648800b00347f7800720020cbc0018ff704c23f3411e80051fb6103c14480610746098c138400581ca00347f7832f00063fdc1308fcd000a0fa480682731246272448992f525f23f92002c0e5001a3fbc19780031fee09847e6823d0fba402c1b48fe501524bac48b8915138a272c47c892f124a09cc80687490fe6096400283ce84e700347f7832f04c23f341d1829725c50396003900100060d4c7fb400d800e40040018ff706a6000c7fb8277201a1fcc1308fcd0e920fa4197823d1ec63d941398fe501ca3f6c123835d06b60b4c8058fa301520b6448b89c5125e26b41e683cf081a003438c875b0eba4914803807300e220f496f40e584e63f940018ff704ee40343f982611f9a0fa40039001065e08f420783cd126226e4483891906d63e8c1b1900b0f1e1d84072436b8152018423882d884e7000c7fb8277201a1fcc1308fcd07d2001c800832f047a0d541a883571f463f6c805840f00c21d841e685b904f10946388870d047a2414497827304a20f321a9c4551ff10b4e1a8835d258e3f9213bc27705a6402c1ae836b1fb50b4e3ae92e284ef4024169827720150b4e0039001065e000c7fb82611f9a08f41ab835d06c63f947ed8fa305a6103c0308917112a09e2169c23d08be0c044de42778f9e4022072c27900120b62003c2611f9a03947f289b1000d039616982611f9a0d4c1b28fef05123f6a003c2d304c23f3411e8007138a245c0728fef05123f6c1b983710931001e16980031fee09847e688f9135a09dc2d7835906c23f6c805828d0f1e1d8480392dd047a0fa43f9800704b116be13b892f11f20b4c1308fcd1fde0a5c80380031fee09847e6823d108240341f487f304b2001495683ce85a7000c7fb82611f9a08f41698fdb06b20d941b983711fde3f948058fa305ea10cc48b89c511f216ba324c23d11f2241412a800104e10dae3af92e285a73fe41b58fe500063fdc1308fcd07c20bf41b58fe504c23f3412983f911ea3e8c4e4837705a6402a003c0070e310dae0018ff704c23f341a9836d1fde402c3b0836b1202272447a92ef00063fdc1308fcd0b5f094c29ac3e11ff1094e1308fcd047a4b9c129449b8ed6126a072c361258e09847e6823d065e0d7c16a80a91f450386070801301c9127634f86828937) (ReplayFast.packedGroup 6 0x1a8c07286491c9e221472686f10dc21c343819317045a355c5ce83c1073e4be4722807f0ef2110471d8e4f262e355c25f86f10e1a08b45ce86a30dc21c0c2f481e109e238b47f6930b039223a46e489d11c961a1c97747f18fe2251a9a8c84b0972402a7f7c6f70a82185c7f7534f870e4d361379116a69714642af46538d2e194a017c6f709d200ba320c62d0c814d2606181f8a68f1a3c7b253458db24d0e0bb87a281cb03949a0c6e1267f215c433533d89f6254299dc36107714ce64b589c7117d4cde61986f10e0e1c0c11985e90c4218647228e4901024cd629c855ca663204c43052f98bd21bbc93186151c8e39243d580eb0b124c3c96c85caa5df259c45d855d025604b429b853901ce030c724928b1c8d4b664bc88ba8cc71b6c96c40e581ca215c33192f925de30f40cc933111d2274446892450d124cce72f80d190260342998c1dd0dde494c1018e37096641247315245a48a06e472f932f82da4cb634a8dc8a5f30394331864925de4be4249932d088238da996c1dd0dde1f4425588e913a2253c1ce85008c971b6432552ef9116198a967c17d0c9535660be81f692831bbc98592471c9e127c98249198c0618242fc8e471c8a183c72446639c9a039432486631c3e4c8c3728e4b0d0a11246ac8c328cc7393436a80e5154e077437788570c924bbc72786f510564c1448c887b093e13847168e0d033e491c13788e911da27444e388d111ba26144d089410832104c32e8663261a236c37e92cf18661a8c42383b90eca1fbc13f91aca61b0fac1f281f68df71a1437d8e4b261a034244bc00f133e225a329c8210ca54ca60cc81b8a64b01ec0de4e319732030c718530b8dde131492350498dea24626aec0bb03e9356e37784c1248d35663728e4b0c5a1b9c72386d503ba1bbc0cc817711b6234c46a89cd138e237c4c389a503ea19042ce827681cb215c324930b0de21b840728d5714d21c3434d93230e0635442498d5916fa0e6c1e088871ac620ac982887b093e138426e87a50a02353c6a9894f04de274448e834f01da357430887b91ab6038413f80c320914c7627d88bc9ab317a411686190c4230146ae8d5902ea14e4040868f0ef206d42ae928f11ad26364d4898c9187255c46140e58dc24c8c378869b0e0617a4386822704464c74324932509b64b7407280e726520e6c4438c3f1c5601ec0ba812b265706d47f0c925117d3f468088fd1051a3f82994c88717454c9e468897993a225e2992c6e126461bc4386822308a14c8e42b9321902a219298fc7650f810f4642b83d0a63b1bc43868223186619241138b9d00f61b8442b931b936221920dfc8d501ce271c45f812a836b06fc32f81b493631ffc40a88131c3e392c0ba862d0db21a244d881bea633130c97453178dc24a76378822325394c5635986a903ed4c4e49289529b9318cc6e453118cbe197420c45238c66148a987c0c30be204a2986c6d50dd2204c725862d0d0a4b3c93e86fca59f1ffc40992cf1c954c2e97e864f1ac24c264458d568c9f215c27193048a4f149c32753058dea20ac43e48db837206f40b6817502ee020470f8e4b1c8a18cc372882111b54bf697e8e4f1116398a97ec88725dd37264098dc8a5f3112471452f781fe08ea97ac6892489194e31986e50ca54bbe4428e4ca5db1b9c433492192ae2482975c1cb21a54ba61378418a5cf05dc0fb52e58c66194a971cdcd03714b7e0db86db018649d646a927503e94b7637b81ad03d2087296dc1e1091a05d40fb52d9818607d296bc6d902ee4b560cc87a2937320d44dc409b80d6026a969c6bd0d7e11fa967c17d0c85249e37b8926a5971bc494e52c78bae0432044c08d011200b2962c6f510a220d4269887ca587105c23492bf927e4ab64e68946a54f18b428c863e927b274449e529d8d3a1c1a4c8c9d1132219aa94dc83110661cda4ebc9d712ff26ec4bf529380fa06f292ec82101a149160bb81b8a01b1bc424c467989b21bdc42d867910f9402e1e2847ca0131bdc27192508ca7062432950078202183a802c76b0f0d3fde03e81b69ba31d441334dcf8dee373a33cc6790d02373e26692509b931b9432940a18c660282479c95711e5371636f861f0e09370e38e8786997b1b2c43246498c9232f26e0c8ed082e34fe4e38940983706e4545c9a5124b271c46a4649983610ec6e184451b8224946e88649151637246e786f10e1a08a437085051a7e2194262885710a637141eb83c5091a48426e4c925110a37426e3c82d10521cda60dcdc7124a221c6e849c18cd623444e889909357067425b9000924b24946e387111b8a10ec6e184451b82113460d882b197a3fdc4d589c11a7e1bbc25b89bf13721aa46e447738dd2078c37e89a113a2066425d8772916322c447450018d1a1ba40f1894b04053fe631b88590ff926ae4928dc70e22371424689aa9fef24946e38445089a37040ba8c1a9fdf04042f04fe58c661b8c3294fdb8c66194a291c5230c9d3f36319864e924b19244924fc183321a240dc4fa382ce0f527cec1e1091207da7b2c1b91ec707dc6e6c4fb11a526fe0ee819906d6080a4a5d25d0371027e0cc8904813b0274008809e924b222c6e7892390a224563708864919b1ed43dd87368c9319246e888cd1b9e23e642888198dc2219a406c80d10321cda466c8cd1116371a466c6491ba2))) (q (q (ReplayFast.packedGroup 6 0x27444a2491d93a224724a6c94d1365258e4a689629173267c45c48a7933e229a446c9c9111922ce4e488b28e3326bc38c46b5933a1ad24b8c9990d6925964cd86b48cd7265c33548c7932a19aa462c9930cd516364b8858c8a7f259429f4161918a058244dc8c702c1003e44d800e9127224c00752f9833e080e3778202a5df1a3437ec6e90df9107e1fd87f702d2107c1ec45238d261b8c29147d18dde1f42293c6e50a4d37163788dc489371a8424d4fa384963e8a24cc6f509314b0602092c088670904219400b8492002a959c247256509ce12482729257092c49545718ee215c2942c2492509499637a92648f9309243e4426d848a09b2135c24504d514b6288852c8a67144429947fd8c6e1ff20b5c63902d5099e122826684d309141344265848a0992141c24705050a1612382848e131bc438447078de21c1a382c6f10e091c0e37887028503091c140427f848e09fa13ec24704f9195e31986568ca318cc32846558c6619522cbc5150b2d14be288852e8a63144429845e18de61782385c6f10e151536289854c85e3092417842eb84920baa177c24905dd0bb612482ec8bc71bcc2f145df8de6177a2f2c6f30bc9179e37985e691071bd4441487b8dea21ea43fc6f510fd0f6e12583da87bb092c1ee43d984960f621eac24b07a90f5e12583d6a487092c921421b8dee086a10ac6f70429494637b9250842f1bdc10b42198dee086243ec6f510f9220637a8880a5bb136c96e4ff990623fe2210c24708410ffe18e83fea4c71a6493152578dee495a923c1ad09ca087637b821c930f261c0dc51a78a861a0a831c2010d621722800c5410c2e16127f9c01d03213fb60ce82778d1a1ba40de8a8b04ed3fae0cc90009f33079c0164f7f808a025240ec14f0139149e319881d0a4d38f6428802e9b931bcc2a0868297374ab447541e78dee079a2b4c5690d0526b60ce87a2930f06747164981930e273446981b491d31d443c348d591f6156207dc0fb01fa00b240cc1a1201116d67b181b48a6b163c36f86110b690b4e378822305a5039632480e5039223a46e485350d2a1a6c34f89808a6b14d4428881911a9237e30f823291ab19240e4853511d22144982849f01ca37241ce86f511aa12242808951139a237c61e89cf266523566188e41135a1b843818e3d0a02254c4e388d5173538f62498865102a38726e8c6ef0332080a4e7c6d902ee3e72474c6a30a6a214437a81c901ca1924415930510f623a4244933b073a44c47bf8441089207440e28feb0d0600348d08293051647dc8b88919848a3742474c85111162064720453583920394324853511d21a5434d869f12322602474c1c90a6a19240728f990912222c4438c3f1cc60e7437886e1201a1c0c4748501094a12846b18e39044e06b441783c1174601ec7bf8feb0d06159c04e48e98dc21bc4381900d129e254c4e889c711d2235471e8e2b086a38e49298d63044e2e8c03d870d139e06d271ec953138e23544a889cd11be05d496d81b50db601ec72c861f17452e6e0da807b01022e6c3108e3c8a6b07240728dc91f3212240f086491fda398c1ce93171ac61bbc25284410a0214d471c4fed910e07227ccc8871c853e0642a88530e6d273e0b689ce9b93222c0e4496b938e25aa4c0ce531c82397c46d8c3c923324644c04dc3951606d248cc88912312a9e22084ec939f372473049ad82da05dc6e48e3e91e323c44d6850093032224721496d9f3a251e99e8500923f00bc6b048e792ae239a48ccc3f1caa398446dc0810e1b1b640bb81b51b9a3e7237dc94f0a01126e0d0821f011e07620e4c649039230cc24d8e4d0de21b8434d87030bd21bec93186210c2a391c0708b9d0782392436d80c30b1201ec1cf812d1f3222f42bc89cd20c625d43f085a88df7126c72686e1039230cc3248e4501021bec428931a8df719247228779039230cc040849b1c9a1a6c37086f10e06039471d8e4f0df61b6436d8e4b1c8e204c30f8611173a0f0404e8e49073e1eac4308ff310aa4c7c7f846fb98660204378870d0d361bec71684351c3e4b6c0ba88e1124a06d237dc84b0dda1de461980810d1e1b8437887030bd2078425c8827033a236c46888d511ae27444e389bb1332273c45f896d10ea4cdc2ae855f0fba1eac11386611c922e7435a8611025a166c723449b8c92039471d81c9110a393c428930518661be40f0849b1c8a1bec716802f09ce10d411b8e0d0772387c1c4848d22611bee34686d50dd2067446d88d111aa27444e388e9134a250413b8d570c0617e43068e471c92401c5ce449b8d1a1b5437480810c121de413b89a5138e25ac46a855d0cce236a0e4c1c910a2126c40c8e4c89370724428930501ca126c2208d570daa1ba44289305093e1bd4415887b1c76078471684ed248e0ddc474891913a2268422486fd0df6387a24dc6d50dd21bd4415887b0f4a127c3518aa70c92068401784eb1c5a38341dc838904de126c5ce860d128e370c72480ed069e247448f89d1135226844c086fd0cb617326e1c6f50ba61ee4341827f1ef1126e3248e0d07120ee471681a10d4638ec553821f0936023c0ec84491f46387c24683c523d9126e3248e2d1c1a09bc1c483b9154e39143048779128e126c341876f0ba600343e28dc32351126e3628f831ef2126c10a49479f02469c00686828393) (ReplayFast.packedGroup 6 0x177a9ccc1dd03ed4e5e1b79286a72b16244b8539380a21d4c299538181d608129bfc5391aad26ee29c89baa6fb26c4434537991621bf29bac851229720ac43d47838f061cda88fc757257944468a5911f051a44424d3c97f134d39367268642a4df1904726d27b13461bf266cc6670b91024666c80e5089e0242725c4b71c8f078c97c4e458d6208026e1c5410c4d1c063dd87b50b5d02463808907012130ce27d81f4973b1b7c94645db8cfa179a048d26f1c961b946198cd901222e74726860d128226944d1868d10261a546e18fcd0a2e4dd472385231c8a01f42ed537581864de29b4c4e9042d49be7268091173a183493749018a321b5c48086408bb725ac49285daa6cb12fc6e8535980a214c2724c19901d606dc706c92526d1037e05580de93974ac432149bf8d321c1a4d8c6c70b79261e2d4897711c51c064d88e4726fa4d9438086ff0bd202445ce8c3326fe336406189bf1c96272c4098fcd0a2e4de4469897b130e196c3478e450c2a39242c48e0d0b8d38ee3c287830a6126fe0488b9d1362391c9b28cd901861b6c9be86ff186605dc4df88e103ea078443388571c7526fe6198689137d26c64d88e4b1c5b204c43149b198664d9466c935926fa186c72286111c9214e4375868f01222e7403e862d136220944178e2d033a4dd24d8d36519b230cc9ac937d0c3639143088e490a721a3c0488b9d00fa1c042f489871362235c423928f27014e460328096937703ac4dd538f89c64e2a9c6c097003a062a9c5c85b10f94e2643e887b093e1e9410385cb270f25fc477538582f21e8a9c1cf810d994e063bb855ca6ff0244119537da6ca4dee370936ea6f31b6c27d897503ea1ac42d253778b221cda9bac9c1036d11e623c86cca6e707a410e53718abe23ee47d863ea6d323b44be89baa6cb024411d45db8d2a4cb4409816d1f9a06dc28b86670ab514be93f85db0b2d07262a085e08377012c2974091a6e2391c9b481bb039217fc2f78e451c921a640489364835306bc0d45371a6d21b7c0dd85e926df1a6c381536d8332077410053699c9a06ec9b481c8a6d70d4c10053698c1217e47228e4926cf024434f93658f0a40029acc1771c961b8c6e152798a3219042d18e4f92ee262a706c7ab0f5e393c7068c1b89d626f246ac6d70a32235432041bba6b2306c30f8e470c4206ec0e48c3324f21a6c722868f0e0e1b7466c931b1c954d8e0d3802ca6c31464860535fa4f6231c2a88640a6bb1d4c298535b8a7217329acc1bb18364d5e34d870aa6ab1ac42e453538e82490260dcc1b1c9905ae0d3816aa67b23ec2ad531b8db605dc98d4719912e1c6299bc83510f94cce34c8702a63f1d3c29853198f9a171a958c78b036d4a8602b875704d9372e428887a9aaf16242e349418daa4bba0ddccd9186606ec6e58c1b1c9a089c3108d571c8a1a3c0ee81c9087e261c71688d1252a250498588511c9d306e66c8dcb18661b5434692ef134a26fe4928987839230cc21f8986837730cc0dd8e4d0d1a26fa0ddc9cd037526fe61981c924f233640dd8c33137e4bbc60d8dcb839230cc0ba8dca937f1a5436a89bf1c99370e34a89cb82da05d44e58fda837733646198e4b0d121b640bb92b10376370c72392a10dfa393411386211aae39140cc8519036e387e3c586409b8706ec9588cd91866392c0bb86d90c3e370c72641bba56233646198e4b02ee1b6434481c92632391c70f80911c8a1464320898b131e4a3c43581bb0ab54c6698c92b119b230cc72581770db2370e6e192eea56333646198e4b02ee1b6434480752562391c70f92a10dfa393411386211aae39140cc931b8a3219044c7886b25e94a866198e4b03922694492843f2541387e66c8c3302ee1b6434481c91c3e19044c2898f24f64a5447389a30dfa39341138d5703ba0664101820103ea039c05d8159075a383426084c7097638b472790491c75387e28b85191c3e3912958ccd91866392c0e492b10c3e393493c924aa5634ac498cce4d0d364c1636f8702a59f1eac2e352b1a4de392a950ce2d2523067497a526f986607249379279833a10fc716526f99b230cc925c6d925de418e4d28fcf924a4bd270fc7850b01372e2238e1e93a3224c45749cd8d2a26fa0e4c1c919b1272e40d8e1e9393011c0258650938f06bc035c06b0d0527162948fcc937f1b7438141a9835200b24ddc6eb20c526ce36c92ce935f1bbc4df49a98db2372a4cfc62d24f1267641393188ee71a343b949618dde25824cdc689249509563a582549333092495842d7847e0b5a4cbc28f1f9d26561499290932708f49504957844649ba102c6ef040909c611f8270879f090c1e74275847e09d213cc23f04f10b5612082d485a3090416842d984820b6228ec50d0a39147e286851e8a4314342904259847a09622e4c6eb0b91190e31686428c7f18b431f46458c5a1912104c6ef041108063778200840f1bbc10348758dda21d22e7c6eb0b9d173637585cc8b8f1bac2e345cb8dd6172a12bc23d04ad24464ab891091cb26a4472453f938a14fa449c9c51125232e4e288ca914b27144524891939622424adc9cb12b523de4e588f692ef26ec4bb48c193762302487c9bb121d231e4e388c6921b271c4864939938e24e24b2c9cd12c9226e4e6889a92eb27344ba4937939a24da4b8c9d112e105864e88160928b)) (q (ReplayFast.packedGroup 6 0x1b322cac59500595036364821ca817215c366512186664482a04c04d00a2194207dd3fd01f6161e9fe821b043206ac2c354078156042aa02c71f07ad500e11284cd0a1550060f48218a7ff4c0413a5213802a0f62885d10b24260f9c1f1910ca21742ec89c83ed22154ff60f281a7042d23fe47f851c82d707940b553fb87ae1fec3fb8864a3db0bd48f653f9834e373a9fbc6850daa23ac94a84fb24f626840fa86410b3a1bf29fad30d082d4fce34286d90c0a1bf44d1927b017f4bfc321400f817e003a9f8c1750daa4b8e97192daa7df175c31353ed808a03729f5c5890b954fa63f090e8a7cf49d472553e585b611ea43fc6c710fd4f8e0f583d8a7c306740cc8d72a6c71fec1ec531983564d8a967c5ff0b1214e496752798bfe162498c9278a50b1b7c94253bb8186405a9dcc1770d1207744a553b18a7e26129b7c6190e114dae1f090eea6bf06740cc8caaa68703fc10d530b8d32188438552d58db206749a152bf83ba3742942c61f0e1149d627f8942a48b03cc9ee8208a42742f41f090b29297067c4a592f8986f14e461b493b8c8624ec1fa513fa54622ba88ac6bd10f9405633887069fe73fcc8319015239a0c54827506385ea0c2c1849052a02b0bf417f905e9fe739448b8903906064582728ce51206e0c3c8b24f9f85ea0c3418491de9caf0bf418091f89ca30be417b903c9c9300447f94e3580a638ce3aa826c9c631b4496a4e2f8332252c6e84c3b80aa4af261bc07d1c9115d636b86428acb15d42b286828ed31da43b38682986b1b4432149018bfe2402602c19912952d4e7c08a6b8e9a218a533cb5314ce0f945354ba1833a06e25a9d14916a644fa5ccc5190c812df63fb924296cf11fc942847a96a70f8488a4a6b87de442a533d13907d244324ecc4cb24d5263617187369277263449d4931a1da18f490948c7833a1ea61e284b9104e4d4495f84168f4f40547cf812121211c3e0ba81b88d6b22c466a419580f606d20c7c195002a063a29fd295275d0f267e788ec80bf2d9c04883c900be30ec29f843b1c6914fe37082291abe06641188ba10a7e3944347807d11f2398492f93ae8a7f077434c92630e06395c30a86db01864ec472d40bd90a2219a02fc09107922d9c21d805e80c706640ee868902ee1b644e58643130a263c94a88e71262080202fc6d90c5a08a411886e100be30bc5a98c05033e1bbc9e38c3f104e4ebc47588ed24f6018c61a868726de231c29c8c390c2230dc28c92ff0c7d029e343927880c7077434c92630e0630dc30a80c3276230e202fc6e10db208a411881770f52017c6a98b7d033a1e8c36c81770f4e35545358a670d12018a02fc68902ee1b8436c81dd0332017c5cc870f1c5e1a6c03e853f24ea06da02fc19903ba1bb434481770db218b441384c5261623ac47684ff11e613ec93d8925118e27640fa86430c8206dc28787ff26be017c43288490d6a21d4053859b01791ea611487a9278e358a3d4c68902ee1b8436c823103321ea47188e390e1e2144717807d0ec6272a718c19902ee1b6494887a311a21ffc94a92611c960ba472147a982ee1b645d187a310a21d8a3d3c19d24c21ffc3d1470f8332077434c87030a7e18540fa870f1c651d8e3ff88648e1f03ac9b5458d84061c3c321453f9c621b7c93187031c5e17a4308807d1c6614e472443c981220f2472f8885278e398205ec7ab0f521e9c29f858c801f030c05e851d12c6003a1e5c04f01b50f265b393b9012210ec36c9245044a2e2c8318c3d1c6e05dc0ce92ff0f45018e25c884b03c2209c376819d02ee1b6431681b911a2234c49e8989132213ec93d8417083221d40fa864107920f2c03187630f4e02fc05e87470e31418e4428ba3187e38e4306819d20c5491636c8235022649143ff881527c24eec61e53e1910a4f846028c3f185a077438889b3091a30c29f0c6d9277705dc9dd87a2a48b08d408993e3187a358471b93bb03ba4f84476892524894f8e9e38885187e044c36c8177277614140dc89bd11a2249471c8d63252a269472586fd1c86180c93086e71cb14f86725930b1c821c4473153df871e04aa831d06319a94f769c385cca7b71aec38153d983722a2c66a53d782f206e29eac0af05d94f4e20b93cd927a23429e4c0691efd4d2e28a86cc99bb01fc0954cdb898e4f3266ac6d10df92d9e04893c917e233841148ca504622d9c9e38ce519b610ec66a4cdb8dc24dbc2f48689104e13149e98cd726ca212c47684ff12d6276443a87d50f56337c30a861119b6337403e934aa7a71a24991926119a61ffc9e253d18d0208729e7c4c1279b03a410353cb897608129e4c09119c6221467293c78a0a26f29e2c19902f206e43d188d10d564a5498543d183d20f429e1c04f04d94f0626b887c9c8b03ac72285caa77f03ac100536583c64d929dec7ab1aad4eee0ce8199173208946a953b9a77230ec3468e5ea7731a243428c3ca76f01ec7f648ff92c623fa9dac7b90f661cda9d9c17d11a94ec6303858901d6080447588ef12ea25fc2d487cf0b954eae43d887d0f4a127c9d585cca75f077498553ad83ba080a9d5c98311e608129d4c8dd252a25e466cccd904011f4e98787d30b514e9e94a8204a6bf18b4377819f261623ac9af88eca74b113c07253a38ea614b29d0c0ab01b54e7e42d8882a73b19f42c2539b8a82) (q (ReplayFast.packedGroup 6 0x4fc624681e103ed49ce93093f30dce2d02115c22504562a2451b81992495430628885150a2617a4304860d0c062cdc50490c116813e964a0927325b510b631a851300422cc437a882b10a24fc43518683085a07147d246b58d6a080a2c6c17d03ba16327d2c51128b22ca456d8fa502fa29427d2c51128b2006401581930dea18d441585130d461a0c00c90b5089e071c549826b1f4a0a2c85953f18a22516459489bd093e214456d8a2502f24fc457b9049005e2c247f58a7aa7e31a1424f819d14a24fc49dc8b0909c629ea860c69f0afe1b9ca294b358e6e144459a90c115d650b45968887169e1bd441589bd28b22d24a63851128b22d2431a85130d461a0c10881a5150e2c0453094cb89265332a63cb2d146a531ca658b1509c608daa65c68902f206e446984fb139e2982a63c199033a532c543542d8e6e2cd48608aeb003200ac010844d146a50b458a83db08762c041e294c9169206440bc844b0a1209ac54a8283298d53262889458a85b1cdc59a90c1089a14443888b4f28b210ec5758a35169205e4344802b16020f640ce81b911a24a545808a61285a4ebc3ff8a8724c2133496950c1a182111459650c194c21444a2c8b4900321454015851309f2221c5a78851137a11248a58a35046e08ec0c6817709c613ac1098b15159a50742f08489071a054c86f4b358e6e144400c86350056144c01094c9165a221c5a786f510562144a2c89bd1692534440a844910ca28d43738a61031a2cfc0bb90bd2182122428c8b15166a10d4271869f29a706c434154d18a2251645968aeb169200640158a61032605f4a67c493217953360be86d90799532e2748b00a9931cdca64844515d55326a64873729960f7c01583db162a140c00c83df299e10ec2268b01299a26f45a754cd878a0f7c2888019005612e4908917d28b20fb40c890eea9970f7c288945910ae2d24a658a870876533458054cf84da0ec413554cd8e222d3c262844d146a4ee453054cb899a24baa64c737003200ac0108445089610ec22683d915d609ac54a828316025324566826f0712467c8aa83e12341532651a8aeb0a2200640159459169206440bc94c7078a2c54265850aa98f4374865828921a949e659185191651235629c86db0d1e14640bb864111aa26144bc9278a98b1b7432854c38c9a14ca233c4e12715119623386b308c91e0e3bf878293531a244d454c18eca1e4c39b54bf8d3a12625cfd4bf1c2603a45cf54bf81e603ac5ca4963816a1e5c4b154bd93463352a5dcbcf096e2f12a5cc6f30dee52de0088013022152d628183b8a967092c1248482932b08fc4ca54b180d20252a57c889168d52b63a894ab809e09a2a54c13b06be0432a53c423294b1dac13f43cf8fe60f3aa51c1e31ba152860248268a93f021ca4ec8a711f9526e16083c0a93315e404c5497839608daa4ac76b0505524e034806506f952465c484a5179d51e6a3c8daaa91f12fc76c548d92d64cd2a45c77104fd5226036827ca90f01a4140548580d209f2a41c76b0501020e08a805b010535166a28d4d098237b26a2c4c70986351292cd25910e94c0698094728d171a2c7935481896612b42538d82a8ff44fc065547d999a2224667547b898a12e46c9546f80ba51baa3cc4b71e1551de3b88280a8eb044c06e547380c20d24a375471897212fc6a2546f8ec209d2a36c6f30dea1f1aa35c0ab021151a605a87c8a8cf268466ac68519a951960328108a8c70d843e344158ee24aca209c4150cd2104aa30c0352481517e039806d0bc1517601d924092c70dbc17648a992c622a259dcb3d167600b2216c68110f621f43b88373085a0a12a2dc7f707b14f06397941d27821f02a10c045025e50827a0c6031e813d162f785f51e893d062fc86091e81516634a86e510263f329c1c6e72705515e2b9874f009614ca458c64324ee198a0c3c65b0cce1bf44588202811b1a5c046818703b1515682f9171063247e2a29c141029e16daa28c35705d9513e301924aa85b2c0451a8a6125aa2d228b1c6e50dce4af2838c017004a036a7e3c75310c53f0e7e3829705220a6c7e14fc79f8e0a641468fd49f8f50b47e3506b802a0372834c79727a9409e8359243204d41462f087c4a07740ec83491d5062a4142834c2fd05fe41a281dd16322f60c0c81d5041a082460c17f9070a0830c0c17e9040a0af476c82b831522d150d6a27943520a60c0481e5435860e50d2a27d075230e0bfc8ef544da89a0c0c18a916ca89b416c17e9044a897180ca24c19d2495511e26093b88167082c0598106a2e745cca23918f06224602a23c309061a48728b9d17324020c5c8f84e4d8d0a3932110c221042d51161b4827e8d6b1a1435a5443891a26caa20c0c3025950fe24b8a4aa87b1844381543b845e4032a1bc75504cd2f26a1b80c901822f22a1cd02f05fa40aaa1bcb6f018a3442a1ac31922c950ce22f906ca8630d5ca17c79705d550b61499154a8570adc1325429833a509e34693f0816302c4a0480da809b01340c941fd8db603240fd41f383e61aac0fe54258b961a9c37e542380a2508605580dca83f02bc06e541d8e521cbc3e2541b8e3a1f12a0cc24b049211ec56a4c3391d6030c36d8c32a82b3f34a0a8fda8ff70f5c3fd87f910f9505e7ed8fcd02ce505602a818aa8271af435f8480a823004406e540f90a2) (ReplayFast.packedGroup 6 0x1b32722c0eb1c8a199c2e653cb83c64f2aa9fc07f0ab9269e43d887d0f4a127ca1282050d561ac437e89a70b9554f62c48cd981d63362a12c8ef252a25fc4d09424a79703a49e5553b82f23faa718c1791c6107f624b81fcaa73077497c55379d7612347825535891a39faa99c48f012154c63d58d1eaa5f05dc321552d896e4ee2a95c1771d793f6e00b802903151a4e247950e8b37166c47d46579fb6195c349892caa5318243018f22aa4f0c04893552589c24f92986c0552619543637380d72a19548e25584b31a1554861258247085d547e1d48154a87712cca1d551d83ba05d4717551b9a0205e469d55198496092423d52bd9f8e4af22adc5390bd6156a974c19f09824ba2a8bc98311e60802a8ac5ed01e64faa1a6c7af0699544e0cc925f0401267e0618519133d544635381f8aa1f1b6c06481f88cc31984102550989c25422411c721005914a641185290cad54362c786130b7529ce0f18a72aa1703040fc537f8bd64dfa5aac3a1071a2d52382c6110e094e9e9d3894ea753174c3414ba781d616249d481f892ab0e845d3489d913a25524c3c0c3130e4d22a84c2db2825523e262948eaa0f230c4c754f98b1253e241bc837234d54167b086531dad540e0758ef6a9eb03cc9d5479b8d3253d22cbc79b0b2d54061c78c4481431a4405054ff8d32150430a857ea9fb22ec09554098d2250249ae54fb915a228aa7cc607018a1e842d44661a52e04a22e4c6ef0b1203ac2f885c904021984a7bc96511d553d630a8702a9e7162447d481f896612ac77f4261932a0174130480f903e203c466494b8332252c97c83e31b8153c630b9268a9df17bc0798209270e50b2a76c58912f225c43308d56a9d753ac78484b31e4153ae25284bf1e7d53a602794c2a8a70914a2954e7800a0a0a820c7290a261cbc28a9040a9cb02aca71c065020d447e02b911ea9c33f1c29654df88065376029826aa9b709f413f807100094d7634880a126ba465aa6cc56f139214c2a6bc7a10732031483245458a8a45722d5c24504920c922d3c5a70d4e16aaa5dd4bb097e12dc77f54bb9e42131476f531f8ada4c7a5ded4bb097e13145de54d580ca025299bc4d3266d52ae3aa8323295553463a98051257953360cc93bea98f20d444054c58b124e22a61c75504d552062679264a8f712eca51545384920c9a13bc07504ed370e24f89bc8b03160c6e18580a8a301a404c544589ae26f2a1ec2cb08d550ee25584a51dc14946a4092511b3d50b63d793eaa803004400981068b9316240758201270e172290cc39d072e19228ebc4e7137111668bc8e5723a5115622a91e32432116490e4455a802477c22a91d6a803117c22b9214a703144c31a8682a0cf419c31e901aa3fb099c3aa8860a3e747cc8fe863d21bd4946252938094bb16142bf874f257923ee31686d712c91e7e52d8a5d0059168e5248a470059156647d85588a3717fc3cf851b0b45022e0d1808b03b1405626f94008437137c92842198432086c35f9014a8572144275887c906320d441883d8a7bf129c2508d0aa79f06b4272821aa7831864382866d0ce21784364821497331b5c5cc53998e56091c12487310f820dea9c0c4a1094e36429a4c6db26911c3e0ce870e92031a1c4805063895a51ea7a2c5f91e8939363688e4c9caf0bd472b4e51a0c639429b4c19f279d226e36a93988c6318c444d41618c620582860c6f521814c363a994c2a5c31dc4a2252738dbe50f2110c1a1044149be3cb9450a3db0124a1551cb835a4da21e8c4db07a1095611e8254a3531a14368926ea32f1a44a62515f8d3a50ea71ac4091c69149e34985268b2b4f1c48345498bca178c2a48594a2bb18cc97045f38be614e42e3452f8d9a02dc297513d83d21bdc42b86e70d9944660f48214a18b01f49ef50c18c6a144c351882b0d05424e40a8862a0af1a4436e8fcc9fa3145439785130e52186482b85e0932f265c7e882930532457a82bc1030f86177a820c7c30bcd3fc636588669fbb1ebc7e1c7ab15a1265e80891cb0516465a216cfc3085a265c8ae82951fb93e5e28885130d42160a59ad04120ad2bf617e8f9695cf0934a1a8317289911ce23986cc95c347b48bd458d8db21632569c83515a529ce25f9380885b3f0c7f89177051646a2115c7370a222cd44458885045611145989459137a205422488511652127c5128a51085a29ec2748af7033a294443286e7289e2c8a216c17703ba37449fb88650dce2c8a115cb35110a222c39b842d045629ca56bc6a30c6a144c4178ad3834a1a0a539c0190a2a18d4015802721821bd496289bd10a20f6426784d909ae07b417886cd0d9e1b94373819314e6293451d8a571486180c3b9844d141929ce37386e50d9e008496289bd09ae0a1426c84cf093e2144539882b22962bf49e04a7395ae29cc5698ae715c2078497c86850c064de257ec6e70dca006401580270042431457e8b1116762b241e28603227a449488c85d70676424a862c17d217643141f290bca18b1b3c72687e5218943064428511003200ac5778a6528b21b545a5819302fa430450492ff1c9a1fbc3ed90b9218e0ebc3e150c195de05f436a802b0c1a335472689a30ffe13ec93983db163642ec0f0930c84571cdc2168511278e2bbc53294590daa2d2c0be90c119aa39344d187ff09f608ac50492731636))))) (q (q (q (ReplayFast.packedGroup 6 0x47fc90187cd2401068e37a8ad280d7068c03541a5834a06842764b959c2e2e546158907045e4e946684b959c2e4dec5ca8b9e904b14e4375868f0c5a05dc36c892f036e1ffc46888d713224a3c41293350eee211a5cfc9070dfe024444380bd1c312e560d9890709f208c4114805f172a353c66889cd0332383c70981b3120e13e402f89cd19a208a46a781dd033208c45ca868f00fa2e7c30892df1c21384e66881b3120e13e402f816d02ea028440d8e0a973f2e5403e868f173e544a707ce0f0c2a186c70982011c214bde473866a8ecf1d9c3b485630d2a14ca24ec787105e12728b8d1710d4b1a9491287cd244d45c6914922d0fc648ba099c1470266085272bd1711f3e395c8e65171a2e2461c17d9164a5c71a240ee817d1c5d491603d868924be528a15cc2b91231434637a84d3106a1a0c361887c9ab3180428c937097d31b646ac4819843e20625f3c6a31056068437b822325961ae435e86bf0d06452c2ee821497af088c8684bcb842652a20eac1d5038a1a0a09bc1cd008e0b0409b94d4800f536c214800697831d1418c945c8e0b1b7c3824b5d808e064a49bc93717ae2d743888be9176e22145f34bb7a6822d725d7c53924892e6e25d947b17362eba5aecb5d126e11145eb4b778452241a5aec93717ae10ec5ae8937089a2f5a5aecbc1176e2f2c49b8bd716ba06745bb9427118e2f9c2ca8be8975f0784247943c972334fc9274b8583d22e4249bd2e3126e13e44438be9120e08cc2248b85176d2e4626f926c926f24dc4438be8926f38f45e0882b10a226f498b942b0dc2127c2718b5d175e2f2c5bb8489071a14044a8893710c21ffc40a8bb702ea49225c2cb8508822f025c2c44d17ae113c5c8839d16ee124c4de849f0a02253c94a9253170a4c5c971c88b17cd4b3649e8412a57305d497152b7912e246a90bc175203d462e47892f893931b744e4935ca2ff05e4abf515181aa0364016514f835a453610b92f7043944862449532a1f74b3416b436786ce1dac95948098e8e2022878c74f0a65434634e870a901318f497d92b71011425631e92b925f5264e338842900190a0e18b8992801b003414180710d0542369808256975b047c2e18bac866b0cd489b912121290cd619a83370692445a19ad091066a4232866d0cd0fb61f948a850cda29e1f3c8a6502d8036004c04c4289a05a42e48598289216940b6816910d03de40aa816d0cd03de40c4144902ca19b44c4144911aa197432c90b90fb07de0f8487850cba19643348c583eb22f543361f183f122fd432e86590cd07ca434287dd21721da0fa487d521787e60fb41f39216a06f50d4a26831b060a40da2bdc1d70af602720c0c15f0301527601b949d010d5636054843301ee22e448d42dd8036004c14082dd04d109d63a08256801309d400482d4a617089c985558b81e656260cf8206ab0f18849995585845a4b2a949c68f25251816369860525dd560e09c81e50429560611792caaaff26045cc553d92f24a540ee953c8bc318642f040fd8346087c07e821482bb0c040ae417f82be05fa2c0d57f0b0218aa921c5430b0510062009242aaff1a7c34d862aaafb0074011810a8117004400e8193011555ee1ea8fa302d20762abcc6d10da61b546965577816a0ca2a4ed49d04a922a6454851c90470914411826aaaeb1d44135557384de3792ab8c7f707ad55be0f1819f096e0822a6ec40929b955b602d8031022a021aab5c73f132a14744ad8902aad30b049e8c1d1012940f6009810aa07340f481c452f8a5e4f42972c65f0cce157234bc69725c91e663cc82eeaacf03fc96e54c384de0d3aa2ac40529854f0605180cea08b01841998274a07b40f48228309061641d2822d03d20ca0c54a2a503d862e0c64186905ea073411481e90390636515281ec311207941168bc9045061e461a20cc82708310bae3cc82eaa6d305d44d74cd992f24a5466c50c58b1217c407685cb25b24c3a174c6e505d1275e30590c48fa718149bc93688cff20d444145e182024f0411386bb0d7e178433f82148b9f081c10286670cd21ac435985cf13ae21d2100c5890be203ac36d80c303ba0804a8b88eb11de25d446087d2a35b216c43d4b7d87da0fbc1f090d3235a2df48cf437188460dc2ab2c5550a39558e05482d086e30dc4151827caa87044caa1860b1e5155860be8497203d557e372881324c1510e0f09442aabb05dc717555b910a3cf2aacc8851dd9555e2208af4aa831eac7854e4592f24a547224cdd87363372a1dc01f004a041a4e2c8170d2a2712a16c5ef28594946a1d9250a783089c9e04c358d0a30d29e2c6852a812e663438b9881171a8404548b18db222c2058c63301614ece34393b2937717dc4dd53718d0e4dc298dc6892635272e34493c4925f1a244e548d5aa3224ba440c5ef11a9176e2ed88808ccb199443a45239026148aaaac7850b05554e445888517b5554625584b31df9545e07595170b95553e42d914a934f03cc4d353d982f24f62aa6d30708fd4e7e270939ea07b0c4c81e554b80fa38022dec5150a2216f2aa4c6390c6e0f62aa2c0f32a89551e4428ec0a84b17e407987af284a081a9dbc60d276d3fb60408feca6ab25e494a80eb040e08143339354aa8b12bc103534b8c6a4d2aaa1c6090c1a2f42309c1030c26178e2c785e2aa831b4431f45ad8b5a) (ReplayFast.packedGroup 6 0x89c0688ba31cc2030c03e8e59104a49cc72e4e1b80fa20925d7c07d22fd2e5e9488dcd139d2e4617489bd08964bf24a5c1e312951ea661e8e371c82398c0ce87a919c52ace0ce913893a70774717489d8cba4b0a37dc89d0a010ba62258091089e0ba437d88f9110e30fa37dc0910717222c61e42e98896024444382e90896111c21f89d301220cbc24f86fb120e4dec47c84f51c7244ac113819d19ca2e8c249838b0a0225444a984fb124a07cc94980c31caa186c72c4ab1a7d2439a552c17902ea338237dc9d30122222c7318091071a1bea550c9530a011bee71b819d256a024424f8aa5124a34fc5588aa119c64a5424986fa956338dc0ce80911c82493c32e81b8954b38dc0ce8091093e23b44a98aa11c822a8e24285009543193c6b093ad19c52a7e2f6894094db1b4c37e49d38122127c70d819d25f638ac4e9888b1c51274e9ba87a510a22a6c54e86e1120e4dec1c689d31c4a1ecc3dc85af10c1274e2f489d3172e561c1138e2119a635440ee8bae93a703b44e98e230c3638849498fe113ad274e8628cd28a4f0e2c3d890c485d3112c223843f089e02445c886f9172a221c29389d305d228445098ab1187d274e54e8a9b156238aa293caa11c722a7c55842e98122127c174852709d64dd42708a6d13a62a9455187011245274e0f189d31c5e05b40ba932d19c129b65348a6d156350ac4914527833a024424f912b037223444699295128a13ec2938e43090a339498a900a8a4f127c26f8d63275a3392174c19d0d361b8432e868f0d120ba45598ab11caa398429387851026211c4168d5f9f022182174c4eb09c238fc927894309fe392c5348a6d1abe50ac1744e3fa6ea2a945518e3f0e020ba25c8c44b0122113c21f8447093e44a48a48e291c6e30f40ce92b526b2398c27584e11ac239040f194a31c5e23b432e8b90a6b3112c97dc88701214ad60b68179265a397a8a4c88b012144e6a138ce4a25705b40bc932d1cc144a64458b949297252c96150b789260e848c550958b624c7a817c6cd10a2217a7dcc74f26b1270e1ae9476900f052c4e147438e86201c17d83052a4e0bccacf914327b644c24e1c5b101c1257e341842b29cd22660a583c090130904054805b11192016211948a8e87201c17d83052a4e567c89882b52a4e567c817804f100e0c1417d91310e860bcc13294ad29560f7c8a2914912be42f402083f722721fcc402854f212920163f980410c7a1d0c40488050aaa270c7df8899028606040d9809c90130104404495f85e6013c7dc4807aa4e0bcc883895f0a9e44ac894902f224e013c1889123056a201c1328403216d201e0208806a25f010497d512baa4e441c17992a5056a568a4afd527220e568c15a9527220e0bcc4af912b295a40ba4afd527220e0bcc4af912580a63ee6201826492bf4e6c7dc9527220e0bcc95291290aaa00dcad190b7205e201e95291290e86013ca558265225e0f7c31e92fb12be4ad440387f307ee44929cdd39b2b47448c1889126a737549c88382f300920adc81781432735071e03381c70129568604b801b01b54e6e81680daa00b0ab480243cf82be0f3a817d39b206640bc1829034ab3f441c8898305221944b68969527862e549a896d12d05fa451aa4dc2f3293519f633e8846ab3b00c42ce8e1297bb16740918bdcab37211c417882907b15446a889107062a449aa88c30305fe44329edc2b525494e6e9cd912d0606451a9cdc31b060e449a66cc2f301c122f607581dd01820e5409488bb117a336427d9510a6274c4c28049d3894a078c9d246698d3218549ed939a840b274c47584c719b608143d686690d6621d2acad5951731472e8e586cb005d4f3e07f93cea63312ac9dc49af8db205dc2528489135d25ee98c8682900714e42fb85cc8e2f1b0c8a5463192f625f493d8d3f2622190a28ec50d0e8e14744ac895f256a200c38b87f30c622232490c92113050b4e26f82d2ab331b9c99f559782ee1902acac98512f24dfaac9c49f271720ac9c5447984624a3223bc47708f154be36c952e90ff1b8499145db90fe176a458c1770d1222c2a04c0c30dba1a449a488e1124a06dc0b689c928123e6aac8c4df26e5563e02280972b07006c06e557f8db205dc0fa5565a63a07caa99c229201935564098d54a9bb4a549d654c3845a241aa54c1a1043e4462102c0e904091a5e40d8696840b131c102547b88f61204a26c1eb28b550f60d0821f03ce560c04454358dc21c0a5d3c1dd018617c45d3542b8e024dd2406c79d1019508e2808471013d4e960bc8e2ea48b066492253718e9e211a7e7cfcf11c14d76373937ca613163c30785410b6e04bc2bf53018b62508a900c5d70f8d47fe8ff84bb097a35328ffcd47098e37d288ac75529b93eee4159115251938666628ccf197e131c2618ca3124e330a70bd413267d384e39f95649c2307a442d84e3090100263b0878f067a0022389d2ab0b7e4a6438982d69c1f077407595129af317f466a4d559226072c0504387870e530a1a7c3890f5e0d3a6a9c82110c5353e9848d511af2353c6aa9427033a10ec6a94d4f8d1a132c26484cf1a9e354c6b1819d0e1e234449e844b133a19226bcc9bd110a358a056c0ad01b91e363c690fa8c6f35e428c8d7c87b718dc1ed4cd1834208525cfc39f17a502de05b810a95a740c408a8fba8f9b)) (q (ReplayFast.packedGroup 6 0x2aca08940699af14646784ca58326004481e45a592ee169261ece7b187a3a825b3c44d1899178666b8ca5044a135426c8b671d421784a998e9b0d321a449428e951d3e3a644408cf496cf335c65284cd09a2135466f8e7b1d0e11145b34cdf844a241a66bcca5089a089426a89071899329622684d509b232944428c4e994b111465284cd09aa136466b888519bd33869548a6699bf067474494271ce9335e26a84d919a7221467a4ca589a2135426c88851cf930fea02826a987b31345b3ce73118e33ca396cb6705da1cb41ec4c3983d2215c6e784cd1863397423f4c2f842a1b247f74c2d92fe4dfa615c17715392fc62e987c6972b0674926421b8342087c10d49d193a2032a4b9c363077916a64b985a89567068410b821501fe13ba556c1a104352aae0cc820095531b64347933d2b2d2a960bc9328953b1a3c7fb4a9b895e1aca4ebc0eb0bee14e40cc8e0d252508260cc80e913ae0822534c6df2b0117ae3ff80628ab31a1c28c85eb0a721562520c17700fa2e64a8394408cc307740748660947f05f4726489b83ba226c1a982028fe3209c42593510fe221d2200c7f7080126760ce899c942724f49274a11808e4e324ebd29713ad260625f93688fa71b4c3e9494b8daa07749bc8d5a923f3f3c4e747a9a9de17bc33393aa8e2f00dc7094661871e030c33047019036062a356c021005606c49c0447180fa14e407685f702564b642e6438b8982562a174c61d0b75081e280847124a5039637a948b0e2e536a02fc20705d2017c226809101ca252c22680e50d461104224937510a220ac32494bf0dc2530c0e891fd147e29041e0838b108e10b4380948a87172144420891480bf017c033c84110c5017e033843b0122081c428802f2092260402f82e90d5a26f424f838b111638a495a8e531c82358434781e31c5d1ba63b785ae80cf081c033809b8dce02f2033c2e9040e017c48f8649137a4dd44c086e9100a1144711842d278e2e2c356885110561bd44318e230c921ffc42188130f52019c022809a93030ba410386ad088a0244072894b9116338a48fd375137a140c99d405f85d2081c9ba89bd10561a7c42388150dd22014a5a805e8dd3139c26b845080bf0ba4324820710561a7c42388151022099c21680750dd2202c35693751296017c61e8a13185a30ac44593b50712024461c8711087617e41eb8c31185e0f148f7405f9296204c405881105d2081c35693750c92247c72f8aab1c2a4ed444583891cb6017c2fc9132923f252c40a880b10220ba410386ad26ea247c7148a9d1c161b4444593b5012238943888b8b0bf238743b98d50923f1ab440a880b0ffe26f424f88510c9226045ca8389142211444b0891e94231c4421d83d71c8238dc1e2826f233d26060bc89811869252e40a88130ffe0ba410386ad155a284454d8aa9111638c40488b8b14d11ba6415869f108e2054408826710261ffc3568851137a1bd432486e908762e2c9e394450a06372c216856725da019a3d4c18f0f51019e43386b9031e1a0c03381b10046005407187a98512338c5f88ce119a638c465246e98d3e192422884e708460ee4216856710561bd421d842501220e7437446ad90a226f441586f50c921a6c483937b0a0a02443568621122a0f041ce8841102220541338451084a108c21685670dd31a0c7c18f73051a3de2356c6e110a21ab442088608d5b241c9bd881d137a141434d882b108e204440a826708a2139c21183b90859081e356820701221134716805f120d1ab644386ac8d670774344955c8d5b13e417480e519c91aae0e692830b05081e10392fc8bcb497c9b2420788761ea410388851c71081e3d4844d040e221461f42078f522acc222844d05d2081c6b18e2b0d1a13e489589ab2652390c469955f09f649ec730805f1c4630d4672818f11360fbc85942078f522acc10345c5898a209c0ce884b078a252a103c4451a9e081c0b6932d19ae2a92103c4c5104e067434686e9265238bc468892510d61aac35686b303ba4a544c489a50cd6081c43a92ef0a6e039c2e287a50bd2179466f4d4f9a9e3292552caa519a52ace55987a8a2531a343874fe19f46467a72ac19d26492ace44284450876113471c8c3f1c563f845598e428f53398c72a8d61087611342228e290f523f8622684f910ae13340f4955f08fe017c6e78e5d883e218a66dc19d133a49d466d4e55887638dc262844d187a3954720955f1cbe4ee46714e55887638dc262844d187a067441384451c520f1472a4dcb84fe522c4198dca9cb3067c72ad3e7082d38fe27f8e4a9c4f009c01581ed269523969a881e1091a25244728be89ab301fc36b8d589c4750dc4314e2180f616d266bc1751c412e9e9d385009747078424685b4972308c49b748258452249a174c43f05d11fee36d8ba685d3113c174844b25f61fec4de8e388ff7111c22582e91722024497d88251746334c66b8ce5094212141e287fb24212e8e223844b05d22e4404892fb104a26f45d14e2182ee389a5d1ce2b1c86124c25083c524223e8c61f817521e520969c58ce51c7230fc715849302ea1b849bd85e9104a186c30a95871cb239745d186db0b12030c0f988dd11c2238c4bc892512ee1c3c2d4865b0f9e171a412d37b0bd2215c4838175033a124c34d8e550d1e1c3c46888d3252a13ec92981f31ac6) (ReplayFast.packedGroup 6 0x3e5a1eed379275907b62888b3880ef01dc71241098212298436c8af882131b543688ae480ef04240c4807703da0f74a6189fe87bb0f7498b8a7a87bb1bc456b8af708a607fc075956f0dc24dec71385e9109221442e68b3083db113403bc69b0212062403b83dd0e0207b4a998a8483db062403b810907ba07b44ef85890b320064380802b031a1bc422986eb004e18b436b8907045208c451d80dd13d607840bb85f10186198c81288dd0dfe25c44248e2693bf1a6ca998a0e83db0624084807707ba1c044f881ed1452277c50749f1950a2cf44efc229173907b60c4807702120f743808905003200ac0c686f108a6145431a80270e5200844ef86df24c64a3404b822903da28ec4f58e2714fa05dc428807d205e2a243d58fb693bf1a6ca998a7e920b1a6c118900c87bb1a6c53d8a251c521c045288af716520f74591890513fe089c6e24905833a17ec34d937b0c3623ee70d8b1e87bb114c3808b29144a29440bb869b1c522bdc015873307ba00640c680270b3222f44ff80dd018640741e2909315b522f6113890680ef04240c4851100ee5164370937b0bd222f45128b2911f627fcac38a5111022c7a47dc51128b22ca436b81990b12078c2c595171092212c3d2914b166122f648386e10a2251640f181ff0de2114c1188e271092214445e88fb15ca2edc36d858a91f716240f186eb0dae23ec2c588eb26ca282245ec58903c61bac51789df146e23ec4758a728b9329945a58881166d162e0cc85c880ef07fc378810908a61444a2c89070dc24dec03b858b0c3e277c4ff89371c4e27944288a09097e4b8c22289f08b172c8c1188a0080ef4dec2f486e10a2251640f181ff0de2114c0c486eb003200ac0138021117a28a459d81990c5a1a249df8e2714ae23ac47688490db2018c0bb84fb24f6249496d89652b2e30dc0db858b006e01da45ed263117a4dec2f486e10de2078c0cc93bf11da249407581ff08a6389c42488510b9a29945a18c2b166d173647989db11de25fc3d584bf0cca173245ed26301d64dec2f486e103fe1bc42298a270a72389c4288a370f564f7453941098a2229b45a38a8703c6389408488bd143251645158a2f086a065c50b8905090a23ac27d8be9141922f60848e250de22d1c2298ad70dc2389c42887d1910e2c12084c18914da2d1c5438e251692103437881e309f2114c70986e126f6530c71385e90fa2214447784f111821bc422986e11c4e21440108027021200ac0f684a50312145431a8729110e40bc5a08a651412498c24480eb074222f459b90b119ba429c02f8fdd074a2a62709c1e308a6221c2c486eb0fa223ac37886e11c4e212442888fb16852d26206869b0de21ab44158887146d2d1e4458a6d168e28d44438a81146d2d1e39787330e6a1ca4390931704552a1e4458453150e1bc43708e2710a22d164438a88967351645424a9f83424302536c7330e6a1c84397872914da08ac0d98701153e2ce44438a81123e299259cc88716962a064158a81161d2a7e37c8197033a2c3c4158887167129b64438453153e389437886e11c4e21445a189af14c917b62f68a6c953f0624443851115122144a2c86f5150a114c51d8e27139e1b8437384fb150e29fc4d18a9e96871444a2c8b4a95f3144457c4b39969e2c140d68a2a964b1eac8634af9a8b22d22572c511003200ac013802128b21e7a540c9bd0422241a380c511003200ac8cb870120ad29660ee8f63265128ae4178b0e9037215c70941a38d2a206c32a4189831228ac592872f0e661cd439487210456221c3788b470d36241c428882b137a1b849c081a30422389a0d1d049271e1ab20c4ca2b164a06244438b46831338545a2869d0312088c24c41898a2618d470a8b450d3a068c57c8a5914562c942888a8124a623ac27d8e3716861b748cb816d03122b9424983cd03e61b6c05d85bd167138de5158b250a2618d470a8b450d3a068c57c8a591502532c2248ae49c2b28ac592851114b2385457c8889168e4304a2c844903422d0c57294cb150138563518a2b164a18d428981a3295d384e37b81e9269528ae515843b15f12c3e378869b270128ae587844d14552c3ea648b43161e2d1452c869b081a111457286890e1e2344a9992951502385470992e2961f11140158733081a0f6457294c9168600644428b470e222c3c1e2844d145606440bc93c7217538be896959e9873089461c4e2b83ba4fdc9d74e29905e1bdc0d693809c4b1ccc70ec7350e421cbc394822a9c2b1c449628b0f1c962be2619c1dd18664eb2709cb47098a2be2706c6c30d821a0a705c6b70d721da26b1c48f2a15358635f8ff096cf215c5b34d5b9d42128c7904d519e721ebc7494be58daa3e925a9cb5310cd2d9e9698866959703240608be48ecf052407045e186b64aca28ed31d2881136615d945489a316c406e41a78a0a069a03bc0770a39069e26886e50c66241c26a84d90dee1a54409932d28b2144402a88651f8e17847c0882d088a11344238767034e062a2f0cacf110a2b2a268c4d509b22d9c74f84d909aa241c75085e11766183426884451ce91346368868509b213542668e8909a239f424f86fd1342268c4a284fb19ea30f6246900b02fa4c525b3c885120e133426884d509b23a1c5b38445036630f26a7c68725622e62672c1171f25338ea2a884699bf))) (q (q (ReplayFast.packedGroup 6 0x21821e7c453079d17462aa8a2a89eb016c08d808688e7170ca398909117203da21ec2f720e90c1e21e8307209e0c1482f430786360c1c8e6443da0ca474c18191f888131c6c38e87c2816700840138106815b1024109813b06be141c11983bf14ca02b421e84f4815b084c1af850717961bcc2ea813b04721bfc33a82330d3a17443408473077e0ef430892c7280226d443b80b3015a007c010832b04be1e7494d4a65842604ec1af8409258e141c53284f5235a13b2532c21306be141c09d8233087a0efa213c687254d109621284271c191026109813b0a0e102411c46618c0e1982526c55317b9176637986730bb21b32204c2130a0e04ec20449b5a4e21744381447388e61a0c92d84ec88eb1e3c19e946f136a0b52239c47508e5206e155881a94870e841c68bb09477419c830463f8c7e482c3f0920c8c7f1f3c3ea92088b6f14b49d193708b2f4ed49ba413180ee389431f8ac70c221b7c38480771c4a18fc56386110a22145436f85b70a264a2c2cb86f30c6a008409880b3281d18fe2cb8e2500ee1bcc28886e110a24d2c0ed882b26f62a04a2c89bd161e18545378ac9093e065c56286d70d0e080c28c88eb24f61d8c31f45979c4a009c01089c50b2e041c51d8b77158528ee4438ad087930e641e44a098aaa147a09ac0ab026a175c0368a0893271a044c94a378686563251ac337175928ae01b956a913b02acabb404380862272041c0310105156636b85588fe312e43f849c98d12565a402c69113911d160a6956882bb1d140ae45218e9614821b9c37310090f3e1f583ce943b04d49804a19825e5392507c6892a5d0a0e1f682828af70b1c2bd4a058e8e44ba4fcc2b1294d271682080768b2f3f4403b44d98092136205cc0b90b2d270e37189c4801f143400749718dd653b2053c6d7014d23fe259948e8a43010c290435386a64d221eec6d507b91ede3db879c811b068404680fa91f731840bb8d00916340e4196805e913b1d2c47f8254903701a44e1441589de069c27b437586ea10522cfc59f227e2f022cfc03b0b3e046406745878492004c01380b50b0d1f463a294608f970dbca344651998209bc67b45db89d61efc08285da8b9312341e284b703c6067c9b489d30d522272293c3af0a1510263708709286a1a7411943c9818204a20f6c681271d06267e684090ca10446372881a80ef04442938e25079228ec03b8a770e222a240c480190e5e00ac39480210f821eac0f686df24c611e4ac08a7d012e27ac5078701031a01f454281771f6d07b653f8a3b120e457c37086ad24c207b41188a0f03b61ffc45889ea8793149c03b811114ee29ec66e8b4482233894370933f0222389434d86f10a4e01dc0c48b09149a07748af8a1d0e022c4434486d902ee1b8423c8e270e0627e442485e90b1630dc58692631615044671280770312044444385c916361bc456b8a1d1456065c3808a4d16220f24aa291d7157917264438e250de2044456b84f90a4e062466e87b10b922d0430f937a8b9328dc9bd86210e0217223d8c233120d1ab637885150c6a1b84a05411180ee04445798cdd0fa10446712852702221ab403b888716351ab634d86f110562864356411182222edc7128285110e2d0c370932329962bba142c88714c90446712807702222af4521851128b21b84564932329962ada088c0210e520a140138527022212ac27c8e250d361bc403b81890e5e03cc3d884ed05e2426c851826f067a2a3c858844f0f9620ac35647b1831203cc27c872f0e5223ec5d380210e52009c293811103121cbc3e584f50f62299247dc18901e612ac27c80210e52009c29381111c4a062428880190e5e00aca2c86e12646064c66e87cb09ea1ec48458b4302fa2bba311c4c5104e49649d7452795ce01dc0c480190a2a18d401387210dee384c47d8aad162a281457c8a35153e2b5c5a78b01095a298489e8b3f01ba17c40618527159a137c5c2907b155e188c4b88449152a09a4575824f207d2be65738e13155a01dc58a88fb09f206cc11d8a610366281400c85150c6a00ac0138af90c7605dc89e818d167e03749dd4b23818a41fa556c8fb00ee2a044438b1b0dc2206a47dce131b8a1a6ca998077161223ec5568a2513fe062400c872f0056009c394802114a21c04594818d02ee334408584df27162cc43e08b2491f727fc0c485fb0d3638a457b807716120064015802704462894380818d14a20674594817711f6498c06e8b2301862d2481248fb944a27fc34d88fa9b8b2b9c5968ae700ee371458a4e139c2638564838e249c27089c7124aad8342009c0108aac9b8b07a426687330056215c222847f08760f6266ec72f0e5220ac9ba84670f892ab6556810b223133460c49015210e193ca0e80ed1f86431a615c77926692ede4158466974f216c3e2914a969718f487b4b498dfe206a3d8c7b1098642c25a3c23125092cf636a92e696770b2c8474b39a3b647441849168966f0af4a6f4ae5843e06845724b0581d62e9a573c6f91c492b9627593429533087c9e74a8781fe3342536c227250928a62c489878db6261a513d1971c6a415a50cc6f50dc2214498b8e26942f01f450b869f163d285e288851300ea01f4aaa8b1e94130dd408545cd81d6212c2fd85cc9403078ca6649f1a162429484e8503066242a24efc05f15ce40da4b8c0930f0a) (ReplayFast.packedGroup 6 0x1b9c4428d2d1b634c8c1e98f1e9a5b22143d8868d2b323b7468a8d9b1e3e3ac471c94451d0a13044e947b1993e1c4463b409f8f623d5c04f88851ea9324616d84cb282611ec42b8865289a49b23d8ce971b621ec47978c910e223c42648ce971b621ec479792c51de6027c7aa8f43192234b4a1484451d8d3d0e74b8db10f6211347974e979d2e2e2c7974e97813e3eea297c38d0bf205d487241ed83da402204fce971b62027c79786e10a5e380e23c89368a5f3a5c6d8809f1e5e380c64881990a5e3d5c7a88f43088a34b47638175153a234494a93af1f853d467018c911d2e36c404f8f2f033214bc7ab86e10d321e6ca1a8d2d1ea217a40ee87ab2a2e1abc3118fc388763bca74bc52f1eae1a6ca9988871e5d380e98b915f1b621ec4797452f8a5e36c404f85951e5d14be4288b8b005e3cbc6968ef30a5e3b1c551c815124514be3d88db10dc22a8c78888570a5e221c7ab452f83d21bdc271938f0a5e4992551c4930942380c55185011eae1ec46d8838d18363a5a551c88b1eaa1ec46d888c71545380e250888b1eaa1ec46d8894f12a624f44928a9f15474c5c64847b19f76027e4438f57154624dc3d88ef3013e11046484aa395463bcca61809f19212a8e696925311da25ac49286e126f6530cac385e90c3232447a18f510d1e30ac3878e03088e3b1a3d8caa3022607fc27c888b0f623d527ddc88b1ea92a8e69681dd0956112485b8ec6813f26e48eb9049093e3a5c788809f252a253c1c6843515463b1a7d2c0eb26aa53f27cfcf9f1f4a461418d90429f4b0c5c18c90729f3f42048ca831524550626496818898571a3c0408c2a8d9b342c7788ef91dea220477e46738d3a088c0d081d88bb301f4995812c816f01bc33986cd0bb202da7ccc2490496132c23d4f97a32e16c44e64f93809e55d27c1c24b048a432a579d52b18a92b9e5738af317f52ce62d7886285ef1afc24142f596720bdc17e82f485ef0bdc8c14e339c66218a17bcb3905ee45d217ad1db05ea47d27b9cf731f060bf418491229f07442417b91069ee7443489382f52261177e28985150bbe01da72bc05f08b3395c22c8f7305ee0c448b64f73a2f20c148b044599cae3e7c18b845885f30be402f4e5f99e632e40798d34994b37646528e5e9ec702bc3cc88669d37392c9d78c7a8cfb02bc177466d8cda19f274ac315219139866c68d7d2852366a72fce051a9633343598c26884f1b5c2134e5da5ae317a263c4c7194110f60ee81991f9e55fa183d2bf03ba23ac27d957f03ea05d476942fb8dd653ca17cc30705f6397417c843c9cbb0bec8ef830f20b50bee188831305f6414a72dc1750b91394e00b80290325390e3d691e49c8311346204e3f803a00440c94e3982fa05d463b45a78bfe14642d34e37910a3b5271ace7119ce05dc6204e21910a3ad270dc4b9098a35d270cc17d02ea327a709c4bf1ce9374e011801501b5373e37380e09b8b1d549e14d41809209922fec5190bfa46a2324c1ab0c9133762218268983b0b6c02f48338f7620cc9cf48838c1a21660cc868d07b91fd642c87f511050016002948697bb067ca774a8fab32215c18f88631ac2120ca2d802320d519e64898192843311ec9b18480842f37646a584c71c1106ae1d383b50762140c2228bdd0cf210ec7dd928d151e307435f8217035608649fe86bd0d364d5ca0992d311aa2d24a2d959b0e3e1c9c30a87868cf3113433c4c1d99ba374c6ea84b91bb519e65ee8503074e0ec433c8c1d1a8226f48ff4d418e2210ec5474c1d8cf22f7428183a7076235046ec8c1d1baa1c446a2c8851bb5307625f8c1c8cf3140c1d383b10cf237644428c1d937a376a33ccbdd074e0ed41d88d4508a6373c33c8927032e30746e284c31c122e4c306955f1c32492c7034dc59bd622146f64d4597ba0ec4668843b19bb337425e84b51bd933766f484c31be9334628189bc994b352c2608dea97bb10ec2268863088a140c8a08813031e2f7485f83ed07c6443c89d831d1c2e55c261bc60d12952a3e6a28a8f1ba5307660e8c21098630a25eec503076226f46f38885120e37921a9c353275d2f2eabe8ca4975b067c1ee4ba782fa4fca33ac69b24e5167e18c859e8a5f19d42974b4f892605f45f49277173104e61b780650bae04e45a4c0b502152d163a08299248126d64da86828ffb202c3fe4261806209825a0c17d27ed2cfe7488d6f1ce63a7473d94cb19e515fe34f857e9663219c37380dc964b1a44a0a437b848e09241bd4b1ba7420044a034b1191ba197ca6e4b0f980e392c6284b0d896e12ec7324b0b82ea38821b5c1e106d64f2a580c441177d2a5654a8fd695cf05f40ba8c8281fb03f47cc48178d2a2b9c40b884695f3072c8654af382f23482577c3b500bd2b9e3a7874d1f99252625b894920152b5e3ff893a95a3005404c4acd89761982564c4af094635d2563c38d07422e9254aca9523712b1604481d88a9b174c2a64ac382ea43b422f90da957b06841118216956f561c1194325864a2abe7f9805e955b0c9c72b805e953f1c3c32e8b94929338fc4a44a958532455a1edc63907b52a3e6ed84c51a812a260e8809c837715bc0dd4a7f86d2521a515c291145529f60328a6e94f70a94a434a778e2a0b52537c04905764f4212dc25b00bd299615e957494571d7c82249b58d861ae44334877a856)) (q (ReplayFast.packedGroup 6 0x25ba100d41f064d07f622681fd16ee07f4370820104124cfc68a4209930e24dc0fe86e104022ffc65b819907a6027c0f1855d1a764b144de9445093e33c410494ef0f3634ca2aec201196e261c49b81fd0dc22ffc0cc936511da17344928d330f364a4c69344798022560a1a9c0c30db61624a9e85a8840307f49a08200860f1304330420183fa2ddc18381fd0dc20f4c04f820106a631dc6cd8f17120a06643cd89371e1a1a3c03e84451d6238e496f435384020c1c0fe86e107a6027c23c8c15192e2e4449b8acd1896511464f844518ba12341a9447984020c1c0fe86e107a6027c36d8905126e030c2ca89710f3611e46d6844500fa063c6be848d02ea14be7d6958f203d11e60cc937b0bd21b6c23c884b097e4d9461988ed11de23cc0ba896b1182276c817868f00fa51043f587dd0cca157223cc4451daa12340ba8b0b0b921792100c1fd0dc20f4c04f847918ee366c0cc82011c0511e618381fd0dc20f4c04f852f182a260464f847912fa24da297c30703fa1b841e9809f0db6261c49b80bd0d26212c2c5852f091a18124c3c90503f9260696289bd288a31ac24f8bdd189525c66db8595088a3d7476687b1891a2602349caab1b790d4e1a9843b18d518162228d7c8a5f4d2446e86db0b1217c44b887cf130d0c1e0ee81e11b3507f634981fd0a5e34e20fec69303fa32743888ef283fb1a4c1e9809f0e2207f461c8937060e181422289a51c6e2494894843b1ec90c1e1e9809f0d2607f461c89370186133442b81e909021c447b0843b1df60c1c74e838f098611140c78ed302ea40844eb90e0860f1a4c1e9809f03fa30e449b80c3170a111402f80e1031e3b4c24b921683fb1a4c38883d3013e0c1c3d8843b0e223d940ee868d03fa3a7c4cec603129507f63888f65088a38dc64881752252017c6e681fc860f1a4c1e9809f1b7610ec3888f611df64ebc4768d3f098a0c1c74e899d1fa10c1e36d8445060e3244064805e93af0c7c07046938d2634e474b86931a722ffc1e9809f0da6345465b88851a76511467889498c061dca349c9d70d2625245c588851e3d25264eb869318ee0f4c04f8d9b0c0622146d888588d27275c349894917163bca4a4c3d3013e30545178c9f109610ec6358949173528be60a8a2f145a4dd496294450f4a31ac6258e4b11de25fca8a8c971a0f1ee43d98b389737111462e469393ae1a4c5c58445087638dca148f648d27275c34683d3013e111421d8e610d26127c68384b7137a3bf24ebcc9d1e3a275c64e83d3013e1b6c6dd843b1df6392c47584fb25b63fc2539c5e714031aec36388648d2739840cc860307b9136e72a93cd133910de0f0869287a7113421b8b9d2b32166426d8f1d193a34e45008dbb07a64022500cf1d13af10ec5c58efb1ec2231c7f843d3a58a0f4c77d8e5b1da5184e24b8fdc886f56643099263046208a449b84371e1a322c6d689d70cea3d1a4ebca010b9a026c7a644378c2619d421b45e59fde3bf221bc613046224dc11492630b32136c2f28d9b1d8e3f0c03e8595088a36f40c78d7d091a231c0ba8d8d1f5a10dc04e45e5846224dc2ca85e518ee327c64b897d8b9a29ca2f2c68f00fa06644eb8f170bca3d72309c59909b6184c6dd859909b63c745c58f610b32136c64e8ff71a71184e2cc84db193a34e478e81ff046a026c7b0884b12fa3d6ca86805f17363a7421d86131df61e94311497d90961eac311897ca05f111476150099ec23fde7f888c712fb10ec77d48c38c1614e4401897d130625ac461855d0fd604aa7f8c4451da53fbe21b8e069fbb07cc98e812c9faf0bac8a54fd188963812683c4b9097e3632104ccb71a0e349c67881e3096e08227e1cc9d04523052763cd39045232da26dc09f07a2026c26d4e979716136a1e8cfd707a23f0c7e88e97013e222c76345cb8d5e172a763cf4308a63d44428909318364b447638fcd2ae2113c1e28dcb1bf609bc8da88410fc246ca7e8cfd11faf110474b4fd1813e0f447e18f510dce114c37a88511c4e26f443284ed2856222c5934fc3889a3a5a7ddc9452015358e0f08d629ecb221477e4e9787a23eec7e18e971ea221440178f65086a3b1a7b2cf51137a127c36a848d26d23d927e1c43b1f770f4404f8fbb1d2e3f0c7a14fcd91163a3a7e1c6e71ea22144a1493211d8d3eee7dd888501363bf27ddc09b1f750f4e37383d29f773bcca1484451c6d3a7e4428e9e9e5f087c49343d187a23d542268f2e9ecb222c6d34f55ab32027a7a8cf511f753d0e4458ee89e23179c03b47b1910a36f21e8c7b107a234542978d211112412469d452f8e22136e4428d3a87a30f447a18f2e87a33d0c78887b10df2027c8248f55035a07a449392dd07a2136c8a6823b0276040409e818f1ea23cf476a8e9f0a5e3d727aac6e72646412434686d51ea23cf46de8ed5033207740ba84931ec93d0e21d87b09e231ec463b90491de7221464f47b18f62027a6e1c5b1065936c66e18f1e9a5b36343878d7c8f633bcc3738f111a5a2e2c1128937110a1ec477e8d3b0d1a1b543068db10dfa3b544d2892522513c467888f431eaa3eec0f68f2e9f77222c79e4f57818207ca7aacf4310da3d46444955a9e871b9c7888b8b110a3c7c42b926103d213349fc954c9e5f222c7834f119a5a3bce373888b267e3c1a763c88b1d793a5e4458c829a5b) (q (ReplayFast.packedGroup 6 0x1a4e37088768ce72fa458889b2860f1b84408886083f309bc86941d98f7e01dc46641cd8d4620ac37a81a117ce088c3498bd7253a4c2c30a86b90d7e1a0c10a856708922f2c3394133911604cc0778955088207e40ec84f90c7607344de84ed09f22cfc52183071277113c1df430789f208e489884931d5635fcacc83071d9107e671e81f8903309bc7f090d283f3193c0ec8a430db207e476f8eab1cf612240be8387a7e20dae251894683f3193c0ec8a4309f21b644de9375093e0dac3d2844f06e614041df894f12a224744a284fb03f205f461e8e871be609bc975911683f32ee47598e731bca07e437d8387022a445c0e88fd483b3306c2208bb709f208e40e683a1137a4dd424f836b0f7e0ddc1b0909103b2540c6c741d98a02253c4a89295128a13ec9298d7f187a36720e6cb871772532c5e141a583c212844ed417b874a017a099c88b02f603bc27c8955137a2064553881906d613e44de81a5218221448a586a30db2113c10f91cb03ce03943e489bf02fa218c3ff880b1022210449d8a1315fe37ac2cb8ef703b2073488a842d02660ee2517c6c50429076657f821f09360764777943d0ef217d487f41339ac204cc1954a1390821ffc49a8df304de25c249dce871cf624d61e29249127624d432f865d142526fe10f91cb0d46113c072881906d639cc37d8863108225c68dc87e1237520664de849f09f221448a5863b1032412459f897109262bac5748d7f1d5656640ee819f1d9253bc6838ece92e3206482484f90c762cfc1c689bd093e25c40ee89db071a26f424f82071d5525c640c904909f218ec59f838d137a127c6bf8d8f02fa1a8c41586d90a02253c4a88953127a49ec486844f1a9609bc20993110c861ffc1f488470eee0a724aac44901dd1beeab98eaa82f703bc0bd888b176e1bec1b5c48909260daa37dc449137a127c22086fb03ba25544ed8eaa92ab07744de849f23151bee5728449137a127c5db8d9d1afe12660f089da86d71124759417b81de222c220817b073a11242278deb299637920bdc39d11162b942278d4a81df05ec077869b09f212641b5864f18362d545408aa30df6200e244849318a51bee9ba89bd093e214440181e11246202c40887a513b62d5c6208a15276a316c07690c518b2498c37d8c5690071b8436c8b5918a605f4280895109f649ec0f9886101861ffc63a864324c61a1c63946fb8df6200a1b5c69b09f20dac24cc23309310dae71e8c1b0c9e21443708acd12aa0dac244849312e2248a1b5c8510dc20dac4de849f0a0125561c6895492e32054751436b92a249ec3b18a0e81df05ec4df8971145e222c07790490db22d7c60b8c4d18f2122421a836b02fa317a517c971137e475c077c88b182e03bc5bb49db928e2fa24dfc17b156e13e411d882b271e306c8e5888b148626f49ba849f137e1ee43d989db162a2c4c59c49bfa6ea1e944de849f10a2276c7438f191dbe2f3486292d51e261ffc968417b82f622f40bd8971911625c24c0c69f108d25c64c089bf02fa25c24dfcc1b189a0e344de849f10564e3c63c84890db225b24c0c88b1c7a306c415938f137a127c5558edf146639ea0bdc17b13021a6c44f89bf154230446c48a2f25a92a8634d889f154231a4a658aa318b12a864d793190d66564c76d49bf8d36227c8eb9049137e30446cb868902ee0784244864b145f21443708762937f1a6c44f863b137e31241c6890726f610d430c8153027a063c62c8c8f02fa03cc84449bf935e1acc2578e82930305ec4df8b9b1722222c0bb8689137a127c41584f90c7626046c78a2f1afe2e8459f8493124a0e345504b9b91162dde4de849f0d6621446498c6d0dce532c9908c5e937f41244df89bd093e139c5bb8b919116305a5bbc88b1b3a35bc519c9cf091228c61c68946937f412427c8237137a127c3598435111618ec0c78c7918be12240be90bc930326f441584f91b6628bc373932309d9227e30f93048c6f06640ee81770db23f3c0fb417ba6ea1e9431b817b1116305c9bd86210c32303c5518c132b2a05f4603417b8c6e4dd43d2885110560774077937b0bd2188430c8aa302f6227c4df898113af162407993ab0cce4e224c0cc89169e316a0bdd2532996275a077c4f9046e26f424f937510561b64445898118f21224077832f071a13b421a8c5f02fa03c64a393f081df12244458a311466077437788510db218b462684e70f7e0db46368c9924a6067c1e685890bde23ac0b9817b2712259427d80ef01e2213c21b889712360b5489349819116412463694cb12e3424c62f4637937a127c31d86b3156e241c9bd86210c32054c551818f15461a6c415863b0b3216dc3708177137a127c36c8b77130e26048eb8971071a438c28c86371b2a12144a392da96ef21448248981159b1d8c96a4ab7937a127c359882b111628bc6b7838d156e276c6ce4ab7a092363c555d2ff25a928be23384e71b3a2e5c6c747a981e61ea24edc9cf0912251a4ebc8ef18b630b462b49bfa3ae10d46238b4f1881261e0ce931b123e36524c0cd8b1102361a4b8cd6b110235a244fcc51169e319a349c4eb253a1afc55e451d886e180428e4665a4e6027a302c661013d17960d0959083f3078424481f8892b125402f45c9956e26fa2d4c105281a499a2c5c5ef27d515767a18efa87a730ac0408209913e) (ReplayFast.packedGroup 6 0x27cc31d818f117a4dec370869b0de213e442b81e9043a02dc7568bc509261254acc90df151e3bd4061901e892b1bc402f83bd01823dac2d6901a816f07a427c882f035a4b7405b86831ed6118621f83be843b27cc254821d092614044a8895309f624940f9929116c2030c1fad5991929087610e8c60874b221c1d243cd8c761efa1d2d317117a1b646278e75176627cc24983a51d1207845cb8b0b1cfa10fc6ed43a5917a2ecc98b8c4f043a39f496e80e7137e566474c421d90ae1b845664207820252a20d2c0ef040e08740d28887111619c20d2c21d040e000c07783a5110e0e5c445838d08823c8476b81a51dfd0e9644383a5040e0874077888b1dae05f42208eff0952124c1c68501129e254448e84fb079a07cc5f580c32b323d621e6c44f29523824073810104de0d3c7af43a5800603bc1cbc887072d0876224820781de08744438206843b087400180ef110e0e5c4458a9b1b7d0e5e4458ea0843b0874849800301de221c103888b0d9a3c847508d5b1462273a10ed093000603bc443820713e618ec0c7888b1dae3a8410e8493071a12a49899290843b13e47508eff071a4b74493823b020204ec3e38f5f0f5e43aa103c88b194104163b7885e800703bc1cb8887020a1b840018449040e4cfc3664207820a000c224931726f64d04220888707424944094817d1b02081c7564129a4a217a436c81291b22255446e88e1252a4d5446c93ad1df2197c30886150c823bd428c8ef082531b641e68d9f034a3602001c105120e221c08984f90466424c0018495170a1b32001c887020a424c4f9811309f2241c119937b0bd21b8434d83a10db218b49a081290bca0e9441784e5035a548421f8e29037e07847ce88dd11c213ec49c88d912a2000c3ff89a90c9619646308687191a14041fa85a90c36118464d93951929000e4f986d91f3a23844b581e126f617a4370869b0226211c3bb821d0e1a30a400186808e1b1c3403d954a843b1df43c08d5e837f31ec75a8df5161601ec0ed81b5037e08721d2c88713e618ec0c785e907421b6440189551d5a3b8434484fb03c24ae438689511616065c03e85011bda3bc424f83a50b52186c3c290e71df23bd43f08a288bcb27cc206880325224b540ce88d310f61ffc48f84fb0a2e07cc05d80c326fa3c52094c9f30c76063c08984f91466437c47083c111b210fc4318947100504164458887074204a40828f2108923b5c0d284411dfd069624481a4820b11243388b85020a1792094cca102ee044c27c823b0c76424c0c794cf1dad04160738105025125567568ee103c22fa2094c3a11cc63b5c7af8491018205f42fd95650251200e4018c6118de069463d46cd8912124c75a45ad8b5a03821cbc0ef110e222c84983970d9a530c98b88db88822baa366c6d917d63b5c0be84930d9a19c47908ed703422a6410f80ff1dfe085435f86cb0ec624d2366c21b0ce311045534397910e222c84986d90c7613e44f9818f072e19c4378869b120e4dec2a8823316c22f3c5dd86892572510c0cb819d0ffe2f1441784e5087e211c5c9839d11b62f7c2b286c507b63dac10e835b085d19c64f986d909f23c846508ab71dae07843448aa12572192c0ce87ff1dfe27ac208c6bf19790e5e44390930c76063c4f984f910ae0e5c48386e1082215441198bbb170a10fc02f8b9324320f048fe824f219115469bd869b110e27cc44f88bd0c4218642a881dd0d021acc27e86708d03318464a8b4f191919c60ee86d903ee23844928fc08aa330646da8daf110236e2208c6e110ae10445b08acd178910469bd869b0c76227c45e86210c3210443668c6e8823104498c94cb18c1104660c8db513ce36ba1cbc63b031e221c4f9888b0db218b427c8beb19423b5c344849312aa36fc5c289db2ace017c33881970d023bfc1cb938510f64bd43ff892510d6211c4a9845105620b0c2808785058e434c7b68f4f1f5210442a8866a90934dec370869b0db218b444f88bd0c4218649288aff03c2261c37789af192a31bc64d8e9b0b1223ac4b2884910c1261e60c8db5130e364257fcc7b0d66367a575cbbb178a532c5c44ab78912124c7594aa79dae36fca658efe954336fc4d78f2094eb0dac4e745bb836e048cabf452587fa16ec29293768007323404e868700fe000c99a86111935157e303868700fe1de428c94412672157a521d48d117d28ce24a8f5700bd003e03e800e942707a426f926a93e705f447d49eb89ca453a4aac1dd0d12124c4aa410f904e1bb49d7819f021d279e0ce931a93b707a426f914c937f030cab292548f5321f424f87a8933f1de42af480f8d0e267a406c80f101926ce07985390bea4eaa4aacaa51b9a2fa24a3c7ff141d17b64d185ec919b08ec8e5487b8db24bd43c589c890ef0bb400982688f7f05f471a46f58d723722339c6bb0f390d4e2f883528933011481680dc839b0c9c7c9832882670c9c72b40ef8c7603bc09981cd09f211244de934110ee2a9c31d81cd0dea21443708e27074226f424f882b10f61efc34984990ce612242498ad48ce707741d089bd093e248c3ff8673160a2b8a24cca7114ea124c24c487781de04cc9a08449137a13e4428863b039a1bd443b86e11c4e2334553467383ba19ca466d4c310a2475c34989ed299627ca43bd341137a13e4428863b039a530c4f589e7154e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8342498c5d1daa3b34761819909664b3c9c393ac841b221c0ee8c9f1daa3d340cc8175268d03ee0ee91d720922144257839d01f64da4254400f982a35f40ba84a123ae41244dc8d6d1b36127c1c6800e83bf04a4046800306320c1ca61893703be08341d2844901f50e96a6183a5126d083643f83a5092608321d2d55107420774443918b1df9077ea6189370742077437086f109f226f4428844903be0e942768e2701f61a4c8c58afa874b077c4288bb7074a124c97686051ce10e961d081dd074a462c73c43a58cc23d52183c4a1298624dc1d08a83150a13e44de937510a21a4c18387a509da35b4491880b276a36dc8628f54863304a49bd86e1120e1a6c046800309f20e6c11985c9113e186404f83a526f617a4443831909ce554477e8c9f1e3e3d347ae819f09121a3c1e993691c0e111c76a44e7a6ea2a8c0ef87a501f6139c6358c8b192e494c9c3937e89cf07746e8936911de3b0c6168ecc863321fc42b84e72aa2327c18c8ed489cf077441581df176e12a418c84af9916325c4d98c4a89533b0c76689b31ce10e9634d84f9120e08cc44f809f26f6186437085c9182a36dc1d284a1910e36f21d2cdad0d1e4dd455187a51a5a4c9c9bf439d894a12bc742439b8d9e1b6c383870311be027a0efc49f094a12ac9c58edc8253023400181291116424c0ef8441074a0874409843f03ba1b9427c88871dae32847048493073a0e6c93094ea874b08741d241df9116424c7698dbb092607744438f61137a127c2738e9d071a077c1cdc8f11ba104a6001808d212604a4445821d265a13e41d2881f0736557c27888871f463b5c77f8f21078a072c89d439b843a0e9440f84f9046e557c55b84f1228104a627c81291ea20e6a094c88b212626f424f84a11da636ec77d849303ba462c1ce81288943222c0c784f9046e3b4c6dd8efb193a124c0ee951d231605d434787eb08a23d2c3c290c2874b221c6df439b910e3d821c3c47b27c6120218cc49326d107ce2a0857e811b000c04683191c5a4dec98b893703e638f421a9341074908364438ed483e74d041c3893726f617a498b89070dee0e6c4158a81137a4dd44288307093e084410682130f4a2a8c0c780fb09420e840f98a2d18ee31ac62583c50a02248c4a7880b127a25144bc85970826402c2328c970676172a0f9c0fb0dc24dec34d81750a0225444a984fb124a07cc0da80c3022a01f404f8f670c364b44341927f16661ba2250c0fb126e31747588ea9158e07840ce850112a2254c27d892526924a4c04f861b1d850e1e1c38c1b126e4c5c9bd839b086a0e9621f888701f617a464f8f1f1daa381c0f08e1900f62c2c0da86db11ae027c94786110c363d746158f4c873724dc9bd88871dfa327c78f83a1094206740f084890a0225444a984fb124a4d24949809f0c363d321c3c87f18364dec5c293170dc2221c49b805f01820e542f48c9f1daa05d42ec8a331e9a238c30d879b12ee027c7ae86db29f10daeabe92568633221c0468003074a222c1b5821d0632194c366932d02da3c845f5950508823bfc1cd84a10a02003c4a786a91f750c66445821d28b21444996816d10261b9437b8f2117d632841c389c30a463d3c03e868f09523bfc21a831925a112a624481e109422e842da88d10d52251480590931dad0dae1b58937111626f424f8f1d07420784244850112a213ec9a4809b013d0e96001955f07490e6e1cd844f1c1112563b78682874b193c1b5c88b1ec10236443808c83bf110464e40fb89120daa046c8bd01f6000c0ef888b16861bdc7b08b4d1eb24cb436d816d2abe3c842448f9d11ba13ec49e8951070e0684227821f0ca654140c284411c12079c04680891dfe3e8c24f83c50a02104c1478fbc870f3d6436d932d02da3e7427d895111c2249446e893d0912516402a88130dca1a543198ca1074a3b5ca0a838702c63bfc4178847102e158c29843a5886a3bfc5d084a1262214040da828f088e38221c3c4a1153d077e07d8003043a027c36d89bd09d213e4327855d093e306c849888b156e3b4c78e8e9d078a0e3400781df0a010dae2498eb0843b214406841df929e05d449e8c9d043a104a07dc00314da166437b809b03be18cc34a89c30dc6204ca2c8b430a56557c84992d10d960c64227821f150e110407d431990aa4cb440986950c6650547ed81631f02371c3b48846843b09bc094c44f1c0903ee37b84f909de04a4a6d80fb223a2c0c567826f152d077e1e88f60837f180452041a58f5656520cdc6eb272904a60948ee1094639f2094c4a909423a22078c0c917c503be18c9032816f180403f9440801f12240784003834a000c077800f110e066c05b94c326f606fc1c693410d9a077c0be88db088204a20efc4f909e636045dd8ac901d2198476586110f8e043476887af216106fe6b88e752996110473e419b889202de48384f90466154448384f90466205421a887f110e2122007c1a5000603bc84983a5071a221c45e931726f617a437086d913e602dc366821d092a0dac0078c7b094625b2007c6d913e60e1c36681bf0a0225444a984fb24f624944e781f317d2283c4e492f5036a2c5c0ef88010336003a0dfc1ad0d9a127c251843f037d0dae3668ee106d6255224ac6cd18c229d475a43878d9a2eec1c38bce843b1b342068803172e17945e740b7a62e) (ReplayFast.packedGroup 6 0x21044a7d1450fc2451a313ce93110a3a422c9c3bf10fa189c53a85af1f02164a43ec8410fc91e5643187ff10fa2054409879512da02f4373894f000637f46fc8dfb1bc2180c51f494f998e222c666479590c621044d9814d14211ba6745826f1dc9088611088290dd2052c51646e984420c7c1e0c0e10dce4cfc7b142218442051c1e083b5129d0f061108143028e052c1e082f30646035c520896d10a2218c43386e50fca53444b68143028e044c53593752576153c7df911b221a450c02e949c87832824110ca6d008a0f0454183a71ac21ba4a6a8a190a060882374c3c115060e9c37481ab0a0e26f43ca46e9950633444318a6d07822a0c1d3832300ce1f943c986e91076210c5f8946d0d06289c7bb4a6d87822a0c19189eb94da14240d5479593d61e52541c3c1064621f654183bf150e019c43e4a83877e2a0c543c96d150b4dd41b089bc92db25b40018dfd110a37fa541c06713650f061e089bf937e017a2ecc2390bb121f63fe8a10893b01c424e47c98ee24b84140801b20921f2241ac75125751e4e363922b0f9e48b2363c7d50fc248ba269c1c906eb1dc41ba948b0502134c41a807310fa1b1c3c9905094ff050c02294508f2b35146ec41c98eca1f1c3e184090f2a072495d4a758c561df42c04a6d8a12290688d8fbf05164432519c5091c5d28c619d91de8fcb1f9491387e124491f963f287e9245528b651692290f9e489a516c7db0fca48ba4a3c71b128d163e2c7945e93f3462418091e093d727e44f544afa4564614257907294531cec3a091869387270c9154a1194224432513cf7b051a3e1a508d11b051a4512504c147129d27e64fc9099067242824fcc345067e466a0e0cfc91ffa0c047f1419182c607040c849eba15646dc19d91d8938f20bc36086c3012a027434f89c6935f26bc91349e7a3b24604180921c93bf1a8c22849b393662a524e7d22d069242b24e4d54f1fad270e8c2830123b926ce4d9828d05263f224dfc5090bb126ce8c28ffb051646e2195c32b13bd26be8ed8301230526a64298a6b2981264e8f885052261261e3f091f692f7057c449496da8fa331a4b5c863102a1d947c99575013200644b2c2490f2e2ce24afc76504a525563f7922692a71f9c3f5922a92a31bdc4bd494f8bb2017a4a3ce49050124e63b6868292470124a58491f90c6101447448f1994e1a4c5b448e9a5521b9c431886729d226c2471c847105e114217cd11f0ada273204cc32905f101ae04c809d0d4601aa46fd45510c500262df8008801b1dac422800c91b70c34915456780d201140a28566917b07448a3436586ca27e242fc555008521762a785531f72488a427c24910ba1e62424c84923f21f3c8fd48498fce1f7491746e9808a050c0e3439d86ae0e7437492010eda4e3a419c31d06ae1e5c43b48058af62012324c2c3077e1424324482986ae1e5c40b481f80b6047407b4817863e4f52406c2c50ed60d44a4348058af21efc04e883d00d50ace3b282b314fd200e2bc874286ef0ddc1098a18900300c4051956d29f603323fec1d104751f3601a947f092515de21586828acf071c04c85670aee257a3dfc045028a52623dbc28d0f4f1c4c47a82548e871d9415f88e88e1b0544315470796ca2fbc03e8cc8801b20f400646eb8146045406546e98bae4e5a367cf311e76146479446cd903e3cfc2628eea8d970114a6a44b1aa623492256c4b127be34642568d028cb30bcc1e044b19a1a349425c8d048947196436584a309623462365cceb094e33d2338c6710f561eb467745ff9e8a3d242ff8f528d57181c5ec46a996b631f403f8c248d2703a40758cee8d0305e434485748cef1464687467199ea1ebc69b46418c82343425f8d248cb333b468684bd1a49192e29b8d568c8312cc2528d188c0b129c5c04601973e37e22f8c5f11e66129478a45f1896612fc78145e583c653da2efd4bb1b3917663a1914686170c2c88640efa28e03bc88645cb808a56822dac5a718ad16b675c85191d6d16a600180c101922f4a2cfd18920ee0bfc8f045938b261eda05bc39f016d162e3d5858a8aff15fc5c7808117a115fe03e807b1bed15763d687ab1d191546aa08f048a932494387446b9066215c16d846a8a631044936425f84be017a235c80d24c103c606080f08163038437180b0859f213c167846a8a571b6436d809e8a034f9402f44f994222012279c07d00fe30a2268c05109a113b62ef854889cf1cfc50444af8146167a255c13f27dd12a633b8992894317c4a9e4493806a2d12244c8290ff9106636c89c886e301b41b843b383fa34821d2c05121290e761b1813f258d0e6e2cc9408871b073c35543198d124e92183c3df16f9083630b930883bf1e9c569811b19c9062649e841882534a8451340a18342087c0f38ac4811b0ecc02f400f8a2614547884003811a04a4001800f0882204c417869b09f2028482b80551226273442382330c3e4c7a007c1290006355400740fb8956462a007c12900061b74319869b0de2023427c890726f6204c99694590b92003c1198b2500aa0874228889f0c32054c0b285311c76034438d885710be13c492887cd0fd61f7491a400f8dba1a6c27c8913139a1724119889f0292054c0c488b0800704a4046800303be1a6c483937b105e10d422086e109f20e6c11985c9113e186404f800f01f6)) (q (ReplayFast.packedGroup 6 0x1222292c5bd0a4924d6242893487a71a3c1e9455f873e157a536c43b19210986149826094c3183c77a4a5f8bf2180c64d950d192929762478092869b03b41a64a55910a36aa520c885190d272652086091e011b8e79986090bf22724795443783c21b5421b81f7265e1b8a520c5f90c063c148038f02945b29840018b2c94533bac0018d08944f32ec0018daa939f36a40018cb89393401c79c49bfa1d2481431e920e8d171a143454981a85e2722371c3d103c22cf20c1c8cb030514a637185288ab31de42ac48818006303443e8da5110221224b8c52b00063ae463f8ee5013e3c0c344870f1b9a4b6a4b5cebb176a03b473446b1888208ca252c4a5284516964c586b10b4925364a6870700fe2ff2438c87125ed259e22093af1dc925961c78e8e8a3b01f428e4209810208224a7c16d265a546a2adc16d265a2b9a104c68f0412156a48fc68f123d25360d9807b0e0d247e36b81790a32387c552490b83c634322fdc19d2709171e4b3896912f249ec2fd85c68c0b494430248ff9c8a21cc9aa48fd898a54721e4c1dd01d64efc94b83c888e30e3c3d7847091d3000c4438c028d4f1de47da45f78a7201f42fb8aa88bf71a9c32145b98bf616e246fcb210006295243ecda7000632da43ccbc700062dba42fcb8300062d8a424cda1000632c241fcbd100062dca410c1dd1b2515762ae8d508fcb052c1de46058c0a51e477647d197b61e363c68b828f97369c25f8f068c0b23fc30247c9897e13146814605a0c63612259c4b30c0903fe07f951e8c0f181c3d08b228f1b12fc5e3477b89e638022bbc557293e124a214c4290aed1db61fb845089cf3f247d683e71fe900de01b84e68eb716b475e46278c4e297a1e6ce35079a05e45f9470d89b2490a339c82b130117fe7a085fe8c57412c8398f9b0ba241ba314c04904d5189e0018b2a8bb3554c5ec888717d50f5600a83d48ba7004c29945938006221c4458d3c8b1f407c837863d20f1134e4058862895f1dd42d742ffa30a41cc17f91dc895746048ec82ff20d91276a889032872f0e5c31343cb8af220721bac751035f0dd4a524093835e024c424859307960a9c4b543cb812606bc4248593155a0f2c15883690f910f2e3b8836904a50f060e893c887630a9c2bc804928a106be0d782a901250dd63b5948300e612720d7c093035e0d441ba87710f92094a1bac793012606bc1a882470ed610844069483294a003c008807300e220bc4318a6b16a60f04409883f200a1adc35c856514b908863e78ffe838308dc8a341af812606bc19582a103820d743b882810022237a0d7c3b1130e024c15483b104420c8c8c382f3012607043b8881b06ba0a047fe83bf08f206bc2cc8375245616c414c885f244507060e0879287831b9c5a943b180ce0ec43f0850922890dd63b8828106ea163c3e34221812608841ae82a907750ec603383b102961f921d8c09304420e761ae82a9077d0d160018b648443019c3c941af855a10841ae948b290606bc03984d3029611e4110884521a1088620487c70c1e4aea0e0c0930842003c3b5824714d63e0459c867310cd04c6057814127d9038605783210795024e4108093144e25c2049ca2701261f940a9894e81270884070809302620ad41d888e882630ec41e0409381c2289c11087e50f26024c07cc39d0f95024e3c98357077a0c7417988290fca0a1c07c8093245641d48579187145200eca2e88fd111e229c0988a2c81271e4c1ab83bd063a0bcc41487e5050e1f848569073230a028c5e0803b11fa223c45381311ff6070404980ce838316642d0870d0ade4882098c0a3022a55b4067854f0b3218aa07cc793026225943ad80f9245641d48579187145201849ff945c81f31f848569073230a01849ff8bc081270a1c7c38f89215a41cc4e784af228a04541a29225047608e47fd921b012606840e986290ba61a0c3b6887904a503861108a3f144e088407080f907620eac58d87e50bae1e4a07cc0e1015607045138221050e03e48c387e50f2628742eb84ab12e6488c314859905e621f2056c339015a487207cc221144e03843f080ab01f2070619183ca81f30a1c4e191850fca1e4c50e84ab0bae247c91040e1944e08840e090af01c20ec44df40e1850e477c915875f2532240c4ad80f9056e0c8c7fe80e10b321c5c91188070fc903e614391df24561d7c94c890b129a242445c890311ee0cec030918714521f943bd91df015218a431585c10b6203e491181ff0bb209520e0c221056a289c110828703821f844e191dd215a1f448c241c1850e29043af82c103823f8c3c68fa094830b047fd4a3f856a0caa516c2c11ff9289e1618220827704ec8a34a0982a6451a4f5d21d136302b48a34987828e451a4a9c7650bae4a1a48fc5990c5221f62a78042907b2eac0018b688fa31c4c47a87d084430884410c0670b27254c4c391f88ad320f442281c70ad201aa110c221123e08844d88593076a218c43e882109b221042c049b190c64abc110c87d0b26088419589b1076a0e9c50492ed2b3221543ca82f113d615bc8164a11883e1a0a504c59313620ed443e862b0a1206ac5208579142123a6474805e90434aa4410911e90fb21f443149b180be164c11088e98a1203ba3cac6bd1361164e3ca824510c61d5440a88e91c464aa4135831d003201242c9887d02a6) (ReplayFast.packedGroup 6 0x1104224844f105626f49ba8c1b01ca3b647578def093e1e9473f817d04de2724044808f0936146cabd8f05091202440458f0304261ffc420838d0c62192a109c82b10a219cc3c094df10c21ae42b291b1238e0fa48ad4089805e000c0fd88851e16029c583844916124dd4351882b03421bdc04486830d7202f20f2c44f1bf5066e0be85fc81ff01fc4cf40fd8342087c07e404d9e16081c5ed402f805e091c12581fb014e000caab844915b20f142ed821d18362c9c7298abf02fa4354137844f152100be026821d005d0136053802f0df207ec00186530a9900be100804d0336214401781fb03c2029c0d080030d4626f44158c1b093e07942278dcb0426123407f8ee907a23f346fd83c5269209bc96688dc81ff12340f080fe8427044c1df8ea51cd237841c7826f269e3de41098dc912d6425a0f2c1e10daa1be4001868b2a861bf44d184fb03ca12345f4934907a10796001868b0daa1be4aa186fd134649ec75e809b0b5a4bfc9e2419b809a08040f081fb00063d44aa3848d01ff14ec5f4404d809a0804428802f076e1be40fd845303c2029c0d086d5000626f460d9375093e113c6e587a50336087c28d809325da12349788ebd1d4a3ae4734826f071218b430180ff28cd066e2298003126e2ed45df8bab171e0efc1c4817d078a206207fc93d123a104c1a583c508c63ae40cd8eba8117187437380d70a4a150c4da404d814e0edc35086f903f6114c100854903421bdc00185d9089e110410f849b011e25b429e955901161afc36286c903ca539c026819305d203fc02a8923072e13bc25a826f209a470c2d091be876f176c1008851005e1be40fd8453014e068437b8003076e2b9404992ed29c2123475e8adb0b5a3a9473486a3089e20ac9ba8dcb25e202241378f7d0d050ede2ed820110a200bc0fd80a7000624dc5da883f177e1a8c4de882b18364dd424f8bab0b2e4b44227837317a616dc5c783b70a320e2413791a48b2f4dd43d2817d000627fc3ff8811101630d42cb898517aa25144bc85f30d5e402a2edc20103f61be4001854d81261234aa34549a242024a100c449014d079e100832c8113068410f81e70ede177410a81e5011202840268e3f0a9a055a29ec21f1565146e0808c2e88fb53a4431443793320c9a167c6f7291228bca6d41fb889a029a063c82d234d029e16781fb0df2029c063823b0a3614f40f684370c1a11f229ec2cf03f61be40538003018e08ec36a8b5b03da31c42ad821d27e2320c29dc4fb0c1a52f228dc2cf0df2029c06388cc88fb000c43c9429177d0b3e0fd82cf0d1a1be40538003018e1b5423e85d90a36556223ec2cf03f61be405380c70476249c2ec8003110a18345f28f0a859f000c0638a4083f71be40538003018e08ec8498bb518aa07ec8e580031d4a1834a24821d1d7907ee84980032a8e031e5c580c7014e10ec0fd82cf2b32557c36a81fd08ca067497f938488cb22145e28ba71de907ee06382cf08761a3405390930daa07ec232847d0a371c3c49289a507e911f636a888512a5119636a84fb13460fd630692ee83f707eca14888517890b3e84980a7018e10ec0e482cd08961b5444293b71bcd0b364428eac83f722145e741c9910a2eea063c0c7014e424c5c58161910a2d84630955f03fa2e9c1fa40c79716058406386f914fd05864428c7a818f424c5c5888518c1029e0e4864f039208742a490930392214401780a70c1e10dc37c8091000617e44e48603285225c4a868ee6814f072432780030a92424c0e48851005e31945118a1f0c1e1b5437c809118e2078424683c50f1a2b9c64186170d0a32042ed950d137a1b8c6228c7f2a52127c63e8b99130a262c4c7894512ee239c232847d059e07ec16686af109a031c053851b0fc24ecc333853b0a7a058438c478d843a072230bc00318ca31c41e2848d10a21b545738c830d0a452c3d286e318fa565430b8c7e8dc72b5c34f882b108e1e14228461798ca31c41e28ad725a1183e2a48003212631540e48851005e3a9410e8ebd289217e475d81010c12180c75b860f1d7115265c581c8886f1a34001894117ca26942a48ed88123000c0488277892e024a0e4c1c900061be413b868d2126221476081750c2e25045f289a51e162494aaf8437031e06b496e8927027a04044ed87c70aba440230bc8850c061b8a21bc0031d821c3c77641f38c2e07ca13bc78d039312cc541843b212630e444281c90d1a1b5413b8101086e1c3ca148925134a4bbc30486031e1e183c78a443784ee3b845f286090c06298477842778d1a1b5413b870f2852249478d89a50bf24bba13bcee114ea3be20e4c8850daa3ad4756819d086e04043d78ec50c2e1a7c9b394f10c1e072476590010c0609da3d7c6d50c123fb45434437910a39d411287c71da21ebc2fc8941134613ec21b8aef226e0e24543c44b1bcd2a0e8498c390df2221463d8c6114ff12340494a758bf22f924a9cead25b63b82396c72d0431248e4428f32886f123c21b478d80062902293c389269912ce26a82250a4d0d361c7834c879b12cc3c643758c760f32153c2a706e9200608a88008acf0abc2b3400d856200320ddd4d9037521f61b78952878305041e046eb80621baa17cc2f912591b2e00195228cf707f443e45bd855629fa152c2a5124504be09786ca895319ec254448990a6))) (q (q (ReplayFast.packedGroup 6 0xed422594e928aa0124008801503624c1c5b3850502aa056ca5b94b90baa1a0c35c933e8217557c0c781fd18721c440dc80550126062408581fb25ae4b546c74189989a4b5c6b7410b821605f40c48ca1043e0e243d6948b21d5062696b8a0f1b1e36fc4c2826f033a06220dcc21326be06e467f8cb91a7a272c684421f98da313462f826f071205820dcc1b9043722143018d30842f33fc6798d0902f207e61c481f8842730044428c02816702cc652820d910a333a0dcccd50d12269449281b9040322144a741fb898e305a037c44500dd0726201865683570e241cf8bb080df10ec037410b9cba35fa07ec389073e2da2059c1fd00aa352c61382170d6501be42b806f099649b407e841080df215c03785030a12218c5b387f711aa01bc281886310ae51ec5b39307002a007420f844b10ce1ae435b8841027e1b8418e82e32b32546428481ab0e2202cc2268b391022210c41d8095018e458c0fd85810a8e17fc888406f90ae080444e81c903d2133424094b305c60834289806f0216151c59c420d8392133442b81e908fe1bdc4318843107607ea100c857039207a42668c3126e507260e4844b2abe566422681fd041a14144838ca500aa1a146518b65197e332c3e98cc283f7552450841df8a86151c31241c990ae07ec0f484cd08fe072400a81de8393112c0e49599113a03744319455065907ee22581c9113a5224388940103f602cca1d806f2b32037419482e32abe11340c7821b046a142c100821310c5086ea1d86e126f649849638213908220ec25741c990ae07240f484cd24ae11fc0efd30710c50726388844b041a1414acc955f089a241c0c7821304fe521413e813f0e36004423c826b03be442c0e48bb88427113410685052abe063c38889c50896084c100832708fa0ca2100c40928da566442b824905c20b8c23782531b8e1d943b7820104d6218c4338011002a210c35c94d2840310b488593ed051208045fa4213831e07f419a8375218e1f7485c420d889a142c9a0823484032dac6548cf719ce336c68041fb913a041a0c2c71f07b105861839154827f09fc13e8727003a0f62088d18107ce484207ec2db13b211ec0f59306816702cc4e24091891a226a045c01d15a1015622681fd00aa02445d3817d07be022c3888113005e1be411a818f087642f424b805f2b3229b423280fd110a061464a40fd805e22146da4091889a0242072c50706490246072808b0e22015408981fd005e1be411a843b0122132c2228a6d031e03f485f82cd00be1314060843d18c103f63888055022607f40bb81608123022c02a843b01ca1c440fe8445059a22146308e7509820242072c08b0e220392045c1fd011605f402a88630ffe183472640a79832302c4728c0881171134045944500aa11140538e2101fa12dc21d82cc814f00bc053408b80aa07f40458111137a127c048844d027d02460ee8685033202446e8413f888a4b1402a81fd0d0a390461b8c50822311340458055088a388407e843b161903f6442888318c102460488858811707f401780e501fa06cc222808b1ae903f6017844d088a301a072c02f088a029a048c17711d623b427d89250b750156072844500aa07f437c8091012603f424b805f14da113442b92ed0e2210ec4428465030a2d8207ec7110391024601780e500aa1c4404840e583fa0394222805501fa215c37c8093092e017c97687110d0a29b421d844d110a044409f8185833e4b8c260843d249621ec2ce8e98827f313c52f894a822331bc77a8199289d03f642b92ed0e2200bc21d844d110a36d46c8944b1831039622686f900aa1114049843b0e220b3401780e503fa063c4428c6111f6511c73a83af14da017c225843d1c460c3c74a40e58e22029e4428d80812322145c440899af249f421340558122022422281fd014e26f426b849f10a24cdc22681dd0d0a03940be92e318c6310c0cf92f90896252c44d858d11da308c3f787e907de243402a40e59d464ee462940a781122144048933703fa00bc5c08d83089a00bc605819d249621ec2fc86030c12145c6cc8d971b2a1b9c34f820c81231134222808903fa26f424f868501160244725819f11d60f7427d92ad0c0630f404d93b918b1024626b8851266e1b5437c8093091a399462887730136180c753408b805e1be40458093091a301c0ce809b289e35ea045c851266e00bc37c8a7f1ae5022604484451c42113401788851b3e07f463d81991c6210f443d924b0ffe02ec2ce851726ba3c52044c1fd088a113404488850d0a1b544f9808b091a4fc446e92951c96296421d8c6e811722140448c6125fe4b5a044c885005e3604226802f183250a421d8d90809b2a2c994402f809a557c017404d805e193c017804d110a07ec0018f3d0c1a215c1008ec102fa39343ff92d1174e3cca02ac26f053900be442802f03f6000c7858055043a3c1a02ac02f03f622140018f0b009a029c22488511d5e05f45d38f030c1a1b9c3b18e4c809b221401781fb014e000c026808903d2516499681110c9e01540c28b2f01fa2f6a044c003043a3c2a026c0a70d4622140d0802f03f6000c044864f17b60134a54821f1e5e086c2278f39059e3bb47498dff04de17e474987c70aba0e248e2813f2355022605386a3110a068401781fb0dee1b5437c8003160e3c1c5e38f0b043e) (ReplayFast.packedGroup 6 0x2ba210ac21503f607e210ac6e728a607e2106c2e11a0103b6478869301da32d2100c6c30d821da47c041fb804a005c06e85aa83f33e0443341ef87ca104a0decb79046a2f320dcd55f087613da0d8c0eb0b1506ae37785e52945058628985110af9056e67b84c51951031e34f80c6821750b4490834e81fb1b0c7c0876f12a1029e9e981bc80df112c0538905014e0ed403780fd02b606c4222843b089a38b404981ab03fa063c085829d091a3aac62f84b902ee1acc14482250966058473986fb0371042e226843b18f23b7c0bb810b044a12cc0b081f91d0d042e2ef810a836307ec07e415b81fa087402a81fd137a127c9628b8b00de11142268093021612347558c5f277235fa085cedf1b3a4ee463c40fd8876111407e80a7076a042c6668d0902b632e4112844d18020ba471684b3031e058410b415b80de345c67f83c51a7a12e4413884b014e044c17981e3033e105c49f89431a7e4ab413184ff13aa11b4ab788750f5611341748a371802016c4cd410b81fa083407e810b110a342a085c0a7021612cc07e815b089a2214135415b80de0552085c0fd014e0ed4037810b044a056c20a850a82b701bc05383b501fa05540858225089a38b40c7816102b6024a0b0c27d291201c410a82cf108610420adc38904de434c10081b082ab221468c410b99a613dc085826f0712055207ec0a7076a01bc96294451b9603f46668d0919e60e2413791a1088a342468b8cff078a058207ed44501362e2c0ad844501f9056e0378cc5194632fc66586d30c061dcc0ad40fd937a127ca2292c51b964f1c04d8b8b014e0ed403780fd089a0ba47168093059a07bc67b8bf72a7632aa166cbf3194e0dd47f541ef831e1b440d881f902f233f44a48ca883730e2486941b184de2fd41e2838902c305848cf818987aa30fa07ecd030a4e33aa053c44b088a38b40c48595036207bc8af80a7037203f40fe818f02ee10ec4838ded1bba14141149471091a43ca0d8c18922be029c07e81b083df029c07e806f087637a2053c44b088a0b340c4915f081a06e407e806f1c5a241c0fe818f278e141411480a702ee1a240f78de71a8612e44e940a7983e029c61442cd888a01bc07e818903722e341668df522be308c6ef81751c5a241c0fe82290d12351c26289d2859b2e2c4de94450136351c24f8dd50cc237c20f7c8c71cb635320dcc44b01fa07bc22280fd031201bc662915f17de33041748595120e1a2466782290b8a328a0c4c44b01fa06240dc81ef8876330a0c4c0fd031206e622281ab80de38b402a81ab1be506260c480fd16ca333430684450d1a067466093d905d106262258188836310ec610418981fa06240fd844d184d06ae53f8de48313112c0adc44d17dd03f6222806f035610ec2268e2d03fa063c07e86e1120e1414284822902b606240d881b903de4f8497f934483df078436c848d11ca1ec45858b7e837310ec22681b11096029c5878b57180e314447585cd073e12fc311897518b643844c987cf0cea1e6c0f785b518b1029e246817d014e12fc87941b1836206e4756952d1b0106e60f086d9091a2c2c31b8b8883632d846308c1918de0e7c24684b7132506260c481b103723a8c6ba8e1b0d6506e60bb81b9032a234c93d92ff141d06e65c08bbd25c506c66318c5316b2302c71c839f098a43820c4c28713e6367c5e78c7b03ba4b5c1cf807b0d12544c3ff8fa91c1e039c500809d24ce3c6a0adc1b102b606e4166818916d6491465441898d1206e40bc818921c10b360dc8bf517ee2fb441383c51cb1056e6858c0302b632ec4a784b721c106c668c8b6f19f22fe4656839f02f21f2487040fd889a38b40fe843b01fa015404981b1091a3aac5558c5e836303f42268e2d00aa01bc0d5843b036207f41668c791dbe2f341d3868909b63a1a166c2870c761b640c78055012631e476f8bcd1d6605d41cf89ad00f60f941f78fa921ba43240248c3e836306c414e81fb9c5a01520d8cf211dc22f3c63d86d5276d03f622682e9087606ac03781fb01fa140c28483a7059a06c4109868905b62dac67b84db19cd0b6e31d818f02f242fa07ec1ab087611340fd806f059a03f428282e90c76063c10982e102f20b6c1cf90e1110a12e468441fb9a7a2dec6858c03276e1b4417440fd80de06ac21d844d059a142c07e84d504d607ec170c88519fd07ee14381fb03fa1a54372881328b2505c67041fb8c76063c170821302f242e40c4c1fb0b8a0622135cd3d1a16300c65d894f135503f6037843b089a0a1c13580fd05d338b40fe40fd8c76063c07e42e18d0a1a24600426b84fe09f438d801104d610da16dc88516f10b3668c88851a2d0a76049848d1dad0a26049848d1afd08d6049848d177106ae143806f258a26f4a2293c70a06372c226821d120e063c0fe80fd00aa08d40d58093217212340bb8c5e81fb03f414390b9222e0dd4328826f02f22fda11acbcd1dbe4d3c743421f921e235a0fdc39f16d906e625f84b9195506c608584bd19d106261cf8b6282b70e7c5bd4155a3462664a459489239e480c1a190a68217042c25a84c31a31042e67584b919e901be21d806e816708c4285406f889a01bc388844b0216557c2228c3914da2414059410b889a218c3ff806f076a112cacc844514da0554482810a82ab1114536806f1872218c41d8843089a)) (q (ReplayFast.packedGroup 6 0x1b840ba8b072aae12340ee84b725f223ac27d83d517d22c9a0bac249049635849644103804e2b641228029002e092c0c5910b012e08ca074c027165605d40138b2b0492092ca6181a301d2127c23d8b0681d3009c56c8a4f091a09240148017049628840c58ac30345038e013810301d2038c0baca79012f009c56c8029002e241c111818b149e091400b824b003e089c11189fb144205d40da9263163a025c03e84e71f4e0f847d541b5848a005c012824b11be03740619019203a0f8480f40e3804e040c56c80e301d2091401480170496068c0da8f8315f219e20dac0270206038c0d19557033e293c56c80e90ffe204c4838b27045a05f42c689fb0d0e30cc58e92631641068e0138a4f15b200a400b818b14424b8c9968b268207221c0814107890a1292081c0270205038e01380e302072cbc0018a6281c70924125849f08f6009c0718b07097212fc57a8a79035a20bca9040e38492092c24f847b0006129c52540b38166005c0128f9701c503a6013862681c72734071814903f5036e007872b0e46561410a40b3849209142d58aae804f009c281806f00be09241228458804f0924125847b01d201bc02f80b3287e0924125847b137a2c64398872b004e1f0c55c81070f5a4782013c249049611ec4de806f00be091400b824701b64e641bc837b1fe6040c06f85d713ee0bd4013860d1625036e06d8249049611ec037805f048a005c123801f075e0eac4fb8a8d049e46048ab840f15e210e450d809500f63f22083c249049611ec58c8731048e1cac3e18ab90f5a487c19c91bc81b70924125847b00de017c1228247242247548d7917b0672041c1278ab907562a32059c0e900de017c12482450496122c05980db034645ec1808454804f01bc00b8025004d068e06d80e900de017c24582450052005c22f91810a120f9c049867921e5036e074806f00be122c12482450052005c12591d522ca0f9c86d85090cf2024a059c06f00be09241228017004a3fcc05980da820f09141258ae0816701bc02f80e9091602cc04940e980de017c124824701d2041ca0c89bd03460ebc9cc810306f1068e576873104921cac55a87c3059612f4721410780de017c124810715da51142678ab515aa0e141658503239a123c522410781d221b4482821681d301bc02f89ed073203a455a8f9915aa068c53881e3020e127c26b8aed110a2ba4370915f142a37442e68ae30f3619d456e8a450a3a2b7a083c0e9156a3e6456a89ed00de017c12482450496041a0d1c0e9156a3e6456a89ed00de017c12482450496069c083ca4520e2068c24780c1286640ea074c0e9036a2b54266941881d30cbc037805f13da0e641248025003e29c408380e904da08ac0db909f05962b52136c24928320b2c25d90a2845727b453880e9003e0cbc012810700de017c1248507036e2cec56a41b7893e0cbc3988249048e1cac3888aed0f861eb44f841b580de017c16581a393da01bc02f8249148a41c424780c120a5058638d941a8213339c0018e6880ef215c175402b862a45aa013cb4701b50066370879a801f389400780770c324dea007c00f05da00645128003141900860bc81b480331cbc39987350e521c84115800f004200640138a5105da241c1198a810509009e0b68511000605dc0ba8b2903462b6a010c9e5000627fa00cc00f05da01dc288801900561ca43908021004e02540b08a3d00f606d449289a502121c04a7f818d14a61e1c3534109945a04241fa4161804200641768027012a003c39787330e6a1ca43908003152601ec1364027801e0bb403b86f3003218d42898021004e01d404b869f0f0a05842f48615145a042434686fd134a24940db8197033a1a0c4178a4900062bda013c00f0e5e1ccc39a87290e42009c0018a1704db08ac00782ed00ee144400c802b0e0253fc0c68b1f1f62182c93c86111f65009e00782ed00ee144400c802b004e0084136823b04661c0434d94ff1c5206343cf8a53149201f4305819d1f66353c3088a5684db0bb403b8511003200ac013802104da1c0434d870529fe06343cf8a5726c2294a136c00f14a2222c516400f80de003c03780190e4209b2007c019004e036c007426d99ba09b2196c06f00be218c8498dc508b10bb670a8409089a0cb411c400f80be1cbc013832b2072003c176432d80ee14543978513004e1ca4010832d020e179c3e181c521810cb69bd86ff07ba0064015802700420cb4007832b089e1124411432d87ba00640158027004202646b0886710c61ab43cc8815065a113c41143dd8d4601dc00c802701b6037403783ef07ba102639982231c390fbe00c80270d46037403b87051c490f76939823887ab214499843d1833a4f5a1dbc21d00a90ed61d0893685c32be453342dba5e20b8400182da874f3cc40018d2e871b000c695437595b2000c522434f849226321a5c7cf0faa48ca19ad1c90516403a194cebf091a3c22193c4970916124468643079a92000c65142e99bae000c65f42e1998e121466242db891a37ba167c7dd0fce48fa166c2cd062e0c5481a42cda0560c6c889429da07211646e78f62851328cc22c427d84fa0c2418b913484fb4424188911284d740c481983092055094681c825108b1098ea8894390939003e1ab8355001d08d63bd8b92844b49ec27d957f0b36106210bcaed110a) (q (ReplayFast.packedGroup 6 0x39b40f48d6505d639bc072810901621324a0981dd08ee39cc06281131ca2098c117879b188239ac0cc81bf0d1e01f473884f907362bf47ca432581ca044c1a98e6703d235942328e73099a0c941898ce704c608bc9318c411cd6066430583c9166a184473744cd86a6399c0f48d6508ca39cc36f81291ce2339c08483bba2be49842f58c4086a7166408984d50636133426b835305720eec150862b0182339a26bc0e5065513560728098899b123c67344c788ca39ca072cce70182044c2638e6d19b203943d08e67091e41d2263c10908ee39cc36f821980ee219a072c10908ee4d0473940b183d23594732819f021211dc73980b110ae51ec48a40b1821211dc73986f119ce03040f48d6503ba044c24f93ad11d613ec8af8857188255fc7388691122604a405880e483d307a46738109005e069c739882504524fe410c446588ee042210cc4650b0e086223bc4771cce01bc37c8a5d19cd11de38888851ce90f4600183d10006221c47c8d0087a3222c67f41a38e3a068a196c32d013103b608980ec81ff182c07f43c18d120f42157c2af078105160a28804858f0b1c2b443d38bea0f4a205c6771a2902e605c847685ef1af417b418d831a102a261c28d1fb11306089848700062532243c57f0d510c3e2248ec0811749a404584ec8617481c18b917484d7121c135830f0615121e1359131062a4422193c3270922123c2438cfa897b2f640178b70897716e445d929512f226ea25ccd852092364a25bc4412ae112d64ef8846835b1bdc0d644b380061f3209fc41d027d12bea808b5a85630ac40d744a7a5de2a2c1e844a5911634721bfc6f327510df61be837e8847180c355438d8c0617e41c686030bf23cb21d1c00307450df6211837c8943000c60142fb8d0a0bec2f6449d8976384a248ccf900063aba244cf090006345a241c44b05c1028635180a08653000c01783290125068e3928591034511fe416815b10d10bce17992ae88df0bcc33e407785e601da14ec2f30fc90986179829c80bf098402f425185e60942123c24700bd079e0f3805e88db370c02f406f80de017a06fc2f301bd11ae179898088cb0bcc396446385e6172a22cc2f32941085e179821681630bcc058412985e604a20fdc1fb00bd10f6298805e8873284c02f443785e621da0e6c1cd00bd107e1798d40882f0bcc719441585e63d8a209c2f31b8910461798dd288130bcc89243f585e624621f7c2f30ecd0f761798e2287ab0bcc44c43bd85e6201a1ddc2f325410ee6179897285730bcc15c43af85e61e621d4d50900bd0e5617994ac870b0bcc834438385e650c21bdc2f324dd0de6179896286eb0bcc9d0435385e647b2005c2f3001509ce1798272869f0bcc952425d84ba017a190c32100bd0c8e191805e81b3036402f431d863a017a18fc31f00bd0b7e16f805e85c70b8c02f40d581aa017a133c2f304cd09a6179826884cb0bcc132433985e60ee218dc2f307750c4e17983bc86030ea402f42ef85e60bba17ac6ed104e06744e08a9c835b06b441b42ed909606aa06bc0d700bd0bae25083530ff603ac45d8311261d0b36037805f0caa07f4165c2cb059a0c3c188907d210a18f481442e180de4abc43142cd937e0c6c51d4009a5560022165d1f30b1e0c4c87b92230c7a48c2142cd7f1dae1314755426da44e460c18691f48403527c12b400f801e08020fcc00f03f10986007834e81fb003c07e4247801e4542115c00f1351085e007884e842b003c4a841fb801e11aa050c00f0141078e0078b3883b7003c6e341a9801e06a20dbc00f298106d600787828347003c9c1418b801e50aa0bac00f2769056e0078f80820f003c2d74103801e1cda016c00f005903ee07d919505fa47a207dc317060a45aa077c0ef230a236c8fb40ef81de0c2418b920881df4654188917681d3056c68040e39b46000c65940dba2de0c5482e40c780de017c059c2cd01dd025e2aa8260804f0ab40d74025801e031c2d7401f804e009400f8097016629e204bc025004e293c012802701c62bd40cf8097160e036c56c801f091a040c44d817d164d025e012802701c62bd456c801f048a00a400b824b149e00bc53c819f01d2040c59381930d0a05f407d8107165e26f424f80970b19041e527817d005e29e471595991641040e0748027004a2b64122824b10260b8207dc02f14f2067c122824704964cb485d90b521662c9c1f4840f0d0a1632074c027004a293c00f802f14f2038c57a8ad90df200a400b82470496062c2ad8237034642ec20790b481c7009c0128ad9003e1be41228029002e092c2208a4f031600bc11b910a81b7127c25f89bd165d02ce0178a4e812f1ffc57c40259116007e0138627004a00a400f8017012e000c07485a3004e0dd406d8a0b0316038c4288e3d120e41244dc8a391496127c07d8319020e296c1c180b281d3005c01480db03160914125802706ea025c0018a0b21961ffc07188510e620094395801f033a26f434d914b093e50d4996879f12c24e1451c86d709d6237c30887c481b7025c00180e310a2241c1118a3901f6110452394c313c21b8406d80e881f7092412581db03c6120c52540e9801e025c01383750006038c3958723049603ec248848500be292c10a95251275036e3708383072a036c02f409781c6009c5958ad901d2293c081809714f2) (ReplayFast.packedGroup 6 0xe643094195920e0324119800309b638b4849819701b61a6c7608eb718aa3af4347807d0c5a039475c92731d7611c43d585391cd2230c17a80e71d4a358492340e5818606fc3f380e4819303249bd890702a60524458413191a64ca2064ce2d2126065c0c780db120e4dec34d8003119e04c420b804f032a227c1138619082a1bbc0ee81a501923ae4799809f1e463cb463f84970c5a1a240de41a58006408c80f84970eb50656849813107ba105c0278e2d032e063c00184db01820e6415a901a826338b406d88cf049a424c0cb818f120e4dec00181a509b604c423e881d04ca3e4406181df1e4631fc6fc8601032a1de410f829e83bf1e5497641978006156c5794131920e08cc467818f003e4dec370869b0006097412f82b5087e0af415181ad0a56189409887ff10760b240fc8ae708ca077c3de88670ffe38340cb8ab1095e1e8c1da41ad803e1b8434d92ed2b321b0c42a815b0f2a4fec0ed80d502d608542a58246834b007c483937b0dc21a6c44f82270c3210540d6825f087e0af40d287ff08fe211a0d2c0030592069479392d718f906960018ae7041e321c1dd8c81034a31fa107c0030d1e4b5c79e88fd1dd106b69bd86190d36227c4838227082a000c43187ff07ce4b5c0cc8f351bf60f4c7934131940224549bd89070d361864119885502b6076c2a388471c1a1d9410785e681b738b406d81ad21264dec931890707de1b84ac3869b0986218c00f8479102207e42a1877d0b06074402282af1efe1d1409844c3803e1b8434d886329d2097c261870d03f106b671680db035a218c370869b09861c343708811048a07e2261c811048a1df40fc41ad8dc206b43c0877d2126007c0fc41ad9c5a036c0d690930dc2218c178c01f102207e20d6c6e1120e1a6c921886303a220542e4886711621b0c16081ad08a1036e370958724c64dec88f92bd1f8e15b4009801700a2219c19588b110aa215c0ad82f106ae076c1a884648057036c3ea802a844308847fe44aba4c614d430889cd27250bfe17f84aa8753091412481328617130c275426d84da0c2c1888309232507ee270951910b60ea460e84810d9207ea25ec01917b623e425e44e78ffe17ea260c7ff0d010d4ea498094818b16a406242658982121c132883f00060204383430586a6139c182831722dd0f361e694910fa113ce43383af90ae0eba11ac23509e6020413240c596e2031468e44f78526454a276c4ed233a0a2c7f344ed85320a347e944c389864704145900289870a6426142fd862e0bf41a8833505320a347ef42fd862e0bf412680fb05323fa2275d18d22b20a4c7e544e793f20d4a26dc01917b5135e0bc819489ab00645ed800316f5133639f873d0e7648f224ec7e10939131e91585d1244512763ea8352859b0b3424e8f6f07da3dd224ec3e307c23da223bc44f04650b3e31f87eb059d11960ef87748607074411942c984c60c0c1e88ebd25aa3a92098c8b1026604c416444159102038a1f3c3bb184a31fc63e855919010f263cb8132859b3e147bb83e71ee10996132801916c216545af83b716a109965ad800316a100b6032802c803303c443685d9212603c4443826516b62c0416687ff01e21b84443826516b64a7442f8b71176a38b449b937b0bd2067c9d784c511de16344bf865b0d0e20fc00c926317aa4ef45e942cd81e2221c1328b5b16e22ed47168937122a110442b8bbf11ca21e2132c0f1110e2ed471689370d122dc49a0887925fe510a130c69b00de112c28488b104ca0d3c20482cc837b0664971853910e22fa2078d093089a01bc4318885102624dc0c781bd10ae4cfc97686e119b203c41e4956116f106f622582e100de09840de8509120d0f264428bb8821f043c20a844d13f9043e1e4810f140e278c00183b713f9043e1e489dd111227f41e484650d1a18bc28789e30876043c4fa446593d20f2401789e287930f244fe84158006278a1e4c3c9087627d21e4ca0313c6165450386ed104e457c4ee83c90d1238b449b43c9833a1434317850f118a19ac93d886b083224dc6a9870f13dd08c611880928083104c19140378a1a010401b880912b10ed649b83b512c90426001953502110eee0fe8c8300062ffa181c3d118a90bfe1819167062a0bfa1cdcd81110a35fa181c4ab06060bfa078c0f11a5e03145bc42ff8956415417e903e84a70d5c12940db8b3e036c18182fd208d069e0d389e685d726bc1758305062e45a2175d1e705fa464a015c2ff00560c0c1754353a3d648bc17e9198864b420c917831523310bae17e904284331b8410c40fb81f6270a132c06f08960bca131c3d119f507a65659074805700ac82c418584ca099c00a8184834f069c18282fd231d069e8b3831723c504b60739246825301bc99f8415116102c60588ba508ca39cc1e889051cd103965cc8e4f0b4d02c6058806f021102c608984c70162359408481a70452142c225831a81630e641e88e69098e02c405d80e524c629a47358c410c1601f40cc812d097622fc737892524e62a743488e3481cb02c40898cd88163339c1928e6d018a042423b8e730162399c24780e5188208bc81940e5821211dc73980b11cce123c1928e6d0db603146b1903311ba08a494a8d651c964afc73292c5093902c608484771ce603940f480b11aca1324a09826302520eec7384263864a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c220dec1bd00dd06de38d806f036e06f67cf832b1162165403782530faa1f8419241b78e3a1c6c2ca890500de336436f84ab0f824cfc237849d01f506b66928d05098a32ba0d2c4a5074d06863a681b6832f11bc1c188b0832b0fa490a4185a3f248ac3ec922e82ef1f8c3f691f882ab0fc41f991868263072c94f412d8676025a03ec06f00fa345c2228cf908963314127839305c205544de93c70a06442203ec8f900de24145b7812d07322e749318675045208bc6878d13195a2fe40cc807d097504b60988d1300de241466c8bc91a22346409687a10f56420c3e38383088a0eac1ee832a826301bc4828cd91a222dbc09886150c0d04c6482813100de33645e48d1108161e84a70907c826301bc66c8261122504b65b7806f1a223364a6b4101820207844104101921632ba072c9cf0c06038a06dcd0504de33b2064c8030eca0f243e040c38dd237e2060c0c1061a0c448c440c1a45e0c248cc40bb857a0fd2048c41d05460612031c7cf0faa4652026c593009a22140128d2480bf007431c816329cd01366918025816e018c012800310c6205413b8ebe804b018c05b800310c6205475f88131e7605f43ff804d139e00946428689141e26144c7897910d60ca442b84392b323a44064805f174228a202fc92725ba08ec0738101285a3cda012c441009a02dc03189cf03421a8c0018863102a3afc4098f3b02fa204440586f70c4e3cfc1948d6110ae10e4acc933f1d22032435c87ad004a1f1c10384db0846030c02f92c90802516c0488023002a1f84598902880bf1e5c02f81db092902461e1840128b6008c00a80dd204e409441c837e804b4cfc35d959910ae358404887e1004a4b243ce840103c6382c88140258d722044409880b05c6017c0128e0b27461b3c91c40918d72204c882840125060bdc91d82e3004a1b3a031c04d000600bc52a404d8006018c05d86d51ea22214996816d0122321c346804d0dfa18243018f2b0a460322026c68d0099024603180bb1ea24cb40b686e5102622140ff80030d2e11047609559033e498430280911e1502ee00180b700c638b479d408f8a2e07ca031c00300c602dc0608c851e7e02ec06484411452036c32d808f1e6e1eac2f78d57130623cc9d7408f8006018c05b80c1190a036c3438f29017603242208a29033e1b3436c8f3f08923afc0be8c3309b6023c41381dd275e07cc47588ed0a2e13ec93d8d3f27ea191206dc003016e030479f8063190a110451493b10006018c05b80c1190a036c2248ebe81b702dc060800300c6321479f84411452209c0cf86cd0db205f4321809307ca37049d740c18176032403181dd016e000c3018685110a335464389a113464a5427d927b01821104aac8e4b12964be47858397093e10f4a878497061d030600187ff102a15d40be8ec08177000c43187ff102a02ec34288851d82510cacc8f0a817702dc431806300063cfc64280bb08823baa05dc81500063afc29f817d0ffe1b640ee88dd130a191428b8d5d03bd018e05b80c10192218c0ff81b3046e06640bb86d903ba000c3ff8a0f00c624bc4c2898f09b601d494a88e726da4afcabf80e70176055c2f48e4d2b3253aa064c0b70006248c1d340c18d1205dc602819903ba1bbc05b8003257e030427d927b044a55fc20c886f0b3a492c79f40c18d1205dc09840bf8c1603ac46187dd0faa290c2dc40b79c5a1a6c00186e101b6424c06093172b0a136c05f80b702fa3b0475b8d7701ca032475c40e5800649ccacc8ebb12fa1242064c55f089e378205bc0031e7a000c7938ebd262e369c34d80c911de23040728f072b32027c05b81e481cb23ac27d81dd000612342e693490cca3cd2064c003262e03946d340bf80061b84060958509b64c5c84980db26f617a4716869b019204b405f8da71e7a027c9398f3501d61eac9ad898311e656643e585ce817f4c5c00186d90d0e02fc42b89150ffe190c4c292952b323ccc4b38da2817f1a1c36c819511c2236405f41958db24c5c00181951aee4fc46c941958d0e1b649bd85e903ba07d40fb80bb10c61ffc321898513164a549478195089e0b6a0cac77900fe03fc9728517275a077c2f8412d8d3638b4370937b01b6424c06093170006561426d80c90bd23cac7938f2310923adc36c92731e4a23fc46e93f12b323c02064c5e900060324795884903ba198c46e9295275e110477140c9800603246d38f3d03ba198c46e929501cb4ebc2208ee88193030c36d880f173214642d240c1a126036c3708e2d0006065c06484db018203941dd8c7d101e078499f8c7081cb1b8499f80c1032a000c06484db1c5a424c0cb818f01b6039479581a51e4d03960618599000601f40728f07091a14ba060c195120e0324119800309b638b48498197031e036c34d80c119063cf404f8f2700fa1a3c93995991e6a3c1c6b084710f56231c74788c3025a3ba2060c00301823cac7918c7d2b32069678088c7034a3b8c21f82648183007c34d80030d0e03046438c7f24e632043d5959918e212343f8944321f231943ff882f122a08ac42340c18dc21a6c001807d018249cc0d2933f1e05069636c8ba281834dec2f4807d01821a1c00186252b32218c3ff94430aa23c1400f92ed10aa078c4168863102201f448382330d3617dc28b81df01aa03640d680fd087e271c7db40c18182) (ReplayFast.packedGroup 6 0x143487b82f307ee48c490a874702be1fcc38c88970f1224cc1e782ee8103001c915875102da41d4018813b215e016c14380a3022600dc8dd833b166e43dc040863b108248c431e92232552447c1fb8599242a057c1a78241040d0206003922b050e0204420803723761d4459b90f701764aa49118097060204ec857833b016205b483a803100b6028c08992310e8e05540b880cb115e257442292c10a3e195466b41558a1a090409d90af02da41d4051888d112e256448d851f0866153c41a922e8177025c180806f027642bc19d816d20ea00c40898f8b07be0fdc90a815f01761c5456082d70006060c48b40bb82be0904018805b0146223444888971156232445a891b019e1bac0c080f701ea0b54168858903e21e4422f81aa8103001c9158751050e2cdc87b824102da41d4018813b215e016c0518097069e0ae4179922307be0fdc918850d242a057c44688c912b206040408a04806f1d4412280ba800f05b483a8031050e04ec85780a3012e0a4c8dd83ff23be05540488301027e485401b92a90162488c286873f0aaa001c28f89590b7e20241e382d0800f4aa4911850d012e0c0409d90af07fe477c0aa80b11f1e3e34003813f242a09040b690750062016c05181130c76065c87b81cf128e537a0cbc15f02fa274201bc097027642bc1ff91df01220c0409f921502aa09040b690750062016c05181130806101487b923102be00dc91181970c76447c2cc8207819e22bc45588930b7e29da0cbc097060204ec857819703ef28249134197a3be05547c785570fae48bc1b99477291611ec22a807108563a042a28e84806f18f401b413f87ee04fa048c34f05e61024911923121ee18f401b815f242a0fdc048416d930e025a0acd473237505561a1833b067e48bc8dd83732439053e1ca8320812f025c917813d8fba47e205dc76b0281025e1d4809723761dc405d813d0ea205060de8092827b02ec04b91bb23f204ec9159147027a081c0ac80990ae21864049413d8ee2050453d8369013102ee04b91bb23f2461c09988b104e602ec9158297228e04ec8578113028205247fe922700b6065a05dc097237604cc458827301ae0da48c391f9027642bc0898f8d1f1e0acc7fe805b052a451c0a4922710ba5274911874f0561025e8a380970eca04ec85791f90666018408981f70292053c83a88b101323ff40518797051e04f40aa88a1255622cc13880f70b821f141b6921d081e48541fb80ba82ab025c0fb8149116241d40a78ffd006247e4147813b02aa42ba09ec1f7029241d40a78ffd006247e4147813b215e22c404b8333022604f40aac4f50a9e0af441a413d9146229c456892907461baa098c3df02aa04c487b4097a28e48ac04b8ffd23f2053c09e4097a3f204ec8578a2b121222e44538291066601840898075228e081c83a81591162028cab68097010603d42a79223036607fc496861f02d9081e0a4813d8fda489a09dc13d027607de4aa91f8827b04f48a341f585360a549158395230d041e496911f020e45720f4c4d908062d2c91841d9939a024a0a6c14d228d0706147829b23760d9c915416d838203c603780930b2a24140b680f116f6076466c81e883b3024c2ca890502da03c4063926314d22f7c221809d046a3ff20b6c06f073247e428491468213111406340a1809a2144049882b137a452c40a821d1022202c24f801f02ea076404d9579021206944458ced1a3e05b405089d7195d05b60268815003e21448a5880b102205d4049882b137a127c0ec821d013655e4084888b1a3e33b468683b304c606943ff810108b633547268089134205b45738d1b123a126c0fa40a1902a024c0268851105626f424f801f2296202c408817503b2087404d95790212098c4458d0d09d255c468f8ced034a1ffc1d98cd51c9a0bec4d0816d15ce117448e816b014207d61a68b708213000c0178109020207940f98d93091a35da0f9c18729e90796001953683c3180c25341bf82f242ca016c045015600b20a1c1430cb106de15d8628834f01bc0264197806a15da094c2b50671041e337939c81f743a486f8317219100ae063801f0dc238b448384d326f600ac43381e10432218c42b8855002602bc4088107082e076c458819702a619641a881b50eea11942a181b680574dec48380c70056052407d8863082604cc21f865881f700ac07d81330826218a07dd34126f6241c015814909a6007c47c80c70cb20a7466c832725da218c0128855095a104c0da81a701f60d84363402b8132031c483937b02a6196421f80c711f204a40128099120e4dec0a983130cb212b416182b500560d8417f4129818e241c9bd809902a6196418984d310ae10fc1c384df08ed03be15a8658818f24140948b9d01de01bc66c80c681df01bc07781be83c31b84279412981de01bc09481bf8896099a094c509025106f637081f8836f0cac43383af0ba61e52094c90500de22c40998cd90dbe04a2077c0ef0eaa218a077ca6b0e3a16540378905037e336438d81bd09561f040db822f24c6118c20892810ea6078428480ee83c301bc3f587d50fc21b1c31f8305247644148cc9013102e155417e83ed0756378a0dfc1bf036d06f60db8759037a06fe28488b0837b2414037805119b2094494485b105d61fa407d41b78e36241403781b70eb206f466c85b30b62)) (q (ReplayFast.packedGroup 6 0xefa036d1df242a11ec22a815f05b22aec95b4047801a3ff4004803520ea00c4143800724560a4c8dd835b07fe17841b8813f23be1c6c90e921508f61154120878f014a537c1a08ba905b22aec87b8079007f25ec48b4035850e001c01a91f901220c8a01ac28705360a3c91591bb1f2601b421a9494802703c40a18322801b00241438007009222f4a6a4009a30e00340098009050e00d47fe8065007e22c419580f106aa00ea01fc2871f1a3e3c3df922b051a02c201ac299052a0a2c04b4009827a00d4004800701e20c4a013c7610eba011a004c035000e0024324922a801301bc0048ffd230e124c47a92ab001a00d400383bf004e26541a389ea8077001c1df4035a30e0cbc0048ffd001a0d6c8dd946f120623dc01a800700260d5419580830076488c3a5825707be02043ea922b05860f5201dc5b100a2037a004c0f1002600348c380071f1a3e3c09b82c1293643dc01f83bf06b60d548dd91df065600240a288f526a648aa009c00d0f4a00ec7fe80b50582004c8b840b5a44e1f7c8fc4013800e01942bd80b5065601143a28012816b019400380b506aa2d24a7180930cd22f5c04e4097a3f2011e9158421237500ee3528097007647e40069187084246ec1458047019a477a023c28b001223d40239460819b0b0c0379227000e0c7c83a8123068a2e3a05dc0f10cb1025e01d91f90d4a001c16180918cb20424049400d801a04f2041c49304aa48ac1d2922280771f7c913400d807642bc8c38f8d1f1e00347fe8083063e477c2198917112a1f6c9138097012202c62b391ba812f0a1c155815881233e347c79473010f0a340a2922a810700347fe800701e2526a006c03b215e461c00380f1001a196466c82870b32020c16183bd2456488c38b8959255651cc0134083a15e1e9400392270bc604742e18bd500062dd2006c31f23be02a41a18433122e246c95188b9092648ac006825524460e9491385c3103d003618f91df0866245c9518493245600d40068259008f1d24023400d851646ec7c68f8f001a107490a83e9008f2104918403ba15e461c458832b0076011a039c233228d00ee033832b1162461c003922b00760a1c1468087237500ee03992232456461c3a0907500760cac458800701063ff408a805b0aaa55b4100949d11420f7c955808128e646ec1a8831281070cac458800701060aac043c35101e20efa041d18724561d0483a803b1162001c8dd9473211a240c1ef88f726a60204a4d4073a45622c400380731ffa15bc1608a89228d01ce8c39075007622c4003829900e6228445192ab11ee51cc13a849323760f7c15486590103031c0494073800e41d408a810f230e0a6402d87410076028c45880870106153c0d9808121ee451c284809123760aa432c8072812300ec051823d28e64234481816f112102068c3829920ea045402d803b010e153c986886280e712cc24340538a9e4c32023c7a522e2014c7fe8007215e41d49138119021e170c124803b014608f43d282c5101a46ec030834901ee22dc45a895d112622b4039922307fa16745f08521019a022c0b9804721ed01ce0ec945680a742bc91385c320ea046405187a50fae48ac02990af20ea489c08c800724460ff4526859d24d22f82029d2271f1a3e3c3a78053050e0a2c8dd83510ed65294a4184a9085600440ec856321e1014e8578f8d1f1e02448dd82ad06a206ba013c2a92375001e003922b012e451c0a987e9244d004e3858092800f025c7c68f8f0026009c38d800723760ab413f828100e621142144007812e04ec857816d20ea001c8c3803b0026009c39c874f244602c47fe828b03ee154c2ce88a92ad900de3ed92268027025c009813b215e05b4003832b012e0d448dd8357245e461c83a80a302260a2c0294027812e004c09d90af1f1e3e3404b80272376001c8c3816d20ea028c089828b006e48bc029c09103ed00de003816d0656257c47c8092800f3e347c78053000e1d4415380812375001e029803721ee025c91580cf027642bc0588ffd000e05b483a80970eae488c2aa956d1146256cace81f680a702ec0b6907501623ff4018813b215e016c01b90f700a6001c051809702260cbc18083ad01ee09a41a788b70ea2488c452922b0aaa021a05dc097027642bc2e080bb245e170c0fb40bb806e43dc04b80bb02c2033e04091bb0542537a040c097010200dc87b8053012e0ad413440bb81623ff401b90f700a605b483a8097027642bc0898301075a0d5c1ae834f04d2477c8dd92230ea204b4915409180c20d242394037812e02ec01b809102a2206c8b84091812e02ec1508037245605b483a8039000e04ec85780a302263e3c7fe8091228e08c40a98339244e1f5c2ab922f2ada51dc451807100e622b44ad80cf2b3a1664083922281233ff404b80bb05420ffc01b922b23be04ec8578091060102ee04b81f7237605b409d80970bd202c47fe8157046202ec0948081811a0202094c0b11ffa025c09d816d0bd2055c1188129017717a4003816d20ea025c09d90af06020eb41a7922307fa16742a98df900062002058c14d012d02060788007012e04ec857833905d20c745184007812e001c009c14d1ff9001e143813b215e05b483a80a3012e016c018800724561d4404091df063a0ffc419834f057209a48dd922f2446004c029823f0ec2) (q (ReplayFast.packedGroup 6 0x1c06c84071026064a003c32b000a001c2558862800f0594037816702c604cc19580d7000e002400686b109ca491c1ad882f085d0036004806f0656035c23081328013001c037800511f205940b392c90656035c00484ef06d64c0a004c13302f6001400386e700de0cac06b816502ce4b2447c80290c721bc40d18009044638b4849818e80131bc40b181650c720074119946b09e21a7402f83810f82041449c4007920e001604d81a68003024c000800701e223e426a40018126002400291f9075200049178007001a3ff408d8121215e41d42eb8a1d026a46ec008859900260dd400d832123be0cc426387650ea206f200dc00523f200347fe812120ea001c08d90af000248bc00485d70022004c1ba8599026a46ec1478a1d2446461c099804310fa15549154013809e03641bc8132802302ac06e8cdf009e0dbc099400d80120014003800d008a004c30886150021004e004800523f2000491787eb245623e4064401199b2126415d81e6801b002400291f9000248bc83a8099022e04e4857400981260004917800523f2489c0929075023e42bc0938ffd228e0ddc1d4802d008a001c20894210b320e7c0bb860b245600241058abd272204bc2b982bf2446010c8c3400981562864a32836f0a6a04cc2b98742800b03c4002800d1ff90016000922f000a42bc1b1800920ea001c0919227077e03e451f400d800a42bc000922f06c60b0401d4005801a002483a80052376000491780070232018408a9227228e3ff4008831d056e200c8ef83bf24560cec1b0875f03a22a2426c8a6f0a9e15bc266801d244600f40098959255616fc13c9563081a1db422a401389b248c4502851f21ee18ec0f48b5c80230004917800706560d5c16083be801b0024000922f000e19640068ffd056e0cac1ab8312801b002483a8001245e001c08a83b9215d00260048ffd228e0004917882923be00148dd80070022461c009828b058619641df8363108242bc918800d07f1004e0048ffd000e00448c39147000248bc41491df000a46ec915801319b200247fe80052376000491780070b320c4c1dc832f215e131c08e85b1244d004e149849311ea4aac3898995015a42ba008c2b50cb20c8a004d147000a46ec003949b01260114003800905821d140e88a890036034c999400da30e04c40ca40098646461c000922f1052477c0038f8d1f1e002485782c1001a40b42689223010e1e9a006c5790ade48ac3db9222801301941b185d7280d00160788001245e001c1ce4001806e04f40048001063a001c07880ee800300248ef82b5228e000400380930dfe00347fe8005003202f45c9400d8012451c07880070cb21e3c000800d23761d8487d8a7d215d003600487a5000e0ec4363922a800b002407880070cb20c8c83a8005022a46ec857835b007500160008009064611d40529074800300348578009050e0014008801320ea000408c9227228e009c01882230faa0f2c915403181e2001c3fe40278022451c00380f1060500068a38287000e001400880f10cb200348578009063a477c219891b11720d0c0099075014609143d28f8d1f1e000407a81ff047208cc34e81c30d8e48ac3a887690281000600690af001200141438007002203c432c831d23be0d0c41e91470866246c447801320ea028c02487a51f1a3e3c02c800100c2025406591bb0386074c001835929ce531c26d4011800a00240138011063a477a008c009000a0a1c00690af0022009c0378ffd20ea00c408a805b000e02a41a18433146e245c48d85c10b86229444788b9244e4f0407a859903fe18942a78085036601ca013c287000e02ea008c00701760c8a002c00d215e0a1c004800723f200440028ffd00b6046c14d81f5021e48ac19081cd0ea22cdc8ef83f721ee09040548433242a00cc01f40058012004402791f9001a42bc14382450f4a001c00282a5013a46ec148922b029e15e41a99227011628d2002c0090022001c07081d7050e001c0048011009e071c8fc800d0f4a3e347c7802724560a448dd8069000a0df4a734027800e0024008804f1f1a3e3c1634011801200447fe8049001a42bc8fc9075022e0a1c003802700de00d40db94df07be0fdc87b92150072000c25e8303228d00e60af82430072045c08780a325e622bc465889302fe01640d98094806b00243d287510309009e26c907523f20a1c003845908120d3c1c8841f059624dc29480f10189004600690af23f241d408b8099066e0a1c00487a5000e016c14d828f006248ac8dd87510ed60d9416e8b37004e09a41338391042e0044a4a84310cfe136a013d0f7050e003485790750146002412287a5000e01bc41e8c1d05be040c01383f7083a0622013d21d000e043c90a824302be224445a80f503fe0f343fa8ff8801b0a1c004800d1ffa00d401391f903820262013c009001a3ff401a9075050e001c0238421237603c432c8027063a477c3c780a5067a0b5448b895d0ea22cdc87b88410f0e48c42a78a050126488c93182f8804f001c00480f10cb23ff421091bb00ba009c83a872700da0cbc1aa835f23be48743c780a505aa245c44a8279081a103c90a83f724262992036c72500121d447fe84212376017483a803100f2477c3c780a5067a26c40364079886e0c72036c751166e43dc21091bb047e001c03683f70102) (ReplayFast.packedGroup 6 0x33b2016c009195d00ae0048f0a8053216c2708c1d090207ac280846703f620c2013c17b001d0076223800e802f007400b8003002634a200ec887002d006e40a802a802f002468d8025002723e400540118ef2182ca9f400f80160024007801110da02da008c009001e000c47c8dfe801f002466388f9110e333a006c00911c5002e004800b0dce02f4026400b8012002c0078003012601340d28011001a345c242909307a100360049375105621443279049176e32e4514819f001a32e469a8e5f0bde5312007c88b00170024026800f0012002c0268d231e62024c79b80130c9e122424690931d7d004e00485ef1056348c4288da903ba004c4eb8e908027002410e8f3b137a127c6918093176e122424686b31d7e1124642400b80120134009801100161eec3da81e28023214412580170052091400f8449102a49740c6400b801201340078009009a002c68e860319da347c00d864f0021006e004821d07661a14415860310a2269c657400b80120134017800f137a127c41586d510a20e340058f2d01c63a2c0ee81f2801f424c007400b8c06006c8498009005e01340058d768037002402689bd093e087441586d500261e9442881dd10b2006c1dd8e8f089207cc0078f348037002436a89bd093e07740c3885919aa1ad44d0819f12f2355c00d8ee718ca1124007401b8012024c8248435001e0792009c00926ea0132007c01f26ea00363d987b903c5002e0048093004e26f424f800b01360034342800f1a3a180c008c0a110c5003e004848d005e3c0c76c80110c062eb2005c00f00122edc4de84e3003a113c1ef8851093e1a8c4158027003e024c6638d05195e33b410e819f07661a1404d801b1a3a07140058013284a346c43286f51a3d003e04d8009176e26f42718453003a113c428914b06e6127c01380930036525c0e8800d001208e4428817d001e12e41838d6701ca09bc1c490d702a6434a007c00902fa20ac0ee800f1cee3b943d4860303363b9c8d4808f1dc5003e00481dd02fa4be45a080c3001d009e220801d8012007471e8237013610fc00d401d813600244de849f0126087400695790d0a009c246802f003a2edc0168c7f181a31944ce8c44805b0024017868525c612e407284a6804f00243428d1d1a0a07845fd401d80121a14abc83df091a25c476c81e118e1006e004888b001a024c1ef89bd0036127c22884dd23960044080831917f61234638401b8012222c006806707be007c9ba882b088212d43ff88111016062c0ba838d19aa393405089a102fa07b494a8d0519da32bc1c58d1e802700249ba88111016062c0ba8ced01b6347c079810a801f23ac476927b1a7e07bc61a400d812608744de849f076655e404f860300121234017867b1e0e2edc8248e8f1dd254e400488ed252a34fc4d089410dfa19741dd844f25d237ea005c08907e217f2004c48300160424004806f001a051c0a58e2f10524332006c109001201bc28480b28013002403780930a0a09f2004c009001e00345b383fb10c5003ea01800a801b003403780130012132c13b800f089a084c0dc818f03fa05e409988b101f60e143ee80c0801b004c00484cb0992003c2268093041a06e40064013937a10ec009806f04ee006c69e8cb91a1213148b9401b80de004c00482770a16002c03788b1029209b4acc821a802710ec009801b00aa083200dd55f0011004e004844d1afe33fc1428eab18be4ee4aaf81fc8017002c28484831162042403780092b323362005c9070036004c241806f0012024c26582e505ce142c1bd800b29024054222844d0876557c00e81fd031e003418a820d037e084a00ec0090036132c285801300de0b941bd948105ce002c80a843b089a111404984832abe134c0fe818f001a0834109910b02f20f642089016801b07f4037849700aa0e6c00686b318bd006e03780130036120c225831b04d5006e03b92ed19b1004e241828900dd003e2ca84cf00110036074805505090026049800d00fa01bc24b800921260edc759400d812601bc245848f001a1114106400980de218c8498008801b51144de806f08d6140c196400782b64bb2000d0930002001c006802b00990036063800700024bb442b886301260034004c0c7041a204c52e80551d65001e00389bd0a06001c0048000801b09dc245807c80134f1c7b94007826600047178009000200347088006801b00240008237150a113c19c400980560002003c32701250016002811121e5001600290cf07c645f2002c3ed26d500060049599000e0cac06c80d501ae04cc03786e70b32026c4338d6110c61b0c360885510a600147cb926309564e4c012869b2126204400f82630206076c006817b00d6000425681a9088209ec007868304ca041411082db09fa12c44cb4001803e006c00980010fc2210490d401ba31e1f3c3f0919103424632009c3ed07c23ebc87784b704c90036099832b00de0efc3e384a30ce206d48f29191246e004c90f4009ab3201bc373809b000a002494e844109e10026099809b000a0cac43184ab28c6001c03786e710ce214c42a86c10d86566406b89070d36424c4088233003e084408181db001e0024123800d02d5004e0ae89b725460a0c88190fd092609547db828d0b7a4362008cd93091a32ba006c41b2ae100262a5868300e21dd2003c8630656)))) (q (q (ReplayFast.packedGroup 6 0x1ac5ca93cd0781007e4368043001638b401a8017004e212c01c8827033a1a24316937b0bd21bb41cf807b1caa234446b803d1312264446083c510ea14dc095806b0f4a016c073881514e5005e001869b0dc210fc21a882f001e01ac03d84d722fe234c025927b0982211a001c017006d0006001844f0001004e02f87c700c202cc8544003801623e400780010d3a006c1d086e1089235549bd8907003e01ac2f480070446005c443803b00ce00340408003007e110403a86cb1f4900363bc807f0d0e14646ac890101fe0fcc4b78911053d000e025802900f1000602380230eee002c00d83a10026221c3ea80030d361b849bd8e2d000e00ec0228001005201e403a804d212600ec001801b00d601740c78021090a43e43ff91f3001a1f1a026c015014a2454039806a808b005c3bc8baf001e111c03540298cda011440a82f0800301c40408000804700a400586e10045011e00988e88053002c4438053001e006c47c809300061b84716937b088e10fc01d800700d601340c7804700521b5c2428935078a24c2029c887001623e4049807b1c5a4dec849803b0006024c035804d031e2ebc2428fad012e43d2000c06d00010146052806a802f014400540018002005a01bc001006d000e000800280a3000447c88870005012e535809d03f100f60ce80a68063114c02a400988a60022014c45327f5009e2298058804b0b4c0124023a67e009200ac8570049001e011801500a2002c04780810146028400380270062012c029835906a21e4c014803d0fc2404c14c9198807b48d480884fd00f600ca014c7d50f9e0d2c80791e909fa21cc22b807b004a00a401e4053932e1f543e7833500c5012e018835d06c20d5c4d9830b00d2115c70b802480630b3c09985710859009e01180510016023c013804a8047014400580a3013e025480680810dfe008c47c805f10ce4cfc0298031246a1f8491b4031884a00c2011c8f90f8d00560058051012a4034028800b0106001c00a86331f8e30ec220844900ae5524166401580160144047808101061bc404f800703960754220844910761bfc03586f1219655240ea87f907b20f5c011801528ea02e4195406989da3f1427b916a80af1124035404b800e11b4025400d82f6003202ac055003101460288001a1260002028cfc71c5a02aa025c8b1026601440254007800e000403440078016001c88f86dd00ed001e12d80570eae002c36f8007010a02a405a4085a8aa537c7f2406f811601ba035c08b00d5018604580ec80bb022c4a7405b8116018202cc08b00b90156045805a80a7022c02c404d8116546a024c08b12ad010e04580548083022c0214039811600e201dc08b1a7500d604583b28067022c01a402f811600ca016c08b005d0066045802c800f01c434880a8800b022c1d0838f005d000604380b10116218c3ff806b000a003c00085e9073e002c04d80830c221de440988412b32009400c84850f26001c3e340198116241c03f804300c20ecc29c8687002202fc2e3895700c9001e3c9835723ed00160458863102202ec409809b003201ac000801b2b32001c3bf844f031e10fc02e8005006205ec1b682ce803302c400d80010642077c00d825d10c61d5401d8019265a02a200cc083089e006201dc01b04ba218c3aa864d00a6025405e92ec80330134044400190c6000400c94e92552077a00cc03b00021d5471680c1003609740548019003609743aa801f25da001c22781df0efe20b406a8041059e03f402440198036006404280988183020c00540bd803e056c022882d0322383205dc00b10c6020c37886e7003e566497693fb0d3638b440883db1256056c417843f002a05a43b4868319c602a43b7800103be006c18f82ce815f01f496540a590fe0092024c049011100de0458036809702bca3a403b8d36002a015c0eb03624e1cac44017814a012c00b4025804a004c015402590da221c012803a816f01f448340b18162002a05ac07101061c0a027c113009d0136089804c8093044c02440b38226043200cc0d7003102c630f8018815b186400c408d844e0062042c08d0031001e04280068157153c29640a98a9e14ca00bc585002d02962be8016814715b400b40a18ade005a04fc561002d02763be8016812f15e400b40958ad6005a022c543002d000e02280031a61024e250803c808f011c0018d0a805700ac0018d18812312fc176408f802e188400c408b80260092041c61b002d01a6716911e8097012c95e86e510c61d4c32381bb139a002a00dc8630036020c40a80688107020c99f4089920e002a043d37b0015021612282490001020e370800a8103185400b407d845a006202fc6710006017a03cc583002d006e049801b10c501de20281c880e71ffc010c6810f160082036c541002d006600c800b11f201b200cc0030016006447c8b7a80e31a6400b403f9a6e000c01f400980120402037c00903590096004802480db002426d406b8012098a034c009064d019e0048a2680cb00242ad4061801212c202fc0090ab9017600484ac80b7002432040598012128a02ac009149d013e00483be809b002411d4049801208ca023c0091dd901160048f328087002468f403f80123ce201ec009190d00ee0048d0c8073002468240378012347201ac00917f500ce0048d2480630024277402f8012) (ReplayFast.packedGroup 3 0x25f40208223001221b4018869d109650d47168449010200d40358b99084e0fac1f88468800b02240018005002e21b4019800b004a01f4024869d286a02946aa806b006a113c007839f088200e4037802b001a020402040058016000c3708015002e21b4019802d0d3a0064002900d286a2194068931700921ffc01a820524f6113c213804f0102004a00cc017016e00ca00bc003011206cc436800b26f638b401a862d0dae005c04680ad011e006402d80412b2a1624032809100a1005e001800b008638b401a86d7002e00e400f80a5002a01ac2738914803f010c005886d1c5a00d400b8039104e009c00f800f088e)) (q (ReplayFast.packedGroup 2 0x2b4043400180020012008c0470009000e1048002801f247c001400d8a32000a004c887000b002c00288f9005d0016005801700660014436869d0032241c1118049006200244be80410026391c10180390cbe199ca1a800d087e02044b48011001d004e475800d800649ec9568019000a241c00b80330092) (q (ReplayFast.packedGroup 1 0x14009801b26f623e40038067007e51640cc803b001e003403580030039001600080050015004e0058001011a241a008c00b00021b840578010800b) (ReplayFast.packedGroup 0 0x10e000c0058001011d000e004800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32100 : (runProg 6 (evenMask 217) (s32100,get4 s32100 0) p32100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h94 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2966,Z6857,(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4020,(R Z7663 u118 118),(R Z746 u16 16)⟩,⟨Z1343,(R Z4916 u78 78),Z1343,Z1343⟩,⟨Z2062,Z5389,Z2062,Z2062⟩⟩,⟨⟨Z161,(R Z3262 u128 128),(R Z7027 u118 118),Z161⟩,⟨Z985,Z4228,Z985,Z985⟩,⟨(R Z1516 u94 94),Z5014,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),Z5533,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z335,Z3498,Z7280,Z335⟩,⟨Z1102,Z4496,Z1102,Z1102⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5126 u78 78),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2479,Z5708,Z2479,Z2479⟩⟩,⟨⟨Z483,Z3686,(R Z7453 u94 94),Z483⟩,⟨Z1200,Z4773,Z1200,Z1200⟩,⟨Z1886,Z5246,Z1886,Z1886⟩,⟨(R u124 Z2668 124),Z6470,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z2991 126),Z6909,(R u65 Z27 65)⟩,⟨Z809,Z4082,(R Z7777 u94 94),Z809⟩,⟨(R u92 Z1390 92),Z4940,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2093,Z5434,Z2093,Z2093⟩⟩,⟨⟨Z194,Z3351,(R Z7098 u94 94),Z194⟩,⟨Z1016,Z4324,Z1016,Z1016⟩,⟨Z1573,Z5050,Z1573,Z1573⟩,⟨(R u107 Z2277 107),Z5580,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z365,Z3543,(R Z7317 u16 16),Z365⟩,⟨Z1127,Z4558,Z1127,Z1127⟩,⟨Z1756,(R Z5151 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z5746,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3758,(R Z7503 u94 94),(R u107 Z545 107)⟩,⟨(R u56 Z1221 56),Z4807,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1962,Z5268,Z1962,Z1962⟩,⟨(R u56 Z2750 56),(R Z6739 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 (R u92 Z3093 92) 124),Z6940,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4132 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z4966,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2177,Z5459,Z2177,Z2177⟩⟩,⟨⟨Z261,Z3395,(R Z7181 u16 16),Z261⟩,⟨(R u92 Z1032 92),Z4383,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1589,(R Z5075 u78 78),Z1589,Z1589⟩,⟨(R u109 Z2320 109),Z5616,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z390,Z3575,(R (R Z7362 u16 16) u94 94),Z390⟩,⟨Z1163,Z4648,Z1163,Z1163⟩,⟨(R u107 Z1815 107),Z5194,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z5789,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u92 Z594 92),Z3847,Z7541,(R u92 Z594 92)⟩,⟨(R Z1253 u120 120),Z4843,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1996,Z5314,Z1996,Z1996⟩,⟨(R Z2834 u120 120),(R Z6773 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u126 (R Z3205 u118 118) 126) u128 128),Z6975,(R u1 Z100 1)⟩,⟨Z926,(R Z4172 u78 78),Z926,Z926⟩,⟨Z1479,Z4990,Z1479,Z1479⟩,⟨(R u43 Z2216 43),Z5498,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R Z297 u78 78),Z3454,Z7230,(R Z297 u78 78)⟩,⟨Z1076,Z4440,Z1076,Z1076⟩,⟨Z1613,(R Z5096 u78 78),Z1613,Z1613⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5662,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z429,Z3639,Z7411,Z429⟩,⟨Z1183,Z4750,Z1183,Z1183⟩,⟨Z1864,Z5217,Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z5856,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u45 Z628 45),(R Z3978 u78 78),(R Z7602 u94 94),(R u45 Z628 45)⟩,⟨Z1312,Z4876,Z1312,Z1312⟩,⟨Z2044,Z5342,Z2044,Z2044⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6803,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2972 u60 60) u62 62),(R Z6870 u118 118),(R u1 Z8 1)⟩,⟨Z750,Z4048,(R Z7678 u118 118),Z750⟩,⟨Z1353,Z4925,Z1353,Z1353⟩,⟨(R u56 Z2066 56),Z5411,(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z172,(R u64 Z3274 64),Z7041,Z172⟩,⟨Z990,Z4252,Z990,Z990⟩,⟨Z1522,Z5022,Z1522,Z1522⟩,⟨(R u43 Z2246 43),Z5541,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z348,Z3505,(R Z7295 u16 16),Z348⟩,⟨Z1106,Z4516,Z1106,Z1106⟩,⟨(R u92 Z1668 92),(R Z5133 u78 78),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R Z2485 u128 128),Z5712,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z501,Z3710,(R Z7458 u94 94),Z501⟩,⟨(R u56 Z1208 56),Z4783,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 Z1892 45),Z5250,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6584 u94 94),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u107 Z3028 107) 124),(R Z6913 u118 118),(R u65 Z31 65)⟩,⟨Z813,Z4092,(R Z7784 u94 94),Z813⟩,⟨(R u92 Z1394 92),Z4951,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2100 u120 120),Z5438,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3359,Z7115,(R u1 Z206 1)⟩,⟨(R u92 Z1020 92),Z4346,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1577,(R Z5060 u78 78),Z1577,Z1577⟩,⟨(R u45 Z2300 45),Z5592,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3550,(R Z7325 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1145 u94 94) u118 118),Z4568,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1774,(R Z5164 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z5756,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3763,Z7507,(R u107 Z554 107)⟩,⟨Z1230,Z4815,Z1230,Z1230⟩,⟨Z1967,Z5272,Z1967,Z1967⟩,⟨(R u56 Z2792 56),Z6752,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3105,Z6947,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4144 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z4971,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2196,Z5466,Z2196,Z2196⟩⟩,⟨⟨Z267,Z3412,Z7190,Z267⟩,⟨Z1038,Z4400,Z1038,Z1038⟩,⟨Z1599,(R Z5079 u78 78),Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z5627,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z394,Z3595,(R (R Z7368 u16 16) u94 94),Z394⟩,⟨Z1167,Z4676,Z1167,Z1167⟩,⟨(R u107 Z1828 107),Z5198,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z5797,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z602,Z3866,(R Z7557 u118 118),Z602⟩,⟨Z1266,Z4851,Z1266,Z1266⟩,⟨Z2018,Z5318,Z2018,Z2018⟩,⟨(R Z2838 u120 120),(R Z6784 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R Z6983 u94 94),(R u65 Z117 65)⟩,⟨Z932,Z4194,Z932,Z932⟩,⟨Z1489,Z4994,Z1489,Z1489⟩,⟨(R u43 Z2224 43),Z5511,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z308,Z3460,(R Z7234 u118 118),Z308⟩,⟨Z1089,Z4450,Z1089,Z1089⟩,⟨Z1617,(R Z5103 u78 78),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5666,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3653,Z7417,(R u65 Z446 65)⟩,⟨Z1187,(R Z4754 u78 78),Z1187,Z1187⟩,⟨Z1873,Z5226,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6174,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3983,(R Z7623 u118 118),(R u109 Z660 109)⟩,⟨Z1316,Z4893,Z1316,Z1316⟩,⟨Z2049,Z5352,Z2049,Z2049⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6814 u118 118),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u124 Z2983 124) 126),Z6875,(R u65 Z19 65)⟩,⟨Z756,Z4062,(R Z7697 u94 94),Z756⟩,⟨Z1378,Z4929,Z1378,Z1378⟩,⟨Z2077,Z5423,Z2077,Z2077⟩⟩,⟨⟨Z186,Z3319,(R Z7056 u16 16),Z186⟩,⟨Z996,Z4274,Z996,Z996⟩,⟨Z1530,Z5030,Z1530,Z1530⟩,⟨(R u107 Z2269 107),Z5546,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z352,Z3515,(R Z7301 u16 16),Z352⟩,⟨Z1110,Z4532,Z1110,Z1110⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5140 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),Z5726,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z509,Z3716,Z7465,Z509⟩,⟨Z1212,Z4793,Z1212,Z1212⟩,⟨(R u109 Z1924 109),Z5257,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2699 49),Z6714,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3037 107),(R Z6920 u16 16),(R u1 Z36 1)⟩,⟨Z823,Z4101,(R (R Z7792 u94 94) u118 118),Z823⟩,⟨(R u92 Z1440 92),Z4955,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5446,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3378,Z7149,(R u65 Z227 65)⟩,⟨(R u92 Z1024 92),Z4366,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1581,(R Z5064 u78 78),Z1581,Z1581⟩,⟨(R u45 Z2310 45),Z5602,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z381,Z3559,(R (R Z7334 u16 16) u94 94),Z381⟩,⟨Z1149,Z4588,Z1149,Z1149⟩,⟨Z1780,(R Z5171 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z5763,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z559,Z3794,Z7516,Z559⟩,⟨Z1238,Z4821,Z1238,Z1238⟩,⟨Z1982,Z5286,Z1982,Z1982⟩,⟨Z2807,Z6757,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 (R u109 Z3134 109) 126),Z6960,(R u65 Z68 65)⟩,⟨Z898,(R Z4152 u78 78),Z898,Z898⟩,⟨(R u92 Z1460 92),Z4979,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨Z2203,Z5475,Z2203,Z2203⟩⟩,⟨⟨Z272,Z3432,Z7200,Z272⟩,⟨Z1063,Z4420,Z1063,Z1063⟩,⟨Z1604,(R Z5088 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z5637,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z398,Z3615,(R (R Z7392 u16 16) u118 118),Z398⟩,⟨Z1175,(R Z4733 u78 78),Z1175,Z1175⟩,⟨Z1841,Z5209,Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z5817,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3881,Z7572,(R u92 Z608 92)⟩,⟨Z1281,Z4859,Z1281,Z1281⟩,⟨Z2026,Z5326,Z2026,Z2026⟩,⟨(R u56 Z2843 56),Z6790,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3218 64),(R Z7003 u94 94),(R u65 Z128 65)⟩,⟨Z957,Z4202,Z957,Z957⟩,⟨Z1504,Z5002,Z1504,Z1504⟩,⟨(R u107 Z2230 107),Z5515,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z318,Z3465,Z7246,Z318⟩,⟨Z1094,Z4470,Z1094,Z1094⟩,⟨Z1621,(R Z5109 u78 78),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5679,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z465,Z3665,(R Z7425 u94 94),Z465⟩,⟨Z1191,(R Z4758 u78 78),Z1191,Z1191⟩,⟨Z1877,Z5234,Z1877,Z1877⟩,⟨(R u113 Z2614 113),(R Z6198 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z689,Z4000,(R Z7652 u94 94),Z689⟩,⟨Z1326,(R Z4906 u78 78),Z1326,Z1326⟩,⟨Z2053,Z5365,Z2053,Z2053⟩,⟨Z2893,Z6824,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z2987 124),Z6902,(R u65 Z23 65)⟩,⟨Z774,Z4076,(R Z7708 u118 118),Z774⟩,⟨(R Z1385 u28 28),Z4936,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2084,Z5430,Z2084,Z2084⟩⟩,⟨⟨Z190,Z3326,(R Z7086 u94 94),Z190⟩,⟨Z1005,Z4312,Z1005,Z1005⟩,⟨(R Z1541 u62 62),Z5037,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2273 107),Z5565,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z357,Z3522,(R Z7309 u16 16),Z357⟩,⟨Z1114,Z4550,Z1114,Z1114⟩,⟨Z1742,(R Z5147 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z5733,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3733,(R Z7483 u118 118),(R u43 Z519 43)⟩,⟨(R u56 Z1217 56),Z4801,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1943,Z5261,Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z6719,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3080 124),Z6934,(R u1 Z40 1)⟩,⟨(R Z827 u78 78),(R Z4122 u78 78),Z7824,(R Z827 u78 78)⟩,⟨(R u92 Z1445 92),Z4959,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5453,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3388,(R Z7176 u16 16),(R u65 Z239 65)⟩,⟨Z1028,Z4378,Z1028,Z1028⟩,⟨Z1585,(R Z5068 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2314 109),Z5609,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z386,Z3566,(R (R Z7344 u16 16) u94 94),Z386⟩,⟨Z1159,Z4624,Z1159,Z1159⟩,⟨(R u43 Z1789 43),(R Z5178 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z5773,Z2522,Z2522⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3823,(R Z7534 u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1249 u120 120),Z4833,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1992 u118 118),Z5297,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2830,(R Z6766 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3143 109),Z6966,Z88⟩,⟨Z908,(R Z4164 u78 78),Z908,Z908⟩,⟨Z1471,Z4983,Z1471,Z1471⟩,⟨(R u43 Z2211 43),Z5487,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z292,Z3437,Z7212,Z292⟩,⟨Z1068,Z4430,Z1068,Z1068⟩,⟨Z1608,(R Z5092 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2336 45),Z5653,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z402,Z3632,Z7403,Z402⟩,⟨Z1179,Z4740,Z1179,Z1179⟩,⟨Z1858,Z5213,Z1858,Z1858⟩,⟨(R Z2574 u118 118),Z5831,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z613,Z3885,(R Z7597 u94 94),Z613⟩,⟨Z1304,Z4863,Z1304,Z1304⟩,⟨Z2035,Z5335,Z2035,Z2035⟩,⟨(R u56 Z2847 56),Z6798,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨Z147,Z3255,(R Z7007 u94 94),Z147⟩,⟨Z962,Z4214,Z962,Z962⟩,⟨Z1510,Z5007,Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z5526,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z326,Z3491,(R Z7262 u94 94),Z326⟩,⟨Z1098,Z4488,Z1098,Z1098⟩,⟨Z1625,(R Z5116 u78 78),Z1625,Z1625⟩,⟨Z2435,Z5692,Z2435,Z2435⟩⟩,⟨⟨Z475,Z3680,(R Z7430 u118 118),Z475⟩,⟨Z1195,(R Z4763 u78 78),Z1195,Z1195⟩,⟨Z1882,Z5238,Z1882,Z1882⟩,⟨(R u56 Z2647 56),Z6354,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z695 u16 16),Z4008,(R (R Z7656 u94 94) u118 118),(R Z695 u16 16)⟩,⟨(R u92 Z1336 92),(R Z4910 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u56 Z2057 56),Z5374,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),(R Z6850 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2968 u60 60) u62 62),Z6858,(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z4031,Z7664,(R Z747 u16 16)⟩,⟨(R u92 Z1347 92),(R Z4920 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u56 Z2063 56),Z5391,(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z162,Z3263,(R Z7031 u118 118),Z162⟩,⟨Z986,Z4230,Z986,Z986⟩,⟨(R Z1517 u94 94),Z5015,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),Z5534,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z336,Z3500,Z7284,Z336⟩,⟨Z1103,Z4510,Z1103,Z1103⟩,⟨(R u92 Z1656 92),(R Z5127 u78 78),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2482 u128 128),Z5709,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z484,Z3688,(R Z7455 u94 94),Z484⟩,⟨Z1201,Z4774,Z1201,Z1201⟩,⟨Z1887,Z5247,Z1887,Z1887⟩,⟨(R u124 Z2669 124),Z6474,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2992,Z6910,(R u65 Z28 65)⟩,⟨Z810,Z4083,(R (R Z7778 u94 94) u118 118),Z810⟩,⟨(R u92 Z1391 92),Z4941,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2097,Z5435,Z2097,Z2097⟩⟩,⟨⟨(R u1 Z195 1),Z3352,Z7099,(R u1 Z195 1)⟩,⟨(R u92 Z1017 92),Z4326,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1574,(R Z5057 u78 78),Z1574,Z1574⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5587,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z366,Z3545,(R Z7320 u16 16),Z366⟩,⟨Z1133,Z4560,Z1133,Z1133⟩,⟨Z1768,(R Z5152 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z5753,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3759,Z7504,(R u107 Z547 107)⟩,⟨Z1222,Z4812,Z1222,Z1222⟩,⟨Z1964,Z5269,Z1964,Z1964⟩,⟨(R Z2759 u62 62),Z6742,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u92 Z3094 92) 124),Z6941,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4136 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1450 92),Z4968,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2178,Z5463,Z2178,Z2178⟩⟩,⟨⟨Z262,Z3399,(R Z7183 u16 16),Z262⟩,⟨(R u92 Z1033 92),Z4384,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1590,(R Z5076 u78 78),Z1590,Z1590⟩,⟨(R u109 Z2323 109),Z5619,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z391,Z3578,(R (R Z7363 u16 16) u94 94),Z391⟩,⟨Z1164,Z4652,Z1164,Z1164⟩,⟨(R u107 Z1818 107),Z5195,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z5790,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z596,Z3848,(R Z7542 u118 118),Z596⟩,⟨Z1254,Z4844,Z1254,Z1254⟩,⟨Z2006,Z5315,Z2006,Z2006⟩,⟨(R Z2835 u120 120),Z6779,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128),Z6977,(R u1 Z104 1)⟩,⟨Z929,(R Z4186 u78 78),Z929,Z929⟩,⟨Z1484,Z4991,Z1484,Z1484⟩,⟨(R u43 Z2217 43),Z5502,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R Z298 u78 78),Z3455,Z7231,(R Z298 u78 78)⟩,⟨Z1077,Z4442,Z1077,Z1077⟩,⟨Z1614,(R Z5097 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z5663,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,Z7412,(R u65 Z434 65)⟩,⟨Z1184,(R Z4751 u78 78),Z1184,Z1184⟩,⟨Z1866,Z5221,Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6006,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u45 Z634 45),(R Z3979 u78 78),(R Z7608 u118 118),(R u45 Z634 45)⟩,⟨Z1313,Z4878,Z1313,Z1313⟩,⟨Z2046,Z5343,Z2046,Z2046⟩,⟨(R u56 Z2852 56),(R Z6809 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R u124 Z2973 124) 126),Z6871,(R u1 Z12 1)⟩,⟨Z752,(R Z4050 u78 78),Z7679,Z752⟩,⟨(R Z1358 u94 94),Z4926,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u56 Z2068 56),Z5418,(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z176,(R u64 (R u56 Z3284 56) 64),Z7045,Z176⟩,⟨Z992,Z4254,Z992,Z992⟩,⟨Z1524,Z5023,Z1524,Z1524⟩,⟨(R u43 Z2247 43),Z5543,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z349,Z3506,(R Z7296 u16 16),Z349⟩,⟨Z1107,Z4520,Z1107,Z1107⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5137 u78 78),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2486 u128 128),Z5716,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z3712,(R Z7459 u94 94),(R Z506 u78 78)⟩,⟨Z1209,Z4784,Z1209,Z1209⟩,⟨(R u45 Z1905 45),Z5251,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),(R (R Z6585 u94 94) u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R u107 Z3031 107) 124),(R Z6917 u16 16),(R u65 Z32 65)⟩,⟨Z820,Z4096,(R (R Z7787 u94 94) u118 118),Z820⟩,⟨(R u92 Z1395 92),Z4952,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2101 u120 120),Z5442,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3372,(R Z7137 u94 94),(R u65 Z221 65)⟩,⟨Z1021,Z4348,Z1021,Z1021⟩,⟨Z1578,(R Z5061 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z5593,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3553,(R Z7327 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1146 u94 94) u118 118),Z4570,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1775,(R Z5165 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z5760,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3765,Z7509,(R u107 Z556 107)⟩,⟨Z1232,Z4816,Z1232,Z1232⟩,⟨Z1969,Z5276,Z1969,Z1969⟩,⟨(R u56 Z2795 56),Z6753,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z3121 45),(R Z6950 u94 94),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4146 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z4973,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨Z2199,Z5467,Z2199,Z2199⟩⟩,⟨⟨Z268,Z3415,Z7191,Z268⟩,⟨Z1044,Z4402,Z1044,Z1044⟩,⟨Z1600,(R Z5080 u78 78),Z1600,Z1600⟩,⟨(R u109 Z2327 109),Z5631,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z395,Z3601,(R Z7383 u16 16),Z395⟩,⟨Z1170,Z4692,Z1170,Z1170⟩,⟨(R u107 Z1830 107),Z5203,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z5802,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u92 Z603 92),Z3868,Z7558,(R u92 Z603 92)⟩,⟨Z1267,Z4853,Z1267,Z1267⟩,⟨Z2020,Z5319,Z2020,Z2020⟩,⟨Z2839,Z6785,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6987,(R u65 Z118 65)⟩,⟨Z933,Z4195,Z933,Z933⟩,⟨Z1490,Z4996,Z1490,Z1490⟩,⟨(R u43 Z2225 43),Z5512,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z309,Z3462,Z7235,Z309⟩,⟨Z1090,Z4452,Z1090,Z1090⟩,⟨Z1618,(R Z5104 u78 78),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5667,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z455,Z3654,Z7418,Z455⟩,⟨Z1188,(R Z4755 u78 78),Z1188,Z1188⟩,⟨Z1874,Z5228,Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z6186,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3984,(R Z7627 u118 118),(R u109 Z663 109)⟩,⟨Z1317,Z4897,Z1317,Z1317⟩,⟨Z2050,Z5358,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6820 u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u124 Z2984 124) 126),(R Z6878 u118 118),(R u65 Z20 65)⟩,⟨Z758,Z4064,(R Z7698 u94 94),Z758⟩,⟨(R Z1381 u28 28),Z4930,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2079,Z5424,Z2079,Z2079⟩⟩,⟨⟨Z187,Z3321,(R Z7057 u16 16),Z187⟩,⟨Z999,Z4276,Z999,Z999⟩,⟨Z1531,Z5031,Z1531,Z1531⟩,⟨(R u107 Z2270 107),Z5550,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z353,Z3517,(R (R Z7303 u16 16) u118 118),Z353⟩,⟨Z1111,Z4534,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5141 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z5727,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3718,(R Z7475 u118 118),(R Z510 u78 78)⟩,⟨(R u56 Z1214 56),Z4798,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1930 109),Z5258,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R Z6715 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3042 107),(R (R Z6923 u16 16) u94 94),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4103,(R Z7808 u118 118),(R Z824 u78 78)⟩,⟨(R u92 Z1441 92),Z4956,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5447,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3382,(R Z7173 u16 16),(R u65 Z231 65)⟩,⟨Z1025,Z4368,Z1025,Z1025⟩,⟨Z1582,(R Z5065 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z5603,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z382,Z3560,(R Z7337 u16 16),Z382⟩,⟨Z1154,Z4598,Z1154,Z1154⟩,⟨Z1781,(R Z5172 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z5767,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z565,Z3800,Z7517,Z565⟩,⟨Z1239,Z4825,Z1239,Z1239⟩,⟨Z1987,Z5287,Z1987,Z1987⟩,⟨Z2827,Z6758,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 (R u109 Z3137 109) 126),(R Z6962 u94 94),(R u65 Z69 65)⟩,⟨Z905,(R Z4156 u78 78),Z905,Z905⟩,⟨Z1466,Z4980,Z1466,Z1466⟩,⟨Z2204,Z5476,Z2204,Z2204⟩⟩,⟨⟨Z273,Z3433,Z7203,Z273⟩,⟨Z1064,Z4424,Z1064,Z1064⟩,⟨Z1605,(R Z5089 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2331 45),Z5638,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z399,Z3616,Z7398,Z399⟩,⟨Z1176,Z4736,Z1176,Z1176⟩,⟨Z1850,Z5210,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z5818,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z609,Z3882,(R Z7574 u118 118),Z609⟩,⟨Z1292,Z4860,Z1292,Z1292⟩,⟨Z2028,Z5328,Z2028,Z2028⟩,⟨(R u56 Z2844 56),Z6793,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3220 64),(R Z7004 u94 94),(R u65 Z130 65)⟩,⟨Z958,Z4204,Z958,Z958⟩,⟨Z1506,Z5003,Z1506,Z1506⟩,⟨(R u107 Z2232 107),Z5516,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z320,Z3467,(R Z7257 u94 94),Z320⟩,⟨Z1095,Z4472,Z1095,Z1095⟩,⟨Z1622,(R Z5110 u78 78),Z1622,Z1622⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5681,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z466,Z3671,Z7426,Z466⟩,⟨Z1192,(R Z4759 u78 78),Z1192,Z1192⟩,⟨Z1879,Z5235,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6302,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4002,(R Z7653 u94 94),(R Z692 u16 16)⟩,⟨Z1327,(R Z4907 u78 78),Z1327,Z1327⟩,⟨Z2054,Z5368,Z2054,Z2054⟩,⟨(R u49 Z2902 49),Z6826,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z2988 124),Z6905,(R u65 Z24 65)⟩,⟨Z775,Z4078,(R Z7771 u94 94),Z775⟩,⟨(R u92 Z1387 92),Z4937,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2086,Z5431,Z2086,Z2086⟩⟩,⟨⟨Z191,Z3327,Z7087,Z191⟩,⟨Z1008,Z4318,Z1008,Z1008⟩,⟨(R Z1544 u62 62),Z5041,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5571,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z359,Z3524,(R (R Z7311 u16 16) u94 94),Z359⟩,⟨Z1115,Z4552,Z1115,Z1115⟩,⟨Z1743,(R Z5148 u78 78),Z1743,Z1743⟩,⟨(R u113 Z2506 113),Z5737,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3735,(R Z7492 u94 94),(R u43 Z521 43)⟩,⟨Z1218,Z4802,Z1218,Z1218⟩,⟨Z1950,Z5262,Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z6722 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 (R u92 Z3082 92) 124),Z6935,(R u1 Z41 1)⟩,⟨(R Z829 u78 78),(R Z4124 u78 78),(R Z7827 u118 118),(R Z829 u78 78)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4960,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2155,Z5454,Z2155,Z2155⟩⟩,⟨⟨Z247,Z3392,(R Z7177 u16 16),Z247⟩,⟨(R u92 Z1029 92),Z4379,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1586,(R Z5072 u78 78),Z1586,Z1586⟩,⟨(R u109 Z2315 109),Z5610,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z387,Z3569,(R Z7345 u16 16),Z387⟩,⟨Z1160,Z4626,Z1160,Z1160⟩,⟨(R u43 Z1792 43),(R Z5182 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),Z5774,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z589 u28 28),Z3830,(R (R Z7535 u94 94) u118 118),(R Z589 u28 28)⟩,⟨(R Z1250 u120 120),Z4837,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z1993 u118 118),Z5298,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2831,(R Z6767 u16 16),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3147 109),(R Z6967 u118 118),(R u1 Z89 1)⟩,⟨Z920,(R Z4166 u78 78),Z920,Z920⟩,⟨Z1474,Z4984,Z1474,Z1474⟩,⟨(R u43 Z2212 43),Z5488,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3439,(R Z7218 u94 94),(R Z294 u78 78)⟩,⟨Z1070,Z4432,Z1070,Z1070⟩,⟨Z1610,(R Z5093 u78 78),Z1610,Z1610⟩,⟨(R u45 Z2338 45),Z5655,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z405,Z3633,Z7405,Z405⟩,⟨Z1180,Z4741,Z1180,Z1180⟩,⟨Z1859,Z5214,Z1859,Z1859⟩,⟨Z2575,Z5838,Z2575,Z2575⟩⟩,⟨⟨Z618,Z3886,(R Z7599 u94 94),Z618⟩,⟨Z1305,Z4867,Z1305,Z1305⟩,⟨Z2038,Z5339,Z2038,Z2038⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6800,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨Z158,(R Z3258 u128 128),Z7010,Z158⟩,⟨Z980,Z4216,Z980,Z980⟩,⟨(R Z1513 u94 94),Z5011,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),Z5527,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z328,Z3493,(R Z7263 u94 94),Z328⟩,⟨Z1099,Z4490,Z1099,Z1099⟩,⟨Z1627,(R Z5117 u78 78),Z1627,Z1627⟩,⟨(R u64 Z2452 64),Z5693,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z477,Z3682,(R Z7435 u94 94),Z477⟩,⟨Z1196,(R Z4767 u78 78),Z1196,Z1196⟩,⟨Z1883,Z5239,Z1883,Z1883⟩,⟨(R Z2652 u60 60),(R Z6366 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z696,Z4010,(R Z7657 u94 94),Z696⟩,⟨(R u92 Z1337 92),(R Z4911 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u56 Z2059 56),Z5376,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2937 113),(R Z6851 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2970 u60 60),Z6863,(R u1 Z5 1)⟩,⟨(R Z748 u16 16),Z4032,(R Z7669 u118 118),(R Z748 u16 16)⟩,⟨(R u92 Z1348 92),Z4922,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2064,Z5403,Z2064,Z2064⟩⟩,⟨⟨Z163,(R u64 (R u56 Z3272 56) 64),(R Z7032 u118 118),Z163⟩,⟨Z988,Z4232,Z988,Z988⟩,⟨Z1520,Z5016,Z1520,Z1520⟩,⟨(R u43 Z2243 43),Z5536,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z346,Z3501,(R Z7287 u118 118),Z346⟩,⟨Z1104,Z4512,Z1104,Z1104⟩,⟨(R u92 Z1657 92),(R Z5128 u78 78),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2483,Z5710,Z2483,Z2483⟩⟩,⟨⟨Z489,Z3707,(R Z7456 u94 94),Z489⟩,⟨(R u56 Z1205 56),Z4778,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1888,Z5248,Z1888,Z1888⟩,⟨(R u124 Z2674 124),(R Z6498 u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2999,Z6911,(R u65 Z29 65)⟩,⟨Z811,Z4084,(R Z7782 u94 94),Z811⟩,⟨(R u92 Z1392 92),Z4942,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2098 u120 120),Z5436,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3353,Z7104,(R u1 Z200 1)⟩,⟨Z1018,Z4328,Z1018,Z1018⟩,⟨Z1575,(R Z5058 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2297 45),Z5588,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z369,Z3546,(R Z7321 u16 16),Z369⟩,⟨(R Z1142 u94 94),Z4564,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1769,(R Z5156 u78 78),Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z5754,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3760,Z7505,(R u107 Z548 107)⟩,⟨Z1228,Z4813,Z1228,Z1228⟩,⟨Z1965,Z5270,Z1965,Z1965⟩,⟨Z2787,(R Z6748 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 (R u92 Z3098 92) 124),(R Z6942 u118 118),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4138 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4969,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2180,Z5464,Z2180,Z2180⟩⟩,⟨⟨Z263,Z3401,(R (R Z7184 u16 16) u118 118),Z263⟩,⟨Z1034,Z4388,Z1034,Z1034⟩,⟨Z1591,(R Z5077 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z5624,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z392,Z3589,(R (R Z7365 u16 16) u94 94),Z392⟩,⟨Z1165,Z4656,Z1165,Z1165⟩,⟨(R u107 Z1819 107),Z5196,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z5791,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u92 Z597 92),Z3854,Z7554,(R u92 Z597 92)⟩,⟨Z1255,Z4848,Z1255,Z1255⟩,⟨Z2015,Z5316,Z2015,Z2015⟩,⟨(R Z2836 u120 120),Z6780,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z6978 u118 118),(R u65 Z115 65)⟩,⟨Z930,(R Z4188 u78 78),Z930,Z930⟩,⟨Z1487,Z4992,Z1487,Z1487⟩,⟨(R u43 Z2222 43),Z5509,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R Z299 u78 78),Z3456,Z7232,(R Z299 u78 78)⟩,⟨Z1082,Z4444,Z1082,Z1082⟩,⟨Z1615,(R Z5101 u78 78),Z1615,Z1615⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5664,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z3645,(R Z7414 u94 94),(R u65 Z437 65)⟩,⟨Z1185,(R Z4752 u78 78),Z1185,Z1185⟩,⟨Z1869,Z5222,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6008,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z3980 u78 78),Z7609,(R u109 Z657 109)⟩,⟨Z1314,Z4882,Z1314,Z1314⟩,⟨Z2047,Z5347,Z2047,Z2047⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6812,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z2976 124),Z6872,(R u1 Z16 1)⟩,⟨Z753,(R Z4052 u78 78),(R Z7682 u118 118),Z753⟩,⟨Z1360,Z4927,Z1360,Z1360⟩,⟨(R u56 Z2069 56),Z5421,(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z178,Z3317,(R Z7054 u16 16),Z178⟩,⟨Z993,Z4270,Z993,Z993⟩,⟨Z1525,Z5028,Z1525,Z1525⟩,⟨(R u43 Z2249 43),Z5544,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z350,Z3510,(R (R Z7298 u16 16) u94 94),Z350⟩,⟨Z1108,Z4524,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5138 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z5719,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3713,Z7463,(R Z507 u78 78)⟩,⟨(R u56 Z1210 56),Z4788,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1913,Z5252,Z1913,Z1913⟩,⟨(R u49 Z2688 49),(R (R Z6586 u94 94) u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R u107 Z3033 107) 124),(R Z6918 u16 16),(R u65 Z34 65)⟩,⟨Z821,Z4098,(R Z7788 u94 94),Z821⟩,⟨Z1403,Z4953,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5444,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3373,(R Z7140 u94 94),(R u65 Z225 65)⟩,⟨Z1022,Z4350,Z1022,Z1022⟩,⟨Z1579,(R Z5062 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2308 45),Z5597,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3555,(R (R Z7328 u16 16) u118 118),(R Z379 u16 16)⟩,⟨(R (R Z1147 u94 94) u118 118),Z4572,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1778,(R Z5166 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z5761,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3769,Z7510,(R u107 Z557 107)⟩,⟨Z1233,Z4819,Z1233,Z1233⟩,⟨Z1973,Z5279,Z1973,Z1973⟩,⟨(R u56 Z2796 56),(R Z6755 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3124 45),Z6951,(R u65 Z66 65)⟩,⟨Z883,(R Z4148 u78 78),Z883,Z883⟩,⟨(R u124 (R u92 Z1458 92) 124),Z4974,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2201,Z5468,Z2201,Z2201⟩⟩,⟨⟨Z269,Z3417,(R Z7193 u94 94),Z269⟩,⟨Z1056,Z4404,Z1056,Z1056⟩,⟨Z1601,(R Z5083 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2328 109),Z5632,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z396,Z3613,(R (R Z7384 u16 16) u118 118),Z396⟩,⟨Z1172,Z4706,Z1172,Z1172⟩,⟨Z1833,Z5207,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z5806,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3875,(R Z7569 u94 94),(R u92 Z605 92)⟩,⟨Z1276,Z4854,Z1276,Z1276⟩,⟨Z2021,Z5321,Z2021,Z2021⟩,⟨(R u56 Z2841 56),Z6787,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3211,(R Z7001 u94 94),(R u65 Z126 65)⟩,⟨Z934,Z4196,Z934,Z934⟩,⟨Z1492,Z4997,Z1492,Z1492⟩,⟨(R u107 Z2228 107),Z5513,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z310,Z3463,(R Z7239 u94 94),Z310⟩,⟨Z1091,Z4466,Z1091,Z1091⟩,⟨Z1619,(R Z5105 u78 78),Z1619,Z1619⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5671,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z459,Z3656,(R Z7419 u118 118),Z459⟩,⟨Z1189,(R Z4756 u78 78),Z1189,Z1189⟩,⟨Z1875,Z5229,Z1875,Z1875⟩,⟨(R u113 Z2612 113),Z6187,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z665 u78 78),Z3998,(R Z7634 u94 94),(R Z665 u78 78)⟩,⟨Z1324,(R Z4904 u78 78),Z1324,Z1324⟩,⟨Z2051,Z5362,Z2051,Z2051⟩,⟨(R u56 Z2859 56),Z6821,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u124 Z2985 124) 126),(R Z6885 u16 16),(R u65 Z21 65)⟩,⟨Z772,Z4070,(R (R Z7701 u94 94) u118 118),Z772⟩,⟨(R Z1382 u28 28),Z4931,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2080,Z5425,Z2080,Z2080⟩⟩,⟨⟨Z188,Z3322,(R Z7065 u16 16),Z188⟩,⟨Z1001,Z4296,Z1001,Z1001⟩,⟨Z1533,Z5035,Z1533,Z1533⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5558,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z354,Z3519,(R Z7305 u16 16),Z354⟩,⟨Z1112,Z4536,Z1112,Z1112⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5142 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),Z5731,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3719,(R Z7479 u118 118),(R Z511 u78 78)⟩,⟨Z1215,Z4799,Z1215,Z1215⟩,⟨(R u109 Z1931 109),Z5259,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),Z6716,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3044 107),(R (R Z6928 u16 16) u118 118),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4104,Z7809,(R Z825 u78 78)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z4957,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5448,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3384,(R Z7174 u16 16),(R u65 Z232 65)⟩,⟨(R u92 Z1026 92),Z4370,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1583,(R Z5066 u78 78),Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z5607,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z383,Z3563,(R (R Z7339 u16 16) u118 118),Z383⟩,⟨Z1155,Z4604,Z1155,Z1155⟩,⟨Z1782,(R Z5173 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z5768,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3810,(R Z7518 u118 118),(R (R Z586 u16 16) u28 28)⟩,⟨Z1241,Z4828,Z1241,Z1241⟩,⟨(R Z1990 u118 118),Z5291,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2828,Z6759,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R u109 Z3139 109) 126),Z6963,(R u65 Z70 65)⟩,⟨Z906,(R Z4158 u78 78),Z906,Z906⟩,⟨Z1467,Z4981,Z1467,Z1467⟩,⟨Z2205,Z5480,Z2205,Z2205⟩⟩,⟨⟨Z283,Z3434,Z7204,Z283⟩,⟨Z1065,Z4426,Z1065,Z1065⟩,⟨Z1606,(R Z5090 u78 78),Z1606,Z1606⟩,⟨(R u45 Z2333 45),Z5642,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z400,Z3618,Z7399,Z400⟩,⟨Z1177,Z4737,Z1177,Z1177⟩,⟨Z1853,Z5211,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z5823,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u92 Z610 92),Z3883,(R Z7579 u94 94),(R u92 Z610 92)⟩,⟨Z1301,Z4861,Z1301,Z1301⟩,⟨Z2029,Z5329,Z2029,Z2029⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6794,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3237,(R (R Z7005 u94 94) u118 118),Z141⟩,⟨Z959,Z4210,Z959,Z959⟩,⟨Z1507,Z5004,Z1507,Z1507⟩,⟨(R u107 Z2233 107),Z5520,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z321,Z3488,(R Z7260 u94 94),Z321⟩,⟨Z1096,Z4474,Z1096,Z1096⟩,⟨Z1623,(R Z5114 u78 78),Z1623,Z1623⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5686,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z471,Z3672,Z7428,Z471⟩,⟨Z1193,(R Z4761 u78 78),Z1193,Z1193⟩,⟨Z1880,Z5236,Z1880,Z1880⟩,⟨Z2626,Z6306,Z2626,Z2626⟩⟩,⟨⟨(R Z693 u16 16),Z4003,(R Z7654 u94 94),(R Z693 u16 16)⟩,⟨(R Z1330 u28 28),(R Z4908 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u56 Z2055 56),Z5372,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2921 113),(R Z6830 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2989 126),Z6906,(R u65 Z25 65)⟩,⟨Z776,Z4080,(R (R Z7772 u94 94) u118 118),Z776⟩,⟨(R u92 Z1388 92),Z4938,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2088,Z5432,Z2088,Z2088⟩⟩,⟨⟨Z192,Z3337,Z7092,Z192⟩,⟨(R Z1011 u28 28),Z4320,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1545 u62 62),Z5042,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u107 Z2275 107),Z5572,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z360,Z3536,(R Z7312 u16 16),Z360⟩,⟨Z1122,Z4554,Z1122,Z1122⟩,⟨Z1754,(R Z5149 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z5738,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3741,Z7496,(R u43 Z522 43)⟩,⟨(R u56 Z1219 56),Z4803,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1956,Z5263,Z1956,Z1956⟩,⟨(R Z2731 u118 118),Z6725,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R u92 Z3087 92) 124),(R Z6937 u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4128 u78 78),(R Z7828 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1447 92),Z4961,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2175,Z5455,Z2175,Z2175⟩⟩,⟨⟨Z249,Z3393,(R (R Z7179 u16 16) u94 94),Z249⟩,⟨(R u92 Z1030 92),Z4380,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1587,(R Z5073 u78 78),Z1587,Z1587⟩,⟨(R u109 Z2316 109),Z5611,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z388,Z3572,(R Z7347 u16 16),Z388⟩,⟨Z1161,Z4628,Z1161,Z1161⟩,⟨(R u43 Z1793 43),(R Z5186 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2524 49),Z5778,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3842,(R Z7536 u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1251 u120 120),Z4838,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1994 u118 118),Z5302,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2832,(R Z6768 u16 16),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3150 109),Z6968,(R u1 Z91 1)⟩,⟨Z921,(R Z4168 u78 78),Z921,Z921⟩,⟨Z1475,Z4985,Z1475,Z1475⟩,⟨(R u43 Z2213 43),Z5493,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3451,Z7227,(R Z295 u78 78)⟩,⟨Z1071,Z4434,Z1071,Z1071⟩,⟨Z1611,(R Z5094 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2356 109),Z5657,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z406,Z3635,Z7406,Z406⟩,⟨Z1181,Z4745,Z1181,Z1181⟩,⟨Z1862,Z5215,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z5842,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u45 Z622 45),Z3975,(R Z7600 u94 94),(R u45 Z622 45)⟩,⟨Z1306,Z4868,Z1306,Z1306⟩,⟨Z2041,Z5340,Z2041,Z2041⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6801,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨Z159,(R Z3260 u128 128),(R Z7018 u118 118),Z159⟩,⟨Z983,Z4220,Z983,Z983⟩,⟨(R Z1514 u94 94),Z5012,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z5531,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z331,Z3495,Z7275,Z331⟩,⟨Z1100,Z4492,Z1100,Z1100⟩,⟨(R u64 Z1629 64),(R Z5119 u78 78),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2457 u16 16),Z5697,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z478,Z3683,Z7436,Z478⟩,⟨Z1197,Z4769,Z1197,Z1197⟩,⟨Z1884,Z5241,Z1884,Z1884⟩,⟨(R u124 Z2662 124),Z6374,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z697 u16 16),Z4011,(R Z7658 u94 94),(R Z697 u16 16)⟩,⟨Z1341,(R Z4912 u78 78),Z1341,Z1341⟩,⟨Z2060,Z5377,Z2060,Z2060⟩,⟨Z2942,(R (R Z6852 u94 94) u118 118),Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2971 u62 62),Z6869,(R u1 Z7 1)⟩,⟨(R Z749 u16 16),Z4047,(R Z7674 u118 118),(R Z749 u16 16)⟩,⟨(R u92 Z1349 92),Z4924,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u56 Z2065 56),Z5407,(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z164,(R u64 (R u56 Z3273 56) 64),(R Z7037 u16 16),Z164⟩,⟨Z989,Z4236,Z989,Z989⟩,⟨Z1521,Z5020,Z1521,Z1521⟩,⟨(R u43 Z2244 43),Z5537,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z347,Z3503,(R Z7294 u16 16),Z347⟩,⟨Z1105,Z4514,Z1105,Z1105⟩,⟨Z1659,(R Z5132 u78 78),Z1659,Z1659⟩,⟨(R Z2484 u128 128),Z5711,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z500,Z3708,(R (R Z7457 u94 94) u118 118),Z500⟩,⟨Z1207,Z4779,Z1207,Z1207⟩,⟨Z1889,Z5249,Z1889,Z1889⟩,⟨(R Z2677 u120 120),(R Z6582 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3018 43),Z6912,(R u65 Z30 65)⟩,⟨Z812,Z4088,(R (R Z7783 u94 94) u118 118),Z812⟩,⟨(R u92 Z1393 92),Z4947,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2099 u120 120),Z5437,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3357,Z7110,(R u1 Z201 1)⟩,⟨Z1019,Z4330,Z1019,Z1019⟩,⟨Z1576,(R Z5059 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z5590,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z372,Z3547,(R (R Z7323 u16 16) u94 94),Z372⟩,⟨(R (R Z1143 u94 94) u118 118),Z4566,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1771,(R Z5159 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z5755,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3761,Z7506,(R u107 Z551 107)⟩,⟨Z1229,Z4814,Z1229,Z1229⟩,⟨Z1966,Z5271,Z1966,Z1966⟩,⟨(R u56 Z2789 56),Z6749,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u124 Z3099 124) u128 128),Z6943,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4142 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z4970,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨Z2195,Z5465,Z2195,Z2195⟩⟩,⟨⟨Z265,Z3403,(R Z7185 u16 16),Z265⟩,⟨(R u92 Z1035 92),Z4392,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1592,(R Z5078 u78 78),Z1592,Z1592⟩,⟨(R u109 Z2325 109),Z5626,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z393,Z3591,(R (R (R Z7366 u16 16) u94 94) u118 118),Z393⟩,⟨Z1166,Z4672,Z1166,Z1166⟩,⟨(R u107 Z1827 107),Z5197,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z5796,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u92 Z599 92),Z3861,Z7555,(R u92 Z599 92)⟩,⟨Z1260,Z4849,Z1260,Z1260⟩,⟨Z2017,Z5317,Z2017,Z2017⟩,⟨(R Z2837 u120 120),Z6781,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128),Z6980,(R u65 Z116 65)⟩,⟨Z931,Z4193,Z931,Z931⟩,⟨Z1488,Z4993,Z1488,Z1488⟩,⟨(R u43 Z2223 43),Z5510,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z300,Z3458,Z7233,Z300⟩,⟨Z1083,Z4448,Z1083,Z1083⟩,⟨Z1616,(R Z5102 u78 78),Z1616,Z1616⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5665,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3652,Z7415,(R u65 Z440 65)⟩,⟨Z1186,(R Z4753 u78 78),Z1186,Z1186⟩,⟨Z1870,Z5225,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6102,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3982,(R Z7619 u118 118),(R u109 Z659 109)⟩,⟨Z1315,Z4889,Z1315,Z1315⟩,⟨Z2048,Z5351,Z2048,Z2048⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6813,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z2979 126),(R Z6874 u118 118),(R u1 Z18 1)⟩,⟨Z755,Z4056,(R Z7683 u118 118),Z755⟩,⟨Z1371,Z4928,Z1371,Z1371⟩,⟨Z2076,Z5422,Z2076,Z2076⟩⟩,⟨⟨Z185,Z3318,(R Z7055 u16 16),Z185⟩,⟨Z995,Z4272,Z995,Z995⟩,⟨Z1527,Z5029,Z1527,Z1527⟩,⟨(R u43 Z2251 43),Z5545,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z351,Z3512,(R Z7299 u16 16),Z351⟩,⟨Z1109,Z4528,Z1109,Z1109⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5139 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),Z5724,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3715,(R Z7464 u118 118),(R Z508 u78 78)⟩,⟨(R u56 Z1211 56),Z4789,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1918 109),Z5253,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R (R Z6588 u94 94) u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R u107 Z3035 107) 124),(R Z6919 u16 16),Z35⟩,⟨Z822,Z4100,(R (R Z7791 u94 94) u118 118),Z822⟩,⟨Z1412,Z4954,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5445,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3375,(R (R Z7141 u94 94) u118 118),(R u65 Z226 65)⟩,⟨(R u92 Z1023 92),Z4352,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1580,(R Z5063 u78 78),Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z5598,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z380,Z3557,(R Z7330 u16 16),Z380⟩,⟨Z1148,Z4586,Z1148,Z1148⟩,⟨Z1779,(R Z5167 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z5762,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3773,(R Z7513 u94 94),(R u107 Z558 107)⟩,⟨Z1235,Z4820,Z1235,Z1235⟩,⟨Z1976,Z5284,Z1976,Z1976⟩,⟨(R u56 Z2797 56),Z6756,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z3125 45),Z6959,(R u65 Z67 65)⟩,⟨Z894,(R Z4150 u78 78),Z894,Z894⟩,⟨(R u124 (R u92 Z1459 92) 124),Z4978,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2202,Z5472,Z2202,Z2202⟩⟩,⟨⟨Z270,Z3418,Z7194,Z270⟩,⟨Z1057,Z4418,Z1057,Z1057⟩,⟨Z1602,(R Z5087 u78 78),Z1602,Z1602⟩,⟨Z2329,Z5633,Z2329,Z2329⟩⟩,⟨⟨Z397,Z3614,(R Z7385 u16 16),Z397⟩,⟨Z1173,Z4708,Z1173,Z1173⟩,⟨Z1837,Z5208,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z5810,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u92 Z607 92),Z3880,Z7570,(R u92 Z607 92)⟩,⟨Z1279,Z4858,Z1279,Z1279⟩,⟨Z2022,Z5322,Z2022,Z2022⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6788,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3215 64),(R Z7002 u94 94),(R u65 Z127 65)⟩,⟨Z941,Z4200,Z941,Z941⟩,⟨Z1503,Z5001,Z1503,Z1503⟩,⟨(R u107 Z2229 107),Z5514,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z315,Z3464,Z7240,Z315⟩,⟨Z1093,Z4468,Z1093,Z1093⟩,⟨Z1620,(R Z5108 u78 78),Z1620,Z1620⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5675,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z462,Z3660,Z7420,Z462⟩,⟨Z1190,(R Z4757 u78 78),Z1190,Z1190⟩,⟨Z1876,Z5230,Z1876,Z1876⟩,⟨(R u113 Z2613 113),Z6190,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z688,Z3999,Z7637,Z688⟩,⟨Z1325,(R Z4905 u78 78),Z1325,Z1325⟩,⟨(R u56 Z2052 56),Z5363,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6823,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2986 124),(R Z6901 u16 16),(R u65 Z22 65)⟩,⟨Z773,Z4072,(R Z7703 u94 94),Z773⟩,⟨(R Z1383 u28 28),Z4932,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2082,Z5426,Z2082,Z2082⟩⟩,⟨⟨Z189,Z3325,Z7083,Z189⟩,⟨Z1002,Z4310,Z1002,Z1002⟩,⟨Z1536,Z5036,Z1536,Z1536⟩,⟨(R u107 Z2272 107),Z5560,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z356,Z3521,(R Z7308 u16 16),Z356⟩,⟨Z1113,Z4549,Z1113,Z1113⟩,⟨Z1731,(R Z5143 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2503 49),Z5732,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z512,Z3724,Z7480,Z512⟩,⟨(R u56 Z1216 56),Z4800,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1939,Z5260,Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6718,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3045 107),Z6933,(R u1 Z39 1)⟩,⟨(R Z826 u78 78),Z4120,(R Z7812 u118 118),(R Z826 u78 78)⟩,⟨(R u92 Z1444 92),Z4958,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5449,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3385,(R Z7175 u16 16),(R u65 Z233 65)⟩,⟨Z1027,Z4372,Z1027,Z1027⟩,⟨Z1584,(R Z5067 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z5608,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z385,Z3564,(R Z7340 u16 16),Z385⟩,⟨Z1158,Z4620,Z1158,Z1158⟩,⟨Z1784,(R Z5177 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z5769,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3813,(R Z7531 u94 94),(R Z587 u16 16)⟩,⟨Z1248,Z4832,Z1248,Z1248⟩,⟨Z1991,Z5292,Z1991,Z1991⟩,⟨Z2829,Z6761,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R u109 Z3141 109) 126),Z6965,(R u65 Z71 65)⟩,⟨Z907,(R Z4160 u78 78),Z907,Z907⟩,⟨Z1468,Z4982,Z1468,Z1468⟩,⟨Z2206,Z5482,Z2206,Z2206⟩⟩,⟨⟨Z289,Z3436,Z7209,Z289⟩,⟨Z1067,Z4428,Z1067,Z1067⟩,⟨Z1607,(R Z5091 u78 78),Z1607,Z1607⟩,⟨(R u45 Z2334 45),Z5646,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z401,Z3620,(R Z7402 u94 94),Z401⟩,⟨Z1178,Z4738,Z1178,Z1178⟩,⟨Z1856,Z5212,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z5827,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u92 Z611 92),Z3884,(R Z7584 u118 118),(R u92 Z611 92)⟩,⟨Z1302,Z4862,Z1302,Z1302⟩,⟨Z2032,Z5330,Z2032,Z2032⟩,⟨(R u56 Z2846 56),(R Z6797 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨Z146,Z3250,(R Z7006 u94 94),Z146⟩,⟨Z960,Z4212,Z960,Z960⟩,⟨Z1509,Z5006,Z1509,Z1509⟩,⟨(R u107 Z2234 107),Z5522,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z323,Z3489,(R (R Z7261 u94 94) u118 118),Z323⟩,⟨Z1097,Z4476,Z1097,Z1097⟩,⟨Z1624,(R Z5115 u78 78),Z1624,Z1624⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5688,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z472,Z3675,Z7429,Z472⟩,⟨Z1194,(R Z4762 u78 78),Z1194,Z1194⟩,⟨Z1881,Z5237,Z1881,Z1881⟩,⟨Z2628,(R Z6314 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z694 u16 16),Z4006,(R Z7655 u94 94),(R Z694 u16 16)⟩,⟨(R u92 Z1335 92),(R Z4909 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2056,Z5373,Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z6833,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z2990 126),(R Z6908 u94 94),(R u65 Z26 65)⟩,⟨Z808,Z4081,(R Z7773 u94 94),Z808⟩,⟨(R u92 Z1389 92),Z4939,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2090,Z5433,Z2090,Z2090⟩⟩,⟨⟨Z193,Z3339,Z7095,Z193⟩,⟨(R Z1015 u28 28),Z4322,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1572,Z5046,Z1572,Z1572⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5576,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z363,Z3542,(R Z7314 u16 16),Z363⟩,⟨Z1124,Z4556,Z1124,Z1124⟩,⟨Z1755,(R Z5150 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z5742,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3756,Z7501,(R u43 Z531 43)⟩,⟨(R u56 Z1220 56),Z4806,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1959,Z5267,Z1959,Z1959⟩,⟨(R u56 Z2746 56),(R Z6732 u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3092 124),Z6938,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4130 u78 78),(R Z7843 u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 (R u92 Z1448 92) 124),Z4965,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨Z2176,Z5458,Z2176,Z2176⟩⟩,⟨⟨Z258,Z3394,(R Z7180 u16 16),Z258⟩,⟨Z1031,Z4382,Z1031,Z1031⟩,⟨Z1588,(R Z5074 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z5612,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z389,Z3574,(R Z7351 u16 16),Z389⟩,⟨Z1162,Z4632,Z1162,Z1162⟩,⟨Z1807,Z5193,Z1807,Z1807⟩,⟨(R u49 Z2525 49),Z5782,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3845,Z7539,(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1252 u120 120),Z4839,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1995 u118 118),Z5306,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2833,(R (R Z6770 u16 16) u94 94),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 Z3151 109),(R Z6973 u94 94),(R u1 Z92 1)⟩,⟨Z922,(R Z4170 u78 78),Z922,Z922⟩,⟨Z1477,Z4986,Z1477,Z1477⟩,⟨(R u43 Z2214 43),Z5494,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z296,Z3452,(R Z7229 u94 94),Z296⟩,⟨Z1072,Z4438,Z1072,Z1072⟩,⟨Z1612,(R Z5095 u78 78),Z1612,Z1612⟩,⟨(R u109 Z2357 109),Z5658,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3637,Z7408,(R u1 Z414 1)⟩,⟨Z1182,Z4746,Z1182,Z1182⟩,⟨Z1863,Z5216,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z5846,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u45 Z625 45),Z3976,(R (R Z7601 u94 94) u118 118),(R u45 Z625 45)⟩,⟨Z1307,Z4875,Z1307,Z1307⟩,⟨Z2043,Z5341,Z2043,Z2043⟩,⟨(R u56 Z2850 56),(R Z6802 u118 118),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨Z160,(R Z3261 u128 128),(R Z7023 u118 118),Z160⟩,⟨Z984,Z4224,Z984,Z984⟩,⟨(R Z1515 u94 94),Z5013,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),Z5532,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z334,Z3496,Z7278,Z334⟩,⟨Z1101,Z4494,Z1101,Z1101⟩,⟨(R u64 Z1634 64),(R Z5122 u78 78),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2476,Z5701,Z2476,Z2476⟩⟩,⟨⟨Z480,Z3684,Z7442,Z480⟩,⟨Z1198,Z4772,Z1198,Z1198⟩,⟨Z1885,Z5242,Z1885,Z1885⟩,⟨(R u124 Z2663 124),(R Z6458 u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z724,Z4012,Z7662,Z724⟩,⟨Z1342,(R Z4915 u78 78),Z1342,Z1342⟩,⟨(R u56 Z2061 56),Z5381,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R Z6853 u94 94),Z2946,Z2946⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32100 ok32100)
