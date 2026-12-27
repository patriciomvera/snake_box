import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s37607 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 9371873810140984098832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833775) (lf 7822257252446690033710) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040943787) (lf 129754183696432) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793767399558) (lf 878307491057238046) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 647243) (lf 9150485882748046737466) (lf 647243) (lf 647243)) (node (lf 8121147495) (lf 9445804950002544263272) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 837769597188259894) (lf 3288473609) (lf 3288473609)) (node (lf 102816619585683) (lf 7822257243650597011486) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 9445588724443871952904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105473)) (node (node (lf 118757524684936) (lf 7379409277394614468624) (lf 118757524684936) (lf 118757524684936)) (node (lf 94300641436780481776877592) (lf 9150485872852442087464) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 17181638864) (lf 1098959680723943444) (lf 17181638864) (lf 17181638864)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 878296495001272336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 6346436649659320827928) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744817) (lf 6863008549512073887796) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773485231) (lf 1098976173398360114) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139277) (lf 878307491728326696) (lf 139277) (lf 139277)) (node (lf 105015105904807) (lf 9372062965723380514840) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465414) (lf 9371900858127027437632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528306077753)) (node (node (lf 10134659219) (lf 1116994973108994106) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 9371900839435329765406) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 1062942979943383052) (lf 1728663) (lf 1728663)) (lf 3293443)) (node (node (lf 1302559) (lf 6715389541134645952528) (lf 1302559) (lf 1302559)) (node (lf 12953542837) (lf 9371729710346070769708) (lf 12953542837) (lf 12953542837)) (node (lf 8929278100447367282850) (lf 747687701855387684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440973))) (node (node (node (lf 9597689991) (lf 1144021517400522768) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7600833261072361553944) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 9371846808334429126708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1657395038999347248) (lf 1071984262045827128) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 43432789794827) (lf 900814494413422636) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416622097) (lf 7084324430306089467934) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436465225) (lf 1044928579018317866) (lf 5436465225) (lf 5436465225)) (lf 1153058410180968664)) (node (node (lf 810731505810817156) (lf 1117002669690388552) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 7379481348182792060968) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777865) (lf 1153051256375214092) (lf 1777865) (lf 1777865)) (lf 3490077)) (node (node (lf 532497) (lf 9371729694952907980816) (lf 532497) (lf 532497)) (node (lf 35738356211743) (lf 9371783753541599313964) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577798375) (lf 1153011673150717988) (lf 16577798375) (lf 16577798375)) (lf 3408215))) (node (node (node (lf 92918464454791) (lf 1116982327987077144) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 7822320307239519846454) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852433461) (lf 1062963874422718532) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938911367) (lf 927848737299611694) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766697) (lf 7084360459103108497438) (lf 106114751766697) (lf 106114751766697)) (node (lf 942163) (lf 6493893499862860808200) (lf 942163) (lf 942163)) (lf 25502367860)) (node (node (lf 10671546503) (lf 6641512492847125954576) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 7822239234749645635624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715)) (lf 3506477)) (node (node (lf 8412490009117514285188) (lf 7084387473004291375120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405487) (lf 6715425586424339398702) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904835670185) (lf 9445588740936546369574) (lf 136904835670185) (lf 136904835670185)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 6198817661073102192664) (lf 22542605918217) (lf 22542605918217)) (node (lf 9371810785588751548590) (lf 7600923345159537033262) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 130307833233580) (lf 8781505959779352690736) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9597722763) (lf 954870333990141982) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 9371873833230728282170) (lf 13893197963) (lf 13893197963)) (lf 16712130803)) (node (node (lf 114908697059469) (lf 900827140072210486) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 7600923336363444011038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974937) (lf 8781695088973470040072) (lf 974937) (lf 974937)) (lf 8658083961)) (node (node (lf 483355) (lf 9371657637358869921808) (lf 483355) (lf 483355)) (node (lf 11585104751532957843482) (lf 9371873823335123632168) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 9445615752638705991700) (lf 1990885) (lf 1990885)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 878301992559493136) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 6862945483724127797272) (lf 57727649128457) (lf 57727649128457)) (node (lf 1614019) (lf 9150404814656219037748) (lf 1614019) (lf 1614019)) (node (lf 1144045712696983758) (lf 9445588747533616136242) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 95117487743115) (lf 1116985077504344104) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 6715371534432717832222) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858300559) (lf 9371873840927309676616) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955258445950812216)) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741415444) (lf 6715389554328785485864) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108004269683425430) (lf 9002803818478277361676) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227913)) (node (node (lf 105014031999119) (lf 7600833256674315042832) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565599989932) (lf 7600869300864496861228) (lf 105565599989932) (lf 105565599989932)) (node (lf 16443580645) (lf 6567833613938326896676) (lf 16443580645) (lf 16443580645)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 878297595049787416) (lf 10134610055) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 6641611576436974796824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 9372062981116543303732) (lf 15503794375) (lf 15503794375)) (node (lf 1657395038596497456) (lf 134156257230904) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 87420906365067) (lf 1116999921515298860) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477613) (lf 9150359766565317345310) (lf 4362477613) (lf 4362477613)) (node (lf 44535523123217) (lf 127550328823864) (lf 44535523123217) (lf 44535523123217)) (lf 1007675)) (node (node (lf 954862087049461892) (lf 1117005970372755534) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 9371729708147047514152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 8781451897892126474254) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 352291) (lf 7379508356586416799760) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 9150449846254446313516) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911015) (lf 9445588739837034741796) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 84122371432581) (lf 878294296917508126) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 9371756720948718764056) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 9150512902146787754038) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905641205941) (lf 1099008064604766276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6420178585566483398790) (lf 1116999921649516590) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 864788446912544936) (lf 9150395795362336374814) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (lf 115457138711704186634616894)) (node (node (lf 1253401) (lf 7379382255796850196496) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 7379535391378320605224) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056347) (lf 9445498659048394145812) (lf 2056347) (lf 2056347)) (lf 3227955)) (node (node (lf 30239724216359) (lf 9150422809263519252496) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372703) (lf 9150395804158429397038) (lf 106115691372703) (lf 106115691372703)) (node (lf 9150634525732254580904) (lf 1062946280491581482) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 6715326495137909162008) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371806279240076607646) (lf 7822320302841473335342) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1957999) (lf 8781695110963702595632) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 1144003926154002462) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 7822320290746845429784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436383245) (lf 7600959383852160712768) (lf 5436383245) (lf 5436383245)) (lf 17114783987)) (node (node (lf 114908697043081) (lf 1144014371850010678) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 7600959365160463040542) (lf 31339638579237) (lf 31339638579237)) (node (lf 974919) (lf 6493920523659648335884) (lf 974919) (lf 974919)) (lf 8658034753)) (node (node (lf 12550660251) (lf 6715371526736136437776) (lf 12550660251) (lf 12550660251)) (node (lf 12819325083) (lf 6641611587432091074604) (lf 12819325083) (lf 12819325083)) (node (lf 1990887) (lf 9003056024455457079316) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704851525) (lf 9150422829054728552500) (lf 5704851525) (lf 5704851525)) (node (lf 1144045712428351662) (lf 1071961172301299768) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774698310208405636) (lf 783720904101576748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 7600815249972386922526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717199) (lf 9150539936938691559502) (lf 131405532717199) (lf 131405532717199)) (lf 136905775554793)) (node (node (lf 5704687637) (lf 954868685058244672) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573461) (lf 7600833269868454576168) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 1098955282677432332) (lf 5973385241) (lf 5973385241)) (lf 3375385)) (node (node (lf 104464276177038) (lf 6641611572038928285712) (lf 104464276177038) (lf 104464276177038)) (node (lf 12483723436) (lf 6863008545114027376684) (lf 12483723436) (lf 12483723436)) (node (lf 15906676933) (lf 801730897383931940) (lf 15906676933) (lf 15906676933)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 878301993096364056) (lf 13356032135) (lf 13356032135)) (node (lf 96218878664843) (lf 7379481339386699038744) (lf 96218878664843) (lf 96218878664843)) (node (lf 8486430125394151096454) (lf 9150422830154240180278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662515) (lf 8560172060188781084734) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387271) (lf 878300895061114926) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477585) (lf 6862972508620426952734) (lf 4362477585) (lf 4362477585)) (node (lf 663569) (lf 129756533751888) (lf 663569) (lf 663569)) (lf 17114816699)) (node (node (lf 3691192343) (lf 1144030862041055299) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161174) (lf 7379508369780556333096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007691) (lf 1062963870798839822) (lf 1007691) (lf 1007691)) (lf 3326247)) (node (node (lf 1400995) (lf 9371756716550672252944) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 9150485875051465343020) (lf 34638576082975) (lf 34638576082975)) (node (lf 8121032777) (lf 792724797640802342) (lf 8121032777) (lf 8121032777)) (lf 3539291))) (node (node (node (lf 110511187370117) (lf 810737553727979550) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234445) (lf 7600878297068635340824) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035209) (lf 9372062982216054931510) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117027414004498612) (lf 9003056057440805912656) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7600842271574514024582) (lf 864790095440904244) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 7379517371482252951582) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 747672308692598792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141304358985919)) (node (node (lf 3825410057) (lf 9371630615761105649680) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023605) (lf 9371783751342576058408) (lf 66524816023605) (lf 66524816023605)) (node (lf 1040479) (lf 9002803822876323872788) (lf 1040479) (lf 1040479)) (lf 3359031)) (node (node (lf 100616656707719) (lf 7822284257551779889168) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117023) (lf 7379517380278345973806) (lf 140200686117023) (lf 140200686117023)) (node (lf 8255266859) (lf 8781695107665167712298) (lf 8255266859) (lf 8255266859)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 878285499884830736) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 7600770210677578252312) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 9371873826633658515502) (lf 4362543153) (lf 4362543153)) (node (lf 8523735087) (lf 1153051258791133232) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624500363) (lf 878296496611885096) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 9150512885654113337368) (lf 131403519221927) (lf 131403519221927)) (node (lf 182523896823820) (lf 7822347334334842257472) (lf 182523896823820) (lf 182523896823820)) (lf 16577781943)) (node (node (lf 936828446616682632) (lf 900827140340645946) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 7822347315643144585246) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 9445399575458545303564) (lf 1777863) (lf 1777863)) (lf 141304358969537)) (node (node (lf 221205) (lf 9150341744470226436112) (lf 221205) (lf 221205)) (node (lf 16845856939) (lf 7379481350381815316524) (lf 16845856939) (lf 16845856939)) (node (lf 1925315) (lf 9003083046053221351444) (lf 1925315) (lf 1925315)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 954870333050617872) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957412) (lf 6715389545532692463640) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125908377182341) (lf 7822284277342989189172) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449747505) (lf 1153029265336860728) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171471) (lf 864785690750451747) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 6420241643651337650206) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656526) (lf 129751499563016) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1153058410315284712)) (node (node (lf 99516071190661) (lf 1144019869408149568) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 6641611585233067819048) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777877) (lf 1062963870664622092) (lf 1777877) (lf 1777877)) (lf 3375389)) (node (node (lf 532511) (lf 7379481334988652527632) (lf 532511) (lf 532511)) (node (lf 35738356244527) (lf 9150404810258172526636) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 855774093315080228) (lf 15369543845) (lf 15369543845)) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 900827138058944536) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695816810658) (lf 9371729699350954491928) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135754527527676485877828) (lf 7822284278442500816950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528306159669) (lf 8781695118660283990078) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113811198713999) (lf 878307492130979886) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526737) (lf 9150368773764572102686) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448465) (lf 1153055653616320595) (lf 14027448465) (lf 14027448465)) (lf 8658051189)) (node (node (lf 10268893319) (lf 5829855753602429288464) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 9371756729744811786280) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 6493992585651732906004) (lf 1810643) (lf 1810643)) (lf 3309867)) (node (node (lf 99517413531813) (lf 7600878292670588829712) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 9371873825534146887724) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835915977) (lf 1044926379994841126) (lf 136904835915977) (lf 136904835915977)) (lf 3342691))) (node (node (node (lf 110512261243017) (lf 878304192522305566) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185293) (lf 7084387477402337886232) (lf 11611185293) (lf 11611185293)) (node (lf 8560262138234951729288) (lf 9150449853951027707962) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117027413064843444) (lf 1153051260938616912) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 26939175854089) (lf 1116991674574110772) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619602099) (lf 9371765731446508404766) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 1062946278209880072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153061709118619838)) (node (node (lf 84122707067016) (lf 6641539514444890226704) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953443865) (lf 9150449844055423057960) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752254075088) (lf 9002812830075578630164) (lf 140752254075088) (lf 140752254075088)) (lf 3178809)) (node (node (lf 6715398561535624495238) (lf 9150485859658302554128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911243935) (lf 9371765740242601426990) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906726091) (lf 801737494453698608) (lf 15906726091) (lf 15906726091)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9150539902853831098384) (lf 1384489) (lf 1384489)) (node (lf 140200551833759) (lf 9150422825756193669166) (lf 140200551833759) (lf 140200551833759)) (node (lf 16846250155) (lf 1071953475719856176) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793767399556) (lf 900827138461597726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189349391) (lf 9371783742546483036184) (lf 26941189349391) (lf 26941189349391)) (node (lf 876619) (lf 9371846811632964010042) (lf 876619) (lf 876619)) (node (lf 8121147447) (lf 1099009166800748654) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429028706310520840) (lf 878304194132918326) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133603213631667) (lf 9150422816960100646942) (lf 133603213631667) (lf 133603213631667)) (node (lf 729171) (lf 8560172030501967134728) (lf 729171) (lf 729171)) (lf 8658083961)) (node (node (lf 118757524668552) (lf 7600770206279531741200) (lf 118757524668552) (lf 118757524668552)) (node (lf 1531963) (lf 9371846801737359360040) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1153002877057695764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425))) (node (node (node (lf 872488965) (lf 878297594512916496) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 6420223625954293252120) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559281) (lf 7084369478396991160372) (lf 17248559281) (lf 17248559281)) (node (lf 140203773452495) (lf 1153019369732112434) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3020038157) (lf 927848736896958504) (lf 3020038157) (lf 3020038157)) (node (lf 96218744414351) (lf 6346436652957855711262) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 9372062987713613070400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 70926621024313)) (node (node (lf 10403094675) (lf 1116999922454822970) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 9372062969021915398174) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 6567833600744187363340) (lf 2023623) (lf 2023623)) (lf 3350935)) (node (node (lf 4228112399) (lf 6862963493724590800912) (lf 4228112399) (lf 4228112399)) (node (lf 12953542829) (lf 6715425585324827770924) (lf 12953542829) (lf 12953542829)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 734173610880778264) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 7822194189957278826520) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 9150512901047276126260) (lf 1630279) (lf 1630279)) (node (lf 1657385142991847472) (lf 1099005860212703288) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 43432789794823) (lf 900827139401121836) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477615) (lf 7379472335485979164702) (lf 4362477615) (lf 4362477615)) (node (lf 663631) (lf 950373882396278832) (lf 663631) (lf 663631)) (lf 2056315)) (node (node (lf 954846693886673028) (lf 1117002671837872200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 7600842277067709333544) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 9445831921022773657612) (lf 2040025) (lf 2040025)) (lf 3522845)) (node (node (lf 4362280977) (lf 6715425569931664982032) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956087) (lf 7379562415175108132908) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257863) (lf 1062953976670437412) (lf 15638257863) (lf 15638257863)) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 1116999920173121560) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131685) (lf 7600869289869380583448) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 9150485880549023481910) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905641320661) (lf 1062977068562448452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113810124955783) (lf 954858789453594670) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318390276241) (lf 7379508364282998194206) (lf 97318390276241) (lf 97318390276241)) (node (lf 679955) (lf 666607515399782408) (lf 679955) (lf 679955)) (lf 25502417012)) (node (node (lf 12282224791) (lf 6715299469142098378768) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 9150404808059149271080) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 9445471637450629873684) (lf 1728667) (lf 1728667)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 7379535378184181071888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691405471) (lf 6862999539014284247086) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117020816129425608) (lf 8781695105466144456742) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 6346391613663047041048) (lf 57727112241189) (lf 57727112241189)) (node (lf 9371810785588751548574) (lf 7822284274044454305838) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906717868) (lf 1062957276010676272) (lf 15906717868) (lf 15906717868))) (node (node (lf 10403029131) (lf 1116982328389730334) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 9150449835259330035736) (lf 34637770743823) (lf 34637770743823)) (node (lf 1053955576127045770) (lf 9150539925943575281722) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17114800375)) (node (node (lf 97316511015049) (lf 927848737836482614) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061900174174208146) (lf 7822284265248361283614) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729111) (lf 1071986462813962248) (lf 729111) (lf 729111)) (lf 70927023808577)) (node (node (lf 3959676955) (lf 6346436645261274316816) (lf 3959676955) (lf 3959676955)) (node (lf 11585104749883086422042) (lf 9150539916047970631720) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876163) (lf 1062963871201493012) (lf 1876163) (lf 1876163)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 837759150552727568) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 7084306412609045069848) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 1144045712696983726) (lf 1153051258925350962) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95117487743109) (lf 1116999921246863400) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 6862945487022662680606) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 9150539933640156676168) (lf 131405666967751) (lf 131405666967751)) (lf 113643491687329514818043960)) (node (node (lf 3556974613) (lf 900827140743299136) (lf 3556974613) (lf 3556974613)) (node (lf 12148170917) (lf 6862963506918730334248) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 1062947377989959692) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 87421510402190) (lf 7822194185559232315408) (lf 87421510402190) (lf 87421510402190)) (node (lf 105565599989932) (lf 7822230229749414133804) (lf 105565599989932) (lf 105565599989932)) (node (lf 15638241477) (lf 792723698129174564) (lf 15638241477) (lf 15638241477)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 810737553325326360) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 6715398552731947221016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 7084387493895012302902) (lf 13490512007) (lf 13490512007)) (node (lf 111830139851395719213236274) (lf 140753327095864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 96216999387275) (lf 1144008874291871788) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288702993) (lf 9371720695450234617886) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 15838371896) (lf 5436465169) (lf 5436465169)) (lf 8523833403)) (node (node (lf 954862087250813060) (lf 1144027568137027662) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642742935) (lf 6715425583125804515368) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 129751901995022) (lf 16711884953) (lf 16711884953)) (lf 3490079)) (node (node (lf 417827) (lf 7600869285471334072336) (lf 417827) (lf 417827)) (node (lf 34638576148527) (lf 9371810775139363586092) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577781927) (lf 1062977066414964772) (lf 16577781927) (lf 16577781927)) (lf 3440987))) (node (node (node (lf 92918464454789) (lf 774708756708950046) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351106279510458380) (lf 6863008534118911098904) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455598217) (lf 9371873831031705026614) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905641074869) (lf 1153051260133310532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842263877932630150) (lf 1144009973803499566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 864788446912544912) (lf 9371756724247253647390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (lf 115457138711704186097745982)) (node (node (lf 31337759301641) (lf 7600743184681767469072) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136281) (lf 7600896320263237877800) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867216195738) (lf 6567833605142233874452) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3424565)) (node (node (lf 88859811084653856798556166) (lf 9371783738148436525072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 9371756733043346669614) (lf 140200686117047) (lf 140200686117047)) (node (lf 1117020816129196200) (lf 129753781043242) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 6862900447727854010392) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 9371846805035894243374) (lf 1581121) (lf 1581121)) (node (lf 7449960527) (lf 9445777897618454413360) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 1144001175226966046) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 9150485864056349065240) (lf 97318524510351) (lf 97318524510351)) (node (lf 182524299526212) (lf 7822320312737077985344) (lf 182524299526212) (lf 182524299526212)) (lf 16577880247)) (node (node (lf 114910844559501) (lf 1144021519950659638) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638579221) (lf 7822320294045380313118) (lf 31339638579221) (lf 31339638579221)) (node (lf 581655) (lf 666609714423037964) (lf 581655) (lf 581655)) (lf 1056833)) (node (node (lf 12550627475) (lf 6862945479326081286160) (lf 12550627475) (lf 12550627475)) (node (lf 16845889723) (lf 6715398563727063498796) (lf 16845889723) (lf 16845889723)) (node (lf 1892547) (lf 1071986463619268628) (lf 1892547) (lf 1892547)) (lf 3375433))) (node (node (node (lf 11074117765) (lf 900827137522073616) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 9371702677753190219800) (lf 128104447385737) (lf 128104447385737)) (node (lf 6778593349) (lf 9371783757939645825076) (lf 6778593349) (lf 6778593349)) (node (lf 7449944145) (lf 1098982770468175928) (lf 7449944145) (lf 7449944145))) (node (node (lf 94567664820362) (lf 878297596391964716) (lf 94567664820362) (lf 94567664820362)) (node (lf 8781442908838841073806) (lf 7822176178857304195102) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 9371900865823608832078) (lf 131405532684431) (lf 131405532684431)) (lf 141303956283625)) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148056213) (lf 7822194198753371848744) (lf 12148056213) (lf 12148056213)) (node (lf 8120901705) (lf 1062953975059824652) (lf 8120901705) (lf 8120901705)) (lf 3408153)) (node (node (lf 855771350710796430) (lf 6715398548333900709904) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12886376620) (lf 7084369473998944649260) (lf 12886376620) (lf 12886376620)) (node (lf 15906676901) (lf 1062947379600572452) (lf 15906676901) (lf 15906676901)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 878304192119652376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 7600842268271616311320) (lf 102815948431499) (lf 102815948431499)) (node (lf 1646665) (lf 9371783759039157452854) (lf 1646665) (lf 1646665)) (node (lf 16577880243) (lf 8560226103384309628990) (lf 16577880243) (lf 16577880243))) (node (node (lf 113809185431687) (lf 819750800632234030) (lf 113809185431687) (lf 113809185431687)) (node (lf 91880723694654925561987088) (lf 7084333437505344225310) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436416017) (lf 1071984262045827155) (lf 5436416017) (lf 5436416017)) (lf 16846315707)) (node (node (lf 3691241495) (lf 1144030866671910996) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 7600869298665473605672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 614427) (lf 8781695092272004923406) (lf 614427) (lf 614427)) (lf 3162411)) (node (node (lf 1466531) (lf 6863008529720864587792) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 9371846803936382615596) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121032745) (lf 8560081975002093977638) (lf 8121032745) (lf 8121032745)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 878300893987373086) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 7822239225953552613400) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769540) (lf 7379562422871689527354) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117027414004367540) (lf 9445777915210640457808) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1187857) (lf 878307492533633076) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 7600878300367170224158) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544182333624451366932) (lf 8560036922513145774088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 141304358953151)) (node (node (lf 84628054252196339615170568) (lf 6198817656675055681552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638497305) (lf 7379562412976084877352) (lf 31339638497305) (lf 31339638497305)) (node (lf 778271) (lf 9445525680646158417940) (lf 778271) (lf 778271)) (lf 3408183)) (node (node (lf 127005875314855) (lf 9150449830861283524624) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309487) (lf 7600878309163263246382) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181262891) (lf 1071986465095663658) (lf 7181262891) (lf 7181262891)) (lf 3473785)))) (node (node (node (node (lf 1597579) (lf 734173610343907344) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 7822131139562495524888) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806492703664705568816) (lf 9150539919346505515054) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7449731119) (lf 9445804919216218685488) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 783718705078321192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 9371873814539030609944) (lf 105015240155279) (lf 105015240155279)) (node (lf 182524299477004) (lf 9150512907644345892928) (lf 182524299477004) (lf 182524299477004)) (lf 9372063017957968363702)) (node (node (lf 936845489248256140) (lf 927848738104918074) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987412501) (lf 9150512888952648220702) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 1062939681408450572) (lf 2023641) (lf 2023641)) (lf 17249067201)) (node (node (lf 221197) (lf 9371702673355143708688) (lf 221197) (lf 221197)) (node (lf 105015911211163) (lf 7600842279266732589100) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925283) (lf 9445804903823055896596) (lf 1925283) (lf 1925283)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 1116982327450206224) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 6862963498122637312024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1026937276696404162) (lf 9150449850652492824628) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8657903665) (lf 1044949469739221048) (lf 8657903665) (lf 8657903665))) (node (node (lf 25840603766799) (lf 864785697394393132) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 6641602572536254922782) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074416623758) (lf 129751767998476) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1153058410315284696)) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 6715398561528040243240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368585) (lf 1062977064804352012) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 2080579601) (lf 7600842263873569800208) (lf 2080579601) (lf 2080579601)) (node (lf 35738356244511) (lf 9371765739143089799212) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074085041038983332) (lf 1044925280483213348) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 927848735823216664) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 6715425574329711493144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 9150449851752004452406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121131093) (lf 9445777905315035807806) (lf 8121131093) (lf 8121131093))) (node (node (lf 96217938911371) (lf 900815593925050414) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783081) (lf 9371729702649489375262) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027399313) (lf 5239505895649074839560) (lf 14027399313) (lf 14027399313)) (lf 208915800211572)) (node (node (lf 12282175639) (lf 6198790635077291409424) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 6863008542915004121128) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635)) (lf 3326251)) (node (node (lf 99517145063557) (lf 7822239221555506102288) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672799) (lf 9150539918246993887276) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904835915945) (lf 129753512607782) (lf 136904835915945) (lf 136904835915945)) (lf 3375473))) (node (node (node (lf 7379382255801213173892) (lf 864777994168983582) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 7379535382582227583000) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769480) (lf 9371810782835944980538) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023543) (lf 1071986469256413288) (lf 2023543) (lf 2023543))) (node (node (lf 3288473615) (lf 1116999922052169780) (lf 3288473615) (lf 3288473615)) (node (lf 100617462112403) (lf 7084387480700872769566) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117540287063797563540) (lf 1044909887320424456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153061709118554302)) (node (node (lf 972861642219094152) (lf 6715326490739862650896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023593) (lf 9371810772940340330536) (lf 66524816023593) (lf 66524816023593)) (node (lf 14765719760) (lf 9445534687845413175316) (lf 14765719760) (lf 14765719760)) (lf 3359035)) (node (node (lf 8486322024707362447522) (lf 9371846788543219826704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200551866543) (lf 7084387489496965791790) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906726059) (lf 1062947380405878832) (lf 15906726059) (lf 15906726059)) (lf 3375485))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 9371900831738748370960) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551768223) (lf 9371783754641110941742) (lf 140200551768223) (lf 140200551768223)) (node (lf 15772246187) (lf 1153018270220484656) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 927848736225869854) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060971) (lf 7379562404179991855128) (lf 61026184060971) (lf 61026184060971)) (node (lf 614411) (lf 7822347331036307374138) (lf 614411) (lf 614411)) (node (lf 8523800691) (lf 1153052362329292910) (lf 8523800691) (lf 8523800691))) (node (node (lf 79724190736521) (lf 864791194952532022) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 9371783745845017919518) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778329) (lf 1062963870396186632) (lf 778329) (lf 778329)) (lf 1056895)) (node (node (lf 1269787) (lf 7822131135164449013776) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 7822347321140702724136) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892581) (lf 9002866873271107174420) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 810737552788455440) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 6641584554839210524696) (lf 31339370061833) (lf 31339370061833)) (node (lf 140750441922736) (lf 7379517383576880857140) (lf 140750441922736) (lf 140750441922736)) (node (lf 140203773452463) (lf 1062953977609961522) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106501) (lf 954855490918711336) (lf 106501) (lf 106501)) (node (lf 131403384971431) (lf 6420223629252828135454) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 7822347338732888768584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113643749955258445950943320)) (node (node (lf 12013707411) (lf 1144016570873266234) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530148) (lf 6420241649148895789096) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1630359) (lf 792710503989641228) (lf 1630359) (lf 1630359)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 7084324422609508073488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12550840493) (lf 6862999537914772619308) (lf 12550840493) (lf 12550840493)) (node (lf 6778560549) (lf 1062942981553995812) (lf 6778560549) (lf 6778560549)) (lf 3490125))) (node (node (node (lf 11208302727) (lf 878288798956634136) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 9150359763266782461976) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302198343) (lf 9371873829932193398836) (lf 5302198343) (lf 5302198343)) (node (lf 1657395038999150640) (lf 1153049056546455608) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 43433863667727) (lf 927848737165393964) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 7600833264370896437278) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 129754183917616) (lf 5436465169) (lf 5436465169)) (lf 1040507)) (node (node (lf 954862087250813074) (lf 1144024269602144328) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407855638) (lf 7822203205952626606120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777817) (lf 8781397854696597929998) (lf 1777817) (lf 1777817)) (lf 3359007)) (node (node (lf 303139) (lf 6862999522521609830416) (lf 303139) (lf 303139)) (node (lf 35738356146207) (lf 7600923344060025405484) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638257831) (lf 8781505953182282924068) (lf 15638257831) (lf 15638257831)) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 1144003925751349272) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 7822230218754297856024) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905641320629) (lf 9445777908613570691140) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113811198697607) (lf 954870335063883822) (lf 113811198697607) (lf 113811198697607)) (node (lf 106114751766673) (lf 7600869293167915466782) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 1062930885046861832) (lf 1745107) (lf 1745107)) (lf 2089087)) (node (node (lf 12282159239) (lf 6862873421732043227152) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 9371765736944066543656) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 1062942980480253972) (lf 2056395) (lf 2056395)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 7600896307069098344464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117051) (lf 7600869301964008489006) (lf 140200686117051) (lf 140200686117051)) (node (lf 1117020816129425576) (lf 9445777892120896274470) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 6420178589958019465240) (lf 31339370061863) (lf 31339370061863)) (node (lf 9371810785588751483038) (lf 9150449847353957941294) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307833233580) (lf 1062963873080541232) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476770955) (lf 1116999920575774750) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585067) (lf 9371810764144247308312) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436432453) (lf 9371900854828492554298) (lf 5436432453) (lf 5436432453)) (lf 16712130791)) (node (node (lf 114908697059465) (lf 954863187500105782) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 9150449838557864919070) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680007) (lf 1153051256106778632) (lf 680007) (lf 680007)) (lf 8658083905)) (node (node (lf 10671579283) (lf 6420223621556246741008) (lf 10671579283) (lf 10671579283)) (node (lf 12819325107) (lf 9371900844932887904296) (lf 12819325107) (lf 12819325107)) (node (lf 1876131) (lf 8781587009179482718228) (lf 1876131) (lf 1876131)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 878304191582781456) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 7379454317788934766616) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 7084387492795500675124) (lf 1663171) (lf 1663171)) (node (lf 1076488969238724782) (lf 1044939574134423608) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774698310208405636) (lf 1144006675268616232) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 7084306415907579953182) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 9371900862525073948744) (lf 114912858267791) (lf 114912858267791)) (lf 113643749955258445145505848)) (node (node (lf 5704458261) (lf 927847087293972544) (lf 5704458261) (lf 5704458261)) (node (lf 12148170901) (lf 7084324435803647606824) (lf 12148170901) (lf 12148170901)) (node (lf 5973385289) (lf 855760899175546892) (lf 5973385289) (lf 5973385289)) (lf 3408145)) (node (node (lf 104464276209814) (lf 9150359758868735950864) (lf 104464276209814) (lf 104464276209814)) (node (lf 12886425780) (lf 9150395803058917769260) (lf 12886425780) (lf 12886425780)) (node (lf 15638241445) (lf 8560081973902582349860) (lf 15638241445) (lf 15638241445)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 6862972505321892069400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503843527) (lf 7600896327959819272246) (lf 15503843527) (lf 15503843527)) (node (lf 16577896691) (lf 1099009158747635768) (lf 16577896691) (lf 16577896691))) (node (node (lf 113809185431691) (lf 1144021519279570988) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477609) (lf 6641611579735509680158) (lf 4362477609) (lf 4362477609)) (node (lf 663625) (lf 15839420472) (lf 663625) (lf 663625)) (lf 17114816755)) (node (node (lf 1237015) (lf 1117009268907638868) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 6862999535715749363752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 1071934784022183950) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 1351843) (lf 7822230214356251344912) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 7600959372857044434988) (lf 34638576148511) (lf 34638576148511)) (node (lf 15503777959) (lf 1099008062457282596) (lf 15503777959) (lf 15503777959)) (lf 3473755))) (node (node (node (lf 110510650499205) (lf 878296495940796446) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351106279510409228) (lf 7084369463003828371480) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128106595131529) (lf 9150539923744552026166) (lf 128106595131529) (lf 128106595131529)) (node (lf 134705544077493) (lf 1062977069367754832) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7600842271574581174410) (lf 1144021519413788718) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 864788446912512144) (lf 6863008537417445982238) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (lf 115457138711701987074490430)) (node (node (lf 1677893641) (lf 7822104113566684741648) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542185) (lf 7822257249148155150376) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810645) (lf 792714902036152340) (lf 1810645) (lf 1810645)) (lf 3506485)) (node (node (lf 100617059377319) (lf 7379562399781945344016) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691307167) (lf 6863008546213539004462) (lf 106115691307167) (lf 106115691307167)) (node (lf 1117020815994978472) (lf 1153014971685601322) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 7084261376612771282968) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592313) (lf 7822347324439237607470) (lf 4362592313) (lf 4362592313)) (node (lf 7449927759) (lf 1071986465498316848) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 1144021518340046878) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221931) (lf 9371846792941266337816) (lf 131403519221931) (lf 131403519221931)) (node (lf 1495239061718728716) (lf 9150485886046581620800) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 17114783975)) (node (node (lf 114910844559497) (lf 864793393975787578) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864371) (lf 9150485867354883948574) (lf 64325255864371) (lf 64325255864371)) (node (lf 974871) (lf 1062930885315297292) (lf 974871) (lf 974871)) (lf 8658034753)) (node (node (lf 12550627467) (lf 7084306408210998558736) (lf 12550627467) (lf 12550627467)) (node (lf 12550824107) (lf 6862972516317008347180) (lf 12550824107) (lf 12550824107)) (node (lf 1892515) (lf 1099008061383540756) (lf 1892515) (lf 1892515)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 927848735286345744) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289417) (lf 6420241640352802766872) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 7379562419573154644020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944113) (lf 1153025966801928248) (lf 7449944113) (lf 7449944113))) (node (node (lf 94567463469188) (lf 819749701120606252) (lf 94567463469188) (lf 94567463469188)) (node (lf 8781505959783715651726) (lf 9150341752166807830558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416656582) (lf 9372062995410194464846) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 136905641238745)) (node (node (lf 117108257235091) (lf 1116998271643877440) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443154597) (lf 9150359772062875484200) (lf 16443154597) (lf 16443154597)) (node (lf 5973286937) (lf 1062957273594757132) (lf 5973286937) (lf 5973286937)) (lf 3473689)) (node (node (lf 253977) (lf 6862972500923845558288) (lf 253977) (lf 253977)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9002812838871671652388) (lf 16443547845) (lf 16443547845)) (lf 3391829))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 7822203197156533583896) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 7379562420672666271798) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056519836713138) (lf 1062963874020065342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938927759) (lf 837765199141748782) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526761) (lf 7379481342685233922078) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448521) (lf 1153049056546455635) (lf 14027448521) (lf 14027448521)) (lf 16846250171)) (node (node (lf 10268893331) (lf 1144050655733727352) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220062870) (lf 7822230227550390878248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007643) (lf 1071986463216615438) (lf 1007643) (lf 1007643)) (lf 3195179)) (node (node (lf 1351717) (lf 7084369458605781860368) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 7822347323339725979692) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047028777) (lf 1062946280223146022) (lf 7047028777) (lf 7047028777)) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 819744752982736926) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 9150404799263056248856) (lf 11879686285) (lf 11879686285)) (node (lf 7969930299079227113608) (lf 7600923351756606799930) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150688575524852891828) (lf 1071986467645800528) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1140973581) (lf 927848737702264884) (lf 1140973581) (lf 1140973581)) (node (lf 63225610018867) (lf 7822239229252087496734) (lf 63225610018867) (lf 63225610018867)) (node (lf 12544308436063486623764) (lf 792708304966385672) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141304358887615)) (node (node (lf 84122774184073) (lf 6346391609265000529936) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119913) (lf 7600923341861002149928) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248788689) (lf 801722101290909716) (lf 17248788689) (lf 17248788689)) (lf 3424567)) (node (node (lf 100617059360903) (lf 9371810759746200797200) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911309471) (lf 7822239238048180518958) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040960235) (lf 1099008062859935786) (lf 16040960235) (lf 16040960235)) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 878288798419763216) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 9150296712871999160344) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575601) (lf 9371900848231422787630) (lf 12953575601) (lf 12953575601)) (node (lf 69826438094895) (lf 855781789896474674) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155085) (lf 810740302842593320) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 9371873836529263165504) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 936845489248256136) (lf 954865386523361338) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 9371873817837565493278) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777815) (lf 6494001588452941152268) (lf 1777815) (lf 1777815)) (lf 17249018049)) (node (node (lf 172045) (lf 6420241635954756255760) (lf 172045) (lf 172045)) (node (lf 138001528610987) (lf 7822203208151649861676) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990851) (lf 9445831925420820168724) (lf 1990851) (lf 1990851)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 1116999919636250640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915957384) (lf 7084324427007554584600) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 954873085387358340) (lf 9371810779537410097204) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047094321) (lf 129756331376696) (lf 7047094321) (lf 7047094321))) (node (node (lf 43432789811215) (lf 864785690951942188) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 6715389548831227346974) (lf 3288719405) (lf 3288719405)) (node (lf 1071970524325265550) (lf 129756533194764) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1121531563521933528)) (node (node (lf 117110136316053) (lf 927851487487967304) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 6862972514117985091624) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1071986463082397708) (lf 16711885013) (lf 16711885013)) (lf 3440925)) (node (node (lf 204817) (lf 7822203192758487072784) (lf 204817) (lf 204817)) (node (lf 69823350956091) (lf 7379535393577343860780) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047274535) (lf 129753378390052) (lf 7047274535) (lf 7047274535)) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 954852741401444376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 6862999526919656341528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 9371810780636921724982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121131061) (lf 1071986466437840958) (lf 8121131061) (lf 8121131061))) (node (node (lf 113810124955787) (lf 900827139535339566) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524493969) (lf 6715425577628246376478) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912791167120) (lf 6493884492663606050824) (lf 114912791167120) (lf 114912791167120)) (lf 208915800211572)) (node (node (lf 10671546515) (lf 6346364587667236257808) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 7084369471799921393704) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 738671706507608084) (lf 2056413) (lf 2056413)) (lf 3375405)) (node (node (lf 6641602578041397330052) (lf 9150404794865009737744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216607263) (lf 9371900847131911159852) (lf 69823216607263) (lf 69823216607263)) (node (lf 136904835899561) (lf 1062953976804655142) (lf 136904835899561) (lf 136904835899561)) (lf 3408241))) (node (node (node (lf 7379454313395251101828) (lf 864780749256523806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218125) (lf 7600896311467144855576) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443753096) (lf 7600959380553625829434) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121147507) (lf 1099008067020685416) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140957193) (lf 1144013272338382900) (lf 1140957193) (lf 1140957193)) (node (lf 133602945179827) (lf 7379535385880762466334) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406036) (lf 129751499341832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153061708850118846)) (node (node (lf 118757524684948) (lf 6862900443329807499280) (lf 118757524684948) (lf 118757524684948)) (node (lf 66524816023577) (lf 7600959370658021179432) (lf 66524816023577) (lf 66524816023577)) (node (lf 17181671640) (lf 855765297222058004) (lf 17181671640) (lf 17181671640)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 7822347307946563190800) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551866527) (lf 7379535394676855488558) (lf 140200551866527) (lf 140200551866527)) (node (lf 16846282987) (lf 855780690384846896) (lf 16846282987) (lf 16846282987)) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 9372062961325334003728) (lf 31338833174565) (lf 31338833174565)) (node (lf 7084410014100092207262) (lf 7379562416274619760686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906717924) (lf 1062953977475743792) (lf 15906717924) (lf 15906717924))) (node (node (lf 5033517067) (lf 954852741804097566) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 7600923333064909127704) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 9150512904345811009594) (lf 15772278987) (lf 15772278987)) (node (lf 8523800631) (lf 1153055660864176244) (lf 8523800631) (lf 8523800631))) (node (node (lf 97316511015053) (lf 878307492667850806) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273753084066) (lf 7379562407478526738462) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729159) (lf 1062977064535916552) (lf 729159) (lf 729159)) (lf 8658083905)) (node (node (lf 253979) (lf 9150296708473952649232) (lf 253979) (lf 253979)) (node (lf 11585104751532957909018) (lf 9150512894450206359592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 9445588731040941719572) (lf 1925349) (lf 1925349)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 819744752043212816) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 6715371531134182948888) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 7600878312461798129716) (lf 565315) (lf 565315)) (node (lf 140203773255855) (lf 8781505960878864318514) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 368653) (lf 954870334661230632) (lf 368653) (lf 368653)) (node (lf 105015105904783) (lf 6641584558137745408030) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 9150512912042392404040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 113643749955258445950943288)) (node (node (lf 7748434236364146507923) (lf 1144021520219095098) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 6641602578033813061672) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023575) (lf 1062946278478315532) (lf 2023575) (lf 2023575)) (lf 3514795)) (node (node (lf 105014032031887) (lf 7379472327789397770256) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953493677) (lf 7084360466799689891884) (lf 12953493677) (lf 12953493677)) (node (lf 15906709733) (lf 9445498667844487168036) (lf 15906709733) (lf 15906709733)) (lf 3539277))) (node (node (node (lf 13355786375) (lf 783715955561054232) (lf 13355786375) (lf 13355786375)) (node (lf 58827831894059) (lf 9371720692151699734552) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893181639) (lf 9371900851529957670964) (lf 13893181639) (lf 13893181639)) (node (lf 13577380159482652917808) (lf 130857722298424) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 81605370723237347941498886) (lf 1116987276527599660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288703017) (lf 7822194193255813709854) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 116011227922488) (lf 5436465225) (lf 5436465225)) (lf 1007723)) (node (node (lf 7822230218758660702340) (lf 954876383787122766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 9150368779262130241576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885001) (lf 1062946278612533262) (lf 16711885001) (lf 16711885001)) (lf 3408159)) (node (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 69823350956079) (lf 7822284272944942678060) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040911047) (lf 9002866882067200196644) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 110512261111943) (lf 1144021517937393688) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 9150395792063801491480) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 7822347328837284118582) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905641205973) (lf 1071986466840494148) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113811198828687) (lf 1116988376039227438) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751733905) (lf 7822230222052832739358) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 9002677715489687502856) (lf 1728707) (lf 1728707)) (lf 115457138711704186634747998)) (node (node (lf 6715326495144419672198) (lf 7084234350616960499728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 7084387486198430908456) (lf 31339772715033) (lf 31339772715033)) (node (lf 1663131) (lf 9002776801278559600660) (lf 1663131) (lf 1663131)) (lf 3326257)) (node (node (lf 1368103) (lf 7822257235954015617040) (lf 1368103) (lf 1368103)) (node (lf 106115691372719) (lf 7822230230848925761582) (lf 106115691372719) (lf 106115691372719)) (node (lf 1049465172316979368) (lf 1071986464827228198) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 6641539518842936737816) (lf 26940786663433) (lf 26940786663433)) (node (lf 9371810785588483047582) (lf 9371810776238875213870) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906668716) (lf 1062977067220271152) (lf 15906668716) (lf 15906668716))) (node (node (lf 13624254603) (lf 1144001175226703902) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 7600959361861928157208) (lf 61026049810447) (lf 61026049810447)) (node (lf 5033730061) (lf 9372062984415078187066) (lf 5033730061) (lf 5033730061)) (lf 16712130743)) (node (node (lf 114910844559503) (lf 954870335600754742) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 9371810767442782191646) (lf 1482805) (lf 1482805)) (node (lf 974931) (lf 6493893502061884063756) (lf 974931) (lf 974931)) (lf 1056889)) (node (node (lf 10671579275) (lf 6641584550441164013584) (lf 10671579275) (lf 10671579275)) (node (lf 12819325099) (lf 9372062974519473537064) (lf 12819325099) (lf 12819325099)) (node (lf 1925351) (lf 1062977065341222932) (lf 1925351) (lf 1925351)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 7822176175558769311768) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 7822257255745224917044) (lf 1613893) (lf 1613893)) (node (lf 1144045712696787118) (lf 129755123269688) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 79174300680324) (lf 1144021519011135528) (lf 79174300680324) (lf 79174300680324)) (node (lf 7010555477762724118670) (lf 7379454321087469649950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 9372062992111659581512) (lf 131405666967695) (lf 131405666967695)) (lf 113643749955257345633878072)) (node (node (lf 46732801155093) (lf 927848738507571264) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154611) (lf 7379472340983537303592) (lf 16443154611) (lf 16443154611)) (node (lf 8120901717) (lf 129751767777292) (lf 8120901717) (lf 8120901717)) (lf 3490065)) (node (node (lf 104464276209806) (lf 9371720687753653223440) (lf 104464276209806) (lf 104464276209806)) (node (lf 12886425772) (lf 9371756731943835041836) (lf 12886425772) (lf 12886425772)) (node (lf 16443613413) (lf 1062946280088928292) (lf 16443613413) (lf 16443613413)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 819744752580083736) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 7084333434206809341976) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165191) (lf 7822257256844736544822) (lf 13893165191) (lf 13893165191)) (node (lf 16846332147) (lf 1153055653616320568) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365063) (lf 810743601377476654) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288670225) (lf 6715398556030482104350) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 1044939574134595646) (lf 5436416017) (lf 5436416017)) (lf 17114816747)) (node (node (lf 2080579607) (lf 1144030862041055267) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161190) (lf 7084360464600666636328) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007699) (lf 8781505941087655018510) (lf 1007699) (lf 1007699)) (lf 3326245)) (node (node (lf 1368227) (lf 9150395787665754980368) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 7822320301741961707564) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 1153051257985826852) (lf 1908841) (lf 1908841)) (lf 3490139))) (node (node (node (lf 92919001325701) (lf 878297595452440606) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686315) (lf 7379517368183718068248) (lf 11879686315) (lf 11879686315)) (node (lf 128107668971721) (lf 9371900852629469298742) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117027414004498644) (lf 8781695128555888640080) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7600842271574581174406) (lf 878304193998700596) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 864788446778294416) (lf 7084369466302363254814) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (lf 115457101795695841518534718)) (node (node (lf 3825410069) (lf 9150269686876188377104) (lf 3825410069) (lf 3825410069)) (node (lf 35737953542169) (lf 9150422822457658785832) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 1062946279015186452) (lf 778319) (lf 778319)) (lf 3522869)) (node (node (lf 96218610196615) (lf 7600923328666862616592) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200686117039) (lf 7084369475098456277038) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449960491) (lf 1062953977073090602) (lf 7449960491) (lf 7449960491)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 734170311808974864) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592305) (lf 9150512897748741242926) (lf 4362592305) (lf 4362592305)) (node (lf 8523735119) (lf 1099008063262588976) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 774711505823563816) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 7822347312344609701912) (lf 97318524477583) (lf 97318524477583)) (node (lf 182524299526156) (lf 9371846814931498893376) (lf 182524299526156) (lf 182524299526156)) (lf 17114783927)) (node (node (lf 792713258540826760) (lf 878307492936286266) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 29140480991253) (lf 9371846796239801221150) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 8781316788803793485836) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249067257)) (node (node (lf 837756402512576650) (lf 7822176171160722800656) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12550758555) (lf 7084333445201925619756) (lf 12550758555) (lf 12550758555)) (node (lf 1990891) (lf 1153051256912085012) (lf 1990891) (lf 1990891)) (lf 3424585))) (node (node (node (lf 11074183301) (lf 954852740864573456) (lf 11074183301) (lf 11074183301)) (node (lf 792726454291169416) (lf 6641602569237720039448) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111478853765) (lf 7600923348458071916596) (lf 117111478853765) (lf 117111478853765)) (node (lf 8657952817) (lf 129755525972024) (lf 8657952817) (lf 8657952817))) (node (node (lf 94567664820356) (lf 878301994438541356) (lf 94567664820356) (lf 94567664820356)) (node (lf 8781505959783715618958) (lf 9371702681051725103134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 936862535504150670) (lf 9372062998708729348180) (lf 936862535504150670) (lf 936862535504150670)) (lf 9445854497302812360920)) (node (node (lf 117110136283283) (lf 1116999922857476160) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154581) (lf 9371720700947792756776) (lf 16443154581) (lf 16443154581)) (node (lf 8120901657) (lf 9445615748240659480588) (lf 8120901657) (lf 8120901657)) (lf 3490073)) (node (node (lf 253969) (lf 7084333429808762830864) (lf 253969) (lf 253969)) (node (lf 35738356244535) (lf 7822239236948668891180) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443547813) (lf 9445534696641506197540) (lf 16443547813) (lf 16443547813)) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 878307490654584856) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 9150368770466037219352) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 7600923349557583544374) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 1062977068159795262) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 878304193596047406) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751783085) (lf 7822203200455068467230) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858284177) (lf 140753327095891) (lf 114912858284177) (lf 114912858284177)) (lf 1144052310303654074)) (node (node (lf 10671562903) (lf 1144050657881211000) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 9150395800859894513704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844098957338) (lf 1099008060980887566) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3244331)) (node (node (lf 88255274378863047984037892) (lf 7379517363785671557136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 9150512896649229615148) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500509225) (lf 855775192826708006) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 878301993499017246) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906250925) (lf 9371765728147973521432) (lf 15906250925) (lf 15906250925)) (node (lf 8560226109437932765320) (lf 7822284280641524072506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1103514964915290292) (lf 1099008065410072656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1140973577) (lf 954870335466537012) (lf 1140973577) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 9150404802561591132190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308434414017740820) (lf 8560081958509419560968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153061709118619886)) (node (node (lf 119307280490633) (lf 6420178585559972954128) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119897) (lf 7822284270745919422504) (lf 66524279119897) (lf 66524279119897)) (node (lf 17248755921) (lf 1062947378526830612) (lf 17248755921) (lf 17248755921)) (lf 3522871)) (node (node (lf 127005875364007) (lf 7822320286348798918672) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866551) (lf 9150404811357684154414) (lf 140200551866551) (lf 140200551866551)) (node (lf 16846266603) (lf 1153051258388480042) (lf 16846266603) (lf 16846266603)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 774708755769425936) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 9371657641756916432920) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559295) (lf 9372062977818008420398) (lf 17248559295) (lf 17248559295)) (node (lf 140203773485263) (lf 129754317914162) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3020038157) (lf 837761900606865448) (lf 3020038157) (lf 3020038157)) (node (lf 131403519221903) (lf 9371900836136794882072) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 9150539929242110165056) (lf 61028331806735) (lf 61028331806735)) (lf 70926621122617)) (node (node (lf 936845489248239752) (lf 954870335869190202) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 9150539910550412492830) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 6494019602851450667020) (lf 2023635) (lf 2023635)) (lf 141304291852480)) (node (node (lf 156132396138508) (lf 6641602564839673528336) (lf 156132396138508) (lf 156132396138508)) (node (lf 9224227823600260169882) (lf 9150368781461153497132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 6494001601647080685604) (lf 1990819) (lf 1990819)) (lf 3391821))) (node (node (node (lf 1006706695) (lf 1144003925214478352) (lf 1006706695) (lf 1006706695)) (node (lf 1044931881915941000) (lf 7379472332187444281368) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1026930679425286276) (lf 9150485879449511854132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657395038999347280) (lf 129757942186040) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 43433863553039) (lf 878307491996762156) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719401) (lf 6862963501421172195358) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 1071933684510777356) (lf 1712209) (lf 1712209)) (lf 1153058410315186392)) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930803) (lf 7084333443002902364200) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368537) (lf 1099008060846669836) (lf 14564368537) (lf 14564368537)) (lf 3473693)) (node (node (lf 532505) (lf 9150368766067990708240) (lf 532505) (lf 532505)) (node (lf 35738356211759) (lf 9150422824656682041388) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040927463) (lf 1098968476816965668) (lf 16040927463) (lf 16040927463)) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 954870333587488792) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913991695749628042) (lf 7084360455804573614104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485861384) (lf 7600959378354602573878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528305913909) (lf 9445831948510564352062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198697611) (lf 927837191689322542) (lf 113811198697611) (lf 113811198697611)) (node (lf 106114751783057) (lf 6862999530218191224862) (lf 106114751783057) (lf 106114751783057)) (node (lf 696403) (lf 1062926487000285192) (lf 696403) (lf 696403)) (lf 25502417018)) (node (node (lf 12282159251) (lf 6420151563962208682000) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 7600878305864728363048) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810587) (lf 1062939681945321492) (lf 1810587) (lf 1810587)) (lf 3457325)) (node (node (lf 8412526040113757855906) (lf 9371765723749927010320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691405495) (lf 9372062976718496792620) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474212521) (lf 8781505954281794551846) (lf 128108474212521) (lf 128108474212521)) (lf 3441009))) (node (node (node (lf 7379454317793297612932) (lf 864777994370547742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707655931444491223180) (lf 7822257240352062128152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 7822320309438543102010) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 1153051262549229672) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 1144021519816441908) (lf 3288473613) (lf 3288473613)) (node (lf 102816485367955) (lf 7600896314765679738910) (lf 102816485367955) (lf 102816485367955)) (node (lf 9002984002601856041108) (lf 8781505937789120135176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443678910)) (node (node (lf 972861642219094152) (lf 7084261372214724771856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279021593) (lf 7822320299542938452008) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671632) (lf 129752304648212) (lf 17181671632) (lf 17181671632)) (lf 3522875)) (node (node (lf 8486322021408760414342) (lf 9150512881256066826256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015642808479) (lf 7600896323561772761134) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040943819) (lf 1044931877552980016) (lf 16040943819) (lf 16040943819)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p37607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec629985d10d593ebe76e8b350e1615c40c88e9503560fe405c80d7164a2cc430e86ed1012204440587e30ff61ebc041856d1666196c78b40838af63b0425f8083165d3dae2b883dd1ed53eb6274856a9f3f022c0104f378a221172791c68f0d753b767cf8a211e6e3b7459b8f23037a262c2a1871d1e72160435c86bb1666136c2e0860b165e179c21887051eed077e2d681de9f570fa47d4804103613e7e79b871d1f3d3ea61f48f671e1a3e9e0c680209f3f3e7c5518f230a961aec2938f371dba2cdc44c81b71e7205f40c0898b166600ac03a8b2f0c1610f47d2c4311f431c147354f9f9e46152c35d8f371f3e2cac76e8b371e46152c35d868f16520f3c365867b0ae23e847d1cf970dd13e8676e8705166d3e7e2938f9d87c63a5276dc4e51db53e6e0108f91831e06aa79bcf910e022cb476e8b370d8a3cdc5948f999eaa3e5e404880b1f2b1fec36f4f919f222cb27c9c3f51d293e460e081b9037e262c5518a210a8615f40ab85810abe3e3e0d58f8d821a06023bac7f10ee93e2e3ff87fd0dbd3c6e78d88089dbb3c8c3458edd165a1c642a186ba9f130fc47c3c6f90ad206b27c2c6cf0d9a16827c1c03102823e0600c80b49eff1b441fe86fe9efb035c25b4f7b89ca13f27bcc09d022d13e627284f89eef16ac7354083888a129a040c081000e020a7bac5a70bcd3dce31086250b413dc633286690b413b762a187170afa1a2c2ae86f70abe15642c0889903722a8c0df81c11442262c0ab84db09b206ac29480cf1db93dbe36486dc9edb152c0be4f6b8c321baa7b4c35d06893d9e1f48f6582c606b27b1c67b0d7d3d862a58f1e9e8f137c298812d1e8e13d27afc18f019206aa3bbc78f0eed3d7679587b48bf717ec12d4f5b901620227acc68f02c63d5e17c83509eab15c434383c30dd13d4e2b8868707b61ba2791cf23166619ac1d98f398a7a15b479c4f518d0e0f0c7974f4f888e11ea7a6c7ff0ff93d2e4008f3b09e93d263db86dd0fe220027a2c2f3064d3ce638e857c9e47137c32b8f23166e3ce42a1871d1e8a3d24551857d0abe1b147a58a210a6213d43dd87d5100a1c1436e4f4b82ae05f40d6833707c60ec27a4cf450e3a150c26f8f4709ea14b4597858109b606dc4c54f478f761f5440286c50dc13d1638e854309be04a40968a2102fa05e42c0852700aa12fc35f85cf08e22cbc296843109e23d0e22f8f418f6a3cfe3ff87949e7b152c7924f3b8fe21eda79ccb2d1e462cdc79b8b291e630f0c7984f37965a06e45518f35875e3cce1fa81631d293cc632b86871e5f15c436287071e2e1ba4796c7fd1e571ffc4064f238d163c8c3688f29165a1c5c37c83fd03722a8a794c6d10d161c641f286f89e471a2c1d783b10e320cdc3348f23144206d455183f11e4f150c37c855d0af93c8e38c868b0a963c8c35f4f2582ae05f2791c5810afa05e4238855d0bce3c862df86f69e3f056c0be4f1d89ca199c2ff85a08e971f543a5473b8ffe1cea78dc80b0f053c660ad869706a13c5e3838f158d8a1b72789c1571d293c463458f0f8cd614f435d4f0d831e06b20ebc02703ad17362448ea68b9717342e585289e171b44784c6970df11b060e785cd0d813c1e01880b48e6f1f5439b4f05849e0eca781c52508e93c062d385e496732c9459c83a7167d3bfe2e28efe8c1b16bc30640b7812e15aa059c0b3001202da77fc04b04013bde0e98ef69dfb16d43384efb8bde0a3c042824a9df306f44cc4ef7824a0cc476c4ef5800e0502779c1a315813bc604580b48e9b1d4c3a64eef8a7614a2776c5a90bcd1b0602881fe8d731ae428d86c09dd706540c980209dd3165c3034ee78c0615aa772c1cd006e0ccc0f247698ed21fa43ab4ee380a214a2770c5bf0bcd110621484408fb3012c0fe47238b061c8c3ec4edf885601342598edd8b8e11422fcc6070bee17e42b547f982ca0d523aac7f90ea91fde214803b0b7210fa3a9c7f70ea53b6e2b684fc9db319441854ed78c0a026412e4ed58ada14e42bd460f84fa182e30585870c1d1d1640587449da716ac2f140ef8b6a10ea076c0ed002203ba768c37b06ca0df45134ecf86d20dfc5364ecd939e19845014ecb899a17447364ec9966a17545e84ec7847a08dc2d685e2955f19442d4866e8e4f02542b547258fde1fc43c345ed8bda2abc2e98b148a271fcc3fa87250e4e1e6439b845d0a2605ca762c4e509fa13ec32b842f0d5e117c3f98ec38fc61e62760c54109b615ea75fca170ba228722f6c5d50ba22ad22f5c5ed0b0a17aa75ec4e50a7214a2152c2a51d7718043164eb99c0218f471f4eb78daa1b4c2d04eb59d3606cc23ec18f00411126224844b040111de23e851908ed17fe2ff85fd0ad53ace2a4817e9d6315240c04eaf8ffe1ed239ec7b70fe21cf224ac48109293ab624484bc8f631c9c3d84eab89aa3aa622384ba9d4f111c26a84b69d4b1b4437d4ea399de33d410a8cf68c63180412f462f8c62163c3174ea18a96060274fc189070d060e302856a82f3060c28e81789d3b0e5c04b825c9d3705740c681b29d330ab41004e978b52178a74ac19103593a4e1ac83b71d230bcc1a24e8f8a46146c03c84789d1b14dc1b586a89d17137c28284f486df3a2c1b78c5b06ba30ea745ca8b14ea0d64533436f86de0d8c614408b8116023c2b54309824a0c22744c1c503ad) (ReplayFast.packedGroup 6 0xdfc38785d30a261ccc5e387358ada020c76082928e6714dc32d84fd07521aba289cbc90106174c38780ef147a0dfc80e8bc300b61aac5e383af0ada14dc76a8aaf097e3b1409481730a261cd435687e30a221e6422e46ab8a6e04b427e86ab0f6a14543ff873302e51aae29b865b09fa0ea43554b2b8192033c0104aaf829a053c7dc8ac089fb14dc59540ef8a8a03ba149c9a505de0b3c14940ef81de0eba149c9a50c1602cc0508d2681df40745e480831f9a2b040db89a501de13942b68ed51d8212fc26c8bc3178a111414986570cba40ac27e42938a66174c38782930ffe1fb43ca87dd0d5e1174112864885271ff437140ef97922f1c32d901d0da2020c2e9860b01de3b0426d8fe90ab6157c17483fb1fca3c4c5e28ac1098639b473b8e55155e068c1cf82931aa103be5e38bc90106174c45f8bc30bd610c473e80ef1cc540ae09e8ba6a04f0da434186a8a03b2f240418bcb0e0619fc80e8a3d06fe3e6c5e38539204d40a638f857ca03b2f245e5867f0e061b1404190270a5614fc2a48bc71786196c2eb901d0d49409e5e48bcb01061c7c2e99027178e15b42be50278cfe1c0c362852f204b196c811c6a50fda40863ff87fd0db5407e33f87030d8a19747dd86dca03b1fb480dc7ff0ffa3ef2598c13d16611c96392841a83bf07340ef5019825205f280bcf1b08354056166841aa02707a46e850118fe21e5a3a1c78f0e85403e0e081bf12b9202635687eb101615c440486e89e571b2c2b883cf0d0e1ba23becf2b0ef9403634786bea0171b2c1e78fb6a01304740d5805f00d2063423e5007837a2692802c5451d8215ec5e184bf09b22f1430b8445090212827bec44709ae3df2801c36920031a0c3564fff88063c227fec7a90f253fee0738ea89ff3137c279429d853a0ba27fbc4311cc93fd6222845c9fe706dc4d24ff18c923fbe3f78fed8fe21f7a390c68b0d75001600287d30e413c661fb8f189fd719ec341852902b62eca7f4c54900ea047c08e8089016a00d401884751fcf14940bd472d8e761cb27f2c0d91d4d3f5635686171faa1fca7f1c7d50f753f862a2857c9fbf013407547a990161ea27c6c1571f193f762b8867f1fb917ee0e885fa9fbb186432386ed1fb73d6c3ed4fd98a1614241a44fd789be14bc098865f09e93f5632387e18fc61f827e9c51d1fa3149c35d4f1985f23c627e7c68b0df13f361fe8f129d47055c0d5818102fa03247e6422b9ba608ac7514fcd82660a327dfc1e906911d8e3f187629f6713947d94fbb8d520d3e1a787fc9f5f3d343c24f9b8a6e137c096865b09ea3e4e1d486a89657137c0968b2a9ef304fc09b80209e6f06440d94f0b8a4a148c1a84edd87be1c6c785434f8ffe1fb21a6c34d0a4e0d3a72cc7410faa20126b3c6c5112f137c297865b112d2cde3648b358cba1b72599cf370d492cc60ad8b2f8a7e05f2596c4df1657196c27a4b2587ee3c2a551c0b91ef128862af8f6493170fdc7ab489980ea3ac244bcf4909e90ea675787ec851b01a402f80208107020c76e8b35051a2a8c2b981b9036a06dc5968a211316056c2a2818100ea2cbc1d48fbb0e362cdc2f5867f0d8a225c2bd84d91f7e2cc43ed86171016202437348979dba2cd42ba860b1d950ea676e870f16690a360418edd166a225c44c81631f262cac1d483e91ece06c4786855f1f3628840de898b01aa033c06b8ec1164a095c1d88e590a3614e41a8835516660cb419781fd025a196c6b38d850b920a346cc4e59965e2c9476e8b350afa1c6c2f58b370c5e0f4c30c8e589f37058c7c98545030205f41d881391f550ea604181631f26225c44c8b2d07523ebc0e081bf131628847e6857b030205f402f8069021a04cc7cd4e598ba239627e6c08302c63b7459a855f0ada3d9c0d68b33165a0ed4201865b166e19fc7974fcb868a3f261c387738ee63f1e3ff877c9f8b137c21884f09f871b147a9477190161dc27e0cf5b0fd51efe40587bf0a2d3ed634886950b411e363c7878c965320443d7c7e30f5d020e59480831f6a2a8a748c68306be3a427dacedd166a06e40db81b5165a262c51085451f6a2cdc38d870f1f753ed60db898b1dba2cd47da86c51ea6202440587db0ff63efc76a8fbd16653efe76e8b35097e136c26c8b2f1662174430b863e9f7b196c36e4fbb9dba2cd42c084db0c1617ac59784558ba239fa041cb29010614ac28e851b1f5e2cb47ce8b2b0a82151429c8b2f14422ccc26f812d08aa2cdc38d8f8888ab3b7459a836b02a21a0c2b886cb079e3ed43748809101e202c3f887eb0e621f0c356817308aa145a7dacedd0e122cd27d7c1bf0a8a2882041cb291f5e020c59b83f10e3615f42ae855f1f471be4593c5270359020e76e8b350d0615c436287030106262c0de8a2102ae3e7459583cf0dd22024406880b0ffe1fec3be86dd1f6e195c32d8fb5164d020e76e8b350e061b142b8868301062cac1e78fa281073b7459a87030d8a15c434181911f3a0f8c0ab81af144202e406a80d7164a2cc41ec861d0dd22024408880b0fc61fac3d78e8d0106196c2b68b329f6f0bcc74f4faf9dba2cd45948683165a07040df898b1442055c7dd8b3707863edc7d783a89f770ebc7dcc3fd1d293ede0ab8edd166a1a0c38583c31f5e2cac3658f551012202c3fd8f170cae196c7dacb3309ca15b47d9c13d09f9)) (q (ReplayFast.packedGroup 6 0x196c2e88b328f2b022405a40ef81de28f426684c317862f14760855b1efa1e523f1c1650fc51e4e06685cc8ecf01dc2a385e1206903be68284db17861f9c5e485d109b22f142408445147a14d407980ef040622f445c870f0ece41cc5e3856d0a7215f438f90650f261e560da8ac08f27186c5cb80d50c22186c5cb8405036206bc29385690dfd1d9e38785d10902111429a816f02da11743c9879520223b0c3d4879f0fbe1fcc25084930c921ab430d86150c2610cc33e876705a51f9e68284d9178a120426d8bc3088a28f429a80ef0a8606d45608cb900c201ac086905f20e62f1c2b6857d0e021c5c5e586c50c2e1f9c836cb290941417e6828cb90222182c51e816f033a34ba65ccd0509b62f0c26c8bc50c16150c24084450ade28f429a906d20e62f1c2b6857d0e2e417c5e58cb90d8a185c25087ab0f3e1f0c0cd8496a0e710c47fc9071892641be3d187b8a0db182c51e816f20d705b467e50698ee23a42289c4310a263fe2833c7c910254196250863f20c71ec43f24aa389462a8c24b4aaf88b22abc2495061824606aa82fc44509021c0438b8bcb0c2e12843d587a90f3e1f6c24984570c7d417633f90518d8a1ba27d4c56709793cd60d58191081134160778a3d1f5205c46828bc906d62ecc0da8f351581341676a8bc70a86160438087171796182c36284f320a2341282dc67b20b3173c35e505785f6049a82ac5b5087d414e04e80b9023119e61d484f08ce719e42c486728b0705740934005800a160a828c0771785413e36586e8a09b16ac21f504b83da0d523fcc1f10ff1411e82386a4a093180412e47678e461d9a2dcc03b0b720792823c51108b1411624084a0a0870be41a650418f52128281fc4f91ef604fc21f4fdd8aa21b7a7d5c039087d3ea63058e3c9ed718641ec86ec9e3b07b41a64ecf8c2e128274cc6c51ed5202e34786bc8fff00ac01784fa8fe305943f7c0470a511fa62b685788fcf22ec45f86eb0dce0ed43438eb502c62eca3f1c15f00411f5e26187d5892612843d4879c8fa7198c78e47338a7e1cca3e8c7091fb91f3e0b18fa88f1f058c7d544358e12359a0ebc5a503ad0bde1bd8ece83d7073c74c41cb83960bda0e3c1c703d5092e0e4824a84930724124424d83920932213c4270869128e2b784a289eb137c27a44f189be13c227bc4df09ed1ba62b886e8834b15cc0d246eb8ae21baa373c5710dcd1bbe2b886ee894f15bc25344a18ade1282252c56f09491dfe3c7877e8edf1e3c3b747c98faa1f223e2c7d50f891cbe3ea872e8e831f543a0479b8faa1e6a394c7e90e511e8e3f187a28ebf1f8c3af45178fe2145a3e3c7f10fdd1dae3f8876a8f871ffc3e1479f8ffe1e7a325c80b0c951e4640587c68ef7202c3bd47818f021e42395c7d30e55192e3f3864a8b071f5c2c145578fa2155a3e6c7cd0aad1f2e3e585568f931f3c2ab47c78f8e155a3e1c7c90aad145e3e185168f8b1f1428b47c18f82145a806c15703591bb62b886ec9d1b1a0c7464eff8a96403277dc1cf1dfd3b660e48efa8fb3073c3ec465583a63b62224c1cf08910a962e482a48c63074431841e5839a07920f1c1cd03c510ee214843a89d313a432a4e9d83a23a72093c4eb024d07860e681e083bb07340ee41ff839e07fa100c1cf0401095e0e8825683fb073c0fe41fb839e07ea0fcc1cf03f11406272850089f7139427d44ff89ca13fa245c42d091510f6214843c887f10a421f44518856114212fc1d104bd09660e8825884bb074412e425b83a2096a185c1d306150c360e9830c860b074c182430783a60c1a184c1d3061140f60ad8ea09daf074476b503b82aa05ea81cc5410af940de2a1857ca0270afc8095035888e135c23d50338902124a818c0d5205f06441fc81aea00b3f043544f218806288234ac6951e413fb6293817c8e6b111c29440ef81de0a4c29e80830ada3b542be84bf0e6a1c5c5e18bcb0baa15c47f68a3d0a6a016c0de89a509b22f1422284810c2e11747fe84a09fdb03bc149853d0ada15f438b8bcb0ae21c047f6815702b62b045d981b71f86269440987b120093fb607782930a7a05f4779c13d07651cce0be8181026a0a32355c4670a510a763308732852703bc35585471fda1c0438b8bcb0ae21b14816860b05263b0426d829d1fd228f40da8f9715821b9c3758687076a28845d9429d9d82157c2ad84db05d23f945e284c31cea0a7c14e8d511caa06bc77942938526020a3fec6c50ae2137c36d87fd1f8a1ffc27a880d0a121b9a816c6110c2e2f1422384d5096a40762ad857a9fdb03bc35585470106160426d82929d8b01d40ab8eb08d5703bc2a18bc71d8a03bc5e1901d0d561eec38b8bca8f77133436284f28f2f3fb43cb44f38a5a137c218902d09e61eec3ea88050dbd40b60ce86df2057126c7bbc8050f4b1f543d246ab8cae2f0c35586b90d1a182c2f384311eed40763db871717963d2c7e2c6c51e913d2e2968fc48e67137c3994f3f9fc62012762cbc301de2f1c380870517961a2c35587b78a5a137c2c084bf086213c43dd87b70faa1fc440287a1092615443704e6d888a125422d8aaf9e7e1e7a3dac6110c7d1e660ad817e8e671b740988f4a8d57195c35d45139e821162077c083179203bc51e85130d5614e45e346ab8d5615045e146ab86fe016c2eb86aa8a272f240778a3d0106) (q (ReplayFast.packedGroup 6 0x1b24748517187c606ba8b7c15d1f3945b6354916b869e1b8a8b4cfd702623d128b3d00b0efa3caa8b2c4810949458e3878e5ea2c3159437d4ecf899a12042228ece88df1334237515f836a2c7a8aec0d5035d13ce26684f29f9306f45034e9185e60f347e48e90a2b7182c74351598a5e14cc5484b278e362c9a8abccb322ab186c60e515387da03540d84b27964e15f428d851d1f111f163e286aca2a3150426d847a964f157c2ae83f1164e0fc437c514f8ae215bc500514d8e1e36728a5c70f1f3545262a084db0b01451e2e88c40a28b1b2436f514381ce06ba748c1531d214506245856aa27f031487bd0f7034944f630b909ca27719846c250ef886243ba748c3cd1d2144e63e48804a26f1204832476d81e2136407443278eda0c9a7a2c76d1e8944d628e857c8ecb19743b251338242059a898c03703cb16dc0f2512fa25e0f741e98aeca25f2b3c1ea8beca25b44a41e783db15a144ae8958c5118e20f4c5fb512ba252300c1e68ad8a2530f5c1e583d91609449e03b8476a24b00e4220507381b204722e1c68714e911be240907288c711bc23185288b83170c2e08528a24713347a15121892e41bc27a41c98392098c0eb511f8cfe1a0c4ef511d88623fe2802c6c5200a1ba288dc67f0d0631ba88cc67f0d0629da88bc8010dc10926042828304911dde3bb8814a22b14bc889c65b213d1db67f1876c8e9f1c8c3a751119f823caa887c65b185144363fd87739eb63caa3b2cfbb166d0d160a882f3079e1a1c805877306891d563aa8764a21701e40ad8eb0a1a3434423951098d8a0f547b78f2d0dd1052e1bb8d80828b052c0058144a20f196c35451058b8a0802881cf4d0e8d0c0e18182f90ced4406004807aa1ff150c79150fd8a5a41ca87dc6190dd9019e0338020a1f31b1414e50f7a0fe129a87ac55b0af143ce36583d30dd143a6046825aa1a300bc2205077885a15aa816c51909693fce3308f6e8cd31a3c38c872107d61afc37c86fd0cd23fae2df8f849de71afc36786cd0b7e16a42d04e6d87a641f25e5c2db179307b411c4bc783de08da5e1c3ef0df11c8638c87208f6f0dfc2e986ae8f03178435f44cf87d63e1437c42938f021d3a077c4cf0e0203bc2a2857d0ada0a4c5e3870f0e0a2f245e590db0d16195c35f85e10f6e2f0a5e2c6230c3e16825d3c5b1087d144e0988512917f008406ec18f01ba06aa45dc5d10a6619fc2b88481088a185c25087ad0f5e22fc408854f0dcd133e07784cf1de622ea560c79b1009269630b86c51eb6429c37580b9076a06c245dc0ef0a8a133c2b684fb1ef616d445d80ef0a8a133c2b684fb1daa11ac0bc48bb887e1fd63ff81788bbf114429444cf87661fd407785450bbe16045e38139099e2b047f984db0c162f0c21e84311cd51fd6077854521d21fd22efcbc701de15142ef8ac102ae0a4c8168129099e2e9c7f5852d178601e40c044cf852603bc0ab8bc70a8a22ec0c08f5f031e015403c89a503562f0c05084cf01ba14b42188e6d178940b607787fd8a8a05f22efcbc701de151487481290bbe2e9c3308feb0a5a14bc5e18bc90e2e2f2c81687fc9fd7198427a8bb39e76200437145df978e43a4149812901de04e45d98bc50bbe2f0c29684cd030e3fac2a884f28bbf151426a8079088e11d42ef847a9767061c26f80ef0902130c7f5852d0a5e2f0c5e480790e2e40f45e590d117653fae7f5907317853fae26f80ef0a8a01e475885210a4a056c5d990d117961c5c5e4865b1fd613d43dc8eaf0f461fb424990770d4943c63fd86daa1df13c4837849aa1db1e9440950eb89e20ea435250e981de0a4c0bc80731fe5439e3648790a1a315cc36290671f8522fe808851708ba053486848bb81de151445d88bf026604e4010829300c606023facf2515811f163e287f4a1cb16a474b90e38b2219c2870c5b50875437e059860b210143761c3877f8efe201a86dc7170e4143663278670a1af056403e50d586be1aa2869c6d10dfd434602a8180a19f111c25a50cd82b60602865c5d306ea1aba864c551092d431e03c8178a18b12043c850c3806a10f2860c4452089034e0698020a17f036c070802083d7012c0f550bd8bae400a85dc07302f142e603982dd022d42de34586f6a16b01cc0c044e9860613a27f3c5191fcd42ce3439050a16317742d047e7a0221f1c3f350af8a4e0602856c157030142ae2178478a153173c32450a79eb61ea436286170dce144425350a5808a08e2851c42f0cae13e2803c523097928f620181ac81df28f40779006a1431ebc40886ec9e8710c47a18ff8a13f3e4c27a509d8ae2054434387c510261b9a84dc4a116521b9a84cc7ff047d02c604480b0a12f04bc33084f4a12b058c34b840306a1424e34b84030dfd424624b87a30e7d423e2f085dd087d4236020807aa1171c3c362907b8cfe41ea844c3fd2109421e03d80130281421636886f8a10702cc840c0a11a8141fe3d78748a0fb1864375507b8c2e1b9a83cc5230d7d41de21785cf08f1177e2ef8440a0eb0ffc825505f8aa21b9a3f4c5390fd1415e2a98498a06b20347a68f6ea00314dc1bb901e9efb1b1433f86e68f83137c23d8477088610bc3e08eaf09e13d0600c81409a0b117c65ccf4109e12e5e0af90568bff1f7432244b18bfe12c42454b3386d6400245ec445094522e6017843c8fcf) (ReplayFast.packedGroup 6 0x174473d52198a7215b427c52178b261664314858b0bc610a42ce866f0ce214e42b684fb027a488490c92171cf7185c73d51a78b3a162c276866f234d489621685990856164c26c9225096d469e2c585930bc610a42cc8629234e10c47318e670ba2255c30b8948a34f250c4a2893d0cb6185c7414fd1885210ac2c9858b0a82136c239847500ee179222ac59d0b26162c8cf91490cde178c7e88455127e250c32d870f1d0d1156218894d0e1e11527e8c4291cd6398c31d870f1c16250c17385d511552f0e91e871d0a863ce42c0857d0aba48fc7e88bc30c2242dc923914909b20e9c8d392492499493e2188d34a49310a49249207014e34d2924c705249149364628617119949262149249240e39aa924c6170d8a251c279893ca48f48f49188705248e0e9c92452478036003c0579243814e35025e1c71d0a863ce491f8fd10afa15742c084bf24862f0c26a84d9248e195c1d39249036e20cc41c924b814e43ba924c1b71041491e2a1871d0b0215f42ae92431786136486d924724613f46007859d003e162c0a486771fa23db2923c6c50e0a1aec33d92459f2e1b9a5e1c5990b262f0c3145243a47e1c742a1857d0aba3ce491e800f003e164c2c590b7248a490c8a485e700e642ec0c08149066e3f42922c71d247e3ce42ce858b23761ae42938677066e1ff2921d23124831c14742523f8e3a150c2be855d0b023ce490d914909b22f0c90c86c5036a216442f84f30e0a219a91ec5990b16181a91dc68b0e3246ea91cc3ef084948de214859d0b1614fc27d84f9027a19c291ac1b7107948ce09e921aa46306dc420522f927e251421a89429787164c3458719178548b62a58720a45705d4294522980f211e2913c4311cc5489606c862b096935861918d8106223582911c62b09792f0e5e186f6a44306d490fc8630ba2216290ec61b0c2e23b290dc1b5036e206290cc1b510cd485e0da885a88f310a4215854908f148568bb8eb087370e6c2b552138e86067a908c4e70856483634b920ca41f152c273842b0d1e48360ad8528a417058c1aa4e279c6237141888e26a41310c44995207928a10c44a94797898e3fd43cb8648a40b033424484b68bef46bc30385f70ded480e29a812d08dd3d267a484f499d31344322420999d208249018dbb044a33b2901c2091b5948062b684faa3ff07b41f98354a3fb1c1c7aa51fb87f64212858c5db216117f62df85fd0b413bce2a187170d16436c37e8ef30df147e61658644a3ef47dc5cd80bb135147de06280bd133946ce04986012365444629b9111166547d629b868302a22ccc1b587eb0ee20d1a8f9c40d03da0d4a8f8c9eb079a277a8f7c3d1159547b60e8825d0b3200823abc08d04ad1ca63948756a3d716b411991e9805a07828efc23123bd479e0da8856a3cb06d454651e3961610c458351e1836e27d28e3d1c7161d1da61ea8c4a83971da40e551df8b8a01140ff51dd8b9207ea5cbc133172d476e02581f8a3b3302405e89b6a3af0f241ed8beea3ab00ac03e51d3808a07f28e8c04503f1473e02285c503f9473630c8617168517c62f885f322721b828e5c3c907860ef457651c987b60f3c57d51c7879a31ea8e2cb3d16920f5455251c393ea17be0db8b0e85a717bc16951c1836e26628dfc9670eab06d44bf4631812618c2141c28305a71d5416951bd8b921f623a6c74d049546ee2a586bea3730f4c1ee8abea27704c489d51b7935a06dc564513382ea44ca8dac0930546096a3aac755049546ce154825a868b0d741a2515d87da45728d8c67f0e121b9a1a5c5270dee1be42e482ab069608025e1c599232e2f0c31441a9835210928ccc029020a46626d4c31d062636a26d9d1b1063a0c4c6d951b19b7a0c5c70f51af8bea181a7dac04302ea3ed282ec70320b943be29690eea35b169c2d786b6a357048c04880209cdb1b2c73651a982c60fa40d84db58c2e3b3c34390a08bbb177435e446d805e16ac236843e99df0b5c3154295852a096a104c209040e087c679420999f608246ec4ceb8ba22d42674cceb043a08441148ce899d733ac111820b19dd33ae6da8ceaa1d318048744ec98106174c7644fb5805601fa481c107022612da480c90112063ed28d3c01b001e02d26f6c1970ad51dbe32f8fd702621ef43b783289b4f37b41888da6a34b180412c51738e7646826dac2171b3d36c6574917315ed356e00c814886470c8c6d88db50642356a6d8c31f063a35e2191ce211aea0c8c6d851a3806205228d0c0a7033d07ae2e481eaa33f15b429c857c8b871b9488c85c2a33b1974540519b80720082827c67f209d466604480ae807700dc01d84faa32f164c2cc862ca32b1634006859f028219c47bd44a18a9a12828c9c551094146460d885670a4a12f28c6c6c50a7215b42be87011daa12fc240908b101a1e7c7a6918d0925463e40887af1d9d463685186daa1db120430b849721da1b9a2dac5390ada462432883090b69462e2d78670a30f13e48c38f7a8b6b19c42da84faa3133dec27c8125230f00e40a05185891200828c1c3d920d94606018803509f545fe3e386aca0db1874222848120da1bba595d175165611f68ba81b1035e058423e40d181960344010517d80d60184010517b811203aa8bcc191035d45de28e852508f145d60c6815d035945ce1798b028b0706342c14e918316)))) (q (q (ReplayFast.packedGroup 6 0x1ea43c893298a1a4112993c58d0b3e19c2992c25f04fd438e2c290e2a1bb43747b753238b1616743385177a2ee05ea972c58525c94c866e592cd1c7d4c7e2c9859d0d363fb298ec58b0b26178a77dc2371df608fa98dc65b188d488e2c9842b0b3210b4911531982b2080298bc58d0b2a073c0e685e30471427e297909ea62b0d541a68693061549be0b7817124dd4c4e2188a7ea62300dc0f1530f88e217aa986c4d720e54c2e2c385890dad4c26092830aa60f13347f853059c024c0e6de82691a5d1f462e887d0a6031fdc90c52ffa4324bf632686710b0a1a6a97dc1f903f6013c2e552f9a09a1fdc85252f78a723b6c82a9200a5eb07f40278350887f11ac3ff843ea5e70b2c0518d26a5e3112c7774bc79dae15aa030c061178d41ae672906a9d2f08fc11b85c51d2d4aa638d83e5255215f2517ca2f06fe0dac5b047d1858a1f42977c5d316fd48ce919880299d7174c675504d88d24132976c52f16594bae36488969e03169c9728f00895312a42b552e986d630aa2d9c5b303c54b9e2d385e325cb163c3034a2f945e0da453952e389b2122a970c5870b2e19c296fc0bd09454b76774918aa5b7193c36b858721b147c68f883d507b6274a963c6c5258d4b6654f843115294b5e38d83eb1e114b56341867f16c94b4e2c385970cdd4b4636486c516e14b3e71f8dbd044633f2672c16f02e23392966c2191c1d4b2e1a6835502be0c2a95cce011c7e18d47234d7f9dd24ae26bbcd7f1abe0c446bb52c98bd639fa878c6c921ce43c2963cbc320b94b1632892a49dd316247744d519aa2068c72a506ba0d635fa961c2c71c0d4b06299916ca1cf15cc87352bf86be1d92069c3770ec9033606680d2a57b16dc0f152bba036203295cc5af0cdd4ade06c84b8a56b111c77742ff849e0ac2072c5d708620bfa06fc0df0976039401052b387ca3a92852d0a5047d4ac63398d80a55f451412192aea14b429403d52af8efe0e22956c3d5209d4aae1f29084a553146c84250d58d064352953c04500f94a962db8670a547173c23d52a184860e2294fc7ff02f54a761a786a6a5370b0c1dc861b0836191c94cc7e10f1148d61e083bb18a5472e8e5923516094a5e20d8faf0dc54a5630d929320c61912949c61b22c94a46003800901d13d3e2a084d51e9d4a3e16682d112b53fc67f886aca51b0b341648082a51739dc6c584ef1cc14a2686486dea50f1f6c3ee8f5b0f3e4324374444d8d32113475e40678a821354223847308f600bc03352858cba1b8a821c3f320851f963d287e4a5071204222925ea5031a0c33f8c5ca4ff197432d8c38a077076411b4fed8856139c2944df5815202ac01046798a7e04d481d42ff8a5e19e2093c2ff024d37366e68e1704c637d2688cd2909de3442093c155024d396e28d8fec80a705640294d019a02396c1118dc8a4fb074c0e78352a42f393c6c184ef1c7111e603a921708f148d61dd9234a4f711ec23a85ab088149e6020802900f949de4068fc7070d410626f87c29fab185c7ea86470a0e41043ed5275a0c6191a7eac67f1fa949ce29984310cb632e665c8458a4e304f485d4433899a10cc24946a78d4e1424357526f899a17447a1526d8cfe1974797526b8cfe49a630b86ed1652459233cc6790d5d439e0c590e6a097056c85a4ead88021a5c0ad904a81bf037c756487790ea21dc010526782b201940bd52658c2e2bfa931c3bd24b549861fc8e94a26b06bc0d8855f226905b6266816ca4bf19fc3658617213505b621885371f6217443f687f31d5e3b0c7fc816d08bd49762e884cd09021114832525b8cfe196c79752598a8213542bd5257836206bc28e855f0af549560b183ff0361494e06c86270975494630b924d898619122b3c4d90af6146428e84b70ace06aa924c595039e07442cd8629056128b62e985d1145948d61db83bd15f147f6217921892031a5c4804eb99d7238f2891c52d2245475e38290a68f6f14dc3db4f438a5a3d0a8e4c3c3239144be1ee91d69ed71a1c7b5512da25e1b948964e998e0a3a62599c5371665192e270864aa2b31c2c91a51338d8a47f21a5c04f0695010e0219132852b180414a50ff8a6e456286dc71d21fd425e2a190da947b058c51e41d78a62425a0e2c1c503ad491e0ab8f9ca40314e49005131867244c291ac6cb077a48d291fc15b0ff948f630b91930dd548d633f86e8a30b12ec25c844f230948ce3f086489ddf13947774f938cb63e4c27844b18ad60254258498b8d2e262a7ddc67f1f763c52918c04708c211423eac4810fa91f5e24087d6a45f06440d5522182ae06047af828ca437139c215854b0d1614a247bc65d0cb623da90bc5930b161792876c0730bcd40863308f489cd33cfc27a4bc3a0422032419c4c321d91156214859d0b162f0c22a88330cde19c429c856d246613ea419c455178648f441981b7246a39a43878835242e48c438d8e86a42f1c3c84591a7901a39ee7a68f1490672f0c22a8e7b08aa2f0c91a84551cd220ca73dc4290856164c2c5854109aa11cc23a85e500f2486a734c4292432196c0db883890672f0c2c585930bc61c3c214921908aa48f47438e7d1cd21c6c2e89207106648bc36281bb02521b6c42c87fd0ff6056c7ad8fc3121111565e1923d08aa1c6c9128fd10b261664314858b0bc610a48d392172432253449f8953128e) (ReplayFast.packedGroup 6 0x112e760855d0ab61a748a4871f045e01d426d81b91db61bd462c854516ee174c7df8507089632648678f4f26be188c2d585e488971c7c03a89311266130c24090650c22186c6058f01027204cc93d852308961bfc9c783fb075d3c0603a817b24ce3f9c0aa847508f649ec9c78f01006a03bc85cc0a71a713efe1b485d30ab61a0c80187eb27ca1dc463b8fbf18163f941d28c9901de130c1638ff08deb1bd49e886f50a66114c117854520963b6c0dc869d16ee4bbc26690cb21721c7c65085811176136464c50cba4fe30e43f1c7e3271942e626689311266151478c90cd1e3e31dc02a806900be04cc36480210dbe20149b1879b1932117426c844324091bd61178545209606e434e90b921961c7c8a48c9716e619fc2e986f4a1971514825815b1132196c5b990cb186a3f5c1d4938ca1973c6478f937f18e542e6117815b1db606e444c8c928fc71fb47a692848e6b01d435285cf113214948a8445b86ea407a17ec4450982116a117cedb036a06e42b98a890cb614bc9c98a850a82136c17e822f14da054c34186f50b9e174c3e0807714551bd6297865b22d61a9217eca5f27c23cfc7eb422f8d3a3b6c0dc81b51512196c9c98a8522921c7c34b8ec10abe157426f885510ae08bc543848121e229e41fb82f921a60e7c152834c845f1a5c760855b0ab2136c2a091490d3a111c3c98735096a188c3f186f500da3d3c23a85ab006a17945e2811f05fa08bc1a64edb9daa136426d84bf0d3a4cec29c81b5037215cc76d93ed2196140c28385331922061c24090f118e64cf49a28c35250a4e743fd88050fda1eac3c887a5271a4cc425190c916e6301c05c809d21714d1676a84db09b2324424084bf24e204f45b993832402174c353842f26894cf6598904b0d2e0fdc5b9938721a6174c3088feea19706e40da869d26764fb476a84bf09b6136476d90cb267a4e242e893a10d064fbc35253a18ba24f8c9b18c569b1f363c0ce8d3aa713315461a868326970d7c8b6533d9daa136c3fac56d0a7204f43fa92f6a1973b5426c84db0a72139419e8b3102b6412c34b8ebd21960fdc9d090d2a1973b5425f84db2196174426c934b27124cf2865cc3516e6432c9f7d39d0fd94fb676a84bf09b6136476d8a85150e14cc2e893630dc53b6e29c86570cba3b6c90c842f27da04f461a93eb186d4fb65428a8727d714cc2e8936b89024daa9f4c52f0cb645b29f3c15b113143ae87587eb085e1efc22184749f7f054c1eb8fbea7cb1b247c587eca7c74a1461153e1a50a297a9efc5b10b5e13e29d1c0c50c364e8a87bc4c7088a031487b534b9daa12fc240844526c6419455786110c3610bc90c86571ede1b6c6258bfb0d864d2a9eec53706d61a0c3e253db9cb21b7a9ecc7c70d493d7682e8f5d25d943de1e8861b21ed4f5e0358116a7ab2f0c7e140f1889603c29e9c71f229140a62b69028a20f14bc88353d18cb64e4a983c533260d4f3e0348178a79b136c03a93cba4f6149444c53c9887e05e29e3c52f0cb61aa49e2c34f1edd42f629990bc824f064c09353c380e60b8c0c0823f046e056488253c180de4efe09c8178a77b196c7b751f3a3e60d429ddc3c517d94ee609c927b0a4a0602997c431265e43029dbc49326821b6a21bc4370ffe460401d803ca5131cfc3a187a3100e4a22860c4c121814ed60f6869708020d529d9c2d10586257a9d8c71f1fc14ebe8cf93ad8ce6393a9d5c7250d4d4ea63d684a6a74f136c76a53a58112047a9d1c64720c6129a9d0c5c708a21fc40c0539f8d2e056c86984ab0a513bf627d8efd1ef54e763cf8f4d27324e6e9a086e2a7331b7c2a88492a72f1f844015395849e09fa3d8c5d10a661f1c35785111f611e2e3d8878aa72713348235391885e11da9c7c07505b237d408f538d86ea4dc29c5c37b06ca2d82977c5d125dd1da61ed8768a7132dd41ba8c36a70f30d41ba8b72a6fb174c2e88b72a65f4cbc9be538588624df29c1cc5506d22dca9c0c9c706be27529bfc12925d5411e21885d1208d2da62e98b68a6fb14bc278537b83b208fa9bcc69707ee434a823c533208d3ebe7d7841aa6ef1a0c8b65375888e135c93d4eb382b601e47594e39886238e2875c52f21d54dce92c8a84a08f13c43dc8eaf1d861fb482353718ba61a9a9b7c60509154db62628494a6d7111455753698fba19229b3c4c509454d969a08498a6c7111424084cd0ff6201440187a90f4a1e6c3f084a3092e3fd432480b9013a015415c811697cf197432d8be6a6c314e476d535f8a82111c26a8474a637197498d535d86ee0dac611535b89a20b1494a5359885e126a9abc1ed20854d5629c918125ed4d4e0518d40a6a31a0c4ea50d189aa111c2a090d11e9d4d3e2d885a708e54d3630890ce8d5f1f1c80886af214611629a5c69708021bfa06fc44701bd4d260f68236a66b0b5499a53478a1a1f0a9a2c7ed0f3e124a9a1c0b91d4d4d06217865724314cfe26c8ed4a67b45b4371850f10021f1c357933d090243c42e88c72a67b1744648533b8e3e467a99cc6c50d9231ea354c68306ca1aa299bc5a70bc54cd60f6903aa55f1b249574ea989ae3aa2999c5d1099a191a833c6cb20ce4562998c4c3018a4a4a8bfc5d30fbd41fe26180c5034a41fc94947df8c7e41943ef851122fd4cbe3d787b89fdf1a9c7f7863ea65b1ebc3e6532b8902)) (q (ReplayFast.packedGroup 6 0x499e00380130292499a935c4c324d5484e90987bc8247048c0cb444180ea0b94220940f89b6047a220c0751d6205640aa84411fa237d290ad1450902137c89c4441a74e01d4172858d0b2a0034a06844100ea179490a540d839a073c11b47e38e1e19743f1540b847e08e40228200a8130ff40c890851d4a149c8d981b2a80f19fc3418c2aa80b46ac0d64f8982ae1c643458f88a807152c8d5c18102fa010401591aa83c700b42d681e2a803024c12b4ee5a17601cc7728236a7ff13ac2728148a7ef1674007830b0292396c1a8529f8a7e04ec94f53f18ca20c1a804c15720114c460c58153079a0692941c33926213ece00480ea8a7714fc7d9416d964e05b45d044378a7610da0b6c16d173a10d40968b9c82db1a74372919f0e3e437c51a93f102d9180e301825c8acf1ea47ad8566a1431c6c8cf505f8a961aea6aecdab1b7608446d0431b9aba0c6c6df45df8b96177a1a4c68706913e66091814097370f1c87d4b9582ae3cd445d4b918bc201e47a74567894e1294288905e896f035c2b3855b0abe12dc29281aa9177055c0d848b38da21bda357c5910401153e2a5815b207a3d843478eff1e463bdc11a91cf06a505b60de899c829f1abc5d0814f0ada2e74459843501de04b486f8a34829f1abc5d087090cfe3b045cc88bb146a053c5cd84d91daa05b45ce414f8a661334384867f0ae24a0c222854f172a42840a6814f076a3a5455c48bb9d822e643848545117615ec26c8b9a8d5f1c3c5c88b9d1daa467c29c856d097e136426d871b17362e6407793f5088a120429985d1146a2abc1be842f0d5e48645c9c8010cae1b8a5c8c70f0cb64e4c5cc91490e3603bc9fa81bf146922ce381865b0a5e06e49318ab9172a3ccc9fb8b92916307044ce8ba10a8622c445981b9037e2ae451a8f9917223a8e75193fd831a48829fcc5430e2e15f27ccc41327f22ae438386c527fa3ccc7cc8b92a7fb104c18783aaa7f306e40774f2f8a123cba302c60504b54fde3548fc122654fd638780ef03722ae49fb8b9d0cb64fd43f68f4d1ede1b6c5ca86c51f9a2e829fbd3f717264fe432b865d17224fee09e9360a7f31a0c07783650e1e06e455c869d233e15b438f8fcd172a0edc8b692970a660b445cc8ec113394fde07781b915722cc479983aaa7eb1c3c32d852f0d524e4c9b88b931732442c04153f38a861c5c2be85810aba4fcc07781b9037e0ebc55c8fcd14694fce38b90b70c2212fc5938f2915722e542b981870d9206d451a922d0cae1b843fd932b173606dc26c899ca1bf1b1438293f3173e1c7479c90df22922e742798b98a7e74fcc5ce93f10a8a26740db8ab9248e055c0be813d0761437e4ce871d21bd4fce2a2865b086a04a491f8b9327e63c9455c53f38e0a0f6c96353f19daa13648c68b9aa5eb0d342c8869325e94fbe48293ed82b61a3c93e52938c2e31ea8e5c4c32525188e31191caa7d31c4c8a244e98d2613a288ec52d223949e60829278a4cf152493348bb898622ea8cac01d2329269638289a48fcf14b43f3506d898241b28c1c6872305144e29685129a0b14b468244cf8d2e133a803d0070df94f9636486e0a7c7194433b50798a3241e29f0c66119150f161e289b2a7970fcc8ff835503ea01f29ddd12f18ba0f5c60753b987f6434a82cc65720b14e8e33086e2a743265c02c8b7e8dab1b4c36a90b11d6e1a3435e523d8d8a1b7a376c6ed0a2248f259fcb3f018a2dd29ced0b126bb0b8c11f406185ba01828bbc07922ed135e9ae8a5f06be29b2225c4d708951ed62e787b4a2ef15248bb538f87a2312a9c4c3dd20b941de2739076a6e30dec9b853878ba218fa86ac15b23e519d62c5859d0ce907be32f90d480a707bc0295383858a33a29bfc2cb0c914d8e32d86a49f5b168475b8faca6971a5c1f586fc8753197c7eb83a90d4d4d1616e80d1022d4cf615f93a2a15f42bc4065307866e05e293dcf0311313e7e29081591f3d428630b90a1208949be0bc81810a4a49ec01c8474a46b1b2c40450038ba6400a892c155026605ea875c12d09e9432e006801d028105b6937816c8a9f13347678617090211143d6909b0a9e145a280cf7b0a0214ec3fb50af9f8e0e22833c12902e5415616386489fcf37d408b4fbf8a8a412a780c3c127753b6e28d90ae96ef13ec82a8f7a901319fc4044b2d8902137c83347c18196022c08b41278266049a39ac095022d0d5e0e981cf06ad1bd616c81168c470f2491a45b18cae4d82225c44724a508be76d81b9045e1bd4225865b0c464e4c2d846238cb6151426d80750c4605e42978129165a3cec40093b927c5188e03a84db0a5e137c2a2857302a61a0c3e087350b9e43aa2d8c44b0a5e196c37a822f037216c485d812917662cb22d8cc550d064e0c9f4444b8dea08bc76d81b918b21a0c2258c930a6616c493f934b187116c626685d1030e24c449985450b622ddc03993c12176060409481330a4a0564010862309b23264240844520ca186c60582dd0196045c04e80a9092e03bc3d387432341188e26692051932120422290650c36302c16e80cb023916c62e8868306d242f498393e5058e31dc1d280ee889706e476d86f518b208bc34e84db00ea112c339927f18720d7c94288010f8e1a9c2e7915108ee3d3c7f39125193216c42618e76889708bc03a84db0a8a3b6c22593c12795) (q (ReplayFast.packedGroup 6 0x133e2a5815b0d1e436c38e923f1fc21b048dd903d1dee156423185a90b820d4c11885e680af19a41a289e7096627c44b68057099e0fa499644cf907220dc77989bd099e28141e987052895133e259871d13e1015e1a286690d1e12cc4f883e700ae07b4965834d0ca2436a02bc96d139a265c1b984cf00ad151e38c86fd0e421be435f86250b523e12267c96d096627c44e6814502561c742a3868f096627c441c88371e461afc6c185a90bb2133ca284057939a25b44cb837300ae02040a2812b19c51bbe33b865125e919a6501870f140619a44c2834513ce280c4e686ef036a25b2377c4b313e21bbc502871b28734b5c805c55d1fc11bbe32e867f221119a61a284b313e220e441b816307d22c9c5029405139a40044b64345939a279c25989f113b650e44c28189068a280c5938a050d920f3c3819276868b27344f38345287226140ab84b313e2276c334854b1eda0604502802b0d960f3c343900b02923f1c8ba880d07da510c377543993b6279c1e68345139a12cc4f88e912872280ca2ac66928a31c14502434592da4cb44ed896d139a279c25989f1068a2c9c50254398d9212cc4f8818b1d2249dc5018669140949de17992771e551df6859877d20154a860c492a0a8671b249504e9f8d923a7a71ad4331c6a10747024e359c6a50ce20f84231bf941f6362907c9fff3ffc2b48a3c896712cc0dc8984896751542598a030e2a51444ed8365140a0f0ca1989bd1ed60b0c80b54338966280c38a94512872279c1fc9432a8ab12cc501871528a250e44f383fd28673c4ca19545389621bfaa28d43302c620e441b9451137a0ffca0254518966280ca198f3313ce0a04a208a05289f51148ac544d866609faa02c545280a22eaa20c54502c61a5c2018a3d1e4222ec78685630af614a42568fde896712cc4f394411e66276a7abc68f1ead512e4b689cd028a04ac6c35441a8822814a24c3c30e0e511e8599445a46a2032028c05103f912cea208a050e0e12cc1de943d0d961bac7368617137a50744fe54438c3226f2a20c7170d164fe42ae8f210df20ff44f38713096550e6a1c89db0966280c1b283b70706104c9f488070f1a106c16682c30372265c4de8985080a50cc8ba8839106e22ec85f93c1075950e64ed83b7287150fe859943d901a50ee7a693e88967276c1db84b328732814859880d1e9a22a450244b38a861a2c38b94390f5606e44c281bf27f216044b685590aba157c25f81570a5242dc0d584430966184405c84a713f950e67a68f6f286f195c84b5433837e25b2334c54b107220dc91d8719245a16a4a1989db0cd2133c2c88676a8673e244c28f2913ce062c91d922d0b52195c38c8839106e054c1e686c91fc23bcc2ae83ef216e26f483f86e113fa1fec5e2877b0cca3edc4e650dd8d924372a0cc6c905e643729d0c15900ca3ac278dcf1b1e554cb60da8984a46b3d3445451c18ada3cd63ff92f69df31b1438286e68eb70f4c91a4759808a11c42f5808123aa3db40ad91de8ea31a2c37e4057a742016c02b89f68e5711a421d46c18a8a16020ffc6c103fe013c294424b9e6a103a0e3c44524e5031e0428ed9018e1cac3ac40018ea21d6c0e38001049522a6383923c8883110451888a91df12e061f691429153110451888a9037e2de2454c441146206d455a84b7170e50642208a31036a2ad425b8b87233e45245c5920317011d2e1ed8db48ddb1ecc88e45679eb61ea430b856703461bb2220c44111522ad43a591c0a35704a491f474b888222a455a85450af63f8476084d917022e1c38081b928362de438d8b8e888311048d5856d1716137c2af855d0a8a4cb455a81b916f21d2c38d86fb229216043088b8109b210c45c39427888a1f5a996c157035612dc06a8fcd01722e1c5a38b6f0ade12048e581890d924cb2220d1ab171e1c14362856d171613cc5c0914909b61c7c22084231fd11d2e2af856d1716137c8d59427156a061c2b9855b076a50cc5b783df07ca2d8c5c781530d8a1a1c38286e9101a204c820874b090206945c380b91d4e13cc5c054338abe15b45c584df2356509c55a81870aba1514364943316c6056c96b8899171e2e04a1ac70509e550ce1da8ab502a650cc38d83ef0b022d1c26c907f170d50ce55a8b8f0e0a3f0ca18c80d1e9a4512a13c4b7248e2c9c7b3900d22ba2e1c5b78b8f25a22d8c1da8b470ade120430e81890d0e1f0c40686eea357157c4cc81c1036e2de455a8f67284e2d8a454d1ab115122ae16192949153055c0d580b9035a3f8438085450af622ac454818102fa50b4020899923aa49645c3935b168e0fb4202871ea3573f840ab8545115622a40c69221235626640d881c1083e2de2a17c3bd0dd550b60ab8181244250ae086818d035550a624084c121f9509e0e081bd036e2de45188ab5164e491c5c78b6f28430f3ca105425901a1c1437454218e0a5082a11c04123a95086364941f9f2e42caa0ec0e724a9506638d8b8f0e02506c5c093a7171650640da8ab4a8371b147678f8b0f555066240871b171e1b142b8870109be480c5c08ec10abe3d9c8ae8b63168e1a1c7b58833101a066c3e144b789b212daa0bc159019e06aa86bc17d21ae05e2a0ac179087e3b52934c4c324d135ee6bd831d062e388a6bdcd83062235ea198c3310611504e2d486b10ce15046009801901d5) (ReplayFast.packedGroup 6 0x45a632f835f22d10c9e7eb8131064d466e03a8899274205e40aa919aa933005c00f81671fd93d16330812f03ae0d747a254978a7a1afa10ecdd9043a37427f5c52d09e91d4634587511fd61be22a3c68b0a8d52562ae93f8a927100479351dd947606d455f42ab85564772a48c0390879523e523948d837a26ba7e5c2f303163f2aa45c1fb23b607e42c9800708f9065e00d801f032e41daa44ca3902a6282aa43c1b5159152160de84b2a907016c0968f42a90306dc259547f836e269aa3ec1b71359363e5ed8bd10bd63b242188e63218610f401c8d8ea8f71c3c5dc5479836e2572a3bc1c1135d4ff63808fe0805f00bc5d351ffa7fa06aa87ac0731d413ad631a841a8cb342fc75a464ba78200822d2c157278246a40c0817d09ba018c09988be85eb1a0c32c82f50c95109e0ad91fe8527150426a90f5219d07162d2842705260712a34d4692239424e51e8569212551d606a92549ddb1a3c2a58eff1dda1aeaa39c0a3093513261738073022d129e22284c9094d51c679686eaa00b196c33f9004a8df1514792546d87f23c4aa35c12d1ff151a63d994678f524302842c7170d164212a32c701233d514e06a8b2b23021ffc08b53659f720ff4368852728a606ba7bbcf770dbd1cfe39f87430f46201c36f86e30aa24d928b0c0b9035d401e8b09006886f04fc21b407b805201ec00880aea8c7150c38e8580a6db02849b654618d161c5c844545f8e3a40da7bccf791ef551762a58ea2a8b705e472d84712375418635c905f0b9e418272cce59033d516616f8424a8af152c910545587a620347e392a0a8a316a42e085e6a857055c7af942b0519512e2ac8528a887189c37d454787de152c2a353f580e605fa9f9c71723f51ade2d586b6a7c712bc31753e1a7c20f441e98ab6a7c32aac1ee8b70a75b055ca0252838b6e4a0a9a7c52908ce0602793c68b1e4d4cb60e981cf06994bd62a18580897b101407386ff0aca15a425e852503654b4e32f909ea45b1a3c2a58eff0d7616a49f151a980f23ac286fc15502663db2834d21b1275418672d8edb025201547a143c1901a3abc88e43bb87820eec6285047a7c230c25cfcbfb173d3e7e0e981d1073d3d6657a8af10cb6411a780c15703553b364f982c51819393e0dc897a966b1b241b88683166a1d943fd850b20d1343e330941899f34a3407782c70596265207bc0f719f13416479893706be241a3c5c78b083533865fd8ae899bb349c07e8cf897f719743308b1e97332e645fd8aed07722b3a5fdc3b7077e2b425d0c0f701ea33725cfc65b15cd2e7634b85288fdf05643f74b9987763c0255cd2d30c1928d6766865b0965280e93f8c9f0cc230ea4f8c465008e1142159c1cf03a20aca4cecce101fa343a458c65b0cba2b9a254cbfb15a60f345f743f582b6055c20341c382aa3e7a0d3c1a7095106ee2ea808282db0fd47ac414f93e228d44588b9f029e26740e181bb01de05b455c48b193e228d49f98ba111621b1438280ef0e3a3ce45ce81bd09e626748a48b9893e3280c4f88b9e9407053c4ce860b0166280a502c0b91729280e38793f50142350486f871b174127c69f98ba121be22c407740d781ae46a24f3c15703024884085906093b710c468249cda37616a491649bd8a961a2c0ab87171fc215642ae855f0a5242dc76f81aa8f03152c3c049ab82ae48ba4cbc61709961b1467487db130b1ea47ad896da08a144437348378d1e0d42259c4b30642279a259d13f139a0c8450180570966281432e8837164a276c1af93ac896744fc4e688370642280c02b84b313e226ac33986c50cba400436e896d0ff6491c7ad898520ba4e241da89bd1c9e10941ba82db132d26ae1908709140520de25989f1106e276c02b89ab248e2614380871b140a43467e189fd901a27de7a6923c935725b44d585cf0642280c2e889f7096627c438d8a050d8a0c84501883713b625b41b5870121a227f47cb908aa1a31504223925921a213542ad85850b0e4d3c75384b51d720a7c31549ab896627c438d8a050d8a0c84501883713b60dac29b86830e02015c35688090fd60f6c1ec8f5b130a26f48458191170227f241bc9ab106e25b24d5c32114064bd4502913f139a197425989f100ae491c4c28701030e3c54402923f0e8204a41d191a113554bd6259871b13e1344e7b0903d0056052241bc057036a3ccc4c24321a27e273425989f100ae0c844c283e31e663c4c4ed896d028a0d740958837135602cc0538d12906f015c25983a313e10c8625989f1030e150c38e913f139a015c7948a050d8a0e8c4d580b30c16029c6a08d2f106e1b8432b8321062a436c35d8d151a561a24184513f896627c41d0805699c750c473645bf86d63ec202bc4b313e2015c1d385be9073111489f45bf8b7e20e44f3c70f140520e64f3818913561b242df80b3014e182c69788370dc2195c84b9450906f12cc4f888050e8246840b7945512d916fe4d584b313e216fc501871d0dfb02cc334c0a70c4916fe2df898513ce26ac25989f1228a02cc3fd80a71eb64ab4502871b0c4b182c6a045bf9356279c25989f1107220dc5938a05031216fc0599145014e1fec4028f5b0e823cac8d089db02c61894a02816f12d918963058d2e8b7f12cc4f883b507da41744de880d1f8e50ca1a2c5bf0c56161c2f24057896627c41a2866900ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3df290ac6c50cfe130c240908b0c2e2f3c84d5161979a06dc305846f233e1b0425984bf09aa26a41d0899f0cc23a1c37186730ff63ca42b389aea29f182c26a86c11a7203fc2118e0c977b225c51f8bbd075d265e36284d10902185c4cb898501fe41b63ce8496977b2ef48368bcd0166182c050846f1a82108c69382cf0202020c03c8cdea10711c435c50818142134469c506d979a41b44d14bcda74e2f32836c46f20da135492c8ed50d82156c5e6871d219e26bc25989ad0c221b2c95d8f7ca0db41b479c93a7135a26bc8c689a8a0db06242378bcd135e26a48a784b30d9648525e8d13922892f362a284db00ea49ba5dec60b08de1c6c59391490d8202cc26a8ac3134626a44ba848119ae439c5dac7fb22892b0e305846f2101230e0d681ab01aa102244bca3f08de41b45e8889701de230c5e985710372070456189a7096e2ed45e68bbd098612048ac86cb0312497c5e7d34710192ed633f846f045e2b0c78989ab096e0ed405c92691799230e51f889701de06e45618fcd075d230632b93fa912f28fc8368bd11182230c44b8ac3164e055c9238bd3177a2ed43fd8f5b20ba0ed4a024bb588de451244bca3f20da2f44237889717a61c6c85086c1179e137c32d860b21063a1c26c8673179a0e8424090f11779225e44b91611799225ea3f8a3f0d8a41b45e8846f09b23b545e788970cb604a4963923f07b62ed28b0c6c520da2f44237908b101a406ca44506d9182230c51f854508de41b4077871d0d8212fc3059083285a13645618bcd22262f4c36285671f29444e38e8545291a1c82841c46f2106269a836ca3f0372070456189a702ae26f425b8bd3179a130c4548a43934a1fea51fca4322c228fa807c0e7205d290e83680ef22c2403c5218a4711521fec7ad9133147206e450584b702c6290426189a49487444c9d38a4308de45247608f2114721c5c52294a786ca4dde297865b26ed458683681bf01dd3e060188f810285444e0dc8a0aa0db444c836513f890219fc36285711efa426c40688110a1a1f0c3d7818522c24592889c60b29522c9c23794a72226291c362867f227e02cc4ae80a109a220cc69c84d5148144fe33f86c508de4e9c25b8a43148210d40ce8832a227182c593846f0a6e44fc76084db274e12dc2af8f6722ba053c31794ab17ba2eec096868306d6444aa55d0750c322f542618e74a27f06f44d79001133e41d489f856d231a49644d454a78c1652a459394ad29562f7ca539462a95b11bc52294630e3a136c059908112b952aea5594ad037a26b44d484d528c552b68a484b70e3a2f5aa55c60b164e127424084c30c2e52ac76084db0abe39d48ae862ea9571b142b8846f016606f44d6871d1a82335c0cd91390dbd52a6a548a0b28f211bc8a493a70e3a1c6c5218a45148e10d432d867f0262442451b83a1147552a60de81b512ea52a48a4871b159552a64ba9149274e1c745638ac920eb04b421a506d947e41d483654a589ba518a83ac1b515862c9c25b8bd3179a41d438e8bd12116203475784fd291346345e75075836a2b0c25b8bcd164e2f4c237919f179e04b483a857d0abe4574305862f2907185c742507588de14742a18f9d17a24bac5de446f8e1e11ba836c1bd134d3d8e34383d920d9232e0b1868f20e911be23788ca97b3173c7b146ed89021e44376446f8e0a11ba465c8cb0e0a2f7a465cbd9119551ee3df87b32709363ea4888b902f12f66372846f0e1e2c9c5648701233e2f6430581b7135a45241738d8e97b31c04a4186e508de1c3c5ec8bd70dca11bc5938ac90e0210941da83e507d651ec5df4bd98dca11bc3878b2715921c040da8a4517b21b02a3dd47b0316521e0a9907ea90748e40a7547d89b21b028fbd4871489079601d81e4a20706f44d64cb9959217445614bd989b251f22efcee30bbd27360f483611ba1233629684310982111465c446f88de232e38980ee88df150c38094830cae52248cf92f5139a2334465846f1596491c0ab942d17821ff44d781890d9204a40508e590dc111be5ee84bf0cae1c040db89af229213645e98bd921de14b40ce846e939b1c047f0855d0d162c9c79392d7216e27341f7814f291a02cc8d783ef076a3ca4881897501420b1420e8d26a207195c0db89a31042207c4d091030d9247dc3708bc50ff619943bd8fb7133d523697a923b1fc2157485b8f2707de1a5434589cd233e452426c85e70c5a42ec2cb83370ced440e4d086c922064c42a44d4830cae150c38092f50afa1574a468f29164e3c9c96b83b507de053ca528a0b2912061c83f8a4109b251e2a52c701233e52940da8ac6a207440c37054a58a6243ac79d8801036a4f9455f548d948e5234380919f17ba04b429892f5229213645e9846f17b1520e38090970d72173ca4185e117a65294523870125ea467c5ee812d2246480c02c8bd909b226baa52d0970e021ae4a4185e117a6467c97a8bdd097e4182a41d0970e02150c35d868d0d72173c7e98083294a2f74a4187fd25ea060409484bf00aa11c47a18bd2a9072f743808a4725ea12fca418bd3294f136ca4654a58fd248642d584690bcd38966fd841d1c49060e0c1839ea39f08c48e74fcb82a63f2aa51c3e1084952863f7807c86631944198549f87ce474aa4ec3e70849095612a839e8d33164434c949b86160d42843c02b210d) (ReplayFast.packedGroup 6 0x182a1a4c03706660772190c44508621f5a07ac481098603d425287ab0f521e7c3ed849701fe191207ac0f501f633a43f2849683df1c3c92e405980b20c8434e81ef07d20fb41f883b508be467c21088d7069229640de89c08693467c3808ed509aa1dd41a4918d17e5235e76a854102ae42b4467846508d64bfc7774775a31a294a1a4d05d101e1dd43e384d502a214dc1b58e8d1666400c1a486570b9e079c90c846b047a26344cb8b4288bf3ecc364805906420fa41f683f10e1e117c5fc8c1d0d0614bc32d8f490db604a440288011fc61f1c27890030d4a3a342178b490b9e45dc52c445f86423ecc1da845e80b30c8402c8fb307da0fc41da8c1308bf1c24a18904e864301647d981ef07d20fb41f888d70d962fc41908c1b0e0a117a190cf390e3a4bd41908bf518221c1426a8687014220cc60a4bf189be0fc41f681ef1f66016446b8fb300b20fa41f683b50e0a1b2c2b88189228a1fec7ad87911e561bac2408bf117ee18445f9871d0525235e4e088d71826307c26f871d25ea1b2426884d50312028460c8fc18ade12043c8906c80b307bc1f683f100b23f044e084d3206a307c38e81bd014243bc52c90498cae418281ac05920571c3c9e8501f94464baa7e0c70500b23ecc0f783e907da3f044d984d3228a10c4050902a9ffb04a488e4fc19f663caca188fb2944704a43fe477d8a5a17449b1405980b23ecc1f483ed07e22fd4a108c1c80b33ecc0f783ed07e2467c79c870100b2270460f85330efa06f452c477d87d20fb41f88bf90d06055c3fe813d257e2faa02ccfb30d96467c21087011e7207bc1f483ed076a016422fc3e907da0ed45fb845f14ae055c3fe813d0efa2fa222fc3ed03de06f44df4059a33e1c0476a84bf0a72114c82e85330cfe174440788090f8e4044352865724324d84217803908be01548568a23149601644d94a2386d20dac97c8a229f670f8c1f483ed07e20ed45f68c050d0e3ecc380871d1806414440787c71f822ff42e88fb10a662ccc1af86a5149a2f8c32d8157119e30027e0d2c70cb6300476a918d09aa2ffa7d9c3e307d20fb45f683f1180a1a1c0f789b5076a467c6008fb30b0212fc362870520a22034050879f1066126c5ff843109aa2ff27d9c545037a2932473c8e713193d760a480071f650bf6222843109020bf47fe84a2965f1c0c1b5900491cf06f451148df866a4af246dc70320ba196c81a48cf827a2cba0f7c4b707c60fa41f683f1076a07bc5f68bf917e61b2c382861728621baa1e0c531053907be25b81ef07c60fb41f883b5119e0f043828c1911ae480c46d43c18782236c859880d1e9a237c471d1451805237e38e9149228a2ff246dcc1f18261c748a443c191b604b41e0920318310f061e090b291b7235c859880d1e9a236c8a28c0091b73ce4a0d8c1691af307c79c8c1c919f0dac38786831f36233c60e841f233d233e38783b511371b14a0f41ef87e20fb40f78a5907c629341f4942114951bb6795880d1e9a1c148a241ef8dda07bc0ab83e907e2151498f90488ddb07bc0ab889907c60fa41f683f111d6234c46a88db11ce1c24795880f0f8e151485e90b5113507be1f68157113207bc46d88e309da12dc37688de83df055c7b6812903de226447183e307da0fc4a2e88dd096e235c47041ef91c613b40ab81ef119e152c7b6818100d2523400f8148919f238c1f183e907da0fc44678bed180a300c5f1852f11a30d7c80f48cf91c60fa41f683f1076a233c5fc8bf717c204c47ae48cf83de233c1f688e92091233e0f783ed119e234482448cfa2d2238a0f7c8e307c60fa41f683f111d6234c46a88cf1f82239c29781ee9f83007400688e309da055c0a48f6c83df1c247958fc103dd238e0ab889907e20fb41f481570a8a50ac25b818100be41242ca859f11c6114475e8f390d3550ae4728f39263d1bb61f686ed11ca238c82446ed8ade055c1f183ed07e2137c3fe812911ae412447586ed11a941260ab8545030250ac20f86c091af137c2b788d711da1bb636281890dd90ade06a903122ba454c16f82b70ac6063c28e852703fe163c2e4825d05690ade06a903122ba0b7c15782b7031e4122a55c55f28bd52a62a28180a91b50b4a3154899e7219da882c237220a08faa3fc15721e9501630b89848eef0f3c34387771e553e4601090bf1f214fee343868317bd4a6694c8644a32711142638617232646c29a3c7b10f59081e1038dfe9a6f10c469b481f9042207c4ba8f6987fe4eb23bbc77702a20bcc7b45333827a13fa41bcd13060220da937c40522c3035445d5063888a1304161861b2666418c8224bbd8cd64d825c8d0e1087616ac35c4ac38e3a109251fc0791d410ba69e082e8912f0a7c175486d912e28fc5de8ac301de070443649a98fc233a2436cac301de06e4561886d1f9a3c4c4d58f3328da0ed405c814f1d8a03bc161846f135e26843438619173649a440889a90ec6135414886c103d21c7c5c8808290db25d49d38ac700ea4524436886b22c22b143c9919b26bd4586077854508de433455e914f15961c5ca538ac8a29f130c36288a90c2e26143fd4ac3a48e45845618bcd12e92b0e923916108de03cc26880b31586453c38d8ac5132e2b2a8b0c57308de2f340db818722c21c7438d89ad135e1b1490a89a909aa496476a855b0966433c80d8611101a)) (q (ReplayFast.packedGroup 6 0x32fe387822e9823480489892189667062c87b49499256155c4428fd1106123ce44288310aae24dc2e88fd1125522162ab83f10f961f360de88568f9724dc273842b0a8a483448386830f96078436489330cb614bc38790228f97173c2e8922912550fc60a38557126e24ec30b86cb236220342cc85930c5203cc2b7800f003606240578481014232fc3e1432386ba0bcc6ba431b87e20c8c18a831906351d266a48d4d0682351233acddf068238c22abc675028e15bc3e5920f1292241c2ab88310902130c364842903121d2449992190ada19ac8cf93f911e61c048b3893a8e93137c3e687c90f46201424986df08621c048a4892a8aaf483c483856f0e9222040ab906903121b2c24080a1110a157c2b681ab126602e426f90410aae1eac406874326ce3cac0cf84450e0204a4495898da8b61b02442cfe10e02265a3a4d20f120e02f498887490f5e1d1c0c586c90902131444249498a861f2c38e86c11fc2157c4a4920f028e15bc240898d1666444c36481892082203422a800f003e006c00b88771f662252599c1470f96150c38e86c11fc2157c4a4898d09be12042b78455103a062436480a10aae1f343a187a3033e4db4094843128b6220a4c6c71d233e252e22a88889293006c00b900d02ae42b41f681ab021a03aa3e5c5430cea051c4a4894b0e3a0c344c687cb1112518c5938bf3097e1b244a9945f121e157c0de84b32292457449f918311c91f2e26f8147129219d44a5898d09021c742b792f51666062409686c90f963cec0de911d103a136c4414b33828e19d44a4894b131a003c186801f02862cca5f8c70529052cce59386c909be120438e856f0b32162c0c485570f961d0c79d8607025a44740c481d7234221b46cb83a70e0a23fa4c6c481061a150c2b7885f108a06245938bf30d92219c4289041079e1a1ca12494b861a24cc42b801f001e050c4a581bd1061252e09685990b16181c26192031b16136c49549498cea11548f348e18c2e0c8233ac675037223824a3c4df0862439c457c79d092519d60df8675115d24f63308f5091eb070440c4675877a0edc385868b114619d442848af837e051c2b788af061a217c0c484df09021b2447a48af915e051a497c361202922be4518713241e22bc8a78912915f22bc48dd43d1e5522be45181c1108251fc457890ba7d20d841668fae91c3051c0df8845003e003c00b801b241e21dc1db856f0e261b24470888909be062424088f5a2724fa2470c4292402486409e86570312506443948c5877a216a451c157243522162b787c30a1a4b7a42dc6cb0c2e1baa385c91302c608ca186c429001e007c90092190cd605020a3c147125e0c340df885a84671a3c11946758a862fc2186c30d0a8a055c7f6888512161a3c4a4870b128e14bc26f86751296051c4978f33123645644068eaf0e761b2c2b881890f863c7c0948ff9106b123c0cf470b8cea252c2a281571fda2214485868f1292051c4978f3312364564407870b0ada2cc476a88f5097e0dc43d881c1127a3f4441a48858cea252c0a3892f078615140ab87071fda19eca2290508ceb15140a3892f09ce10ac906890b061a055c7dc921b1fda246c4a481e10cf60d9438889470c13441c32d93c4861b051c49781b91109065e33586748297064483b4147828e2524007801f061a216c4c6819711ea4c8c0a0865d0295065e1d08196861b3bbc0cb430b801e007c91f83a1029107862b69236832f051c4a4891b061623d43048885036a216c4518197025204f49758946832f065c0a38609110a06d442d830b11ea007c2ce830d0852003c2c592010cde0e9c19d81e121762cca451c1470e1e2522304c1471292228c38186089147051c4a4830b11ea246c451885b02ae233c80f89469147051c4a4819712161a0c18588f508520dac7cd89470f6f480419b92188ceb14fc9994197861623d448d81471292139c2158197247e15145988129241a251c97587031295065e42d891b032e251c4c6814712924bac0da8703110a1826593894a832f246c0a38949085216642ce856d2402486477b8657233e1c0438d8f6f12961b5c3fd88010cfe065c7ad87c707d243cc3db834d11c207b4451430b828e16742c5830f0616251c338842924310c2e00f859d061e0c2c48d8147129213b432f86750c12242c1af82f31c411826276801f0b3a0c3c185800f0292051c18784ed0cea252432f83f103aa051c4a4876f06ee48fc42d43f18646358418983171b7d08ce2a18fec83c708cc0f14147828e242c79c83f10b16167433b90da828f0fc447a8f39128e003c2ce801f0b16182442d8147025e0d7433b86611b0118261f88f390b3a162c33b800f003e1c7482f81491cb50fc660883f1106a18241d0891b07e220d46ee890b03123e2479e894b02520e9c462809f033e1ce47ad8fb38e0a3caa6eec3f1106a483c304c1bd10b50fc638e83a1123606241d388c51f66242c30483b507e20164a19894b1f8e1a1c406870521e5182648585990b26162c00b842505be0b9c30488e10402228c1e581e91bb93ece2c980170d1e058c1f4947506aa109417381fc9ddf491c608c45511092fce3478bf182c63fb25a1c1291ec12cce0db8834931b10a4094812d2402251a46bcc9d0c36303a3f2c3a708dd1dd61188180894b4604058445f86ea0ddc51944218746) (q (ReplayFast.packedGroup 6 0x1c4433f8bd11e2d0a0e2148283111248642ce858b02961a743388057074221e2141c4ed00ae21e40a5869d028e003c2cc859d0036162c141847911063f4440e80af0142181c337865b1a7d11e632d932e85071844141861711290a0e38d92b282970a0c0a584790fe6015c43c8f29112a051c2cc85930c52185c79488950e3a16642c5860724811fce0a58057050621e40a387f3112a0a244404283837223b414184550fe624ea141c455028e130c0dc82830ada24cc0c381470ade1b142409041101a1eac3a5c617208a144477c4283837211e40a388f512121c0414191e7241e3b04483874b1255242681b847891eb517c23c48ed8372015c22a89168fe711e42cc85930d161c5c45993f30c591c2e1fd908487e3028c69c414b8e16052c0e08057105a0fc449f470b829611e40a385990b26162c3858b270e3a18a430387f317e221023f9c70b164e015c3f98927037a491c43347f3828e1f3638289968e1720c402b891707e21f320a5c4790296015c38587f31276518448b47f38b1616643038057028e10a42c98b270e3a249c31491490fe640c490e8e668e17015c0a385990b261b94314858b0b32181c3859031122e185c476470b8986162c2cc86070c2e23d438588ed122d23d646c88ed8e3a4902385c58b0b32150c3038bf30e16136c73a470b8e162424451c70528351c2e1ec870b0d8a460a385c92b07c639720a5c14702960a26389914e829711e402b81470296228c14488530e2e0c348a4891f24062462144c8f508f1052e23c8057028e16642c9858b002e249c385833d0c5240c410084c30e26181c476921d05860efc7428e75252a379c72e85750512052c1ce8df291eb40c447a494d818a186c6aa494b8c2e1a1c37349438d1647ea491c2df294523d634591971efd155e7ad913288f311e402b89230a8a155c44681571e663f3498f45578372115449b4479828e155c4318479126e3f444a19203129a467c85087012836255a2abc83d0aae06f443148a1832245c22abc83d0aae06dc446455780ae248c1f8c01b002e26aca3680ea80af155c1f8805711421c144ab8b2708aa2232450c557114207844508429001e007c47a48a18aae0fc40c48147110a25322f4c6cb20f50fc6387814700ae0fc42ab88a10bd2252c59390a1036a22224a5c1890852003c00f88f50ade252a450c56f03c20624450894ba42a254a450cb27129517a6214885f2432195c7b786c90ff63d6c83d90a110cd0fc64508146848f06244044203964e3d9c2f440578aae015c7e8824700ae080c0a383f10312070438a8541165a32ec49f4b2d8ade2cb44204cbba4224f1c4144bd1869e441a1f8c20307e225260e084b2928b06240508809015e181c65d43f18406155c0f083f0927f06fc40c42478aae080c02b8fd1048d231638688c490b30b8c1d747cb82c64ed202bc5570406051c214800f003e1f2c02b885911eb480490c83370281216623c81bf10b2487c42f8445098e49ca479c15127b9015e38981e100ae2534450c189110b137c404c6c90ade12045e840578856139c2a2920d00ae24249e3893e80af10ac2738545241a0e0c26385330ba22024487836503724a6c44488e5080a070445d80d500ad20262a2800f003e006c00b86c90cb6408c33d868303723fb40ab88768f97080c2ab81470f96250c4ab870d231e23123e5c2030e2a16642c986290aae4c740a384290e3e1b243e589450ba239943f9d19f240d1f2e38a91590c2e20347408f4d0ba2467c7de893e8f8b06fc43345e982ae4c7a2f2c0d51e0111e60df886287e306fc47a4247838220f2101c2030aae1c3c49b420388f2080c4508557126e139c21583f1048e055c2a28fed241a19ec0f0890712660da43044247848e175e3e6883087e3091c1f8883088f322041238283836e20c2123c2030aae24dc0a38479048e2204141822f126d091e4508937028e175c3808fd1048e174c49589070a66111426390bd0fe63b0c7fa845900b6215c0f092088baf228449b8429001e164c2c58017038e45248cf8857125617a403f92090bae016c68144798aae24dc49d8709028e155c49b893b0f8a19fc36582030bca11e40ab854512564c7c22284c1090251d484d861d11b117960a38557126e24ec10188a1001e16642c9858b002e215c7e885e50c52174c30b892b00fe016c68447c5910208bc44082838e02071c8f342478b32164ca3a862d2125080e2ab8147110a20c41018857126e15147df81c70e0208bc44081570f964c7a0e3c6c12292467c25f892b126617440e34245825a4baa101c8851062155c49b8d450aae24dc101890706d60544341838311e614dc4428831028e15bc2cc801b048e4c744958445048a097c06a8283129233243e24245828e22144188557126e14dc4798203120e0dac123892b088a4c740a8856f048a236406a82dd05060abc0f3880912931c0489a480986d6054434185370f8a47d46608385199d0a0e1da840512761b2c3848808848b24dc4838683028e16642c98017050208043168244848f155c7e842458c3615bc98e892b1be2378c6698445098e0a2428b93a8840723cc44288310406155c49b8383028e166400d85931292114c263931d1a8a51d446c825f0c5a186c6f88e6f0486091c12280ef05c638441418d53021a34240b88e409a931c241174d459102) (ReplayFast.packedGroup 6 0x3d4446e8f4b176e13343248fbf0375237640f886d116a152c2b6866b03ca467c76a86b3097e246446e8082923301cc16e823e8757195c2378f6f100a3f8c1c184131e962f7433583aa903f152c40f868b0e2e21b49fc858108a6157437b862709b9207ea3b89190372070440f49199e6222d246ec46f0baa192245ac8b511ba020c1b081c110da114c23781b9123251b44de892b134626bc1db8f2b102a1e34946841a925722d446e808310da114c23781b9123226f4a369161076a24bc23787830f0a3d6c7a69133228a2f0248cc8b511ba020c436846f099a4a342ea8649116e1f6c55f8f5b0e1644cc56548b5838222d2474c3f31ead22de91993e8916b237404184130372207c47488b5116e2af4a2e83b291d321b42a5868f28ea3d8481e86bd025201542ea84cd1e8611b490c8ac6903f207c4d048e589b241ca46ec8dd212e23940e081b9157a3efc4ba48e588de06e456583c3288d237684b947f28da232c0e089af13420f0c23789af134250fc4d148d997aa185c5ee4895a37247bc5e042a7854e5002395c5ab0e5521262ac857c904708e4102808285a70a1416946b7a5ca3dd2315ca9f0c2e2a5a2ccc115022209fa2c9c6610cba2f6a02ecbad0cb62eaa01fc03f01f201722c5cd2f04ca37aa21dc43b04d209946d2443b9a36098c690442d8fee4a0c27c442b86f60d9455444298b0a161c315439d8ab612d2074c013003203a21cdc39d0735006e21d90e10d6d005e32d9384801f005c474858b0b32181c02b800f0036164c48c84d909aa208c05788dd0bc602842e88d3a802f162c2cc8607002e015c214800f00361c5c8cf92f511ca136426a80af10462374050924e802f220c4118017037a212200bc883002e006c44a80e91256236402c8057085610b42cc85930c5612d426a88dd201a157ca2f923711d240ac472492b91060704411491991d2015c215842d096a164c2c591af12323f442f18ecb11b92466007801b104602bc84040c7851e031a254cb990951243e3888b348bd31c242f441c58e1241ea029c06300a5009e01381c4921314c4a3549018a72470247bc70d173523d638b8f2691df14c487548ed8e063df2326c64d2825225691180569107489402b409981324dba302c0990c09163e15187d90b1e46d243cd04b278521de3848fd490e70fdc9cf486f8ade4caa434c4c32529217e384925e90af14bc7c947e78e1e1f9a429c0bf26b51f1638192c68ed31c2493546d38e1e4a122edc71526e113a62b6935487930f243b444a78dce2ca42534343868238a2027c201009e3b8a156c5c50462527c8ef422b8d1a17148dd42298b0a164434685db292e19da113c029016108760968a68842f1b4c274421584e202ca109c40900b21042108c2ad2379083e06a9400841b387c1a18e2e840f081c106822b044e0894679420d840e33c46e882291bb1081e103820d041e084467d420d840e33d410b8dfe840f083410a821319ed081610382051aba083410a8dac840f081c10e82190442374a103cda11b3e089c6d14205840a082c103463183a245d42ce91ed04ae005c070847c8baf15ac29081ac8b3b0744004801b012611f2295d40104ae063c0d744fb83b60cea262c54900e205ea154c2a90c6112f60b19314853f1c4c1e3907c8507189c25e41b38c4e055c20280e7097a06cc2918fa8838f152c856414b829200840ac8732828f4ff41174057828e052c02b8283037206dc0da883110ae08bc38081c6851314bc26f856f088a51ea141c45500af0a7c02b814b05060a24262892710a613ec83a891e89f7015c14f814b05060a24262892710a6400447784290f6d13164298b27037e245a14fc2831e66051c0a58283051214ac28e869d09f60a7c59383e310d21c3c2ce8867098a20622cec59d122641d4487459d86d61a0c387914b12a612cc262c617098a44fa14fc4fb053e0a242eb44fb853e051c0a58283051214ac293869d1fa240c48cb8f7f243a13ec0f7892a89f71a74007859d003e162c437866f02860e8447b84fb1c9a21441af884c89f723dc726816f1b310a7e0a582890f8a0a7c38884130d3a1c7c214800f0b3a007c2c5919f028613ec3379216853f0a0c2958527032216642c9858b07fa434c0d7862d0c0e0a7c3f9c7f3082a106470347f39c02105c717452b85063ee429547c586fa0d94428452b85060a240a5869d263e14ac29c87c51f3a3a5442b8907126624ec1da8b2e8f8b052c34e8283263e14e429582891d2a0ed438887c5121e2144489837d20091f161da84130f8a0d94388900509f706fc42f42898506052c34e8157051213ec2a287f289f70a0c7e682898506055c0a5869d00ae16642c585451fda13ec48b8289120207841b2871126ee247a144c057124e052c27d89170512051a3d6c7ad101e464a27dc1570a8a3fb434e859d0b262c9c493869b03c248fc48f812908690ce627c833909f521be7ce851d10d30e8427fc429001e007c0a0932309fd1fce799931e8f8b1f1449d44e789ce3dfa338d08909cf149c7dc4283850622040a5869d09ce07840df884489cf052c141888100ae21e400784e7003e10ac00d8017111206fc42285450ce20d941bd837110ee21a4439920d26ae225443783c724b519c614188811112052c38881bf108a1514007801f0036005c23c889524224ddc43b44798cb6)))) (q (q (ReplayFast.packedGroup 6 0x84ea088f5c82473efc091821309521f167df80730a8a42d417390bb02b205544389104895315147df812300e642b420344838f622002091cbc710b23efc03985450246120c85a8a6510ba109485d81590e02441419984a917f22b6c60f8e9117d512a689686ed17c22fdc32e87c489073efc5e38123090642ec03988591d42056488283330759120e24184a903722b62254c48303722b442548adb24c649c456b448395a630346a48c0e824721647df80730a8a048c85d818102b20ccc882412391ea2f1c7df81230e362ca2091c4a90246120c11744a989522b445698acf15b2243c566412383723032048c5630246022c0488116978f01cc5b1c54521592166173885894cb3efc5f6854500e605ac85a82e715a242ec0ac815510ba44146018871180a1c0c7e1880d06663d343698be290e300dc85083330291217638e911304261092423c4d104291d3600382e703b644120b5c05922ea235400784b717fe05ac6018f3928c6515c60084db149a480c5fe416b896e2ffc5938c050e9a45245fe84c102d51d36380908b231a1b14406901b180118160ab817a8a2f016480644599df23f6c31f416b8e12174433f85710a6611143d687c720223ec43528ff508b2195c02a842f2432300426f8517029a05aca548a4c88771b441cf4267887636bc6f482671a4d0eee2ef835284b70eec57b83b71605065612d860504b206542b547199d3a2f1a254cb9909521c641e583d715f51c669c78aee86f30d8c768837906c229d2366d2191f564d822fec7130dc5121604980ea86c70d8c5158ed114610d8e1b18b5d06d62de21b1c3631da22d8a111c5a304463a22241c70f0e26303210ac5530aaa3ddc24b41c98e1e13448a280a1100a1e948cf849b092e120c242870f0d3a07246a08d7f0c16350c1d388b0839303cc3078215016609d413c8e191bee09846e782c5059e1d340e445658aca1574816857a8b6319b47bd45a789b24ada1b9c2df023d0c8e3878a9c828f2fc40a386d107620b5c137c71b2471051e5f8826f028e0fac996414799a609bc5f8814710962c9c438414799a609bc86581cd0b1a074c5f881470d9a0c8c276867706350c8e1b987010646428442e432383a604ac191919f12190dce0c48373025607340e9871b1af6358a1b9c847109e21741e585b1283109be6698d4d028a0dcc5f881470aba09bc2d381b50bfa29cc74893f9153917f62ae81310bfa517c65d8a748bfb19843618cc88b4f06d41f5871b0e3219cc2d3813114aa2a741e8865d22c5169e2d38a55153a0f4432e8d848b4f198489d8d9d07a21c3c52b426f99a635341b98bf1028e29941378b270e32286c50e8131197509be5f88a6519a635340a2837304de1b34095871b164e1c649a58bfb0ce636746b8870f0c7622346ca8d910b4e17f2532ccd31a9a05141b98bf1028e1b443668307164e52546a2472384fe208a1b9cbf1164e334c5f8855d06e63404387872286e70dcc6698bf1028e1c6c361855d1ac2467c7608a651af313cc5304d61836a4fe48cf8ae9048a2b9a680c1b51ac11c8ea2f8a6686e7334c6848cd319ea283a137ccd317e2051c36686d10aba0ae46a983b1084609dc20e826f05ca0b841398d75060e34046c586d10d9a0c1c6698bf1028e0dcc6bc8d9f1c4a0c4418a87231b8d367e36886cd060e36e470e83190e4638ca1b9c8e706e6387c1798a4b037a26ca680cd011b3235e44738d9f1c460dce1ad83731495367e1c28da69b3338d46e483111c51340668493f920722b3455380810bd635e46804d8b9a1235826bcc3d1079625ec0de8a109aeb1b34368869725964d2c2e481fd00260594a4d4d618e1e4fe45744d5d8ba633c2391c55d27f21c8a6aac539230d354e5938bf08b6f16dca054d4da1422fc26a2c67317f6351450e8a1b22d228426a2c12b1af236041bb8db090e306d44384d21954e06d45124d09836a340e0db896099eb06f44bc4cf3837a261a678d29d1edd334e2ae8b2d17e133260c482f3079a0e1c660c77b0ff61b8265dc70f25d50c4e6e083131b6d2fc636883ac97ab04c40958a8897a300247a04bb7a37e06f45d5c1b714292e6e5868b35836e27ca597d2a5260124fe3878b36828f525449f86d10d8615745978c79185a197438786dd100a20047f187c71fae31dc0a38afb0da231e429c86d10ad215742be8a3d0de2312c8068e8d14f1051e63c81b514f206dc0a389e0965f2cbc368855d164e2cb456f81b514b92cbe2ae8b2d0da21b0c597865d0e1e1b744028fe31fae2cd459390a116012cd636881b5214229fa597c6d115022c9c0da8b028e47428433947198e321b3486d89972911000639180008cbf18440f7412f86ee04bc32f8d8092a7254c7914b2d8e363f822d5c5ab0b5213e2594c42505ca0ec255fc1b915d1268e22285d5226d265e3458543212e254e2d486be927f1b44495c41307592376146817a916b14e477e44518b8e114240fc53f1df90eae0c48e591edd06ee20981bb0e160eba0ddc81f116a195c0dd892b07563d440dc8bb120622af21d5c92b116a207c436865708de51d47b083ab02523c5440288031fc61f847f581b911ba2b1a495c81f03762f0481881b9159506ee40f860b08260e0c0dd82b9251a51fc7df840b0fe50eae40f8fbf251906ee45a865708de207c7b788030fc220147f1886d0756) (q (ReplayFast.packedGroup 6 0x2cf425f919f0e0214e42168b8f16a217548328dcb0c22186c60f82df1c1e086495c442da74e3ce42b6877716922cf485088831daa136429c84e520962f8c173842d047e2c8c3ff878e8eef15b429c90e50b561b32216c2e7196a2f2c11f862f183e04344a64397a74e3ce41878b490ada2cf485088831daa13648cf87010a720e5ca168777194e2c6c8688c69247e4334825842d022a4c3c5c385d526411dde8cf8ed5097e1c0442d43979daa12fc8cf870110b61ddc2b693a71e720c3c59e8ed509b2467c38090a117f62ff464383df1e660e5c58d862f182e0f7472e4bfd8d8a45143fd8f5b0dd639b41ea8c1728ea2c6a5fdcf391daa136454c87770c32305ca3a8cba872f0e8c79c830f17f63b5426c82df274e15b459e90a111060e5c5eb47779e723b5426c84bf233e1c0442d8a9918d21ddc6438bfd0c32305c8188cbb836a2c6a5feced509b23ce48cf8701097e216c63486870d8a49122a6d09b0a9a427242dc6170d8a12044c2879d0ff64eda21cc3d510b50e5e2b684e508723e0c1338399072e13a604c856a88732d242b6920109d24d8497b843904ce4b84871839701323eb20c1c18326c2240474b41838ada14e4272818300161ffc74b8d5483073e0c0a08f9904ce049420f839903060c6a5fdced509b215b429c93a709ca2f8e3fb803b165e48045e7d2190b2e193c18d4b51807610b495e8500969b42d485d8155169704ec0a54b498b1a4c9c366485f8ae21b2c2f48481179e217a59ec53925ba4f7c366460590021b4a2d9c61b03dd164e2a28604840f0814103802d0b6501762c9805c806300c4015811896770474014811a967300648d1499989ca460477840b5811a3c1a003c007002202d22d4d31314f5006600c85a8928b003400e8148855b0ab41a9417782ee4ffc91548e78e76067a44ed0bf08f90adea3a82b701aa4f5a3fec1ed09791f660ad8f1d03da4c541aa81251cb508b61168e0683bb07741a493ce8e931334218849a8e5706f44e846ef83121bba04bc2572802025c0d546ef8d96090c1e990af21e51a661e783db15bd19d6098812b153d162e2c58e008b8317045f183cf17c117061e983d9184116a600580b4862735ec1898d628a9f0c44715431d8b96170410243178a9e0c746b683171bf10c7618e83111ad5153e6d58da91ab1147e0048d5a845b370c1318dee83bf08b40ef44298a963c8a1a1c48121f90c7e1e788da86372f447cc9140860f17148e9815b207a3ac42f543058d2e058c1aa82e1a12608440d84289827a05e201ec3a7083a00f20b3c6c9199103a632e86c50c32469c8d8403d88460b5c17282e1057209841d18273007a03a434c8167060a2dac14487050e1e2e3a182cd751e110a2671a8dc91b320c7c18e8e5f1dee361a0b3c98f036e2a9a074c41301d2059c44e8b4b16ae1c3c5a68289079645d4a458e351bc20c141a14167a33e19cc0b382890881059e8cf917516520c140a2831a81d32ce45a38b3b06be197438793ae807b0e8c16b82e104c2104c53280e9007a2ce459e8b4916761c148b340e98d1e467c2a190db12a61bba01ec2e105ca0b5c1d1854f14ca09cc01e851b0a4e147c34492fb060e16a43ec919f25ea03a40a28d2102ce0c6c214867681d31f643fe81810056052400980e900fa13543178749239a389a2d4d4ab035900f617082e505ae0e8c2a78a6504e600f433a919f0e5616a45ac8b6516e22e347a28a328e574bd49f191348b53517c2a185a90ab24bea33ac54b038e46ec79e815700564ffc9a794a08b5345d418285430d76059c32b8b4b13322d3430c86750093062486e403d85c20b9416b83a30a9e299413a8273233e4bd4a2f85430ab21afc35d872b0b5219dc2c885970bce33bc231847100924fc426a801902aa00f43ec4049a8be15642a192fb14ca0c143ec804902ce1d264c78b4b154e186405d8748807b051401e8167131e26645a6894516a5059e30c8e268093150c97a919f252203b426a88e70292012486b816691cf4bd4a2f8543095a512a3ecc99b036e2ada2a7ca650a9e2d44347869927c235d437c4699a2ea058c0d884bd0d321f622a7cb3d17f62cec2a788e697f70f3c1e68b49154a354c7e74b6ba7c247125a8cb5107a60f2c5b24b5196b60f645b84b29a01a2ac62af8fe094cb1a2c0a386f8944f29945138a0894cb06dc4ad8a27836a06f44b9499991ea1c145ac485d8e2e051c34a422590ba087c1128dac90bb37fc10d8dba8aff15ec2bf85430e3d1d2e3628687233e1c0476a84d9097e1bb442e87ab101a1d2c7e186e716d62ac481891cc90bb1b148cf87011f1521667e38e9e864f3304a1942898d3a0c9c5538b4d169606e40a98683079a2d3c42e8d2116aa151432d88db16b21c6c2c08859229213645a8828916a521765a58aa7169a1b2442e8b590e063e5c7e1485d954e06e48508b4e864f0c9c5ad8aab0e1e217242cc1b710b121760dc8b6706be1a0c32e885d21422db4098909e90bb4b449ea8b70864f0c9c55481b5144e1c3c59b87fb100a3d6c7f192ad1fae2d945b0856d165a06e45ae43278cba3a441af82f3064e2acca328e9106be19741798327156615b40c486830eca459c86e8537156e0edc5048b2d155921664c98991131e266474889728ca700c48748eeb087516b603982e71dca08dc2d6823c89530c1c9f8865320bd) (ReplayFast.packedGroup 6 0x54c59946af8d5e31ba327c64f15ad1cc69f6920f28b91b6e8ba90bf03611b5e6368bdb18360f2c95746af9cda2fd234dc07521d9193e7368b208c970f2c950460382ae3c3432545f59e662c2a27cc61915ad122e1e183c717e9117e1f98338885b158c2ef439b8bea09fa1cbc3df0673056c7ab883686370b8c9bd425981ce015a11ccb01036a29fa0c5c3d503161b2c93b42258596027c692421ba0625212107c4031de508262a290cd0f1e00ac91f41ff80e642b20a0c481196602460de81b5096612dc590407f9ce64b9c73c4043836a2c82005d3a70a7215b4021800b0027060c5a8400ba33e108c9d38f390ada010c29c801300fe00243ff9181022e002c2b6809107460e9c59e92e104fe0a8c12f40918bd6182c2c7826701063b241128cf719f60864676400b8ada14e403f87ff2302045c0058013274e3ce402185eb04363b5426c90a1233e139420f81410c16208c133809903fe0e841ca809083ff002c0048603041e37b20a0d19f083e428479c83a3074e1954048c34d0ada2cf404840a981320e6a048c5eb233e1c0429c84e521c64bf41cb81ff04122d5c8c68b5280ff4e9c97b8013015215b476a84d91e72139403f809125c2193a048d3a725ee0cdc009407f9daa1364850856d0b0e004c33685af0b124e9c97b80a9043612fc8cf870100fd004e2b690a111063b5426c8539274e13949b084f90d9a00e42c3858d0026050411c83a126160964048856b0916022c39a425987d22caa11cc539002642842b693a70d9a16142c484f9085e3ce402185eb09ca1a6c0ff8209274e3ce40218ed509b212fc850844104722e0c9f58b888473010c79c84411daa13648c6874b16bd050629c856d274e1b349ef85890b0e13e49b080390152086c76a84d9097e467c38090a100ff139418d86d707461abc7c1839904cd004e76a84d9214215b49d386cd0b0a161c29c858d0b1213e49b08039008602a44418f391f6a01fc9188ebd0022004c34d848b0f1e461c27283a1261637b2021c0a90ada42844418ed509b23ce429c93a709ca0b9c98b8141030610b422f93610d9a00e409b85850b0e16242d5823f022245f402183a117920e9c3c78ed5097e467c38090a11e72182c12c82670671010e173823928161b6c021818f22b9117e0c1866d087e3a5a216c7b702810ce619c8ac510b62b2a19cc573036a061c5238a45242a29020c1c7f7067105069d3856d1e720b9c0548ed509b214e4272877706ea4bdc22f8141274e14e42b6821b05ce3ce43bb837525ee2cf40548ed509b213942168bcb17a23e640c183a30b320264773825e830715b479c8b3d1daa12fc8cf870121420ec40c186af975e216c5d44141a74e14e42b682e71e721ddc1ba92f70152428476a84d909ca10b411c86af0db604840a046db8bbe172c34d46af8a7215b41ba92f709ca16242cb86cd0c9f436418d442d9daa4e9c29c856d05ce3ce43bb837525ee02a426c84e50859117e11f842d8fee2f3c59740a99e7214e49d387f50eee02a49d38f39214215b48cf87011daa136410d87f5167a1ddc29c8b51072e12fc216885b188510b69d38f39214215b48cf87011daa136410d87f5167a1ddc29c8b51072e33ac8c68b531c7e0da461390cd1b9604549664397989231148a38c4116b214cc71f8dcb0432087c3cb40a985ce412c85a80730152056411f823d0d5e2cba054c2df274e3ce42b68777169242844418539216a01cc0aa891906ea4d145a687f7015230421bac03b2131086e76a84d9097e467c38093a704361b141cb865d0cfe10b422f837510b61b6c5be88010a6617449ec445fa74e10b410d83971daa136425f919f0e021974362856d0a72216c36d88010f8e1ec49c68b7c885b086c1cb865d274e3ce42b6830f0eee2cf476a84d921420b9c398821b072e197476a84d9097e467c3808539274e0ddc1af845f0ba24634216445f8cfe1b1422c86170db620043e386a50a6610b662f904b151d086e327842d0cba4e9c79c856d061e1ddc59e8ed509b242848cf85390846086c825873106ee2a5454d85d103de39f430d8a5907ce2f2c9628f1c84374e9c2b6919f1daa3ce4850830f167a1ddc21684230cba136425f870104360154398837517062e2429985d11fea2b04371421ba74e14e42b6830f16a2467c79c90a1167a1ddc216864f0846433410d845f170625362e88e3e8c9f10b432e93a71e7215b41878777167a3b5426c919f0e02428429c84e50c9e2d445b2894d022a4b3c5c3421b8ba6383c683821b1b952e1e5b2865d17064b54960494d96ca25347244b6586ea0d7c5b2494d861e4b8487192fd0c5207fc1028b6506be4ae2327c42d274e3ce42b6830f0eee2d2459e90a111063b5426c853909ca0b9c4a68b8f216a01cc5a68159047e08f43fb8b2f243216443278b86971f2a5453b85d106be38fa4a6c65d061e0ddc398ce4925c2438c31492b8885b3b5426c90a10ada4e9c79c830f0e622cbc2c885970c521fdc90c864f0a722cf43bb842d18e225341738b491106139495c835d154242d40398b4d02b208f45c3c7c104011cc69d3856d1e72428476a830f167a1ddc26c8cb5085a31c44a682e7195e08fc02a890100e604a4550853506ba05440b992b90e621844a33494d995e2e3c2ea835b1c7d10b679c90a11daa136465a8481274e32bc222856d0eee))) (q (ReplayFast.packedGroup 6 0x2162f591450ff6200c3d487e1010a0b9405292ef18364cc465840a59c2618fc66a8de510120a1c60a40858bd6182c36b92ef1cfd00160218bcf000a247448f8b01191a151c596871b07de322c2ae86fb0182184464281b703de12cc5e68c7e800b001425980430a8a02942be855d01860fbc37d80c111ea1844042870f16a5021607a808481871edc25940c187de510a052c71b0f6d00160218bcd05be001426c80d920e61b04a31811b00e61c6c2f58cad196e183c765400585be1b242a280050e021b0425f8b33164232cc5b28481293a109463783b5014a1e743fd84970dc2029c32b846f20be3f4c1d3867b216a311c5c6835b1f95029624086c90ef621bc8738fb70c6e311c5c78cc4800b451440287a50ff61ea41378b21129e25446598cad0902202426190c1117a125c21984e109c6184c30a80c101860294002426f85be09ba048c075261901fe3d487a51545010e04884b30142010c03f8f3303222c9c26882d306462a7c53986c50d0e20cc54b8b8114aa1596162861907b24a1c32242d3a90a0246021807f114202e47998191164e12dc8ae81a90e3a024454e8a9f14e62a5c5d48a548123010c03f81a90e3a1c04593819122ba12dc0cd888307c63a5429288a101723ccc3cb855d1f3e2cac04882d300da1592169c6af18ce32946588687099a0b4a357c4c30d5d02460cd8091196e32cc637806d0a6e1204261836b0fbe173c8a84797808601fc1f18e950a3a22842bd810d0ac91abe8b287af1022506c4768caa8acb0e84210814520d506a61f18e950a3a22842c0810f0351066e8ab86170c32305203fc04300fe286ca4083231436066c2b28a5486470c8c79486ae8acb159454f86c50e973e5c74c45659e521c6c2b28a9d22920b941738a2d0c164b220cdc2df0aca1abc16f8565153e0f841d18a1b030e15cc305874b15224524760871d0ab62b047f2819a8e971334a0d8a9709b203646a845658e361f0a27cc4d50b0101fea42804300fe13e40da8b1322921c741d0874a8ac3029c41944f99e521c6c8a487970e1e32aa03fc04300fe06d43878705163e3ca4590407f808601fc38d871d036a2b04590867f0ba2506c26684591632184427c84d901b2169c2b283e105be2cec08d82b50ab615841278ef0812302441e6407f88a6010c3cb81b51642506c2668b1909b24bd403f85d115811e5e7948edd0f860b9c3cb915e8f870f9421247b587da039c89a47358f861eac406896c8c9f203440887c30f5e4ca2042c1b71631010e0218085164e1abc327870519191abe3828a9e8c9f521411cc6c903122c9c5b2945f0abe3d9c38084b7229245745be870518de32b460e83cb0c3643043d58fc71f6e50cc3f28c46808702143828239179e02143278a2f0e02517c8a492f50aba13640218a1b153e2a4454b88f525ae0fbc539873514a9010e38092f509b21b245ed80430e024bd425f945f0aba42dc308886f0ff650dc370464f810a1c3c5604141989e31fc7b18c84810b0214593814114fe2a7c0c486ed0ae2451453987fb02c60fa47ad81b1144239b4a2f8a55153a039c0cdd215152d0506042814128be157ca3184bf03365214a2f855f1ece1c7459384b7229245742868c85283631fa286c6ed228a3cb4357419b964e32340c486c9012245140de8cb30ff612cc437915d22a90506042864f028252143628571096e14346458c850cfe48540cd88328a1b06242b886ed18da48546334141964e32dc646814118de062436480910b7e1b7c6598cad0ff6130c40487a910de06f4286861b0966128c02c84db0172495a327c085164e0fa47b38a21030a06f425984b728ea3b041e685710c56322c90a8c848c5715c48a287fb1eb639b460d921518290f3665b8cb3183a16cc65642d38ba21162042c64f14fe286c04285430e3a451440187e105a629cc3768a9f0d164fe497a855d0d7e12fc3da90b685a7451440187e10a861c7434786bf0b9e06dca2f92f50966157425f84d925ae18ac31f40858c9e2a7453f86c914362f3c20991450ff6201440088030e8a1dec7ad87a50f8e1f849568a9f0e362f2453983cd262206dc1c480850966452454884cd0ba242f49c3807f0c920b4c26c80a7092e120454b4bc98c9e2a7450d8a7f228a1fec7ad92ad153e200c3f081b7179212ca327d48517c6193c2a1871d179e4bd426c81b516022bd458c86ed10122c8466b85f78d1646b42fb4be397c6193c38e81bd036a4bd425984db09b22c4ca0d8b1897c7193ca2f855d036a4b5c590464f836a2c045f18b210c9e1bb457a4be3836a2c0456081bd09661c6c8a48b130c9e2bd42dfc6830b7e45125edc1b516312f3e0c381891601193e0de81b5158212cc58091450ff6200c7ad87e117922c84327874b11da17a41f382df0c222c641d385a701b23b5c15a4bc98e364d2c1f58bc92292184415c82e725de19025e5c60b016635025e4c71b08492ea61ec8768971f0e9c3054b878172472a193c6c9064d2df63828cb296cb1c3c3828cb696bf19748114b53836e2c7a3a5c74b15cd28be51784b296a31b7c9cb91f8969b039c0d84b3387de5162597c05911752b161f4932d041116fe1a785be9583457c54e4a2f836e06f450d44a78c2e129a41bc189255d1f46a2a8e6c8f6f06dc5904797945e17ac9778e448f1f134c3e8474b94362c848008b1e8e6b) (q (ReplayFast.packedGroup 6 0x2a7a191d43b0f090b4e25b8a97080a03540d89257035e149c26d85690dfe197c548421b837e07720fdc3fb09b2189c929852321a507760028c9f151205ac62c821903ba328438f81b51616086c60586191ed607ec40884b30fc24e0a10dc00518b252140da8b0b043640c463b421ba22217448a48c9283bb001464f816b18b22a2410c82d303ba086c605948507fa0644368853706d624cc49884b703f645e47dc84e71656326428e85210a4a184425883230aea324c24084c300da4a8c3ef41dd800a07721a4c47b08ee148c221842f277218443eb42d3800a31645448c7703121b240de81b509662c2c25b8c9905a6302c185c61b06150c8e2b7868306d617442638fb1088a1fac47987a909410b4e20282d286174514261830190de1fea169c0d524ae16fc143c4db192507ee25b9149193216cc649416b800a08640b582870326001410c816b050e07ec0df944f14fd0a1e10c8a89050e31dc0da85f4850f06d45859485031251d425b862a84331c4c3878c9e82d708640b581fb9e6607ea10cc16b000a2a2410c948484ab521454442198bea08bc64f41dd815e2c2a0b5c00502d6077210bc2c310d105ae002816b129200140b58217037e2a7a10bc1fb0806058c8a29475096e1fec0d887a9017206fc52a91cb152d07ee0df81b9143505ae5448ca1228a1fec3d481bd096605ac5858163080651d425b81b118162e1c64c41dd94fe06fc63b4193837e2a720b5c1b9015f06d454440438846349a002c0af02d6518c38e8043000a3ca492381dd0e0a2c840c989232901064e3828c6f1642064c1eb8c1c83bb1c7400281dd096602841d18bca83bb518c38e8f2909b2248c0cd862f08423a120c9c705164231bc60e818702a606dc83f84b309b22df20b5c0af00860e5c00240af815e05ac143819303ba12cc0508b65000a0e8c2118bca83bb010c0029247074609520c9c043179a2d94002924703260b9c17285eb0c16086497784231cfd064e0ee8043179a15145b28005248e086488d819325ca4cdc16992ef03f6081c10b42d380e642d498c8ec68327010c5e6867316ca064c16992ef0bd6085c73e8e0f057e2f9a169c54500e642ec85a811f02aa468a0eecb650086001492383e10746182c0ee8219996e2c7c8688c6c83bb010c5e6911b05a64bbc2f581dd1cae383c71f8dcb04322e3455983db16c10b4e0218bcd1106151403990bb216a16b498b851f1e0e05540ac802109920dcc01b80d9054612fc48c82670b9e2f7446c8458850f0e8400242558966028430580b3036e349c1658ac6842f2e345a28b7f0c32133422c4209a74a04720c9c4bf09b2066c31783cd1d06391c350845882d7010c00280af07421b441f292a90e36157c1d186f9084a4acc3488e5b0a3e0c2414a843a815f010c00283a10ce60c2c91f8545219a00ac0a4830103264ffc0ad83df069a172c0b584b30142147c05792470746182c0db8d3f173e2c7a0b5c3df069a1514866923f074219cc10b932d27ce3efc6c785eb23a60e8c30583490b763adc12a85a0828322c467040d784860aec68f40a585e221644064005814a001406b8705164e323206bc0a5123e24740028043164e08246468c4f0d8a1a1c06b84b3014213444198c850aca30040738b2e81af2c9c646891f123a010c104815722a62f3425b814102d5029605284b30086035c00242398312046e944819e81af1344050818902ae035c3808fe116522c9c2af805916ca06ac1628f3d038e02e40948055033e1cb408140d789a202840c481572512288c0cf40a581ae010c00280a50e0a1b940ab91530a19035e0028239000a010c0ab91530a8a2f3459384b7216a32b40cd8cb3171a13344d140c380d24efa052c3e901ae4cb402b93ac800b029425980c3014a12cc0028bcf0086046c26880a10e0a1bb49448af52356067a08dd481014b00140528b010d8a1c1408d874b1801046e0028705008615145e68c7f099a506c64284d928c615ec645855b0cfe17442d3861108b1029600286cb014a046c56b8705050b1b7c0e4cf2d1cd9046e0218bcd03921b945b2811a84df076443c411b8d961b7c3fd8f5b1d324ab460d40a58086001416f80a50e0a1bb457a93e71626506c58c84cf1f7e136406c8b1f0bd63b2c307811a814b00140218bcf179a02940e4d463099e136438286ed18c2506c63340a58dca2d9405280f50dda31b207ad431255902963728b6507aa48fc1f38fbf025252442f580a5099a03d45c5941b0baa32c426c8e5281eb0f543658571255a4bbc4068813199e394439d88350f9102963658cab0dbe3cb49564085814e090c15e826b0eba1d843bd87a52192192a002c0050086021425980a5018706dc58040a58f6e13443648b2d0e3615740db81c915ae2c7c1629097247642dc32b85cf0c221b849cb8642810b00140218085191a30042a28bcd22262cb438d87c519161564a1c8b6d0bd64bbc97d870f014a313a042c043000a2f3c0428b210d9230741e88bcd195a1334061870116ca1b0426784d918de066c65981531071030e26683d1228a1fec401877b0f521f841c4933119661364a318cb7270e17441428648810b010c5e78545179a444c596871b0f8a1564360943925f612fc26c808501861c3c58f40c38e1e306c6588c6d07a2521a042c5eb010a2b5c58f8f59156617b4052c1e91bc9) (ReplayFast.packedGroup 6 0x2a6405c88688b7740c42d9c1c112dd16b60b1898a8ad3042c8bc456387720edc5fb45478d2e100c905451d880a0a0c8ba805711390a0e202828301ce149c0d8450d8a3614747c344e387fa3a921fad08907fa149c79b41d387fa06441cf401d837225e2006c1d3001a00740e68143067508e611c84e308260fd41d644e383820fd427684070e161a2c38b841317e21bdc30884e10a96425c35f86570cee173c42e85970c5a51f427144078e2e265a1fac1c10a1a138418590970cca195c34587170a961afc4cb854703721a2c2a586bf0826207440d897d12ee1d4438981890772437420383f505e20d4c3ba83068a8f1c5ca4981b9103a206c4be897b1ee61c4c7b783b7216e201c367878d216224bc4b9450d89c20704345871711661844385830b0a961afc2e790970cae138e0dc86c112ee12fc38982c30c8e4e5c2fe430b8d161c5c2a586bf132e3f842ae86950d360c2c0bc44e18e2e152c3458157137a1b047f085590a52118c83c44c99f0a42da158c24105610a4605c82908963158c0d544a38abe06aa250c661077e0d6494b447b86c207a466392fb1bad08e611c81bf08f6122e0e0843288f71c4c0df847b2766518438b81c127f24bd44b2855d097e42dc30893e9272e191223dc40511e910ce0dc8958847308e4a308717096e452438987170a86160425f93f90aba06fc38b90b70c220e5c20983ad0312137c84b865708660674877845888671a2c27687170a86006c26f8433086211664048a8e88671c5c1858d88872f29f41908a7a8647166411b430b866e425a169c6270b4d08e60dc868b037e150c38b92f52292425c35f84d9142e195c2e788cd143108667a6879f0bfa13bc9cc40e381ba038c01041dd814212ca0b5c5450806288451e909311763b042b18edf241901fe0b5800500fe327c0ee8c1b0472086465b870d078e252425b8cb1051e322c79989ab18da02e43439268851f120426186190ae2062473686cb0c9d08660ab8c9f1f72322c10c89490d92062425b830b196108e664f81b9163d07760b5800500fe327c0ee8b1f28da322c11c8cb70e1a0ef44a4815728ea12dc06a8c6d196206ac6da855f1d8232aa11cc00500fe327c0b581dd163e49bc4a441dd8372327a0c9c1d9217601cc03093c102660b4a091c4b328ea2c7a03fc16b000a064c03f8239129206e438a812303ba12dc22c41dd8372048c38a862f03360774161828f172a1c7c360810f1c350a3e38a845883bb307460a8ad7091628143b441238a8a1c5409184b715ae2bd4161868306ca0efc20d92970f061e1c5cf87710f8e07747d88ab3162601cc9e093748247048c1cb8fcd178e4e2c16187150646313c1478c8486470b0c38a83b90646106a1cbc2c30e2a2bd458c8365051f0efc261861b2532106a091c715182a2b5c2618fcd024630045a282cd0ba622da11cc07f02d6064c002894903723efc11c87150e3e11648a484b725de17ac317819b1d0108e67df854508f60a3c25b8ad715660b0c11c428f8a8a3efc23d8433072e0a3a23dd2110d2e056c1b8837b24fa2d547518ab288673ccc78c8ab30fc62b9a1cbc2c30e2a0e5c3fd88070f521e3420d83b507722c046428b8711750e5e2a292110e2a4514369891d185e3a8c580428f8e2a2d1460a8ad7059a174c2618f33116e300203fc16b03261c54002839728da0a3c03f81b915ea2acc2158683059a174c0e084b308661166590871f0d82453c26c8b18886751b40fd8b19098612043248ff10fb61f7428385330f521e7c58984a3092e01d426d905287c3156c7f2407f851e05ac1cb946d03261c540dc8af50d060d940e084b300fe2c841e183e124da2b9a1f0c07305ba51b444388890a8a049c85d83a52782060456380d1268a1484164811d1e0e38146fe85750726022a03fc1c1096601cc16e946d0e2a0fec0fd8b19098612041e68ae7173e1b4c8b687fb100a141c03f43cd85ba0e9430587f2872f064c0b5828f129206e41cb83cd16022db4627926f096e0d8416685d3191a321424084c310ed0f362a28189079a0f840ab926f01aa4584441911b03560ed42af818d1d8210cc1b2890d244110ce38a841b0f061e1c7ad87c722b23ec465643e18e2a2bd455983b712150f3615c82cd1566229c452926f096e03548048b8d170a12fc42f439783722f1c580800503722f1c57a8715076e0f341cb8261075d0f3657a86ed16410e5e039854524de2bd44448887158e243c57381d92782449403082d39bea4d12147c19302d600144a485450e2a08bca3a8fbf15660dec16682398ba6056c8668899162617ac2668dff022a38ea0eec1e91fb2400a0c9c16b000a064c585815703ba328438f8fe10d82157c80681ab076a02e43b48c99096e039c26a84b318161e3c64941dd82d600140c98b0b04323f3463b81890d92077460582d309660b14a208c5907961344050914504721fec402880302521dec39787e10b260e246748055051e040a180c4af1fbd0b4e3648189096e0c2c64c421b8c360c020eec00502d6064c5858933126210149d64193800a0864117948082d707740c981dd02d6001410c821b14e606e41b28a1b05a629fc0e084b3206212dc52a8a9705860efc30d841b0f061ea47ad9133153e0ff48bc80b906e7130c8b242d38372286c1b28219076e0704259832308360b0c52a82d30dda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c08a857e8b9b51fc25b87070b9a24f489983c3102a0f343c6945d125e227a1b6c1b909da0db40ad8fbf1ec240f444c812900aa1a6c1ddc4b707750db60dc836d0d92062426f86a115f2188c9f48713100e2024279878d163a2c5c4978767156d1a8620984b702ae1a843808fe10abe230a350d47f09be4514404880718d62e243c683b7125d0db644184ed124a2c14a2e8713096e51fc61983bb16e219841b68c53059a4a5c25083b522c23012322caab0c562bf21ddc1570a961a3c3988f611a263b1427581250775155e0478557037206fc35081890e0e1b140dc81bf0ae2137c322914f228a13cc50c87fb142e3d6c3c8829f08fe3f9450646458e0e12dc32586450dab50c414f464b8e0e192a350c6071425191625b94750c89192e8a786ed14e1181e38384b7229e29f22e6c70715da12dc8a78c4c8aaf023c11c84df037e06e45418a1f03121c4c25b880915350f861238c6a82bb0ffc7b2408f847213b40dc815d0a96023c799815b1ec240f48258339113204a402a83f30d36015435786a0811f057444181b9011e0f8423bc47708f7511414f9133159d11de36287070372453c27988a90ff63d6c899887515e62bc406c807526be17348cd43e19106104c25b9031172a3c4ca3f91db076a073413783cd8e0e453c4548c270aae1fea137c7070cc23cbc87c41cda8fe152ca2e8ec5215a16342ca81cd03a2166c08592790c0e179c1338722811f05742a581b90826023c1e68af915b6103c1df826f08f62ada137cadb077e0b0c2a587131122220c03990bb1d423b6c0ac84a115d64f041378eeb1596182c0538d33065a0cdc05a85dd0daa0e7a1e6c88308262e54789947f23b60ed41e68413172a02e4a3f84b70e26192c09886610dc620144038fe30f1a44747628c65125e2e0a1e6d47f0a96517476290ad0b1a16540e688ad0216179c102408f82ba06e4209903115f21c4c0478ab7059a0d841e683e115d604c433086e3100a200c7f187e1223a13dc3248b17085e173c03a84db08ed0f861d281bb0c16029c6978e01022638f21e6c4bf099a130c2bf8b1707c22c72047d0310e26224444184ed00e60b7485d8ea102aa023c57581492346198401b8117023e246406c84db0b9e2c744668b16811f01cc750815502b2148416e83a527820f340dd860b0042034477593450592023c08e8e19072615d42b5415d837206fc0ae8f33143e1c1c36284f3229e285c4548a1924b21fec2ad8f5b1fca0a7c506415d837206fc018815d096e40c4367c6450d5f511414f46458e0e453c529415da8922842018c4ed143e1c4c25b9031153618bc52c84c30c360b0c4558645064202e43ee8a95245e086426d815d1b1a00c40a146a195aa18ac552469b956e18ac58b44f59f8a13d2325cbeb042e31122ddc2c309410b4e347815b245a0d4211cc23908260b4c1d64451891e13da11cc5bb04723f3422585bb1f9a1514169823909da114409881b919c217f44028fe31fd613dc58a842f00ea136c93d464380ea503a228c5bb1f9a0b4c11c8abe85d3062468742d3838216ec174815b0d2e0b4c38084510c86192a228c54511323f84a3e81810ab2157402f852908a21bda321c7010d2e100480586f885a7070411c85bb05d2193c2a2815b05a6192c7df889902fa0604094805503722c542f6912285a708e42dd82e91e32190c0c4864f0a8a48440ad869724fa137c200835103720bec169464f8a8a48440ad869724fa100c9d642d38a8a261c404818116360a3424482d28c9708e42dd82e9288218da321c54502b627a47df8b6f02fa060444c812900aa3204315c5d52245158e19582668897070431b42e98e260ba21a4c54502ae3e3a174c1b9038216ec11c84df05d2277457b8fcd096e31441238c6885d306e40e083490b7608e417489bf130e0efc7e689e90d92190c0ab91a909e627e2174c34905d216ec2a2826f047211042dd844b0c563f342b1892f0f0a1e247a687e111c612dc9f48c870c364932315c3610b7606e411c8ad9077e07a449792970f061e143c487710e761e7c7578f4d0fc23f6436f85550aa2192c0ce862a8c97067c88e8ff9162a10bc248807509b642a423b463f8a8a09ba225c2c3059a2d1a1a4c5bb0472112c11c83490372070417485bb0c7e096c5818987111a222c0c986439216110231fd26f080a20ec41e93ac8c6f06e44c34349874a0ba62dd823906920ba45dc8bf703722bdc7e68563106e3142174c34905d2104c1d742e98b76151411c8413024e3f340e081b9111622345648ad9130e0efc05382e90c6e1e14497844121764f040398181025214940ac91a100424a2425f84c3240a2c6a31bc0a70e761e7c7a6819f0dbe1b8c2a8862b89de1262174cac9014e13b42aa821509e612fc2618b15163601d49ba82e91fd1112e22581b915ed112e93781c113b90d262dd823909be18ac1a481c10372261c58181890d9213cc4048b1508962c6a1a4c54507f607040dc8ac9130e07ec1e68b1b0882029c2618481092e1e7c3ee90550b9e17b403a84db069118ae209946d075d18562188b148c27146c29393f48ac7158c62883bf180517d616182d1137d16fe2768661256116ee11c81bf0b7e08e40df85bb150208e40c484df0e2616cc25b8809153116ee11c81bf0b7616fe0dc8a1c8b771c4c2dd8a57058616cc1fe84b722f2) (ReplayFast.packedGroup 6 0x3acc480417f8ada4804230817e8e1715b42728ec1267e177a230c7ff08c201f201cd361243200e43478543211e1af20b2c16503e20d4a383c56d26c235548c4812106a51abe03990bb21ea19e409d80d10d5d1bfe16192968df7136426d8af128362bca37cc6c91f6d187638b868b0a8646b48d741978a9619ac09e819702f2396c30e46d7898222f236aceeb0042094c21d46af8826056408b8df507651a860ab823327da3da2031c68f02c60ffc1ab866b00c604fc9b04329a8223a6a013c0270651196609f8137113914f629e866b1ef1188e3fb827e8c3b11b435e45f98cd640fc2d5880a8b9b1c4c8a78c6687c30f8462945b389ca4f7c2fc44b1a7da483c399420d841a376a0e8c1cf03a20aba031c16300c50ef63478f0e84df3dbc61940638d1e018a00ec713003908e60df85b282bb06fc245401d847212c400e865902ba0ef4137415d8d4219640ae4239837207040df84b1003a08e44e788fb11f22ba453385cd096e15146218be90c3a055c0be812928d23b1461f42398cb206e40e084b1003a08e43508623003a12c435786a1038208e436a42fd8a5a130417e46d582ae1514209871f1fc21b042af900d035610245cb8f1f219a04e4086883b107a038c8a789fe8d5f1a840aec01d0372070425882390c461a840e084b1003a08e4209871f1fc2157c2f2815d13ba1bb44f446598d4219640dc81c10962007411c84130e3e1abc311c623130d1abe36084bf038212c400e8f33135602e436a87fb0d5d1b563628f5b23ae166c7aa947d18d11abe45484b08d4306e40e081bf096200744b78a1d096e453c54c4659837207040df84b1003a08e4350946d0cb2261a350c96f206228721e3cf5b20a10ef61e383bd18051a6e6188be9051e310a067c0cf051b055c7af84b700ae0a3232cc4130e3e188c7f080d502ae128a311c4130e3e453ca3e8b1a8963007411c8413037e07040dc8aa1140e2c8c258895512ae312409885cd0c46307a322c4a10ff5188e25b8cb50c3651a49e98cae8b9b15140ab80d523fd12c62a2895512ae3a8a250c56f21890a3614680210272164a23bc18703122c0a213c42718a60ee45fc4427877e0edc60243c393be0efc4e0436d8a5a43e2159c6191c350a761e3870d05863dac1ac901681bf1864161870d0fba2034323905b11ed01460288352811f04a478f406387fe0d441aa82fb03ea196200ec1c1053a1b14389801d0a86023c03180df05660ef413781b906da056c9f6920f1ec240f401583c3101a231473686eb137626c430890df09e626e44bb80e31d550f0e81e815b0d1e0ef47e38f4d1d3e3c5c1788657060f0d4c35e8231060d0db638994310b350ace35789b481bf1c4c1b681bf0daa257a031c29d0d8a1c4c00e808f084e018c9f6920f1ed20acc1de826f03723d844bc8139026650ec40688c50dd6260c30884f31302135406f42b3a7da483c7b4806f837225f2031c427053a1c4c00e808f078606e403186ed12f5018e1e183bd04de1c4c031806f13860acc4c7406f82ae0ef438985431e7a04cc85681392876203482884770cf6038425887ee80c70f0c1de826f1e7a055c750806300de1c4c250891b138512860ab8133246a203423bd133118a209c41488bf13b10f0e38989d3105620b449e83c32266271440a878d037224bc4be899302ae4f0475090df00c63e42213c29d003a023c213868f06da0ef40df848b24aa058c1ff88cb01ce0d54947896b04220a5c30b8e08884f1c4c1b681bf0dda258a1b6c1bf12c90a760e0801d011e08e4213836d13d627041dc82c3037e25c436481890e26150c276815708ee2744330829d0942437429689df05e227ec3478d1306a628fc275805088ef27ac0df897102ae1b240c48841107e1c4c26f8f3d21be04e440484f3140227ec06e93a10041109e0478239003a0db44f581bf12e21b24420883f0e26109c4e88ff3053a1fec28585090ee23a4c7b489de884f055c420883f0a86104c79e90df215a04a409c8055217e06ac2af818f0afe008425f93a100c627ec4cd85d51e850d863478426803b11dc0478361038200722e5c15b11d100762e586230c8a17341e3826f0039191632284ed08bd19160dc897b127a25e2311d46d1e6616ea2e5c6c50e26172c0ad8f331eae0fcc2e68f97053d17360dc89768b97172c0dc944912f5172ea3685bba88a166e899829f13650d860e0836080a314a42e5805086c30d84799808f04720db21b0c477011e08e40e0871313be0d844e881b9131251b42dd89c086c3277c1b68127108220fc2a1841328da26ac0ab8f3d1382060409c82c301c62804317861b064227ec03c899b05da0d847014477811e11dc2abc1bf1e66122a23bc08f08ee0704a2481bf12c511de0478239038206fc4b8436d8372262210ec13104390ace78d892e8137055c2a590ad1eda01a44a289e7165650b420480d52011023e2ab808f047213b40dc836d0566056c9f68fbf1ec240f444c812900aa0eec32283bd04de1c1c36281b91106104c23b84d90afe157c04d8b97019b13cc571409b831201a414680cd0912461430886eb101a1cec7e3819f07120274120809a88ef1c1c36281b9229e13cc58842b386da06e444182b3037211da159c883082612dc2e683bd04de0f340e6c157096e220c2a5945d215a16540e7859b039a18a45ca81ab0566)) (q (ReplayFast.packedGroup 6 0x2bf2166c2cd03720efc4bb42cd878a25ea12dc36506e2270a11cc1b9142505ee4b5885b12e1048e4e5885b13a1037e2dc8c1080a7130c2b68539268e430200ec01d00c201fc0918053233e1c0476a81b9037e07042b6853901be018412d823902ae14ec09e817b0cda10fc900423980c2037c0e081bf0372467c38080530246096c209871f1daa12fc29c823914ea21844318a8109b24fa43648189076e2a643fd880710de1e3430d892f14ae1c34220425b84b62bdc4c38a1d16064fa493888070e2a110214fc157119d048e76a812309b24e9c029919f0e0212fc0dc81bf0ada139403084130e3e0b4450e8b1b24e2120422085ed03060b349b44123a33e06e40e08061082608e44c38fcd0e3d036e5408a6722ce2a82029c413075a104c8cf80610e3e1c0476a84bf037206fc0e0856d09ca037c168829f143a222c44693a709b22c5458d848103061eac3ee90c1039a184430d80b915b24ee429385230d22396c94f8309026a036c09186491dd6014c2f6430b82524bda180c32d065e4d82168c19126c90a7e030863682470fec782843a81bf018400e829f01be07040dc8122859316ac2f140df8ada0a7c03080df02c60ffca3a81c1047249548ba929f107620f485f40df80c2112c03081bf03723b548cf93a7143a2c5425f84d90e023efc58d80df088217b416688b716060b2459193790c2244da164c61724ea3b3a14fc061003a01fc2b6853900c2104c0e081bf037215f414f89bf14ae2b640b5871e853f15b429c857d0e0215ec0dc81bf03820184209829f02c61c7c34b8a3d2126100c75e818f03620a74180429f897e01844c38a1d1d8213647df80df163617b430d9136853b100c0b18ec121263b7c0d84291a30200ec13f41cd89021b5a0ddc1571ebe237206fcb1b088a2c5206dc2cd05920ae41fd806103a206e41fd8ab51592014c36a409ba33e12ca030c1b9038206fc00e854300c2026c272856d233e3b549fc870101b6037c0e6898912ee06ec14f897b101a1a3c0ad8f61207a3d3475e87f108ca3c548ea86570071073620981cd042f15b49fc84e50a861a3c0ad904b0e1601441aa838d081907362b693f9233e1c0476a84bf267e11ec58e8adb0902186c16181830bfd037e06d856d27f2065c76a84e50a8606e40e0841301be06ec4bd868f02b63d8481e8ebd253e1fc423291d5279643549848ef70b123eac90c41bb8ada4fe4a24898881bf069c2b693f9110606e406d919f0e023b5406f94490df5069e99f81971daa150c347815b1ec240f43858ebd06aa0d4c4f883f30b224c2206fd3a7267e06e40cb8ed5097e467c380856d27f213942a18aeb163a2c5c24081830f0a1eac3ee88bd0172037c0d38af90d1e056c81e904b1d7a045455b8013063a27c20d3c89106b224bc20d8ab7059243d403981bb02aa056439140df9122105c06f86490baa2ada0c1c79f1e9a124c9a085fc81bf065c16e86ae81b7065c20983ad1e66070406d80df0b76467c380856d27f2065c76a84e5082627441d682d1138212fc7998f131356277c1e180b906b2106c3c28f4d11561b7c50086c3034d037e0cb841328da0eb206dc56d02ae4fe476a854308263d7c25880db1f1a2e5206dd031032e24aa04dc01d037e07040dc8061082612cc04d871301b62c84362914f11522c643fd84d91eb615fc899829f0ab62bd456b845f0b4e2c04308942e81b71c5c185914925ea51f40a38b13097e2c6485b84450902184430e87d720ca115c2ea8d0d00e62aca04dc09b003a070425981bf0372018420983bb09c22e5405c81cd0e2612dc06d85cd229e0f3414e8c1481b71c4c65982171839026e00e81c1096606fc0dc806109c2220c20983bb039a40c404d40618e5a15b48cf8ed527f21c0425f806112b2287c26c885b1431018676a84bf233e1c042b693f90a86036c030868f01be060c4b293b312be25c430c8e6d101a20447a687e11e2a416432341838ada150c20993a70bf20eb206fc30d0826018c1d6406181b6467c380856d27f20c3420980610812037c4b288172766258c4af897103120edc364859b1ea20a7430c880d1022205432b89611f8e1d8c3c69361070e106c09f8341052211f206fd3a7096e15b49fc853d030619ac8fe873280c3036c8cf87010ada4fe4030896512c61bb44b84061a33e1c042b693f9061a060c4328a7715064fa41db880701be1e34030892f1465060e25b864b0c0d037e5348a7715060bcc9f4877f1d3d01869d3856d0a8619ac0c1903f26c201842ee813f026e00842938f5e81b7036c79984e50a86104c398866b01be486497d842f0d9e256c9d9896312be0bb44e646cf8ada4fe425b93a70d9e1cce52c8a9b152a186ca13473181b63ccc2b693f90a7a258c4af8971053a258229ed19f0e0215b49fc84b7274e1b3c5348a7714b22a6c54a835905860efc30d878b2181037e06d8ed5097e15b49fc85430cd614f44af8971246a037a29ec66b26c204fc90c8f331daa15b42a193a70306423c36686bd0b0a149ca05810f245d036e799856d27f20c3481883f924c240bc40b896312e245d40b080db1ea214f432b8d548e5b286c2598713096e2a5c8a78a9f28c21c5c9fc8a7f0aba062440490b70c3a335a391c2e31fcd1c563c6892e8e1b035420282dd035e157ca2942d185a20b0c4e044618d1e150c86a8ef70f32) (q (ReplayFast.packedGroup 6 0x1c440e084190062033c0dd8545084e023c1608b04811f00742a28419086e12dc02b826f100a3f8c04792ec84df0074388865b1ede09bc4928ea2884f15144f582c1811e4baa0ddc031083206fc00e81c109be25c421f8a83096e062436481830c8a2a6a067c01d0e22196c29784370826112c21384090a8a033c34183650432427c1a082c102522c14492892722ea06ea067c9df15f230ac4888b9522ea033a10cc36508f500c600e87110832196c0e0852f086e0184209833d0e3e00c4245868306ca1aa484f87ed0d8212fc10c4031883206fc0e0803112e10cf620c801d0e22196c0e0833d09461514799815b131210ac072c37b01ca226458b44a39e6610fa245c9df15f230ac48889ab024e033a23dc7250d5111e652684418d061102225c01d037e446453b8a8308830d941a0443f837e287a21bc01d00c2009c03f84339fae3cec302442b956e412c57c441b89463f8220cc02700c201fa1bec14525610dc609892d2853f20b441586db13690a7630b86470fb61ea47ad919282bb03645314053a10e2402026c15b02d6100c36d4027a33e014c0e08539003a018420981b9009a0dc41bd802716621c7c327897920962a9a013c01d009a0df40dc919f0e023b5425f8053004e07042b6806108261c7c0ae8a1312b23b0475f8419116d057634b8ed50a7215b42728163147a100c8498271031e06c429487f909564ed414e80ea809b014c0138413009a2cc41d6404d803a06e48cf87011daa12fc29c856d009a0574760829f009a06e401381bf142505760ae804da33e014c29c856d09ca01842098163009a1c7c14e8b9c809b014c0b1919f1daa14e4272806108261c7c51e84030d2e424c0c781b10a5212ac02680eb276a09c21bcc4c306f10c162fa8ecc84b7096c9c0416b82d65102138c4030609089e3478952844711e400e41d38da2074a05ac271016900960128222820b041411340618d3a01821e6c1ff0b49007e00f93f6876f15249a743798e2622aa1a0c7110c110c36118875884371c3c3be41838e224ef2029d19f0e0200742098053030608bc10d830d068249c4215430d80a6009c209801d233e1c040c1822f1daa4e9c25f856d0a720c34576841715e10c3610d8053004e104c00e919f0e02060c1178ed509b24e9c25f856d0d3a1a0c18683ad24e214ec2f6865719e10c3600e830d079a2bfa10dc053004e104c00e919f0e02060c1178ed5274e12fc1c6856d0a72007410d829f837e105c50b421b837e08e20c1c053004e070476a856d0a72007472781b912fa0edc48781bf12f210cc29d813d0cda4f2490040538ada14e400e869d00a607840ab929f03064e9c7af8b77027a04d45a4814a8307014c0ab81c1003a060c467825a8307014c00e869d0826467c38f829f004e07042b68157253e1c0476a84bf0306496410d89d313b2270c0c488090cba140c287916c843700741bc81890d920edc4878825139614748a2821b13610de641589c50a3a19741ac86ff1369060e029801d0d3a0784209919f0e3e0a7c01381c10ada055c94f87011daa12fc29c8379030603745bb8b49026a038c010847d089e1bcc75e437993a6275c4e1865d0ba233c20c1c18313c627241db890e83071a0c29981830eca20944e5851d0ba24a6c4d841839056271428e85d10cba0d644da82c32755014e0e0919f0e023b5429c801d0d3a104c029836506fa0de4427885112c64e9c26c8a6f0e3e29c438690631495014e8cf801d1daa014c9d380270e0212fc2b68539037e106c0df8ed509b24e9c8cf8701097e15b429c801d0d0610dc0c486c9076e10fc3e387b1151e12048a2880903061fec281878510de3ad4356443f90024fa221bca7d079a29ea20dca6b14de105e241914480a7014c01381c1233e1c0476a84bf0ada14e400e869d08261c7c0df896512c6205c1db84170f6225a492c843712d6147424093b303061e1420d44178d920f1640086de878710dc26e40539256009e013805302b6467c76a853909ca007434e84130e3e21cc9bc920d0b8e27c40c04053804e3ccc0e0919f0e023b5400e869d0826014c1be8433274e13641178a170e3e286432f937880a700748cf8701004e3ccc1e193a71daa1364209822f0d3a1c7c9bc8611037e285c0298a188787155c013c1c1233e1c0400e8413004e0d941be83c31c9e08bc1a0842b24e228421e1c69d0826467c2b684e50785009e8cf87011daa12fc2b68539003a06e41e2843f274e4cfc0138af115e614cc3d885d1088a12044008aaf214617f2013c417087e4cfc9d3801d078a1a0c3fa93a7003a06e48cf87011daa12fc276844116222b8c240865d0da61f8c40288010f4a1dac24b8493033a029c01344418ada14e400e87b11f6220043f68fdd030510fe00e81c1078a105c209919f0d3a1c7c0dc87011daa12fc2b68e4f0d0610fc2fe916d0ff6201440085070a661ea43d287c71302176c353925912e6173c4c18481208a124c308861b085e25dc74793b8887f195c32e853b12f1105e1e2801d0372467c3808ed5097e06fc508848b0d064e9c26c8a1714320f367d8848103061fb21e2d19f0ada139400e869d08260f0e168871e877724040bc438d86ca0df450843878ca2207a160c9eb05823012194cbd106523bd40754359876e0efc4da434186ca0dc456e431d9e2a3dbc582430d8372) (ReplayFast.packedGroup 6 0x4a7c25f82afa2ce055c32e92c71e2a0ed41ec87fb117645d446a89a501c62ffa14fc545044624446298c2b12260a7c63894631e7a3ce4a168129000a277c050866107550a7e4898c2b12222cdc4028fe31fae00148cf841f2759088e2a2822311fe30cc47e8beb03120a7c62494631e7a50b425f812913a2028408d429f8d9206240ab8683053e001498d852f25d6408c09491470ba6164c03c8b58853f15b40058ed5253e274425f885301424a24622819f09aa0c2a111c22302ae0a7400281310cc20a7c0c482f321ba0ed41e5900d1176003c60f88eb28050a7e2a28c8f124a249ca31942d097e27ac050821502350a7679c8c8f183e1b241e582399f6e1dec5da422382ae151434e868302fa4c7c002800b01c3055c2b6929f1daa0d7c34185450cba03840c486c9166e1d94a0c87fb0a0a140c1da83cb0f2222ec8ba88eb0902038c60c40e18ada27ac60288530da6322440084d501c2320a0fdc16b03f60eb210cca11143e283c8b38a1283f707ec111821914d6338c525421983f6036ca318f39000a08e48b38219149a136c26a896510a629f2111c22314d6292c52d826f87a6090632e92c68447088c11cc6ed14b9088e34e9167233a29341ec92c68433459c1b68a7a83ff236c52e41fb94b229dc5418a6903120f2ca0c865d0cc2036c0edcf39000907065778afb161e459c57041bf803a29e452f8a6d22ce2a320b5c3a302d506ee8158b1683671a1c0d941b98d8a3e5c82e41b389a202842b2416b803a05ac5778ad303662c3a0b5c01d02d606e478989ab076a02e40dd84b7037e303c6518c9d28fe2dec15f88688377055c0dd8f13076a00740dfc6c51f2e1b1485986eb0c322fba0ddc01d181e30f44fa84d10142214c10a9289193a067c0948131194215b494f925925ed06e600e8a4f14da2a340d9c68707b21b147cb905082d71a740b58f13076a4cec00e927f258e060e00e9281187a3174650817d86be0dc20b5c01d14be293c5368a8d0cba0f648d390b282bf0b7403984e50f82033a072c1c30301038626687b0819f01cc33c8b4b2175032e09982fb0b05023e053826a80c3174414e4031917609649d6402794424ec200ec01d0062009c030807f0446105492d406f9fc21b042af8348806306e400e87110832196c0e0852f086e00c4037808f0a8a032c75680cf01c2086475687111e3207ec9bc8aa715ca1844261848106f645fa070c01d0e2225e44b98f1906f6174c678897c819f1a5c200815b06ae15149088f688197007438880cb24de529c21540cb803a1c4421b80cb294e25ea065c2810e22196c29784051f9a06cc45d917500ae0384065818310021f1c35485db104e270c301899081971514806855f0af6055c4e2829f0272131426e408f80de00c420c81bf003a196c0e08437004e023c20080cf28ea283c422884301ca284c0c486c903061fec400877b0f8e176c50493b503da0b740af834d05e20e2c12082af019603448be81db269103963889357141245ac2ed40cf803a1c444ac826f0f9625944ad837b1ab9023e388808f019e28441c69376819f1c4432d84052062035492b84db077e4e4c537408f8e22529c4b1406f8062007438884190cb6070421b8061037601bc19e815b084e3efc04780e5156d01be209806f019e05ac57c8441160905ae2f2871f1561033e38894a7091501be4c489df223e51b41b2834113d500c600e87110832196c0e08031019e01bc0be854502d607fc10cc2c102b64e4c44c8afc83ff10640e08031019e01bc0be816b0a8a007438882c112f905f620c81c10062033c03781bf003a1c4432d84df086e009c030817d03fe283c5068a13077206240c192eb00921fec400812905e21dec3e394331416176c1618a09033a0764171833b1afe4e4c4048d27142e2864055854100ee4dd20ffc1bf003a058c20184b721263c840d886111d8202e41cb8183100a3f8c00b8a5106f22a3a0bec697037e0074388865b12b2257c4b2816308060ee402482f106a101be00e87110cb614bc11c806f02fa2e6421582190d060d941a082c315a105f62a2801d0e22055c25b834f03fe0dec856817d00e604a49758b5a83ff0074388865b03fe0b3497541ff97da313430d84c303fe3fbc2e98b5a869f1514388865b0d060d9484f82cd82523c92037c239003a0b34037844112f50b362a2801d0e22055c16689d320324baa166c7110cb614bc341836506b208641a082c3136908e60df801d059a0d3c11c8a11071a1a0c1a0434f803a06fc21f82c3069d10fe23c8a4a877f1c44341836510ae0d042d4434f896e06fc00e871109be0d3c535824714e10d3e388865b0a5e1a0c1b2821906820efc52642cd92c611044b240cf806210640df801d0cb6070421b80cf059a3f3478c89791f7e2a9c2fe834f0bb50b369bc86110e22196c297826f1e66283416185fd272620144008803142e3f8c3e387e109b613c42ed8641085e28242e7912684df25842d68958819f06fc00e80cf1f9a09bc166842b803a196c2fe880510023f8c3e392ed0bb604a485d8aa8859b1c44a53426f803a06fc0678fcd0e22196c297897712f60b3421540cf8e22196c29780cf04de283450883bf08570b0c10c426f8cb614bc1fe8191096e06bc05c826f14960de4538426f8e221aa43f68f4d0bf9033e4b1895f077e4ecc10c4031803a)))) (q (q (ReplayFast.packedGroup 6 0x4334094802b27fe022c002814109be0c743fd88051fc63a2c97684f7160611dc36483ab091e1e42045d23f0a8a433401583e70fb24cb416b815b0ada002c0f08ed5026a4c540fa802123aa0944235921925b64b7446f808b04fd014e5098a1f141e287459b865d0ff620144008f5b1fc61f1c7eb80050ada002c845938d1432289c92c81ed0eee014c11e403985ae51d400f925501ce00e406d8005028a19cc36280dd14ce298c7de87fb1eb6422a06ec66121f204c46b8852f150225bc07f83aa81b74954073805707ce45d4510801f02c60b5c29c91951aaa1b6c32a8351262a1a4c151918b052100e600f816b14d1009e00e8027142a2bec5708b0d0a8a2cdc4028fe31fae07ea013c3ff004e007453c8a5f15162cdc4028fe31fae00e2018c00100620e8c34783f3003a3ccc50a815b06c20d540fa833902b61a3c1aa801d0a863af4385817f12fe01660508129008f1344423811a806300041d183f3003a3ccc5708b0f161a1b1433f865d1e2a1fec4008f5b0f8e1b9c308804705fe07b4018404785aa00c69c68aac80030a0407480dd05ae036c000871d1e72109400283b500b200c402382cd15b9011e0dc804715d906e63628661178642ca018cb0515f20ba45754001800200c40df8add15d21a640dc41bf837e2bdc57686c50cfe2cdc3fd88051eb63f8c7eb80050ada422c579925915e2070629985d116bd06fe343916716061b1432e817d11a21b7400285330ff615b457e8f5b24b249943734001850200c45828af9111e224c5758b2303121b241798b3706be1a0c32e87fb10021d9467887710ef60bd43b585050a16140c1c58325068e17c42d1820b0b7a0002018c281165e0fb407392490061036e10c83ed1586036c0df86c5038200142978fbd21f21fec52d877314b9036e06d8a7483830fb48ba856d1aaa195c2e186c51e2a1fec7ad86e70c22079c1198f2b03822972119ca75211629c20f3c3ed1702039c8c841c181b6459c4688533211629ec92c8a7c837f0fb48ba8a77150629a455081890d920bcc88c817d06be2cdc3b280050ff6142c299856d1aaa1dc43bd8347152a438c970838b03ce496431482b081bb03a400e81bf0a8a07040ab823301ba08e41da88bb201a039c2af857b097e09cc61183cf185909ce00e827322ce316462b8a431fe509ce00e8c7718ea19844d287fb1e2908e6139801d0472308a139c01d04e6312c0238c5884e700748599167101a0bec63b42598cc23c5206ec27302ae15b406e929f076a22ec12c86da84e7007448a890522ce23c206ec89b01b908e63768c2c81bb3b5425f81570ada4a7c2728545003a312c5da8907120a3d6c4d2905118ae19ec07380dd0a5206ac2278fa68467007461e893918ba31ec17982331942198402483b5006108ce00e8c5d187a31ec99c893b1272055c2b6929f0db60ed411c41c1803a0702074c0e9074651b400e8ae115de2c3c34386c513fa1b9c3088233161643e42968b0712962c2492c844709aa0e72119c6c5003a3b5425f894b16124cfc4bf80a1108e1b7c944819f03ff201409487a526b248020fdd029161503a61d180e8836705f400240e9803a29b452f8a8d142a1b141fc902f22ea02e40738a8701d22a24330803d1e2906367ad894a81d315b476a8d55097e195c78a91d70ff500f6796894a80734cec544400f801e00e401e80e9075a007c2678adf159a2bac57483d3037103a61d6923f0252007c26780e9099e063456c8ce31605063691f81290cba359c18e80050ff6002c7ad88ed0c322b444bb80a1075503a65828b230cba4bac1d58005001602844c4401f82b60fa4562823303c2007a023d0f91fe614241e387fa807b00e400e803d14be283c5248a5d14d23d9c1e9855f031a517c53381ff03664b1a01ec039008e00f450f8a0d142603a450e90db0cae072418e403d9ece058c1f4855f031e06340d8816b28be00f45408a571cda20347a68f151fe606ce32b8d55000900f6a2f865d1e2a1fec40288011eb63f8c3e388ed1fae001429c84ff1aaa4654970825f0c3229349c685e9007a294c0719259167a0a420b5cf670abe517c0b183e903620634433886515062a8432e8b37100a20047f187c71fae001429c8d550caa4e3401e8a33097a0d44025864d06ea1f3a023c01d14f2293c6718a8c807300740b58f3300720e8c570403987463ccc0ad801d15a62c3c0748b0d007225fc44c8217160e0db458540398c321a3c3628f3302b6151400e81811ec200ac0bb803916160ce433083b528e23c5201cc047058a03cc30c8ed508ca475401c86571e2a26a4401416b874600747998a14801f05ac1d681fb001e104414f912d058606cc57b8add0e3a12a421282b904e636620d9c00f053e0b0c89681b3059b1bb456f42c3a25a06e214fcaf915b62bac58291290312506432e866103b62c8a007c29f0586003c1668be119c63082166c6c5059a3cf438e8f3902522ca40029021076a01643308509234e43ea166cc5119c62fda007c2c3053e0b348b3800f0367459c0d990b3000a203417dc6611cf5003e0ab83b507b2403445d8c03001e2354a0141b380163ce44f481b318050b0e14f81570a8a1a7433f931f05860bc45f08c21286243ca178c65d258e3c541da87fb1eb623b430c88d327590b0e16182cd8b82226a161c67f02ae05f4002856d1daa) (q (ReplayFast.packedGroup 6 0xb6436f87fb100a068c3d48fe30123093c62b933f0122316462a81312239093e30b837281cb0eb40db8543003a03bc0d086c521a24fbc48389d5049e1b7c207839107260e3c3fd80e51eb63164828850921f109ce00e90d114d9057e00e80ef0e3e061c5468c5d02be06dc4fa824f07ae303c16c81a304de328409886610dc620143a08fe3033e3fac04e8643192d09be99f93a71daa327464b84bf090207343d5879f1e9a4e6c249424f9c5e183c13b827b1dd234b46fe8db9033a35f41848e1d063238cc35985af1c5a46bc31a8e3082bf007462e8153127624e42a183ad030e06841da840f07220e4c1c781b713ea0b640728ca10262198437187fb100a1d143a08fe3034a067c7f580b9013a325c03a811681cb0b642b693a71daa057c2d9801305224e542cc80e4847b06dc4ea4239803a328c11791e084470dac56e42198986217a105c6190c2e30220fad29318e9076e16282b2819b0074030c1bd12fd00e600e8031837a2782000c001006200e438e806103b62bac36281bd12f2002c8a480cd0009076e01c806103ea1b141e081da83eb2b2c79c800507820e8c3648b0480c305a479c8005028a04b40de80610e3a517c2af8f6703ea082c25b915d0c5e366c30c861717c9082e4e1899f074607ee37689c483eb3ce400284df175e27441d184b71866091c62240619e72018400241bf935e066e1d189ea807300e40cd8ae915d606e4002812d1acd06e60058cf4833704ac01c8169033600140a28673028214c427a812f1645066e01c800b19e6036e800803d837a262201cc03902d2036c229886d007a0fa4799819b144200147608531025a06fc27a81bd146900f60dc8005037a07b46248c29139e1b1425b86df007a310a0f6c12d280e359c9748f9a83931bb461841b98ada002c76a9259097e06f409140db807205a40dc8f33037a036c0028531025a06fc27a8d67146a12dca3a869a837f31249758c3281b70fa48ba8a211e66002c6aa89cf133e27444e28657258e036c1e989b0837300e40dc86c5037a06fc00284df0a6204b46b38c3f1852273c25b8c43088a44f20dfc6c50ada14e40058ed5139e270c4e484bf06d61ec41e241b9989230aca03836b1f360014005872a83370fa451092591d82058c78681b11e66036c075832925e21a4c45a416b849e121201cc16b08a621b40de819b00720fa47998f67144206147609259140e27ac500853706ee1d94287880883371b1480083c1000a15b40059259023627fa069c6c501a505ae0de819b10da14d40dc81b307d23ccc510816a8373400487c89ad001600120d9cbdf135e2eec00593fb0365066e0b4819b07d23ccc510917502d61b1480083c1000a002c06d8d5513d226fc32b81c91edd05ae0b4816b0a72002c76a8a0713f627ac25f837709062cda0cdc0390d8a40041e08005001627748b383a313d100e60b483a30072002c0b5c005028a19cc1e0812f01a71b246474039940e447c4f5853701a500c60008039006103a626380528073007401c8ae1161e1b141e08b0b037a25fc08d933f161100e600e8039187a1b140de89c7096e30dc070c4c30c2e26147ca40538a6a1a1c070403981d2014c01c86c5078205a40a2812b003a31648b38c77037a12cc25b9031193218bc0cd84c311460a1c6c640e98ada014c00e80e902c61a3c0de816b1d824ad408d89ee82d7014c0b1868f1d7a00747998ed502d606e425b84ad13c249548a281c9136d06e600e84dd18ea51d48a281c9181105ae76a84bf0d1e058c36284e50a8605a424e89a50bbe1fec36e86570e0d03a602986c50ada00740de80e91d822754343811b0dbe27bc3fd84d51eb61b9c7b586111ff626da074c01d01d227b425b8c910237130c42d40e98d8a007407484b713aa459c4f086df0ff63d6c8598f6b076a26dc07cc0e722f103a6362801d1daa13744518c570dbe3d348b3880d18ea3dac8188c0881c3185c222854c80a700740298ca100c3075c3308bb280a700e400e8c5d06ba06f476a89f509b20eb42b68c9d0a86064481885b3181e18bc30d8e4680630004018801d15c22c3c8008b0c806300c401ccf33075900c60b4801d267601fc0a28a030ce604b44778d811e760dbc4008f150305009e2e8853309a619fc25387ad088a018480880f908b9003e2998fb10ba20c54352400180020074077800f0502009c38e8039233e3f842af886d0a2e014a013c02710da114c0708ac9157600c456540e1a8da0ec2013c01d01de29145238a0b146e0fb443691750a66116c468808314723ccc013400f80020074077814f001e1c7401c919f10da014c06ed2470761014e55d8acb06da2b1a01cc01d01de291c00fca371e7221b41b68004801f003c01c801f15922aec56588950481007e00e80ef10da007c02980050a5a037487c8bad0b82236c5d240dd803a03bc00f82231775014e00e80ef003e21b40058053175a2ebc4cf85c10f1d014e00e80ef003e15140ab931f00a603748b382f11771037676a84bf0ada055c94f8bbf055e2ec2029c01d01de002c5dd80e1053900e65228a3b148e09bc51b400f803a03bc007924710da2b2455d8acb08a600c6299867f0d8a32e45af400f948a291c5058a3704823ccc1ec8a3880030004007402787da1ff2000c0010062009c1d682d70e3a5272013c02705ae00e40298545247e) (ReplayFast.packedGroup 6 0xec2045c11b150d003e007800080a30004045818704c2003c09280510e3a3ce400281b702fe27445e6827b188105fea3184bf1e72001409880a725124682028c17f00a200140c381a7826219840fd91a080a3002c0d3856d001615140c38261014e06dc503865d0dc620143a0819f0252014440f93610b2e07943068db2824b003c0538a69030e0494002867503a907ee3a188070dc50496092800e83ab067c3a188072745022e0008261003a022c5348c3d01ba2baa045c001011609841d8408b801e022c79c80050262518c25f81c9814e4a240bec2152341022e007808b000a1984098817d248e2c8c0c5cbb325d905f650f8aa11e6644640be8a768117003c005808b0316491c76a8b23131212fc32e809f05961b8c40088030f8e1d7c3f0938d04da4dfc55b81d50b9e174416d823f00f22c5a0c5c00b0a7215b41308a1f10ce219455089711e6622848b7809f14ee42fc6aa835f23024b843068d2e8117003c00582610116491c8cf898915b6027c15d860b0166010a045c56d04c2287c55083e31e6645bc7ce8a770b6a35540b0835f21c64b84100860d0419003e13083b2800300040da800e80bb0ddc1ae8c7080a314fc1c38f7a803f06dc4b3400f80020144007801f0a8a017438e94631e7206cc25f8005011621b429690f9174641847e18657234d022e79c85450e3a06cc0db83a31e72001438e808b03f62f34a3e89f7101a3f0c61288a3184d022e36284df030e15cc098866104de3c5202ec001011600140c5886d00ba14b478a90f909ea1fec0948f5b247e3f0c5d1418b800a062c91f8129036e0e8c3628d67050a43e433085090a5a44246408bcd13d1062e0db800503160e8c1438bcd0522072461442918d8a19fc6b3852f0cb604a481190bb19d50a1e51a89cf23e24b1a142c9cf179a09062798c3e831704c487c86611ace14b478a87fb1eb63f0c4ee8bcd18c5022e00580010d8a022c43681b7135a267c33f81c081171b1400584e5031606dc1d1808b050e09044e2828513610a1e4df8ce313d1090633f82410cba44241ee89b48317002c0db83a323e2062c0fdc1fb1385062e12089dd031627a200fc051050e007c79c80050e3a06dc148800521f219841d185090a5a442453d914912c90a46362871d12c245246bc428780a20a1c5338a370cfe0a44002865b22120e8c52e429180163422143c051050e2914362865d0dba20147f18fd7000a002ca3c4287836e0a1c002813121f219846b3850922120e8c5404287801625bc12083d507462592007c00100a2061c0078a69175e05fc38e8f39000a137c1d18c33036e2744a3e8809188905fe624817f034f06dc4e8417f80162f34002902b1881003e0008051001e150c38e817f233e00140db81b3034e26bc4368bcd04f710c46c7860b1cd506ce0ad868f219a0b4c91682ad1dfd069e1d1871d233e001409884df28c612fc0c38661034e2f34172947d084a0ed40d9941907c106ce64183431911069e4ef89eb23e250620bfc0510e3a06dc4b8800b229200140a2867525b219846ce90e11b11003e000805102fe15140d3800f04f606cc4d78bdf20961f8c041427b800a04c41d18217179a066e0cd8273a5d640ac6414217940e4bac4f5419b995e323c024c6c909e5003e2a284e500163b5450389af097e19740cd90cd00aa0e8c4f5808b127e2704402880107a21e6c3e38049271a266c88589fb0a66174422e8511001d066e0058a0713be3a440cd41a7836e00020bfc0511542291c0db89710016001433a92eb07462a0a092c00b012306dc4b84051803a014452f8c3d012205fc61c90d11846056c0db89c71f7e22647b0903d169e30d4094812482ff068400e90d1184606dc0d389c68123007461d822f036e271a028c091042e09cc028827a824b015431540518d8a056c347854302fe06dc7b0903d1a2600ac0bb84eb024a3c2c143805107e60eb2143c15b003a3efc51f84b309e627b20bfc15b0d1e068400e856d1d7a069c0bf81b7023627bc7b0903d24b2113c8ea8461050105fe0d081a70d1e056c75e856d09ca1b149f6920f0a8600740db811b0dbe27bc3fd92b5089a113c7ad82811d32199c33189b71d6e16841b0848702fe15ac09d8eea850315b42a186cd0b561af213dc217003a1b140c38573036e259c13d8a8909be43e433085090a5a3c5454287fb1eb61e4474c8ef908fe293c30b8fe5150d09ee00e81b712ce15b42bf8ec109b22a144518a8684e7024410b871f0d8a061c2b9801d233e280c339807f1e2a3364098826f8ff620143c887411fc611440cf4239a33e01fa10bc1a1003a2a3411c91e1003a1a3c0ad8fbf1ec240f444c8b7b00d205dc64b8443099a17542898ca1034f069c10b418398aa228c62b40e589e6154487e4091803a03bc04880e5036e007436290d113aa45248cf815f98aa13cc62c40e5803a2a34072815f036e27d48a4919f192e32846c78e3881cb0074651919f0305024600e80ef0e3e03940af8273036e007436290d113aa1b7c3fd88050f523d6c7f18e9917de0b6413781a3012109be362801d20a21bac284861721f2315c99f8c5882bf007449c8a8d127631741ad8b7b036e27d485d90f500e60b8c094815502b237d4391811f017212fc26c84db04de327464b83431941039600e80ef0e3e057c13981b701ca44bc1ed89d50d8a))) (q (ReplayFast.packedGroup 6 0x44d2156c55f0aba10147d142a38a8213e2062c157083502fe09e8900817702fc8ec80bb018a27ba05fc97f161202fc569425f8c2a2c7a05bc0b704bd06ee0dd8b208097058c1a6932d0f9e012c0d841238d8a359c23b81228287002c1d082610666050c06188bb0c621e541334143a2ea09840a18f810012095e15b825704cd06ee0dd8b22853f1b146b3823d13d10a7619a83330a01092e295824b0c0218c40f383c282f71b1491e87fb100a3d6c3a0819f025a05ec54c894b0465037e36284df02f62a6423b8a930c2e131c06f429192de06dc50e417b8a5e19fc32d825d02f6442475f425d8cfe1b14812417b8cfe29ec362817a8497167412e410b98f208bc57d4019910605a4130801d096e3ccc818820b0c5e391c0b88d0b0056050c595812100320e3c125810b04cd0a362b684b7032240c47608ed5041618bc1408e470a4e05c40d5810d1a15099600e8c952406326a131cd5f1aca098c6b74127832e049c0c88264850f08bc50a4285803a2c2c3dd8b0684f72ab41b48aee84df4bb43de8f3b0e8620040cf85551f7909a65e092eb17bd093e3dd824e84cb151476284b702ae42b4a0b81ab00aa0a3405c893112520bf44964259896e007412c8c99051e51d460541f598ea07d4261898484b300743768c58849f04a45238bc117be04f4975807e808f0284023423d825a137c0c491450ff620143c887411fc6067c2478908844f3cac5dc92ad157907b6362852d148a19fc2e8902483bf2a2432d8a8a8373007411e8aee8213007457d81b713c1037e2b8873481bb007457d8aef221a3c5206dc01d15f62c2c586831f15dd032600e8bab12cd017690085390ada5052007c01d014225fa000c00f00a2000406d81df04c20ecc002812d0a620ec40648f3300ba436c32b81b503d90176002812d02d20172064c261076600140968169028a0ec40dc80c9036a518c67a8add15d6136434386c5014e20cc57240c99142518c06e90310192043c0848d7301be34620dcc005025a05a40a286731b063674887836706d62d5c1138005025a14c41f18425037a0b9c0dc41df80a2000406d800f04c20ecc002812d0a620ec438e81b5037a06e40ef8f33028207b627a8aea83bf0014096853103be07b40a084f483db12dc3628d671852310c343856083bf07b462441b9946a13d44e840db800209841d883b3001e014406d8f33036a06e206dc00104c20ecc1d8800f00a206d40de80db001625e206dc051037a45bc0b4856d00163ce46aa89d11386273c32b86870a6e0dac8b6405d828a0962007c00100ba003c0288261076204ac0b48f3301b6051412781df04b319cc6ce8227836a05020efc3df0a861a3c86d86bf044e0c0c18981df0699093e002853102d2051413083b11e661c74339812f036a43e459140db84c20ec479980da84831c74100c1b519e5036e8cf871d01b50176007805100ba00020cac0a71a5d037e13082651b2e17ec6b4405d82d2017406f81450e3a04ac130860b1b2d037e79c805d80ba037c06dc00b01b606d40de9001130d036e00580db140e06dc59140db836a036a06fc0df00bb00142988169028a04ac87c805d0b7d037e0b482610ada14e400580df233e0ec421188a122de3554970860d032a129413341958322467c20f856d09ca09841cc81950bae2e0404c41d5836a2c320e0c1b5161d069e1348dbc819b06d4066412584563bb2091d3db2341019e0f48d1c80a30144000800f00ce04942a281230e3a3ce4a3181b7036612fc0d381c128fa1b1436f87fb1eb6159c7e18c26838343444e141a79e720014098818703aa0962091c1a7024600140e08bcd0401083626c8d3921863982100c6c5052209020e0c2610c1606dc13080b30ce628d40fd4123830e002c76a84bf036e029c39f8123033e135409483ba834f061c0e081a700090756402874123410706130800b233e037c059860b014e346c1d884231a5e099c18883951a5505764ee81c513b10496092871d02ba1b1405386df100a34243d28f39229200143a48a6082bb049438e826102ba002c00281450c1604c46cb415d8e3a3ce4002814502620372092c261024a299c362867f0dbe1fec68487a91eb6002c3749389000a19cc0d18a490cb6182c6ab824f02b904960928005028a19cc0ea412584c215b400580b3233e182c021812524b2046c4b5412592de25a433f86c50381037613080a701663462033c26100ce151409282010c16083438e81b301ba2b7434386c5014e20cc6a08ae528fa02ca106c2610c16001433980dd02822ba4053902b1a7e2b8c5e680b284030494130860b000a04c42a2866104021c740d98d971d0e392c89883310a9e373a100c2610ce6365459c81fb814e34fa0f2cd8f1a6d0496130800b233e02cc30580dd024a010c4bc4125a33e098400580b30c16037476a8f390d8a1b7c3fd8f5b0086261c33f81c1038a260426a89828087027c165804281bb098406e406784c20494002814500ce1c7430594631b2e0ec40ce81311a82283c05981091141019e002814504c219cc30581d51096299c4268a0f0d8a19fc32d852f258e029c815902310660ed469f8a610b9e174c531917501661e4c0338a2483ab098430581310cc236520bfcf3f002d05ee2e89022824b002c13080b3014e467c30580431daa12fc13082bd0596257c4ac817b201e) (q (ReplayFast.packedGroup 6 0x195c19a8cf10b9e174c11f8994870f20bc4188ed50a7213941998337027e486423e8379056e0e1c1388389932a4bec80989d4870f08fc11b8efb08d207cc769437b81de182c8358e0101660ccc981435d82d23e6c1228683037a46fc4f085ad13a909a634e801d0e0209a41d2835d00fe3b5414484bf12ce29e40ffd145008e02840ff435d874a196c17d8a7919e2173c2e9937b14550bee5b1817902524bac08442698d3a03bc17d807f051209a217dc0ef0cb61b8c4028fe325da04a40bc8269829e259a013c05b0e020e841d3871b004e002c00282cd0d3a0bec1ae812d04de029c134435d8cb614bc541914519e220142e785d11fc62a5427884db2721009e38d842300b61c041d3802706c206f41ae89ae842f1a7409681bd042d0de68ba889c86c319fc29b923d0ff620047ad87c711da1ab430885cf0c164ae2013c3a70742009c17d8a47029e25c217dc545219a05e4094813d000a4bac88a868318a5009e1d383a105f603d41b082cd000a14e42b68ed5097e009c91e87fb10023d6c3d8908b12d249644b54027829e009c51d414f8596182c70040279daa12fc2b685390d8a21b42e885330f62009c3ad880f1482053c476861103cd0d864ac8a0b0596027c700860f1a4903d60db80f512c90bee0bc8129027a359c00241a78d961f420d1d1c915dd016e02d81a705f6107c1d083a708461c6c30581a1036e38bc22a81b50346352c1b083650a8a0d3489280c32256239492480d086cb2a841ea8a8086c325bc1a691f085f7016c0d3801d0e0206dc0c389f3036a2a2c14c80ef0397029c0bc81cb0252484a14cc1b713e60e9463c9145100a3f8c0e5c54502f204a409e813900fe4f3488e8c94834f0074380871d0e2e06d42a181a7151a06dc4fa819702f232840948139279a325c26680e4834f061c2b986c5247a1fec40287450ef63d6c3a08e991f86069c06380ef075e182c05391a10252072c0bc8a6c839740f417c8ccb1a5e293c3c884a107e611fc5438f0b12062392063c0f31f860c3c13083a5000629e41a68c4a80073f0c362818707aa10e474f90510dd60e2428a8685034a031c76c80030395069e91e87fb1eb63f0c0d080c9207a06e202dc01d0e02016c0d3829707420e9c38d82990016001426f82a5143a2c8c581834d0dda2bda152cb63096e2a041238a988533182c059829916c605e402c8986853303f44b74297961a2d8c54541a7803a1c0438e87170a86069c0708a15161e48f40cb8179100a2c2c09481391fc644749e68b0681c32d8c25b8a8d150e1b1407041a78e2e1c7400e870106c20e940838a15161e25fc57d80470dda2d0c0dc410796c62a344b38a79247a1bb43fd87cd14da3d6c5438e6d283a293a02dc70100b6041c0d3841f07420e9c211871b0016182c002812d05162c8c0918ac8851712dc0058005074e41ac0a1886d24062f5a0d3c01d0e022c3438f84b71936069c81883fd074a45e460680ef01720af443441a7898624dc1d78c790d9206248a287fb10de186c60682d90155041e00e82fb074e108c30580b3037a41ac7008d2f135a0ccc0d3405b803a1c0438e8717054a0d9458786c5247a1fec40288031eb61e943af87e106ea2bec1d280ef0c16029c02d8aef0d0e3dac4a586e715a62c2430880d90b4e3aa423f8b07099a125a02dccfd020e2b4c9ab9043155a0b1c02d8e0124a22c1c14c82971d522c22083c0a71a5e186415e86eb1c02023c083828b1a950dd636285710a861bb411e8aef16160dce2b693a70bf10d9625b836520620e9431780ef0c160db464e8c0f0c36044e15e8e15014e130c73a81131a790db61d2860b096e40c4317820b1c8d0d961d79339096e220c0fa86df0ada2ef4335829d1daa48649d38805027e12fc2178fab174e41343d284930b0e16242c692cf09024e745ba43579e660d260b1834903eb4ce425b86df0ff60d5c0fa8c7a86af12dc0c48357193a221465043578ae208f412c42a58e2e1c7400e870106c20e941ab82a500c10d86077835d8c1602cc0ca435985de349a1abc1bd05c327d44f086ed13a90a960b681d182c64ce40de834913ea278425980d58ae208f2055c40501aa0c640e880ab08f907c625b80571e6651d42a381630806424c1d781cf0b920b840f882a522ea18b417181d91bea0e6a1a7c4d119a209dc661434d8a8a43321a5c32d06a10d26347854309ca15b42fc866b1daa118c405434794f640ac53f43439902322c6438c030683186c190433d9636097c8194339865a3c72194cc6518de0d0c63540fd99fa03f469741d78cc2075c7a58a94864b1e7c7a69398863f0e64274431d8c2e132c8fc431981aa1bd20c9c1930c7d0c566438ecf19010c4e26590a6862313441f8430ba0ce4d82181c1b5045e032217fc22f160e2c2c36282fe82ff2a0c54a8a9f02fe451217fc17f1f790bee0de89f285e30bc425942f5951a2a24178c6c525764172174c65709f50b9616b89f285b706f454642d385a612ea16bc1bd15150b4e25c851920390b3632d852f1f7500460089100856f00744db40b78d621ad435582b681532f5452f40138a72004a04cc099015202da161c237220a0d2c77142bb8e0a27d215bc07d0102152c3f742498082043403e40f18a824d7c0788474807f00fc3948248856725fc1628ad285634eec5778ad307b22c3a157c0d5080a) (ReplayFast.packedGroup 6 0x29641bc80590a7215b430591810085016616583a7000a14bc32d84f104d20cbc55c8dfb070a381a01dc0ad0cfe0e9c1d0805116c61c7438d8423083e1c0405885390ada3b54305805912ba206440b89650dde257c1bc9181007603d6125826680b315b429c870100b20b2c021918101ed0166362867f10da174429990230cae01649b040b18d8a0e9c1d080051ace3ef4297865b02521fec4028803056209749638f5b1fc61d7c2e785d10ba623b484584f10c6a02c44b48f4f12d502c61d383a1013e09a4135832f066a2ae46fd823f070a28a2056c3a7074201445b1871d0e36107c011870101223f241d380ad0c160e9c1d081bd107a20ec4d689e9034e339432c89be815b00140968571074206f414f40918e0225bc5508a81148a069c91e8a570ff6200c7ad87e11e560c7453a941d1531014638d8701000208541d3860b07420c04028871b0846107c0118701043200f6046837f06d602440da803c812306d40de897512fa25ec4b981a71e3a25da046ced5097e02442b685390d8a03d44ac8a0b1426027c5a882cb034e349c3088a0d230202b4058808d0569086638e82410521014610a871b0e020a240b4805081ef02c407b42158e361c0400080050e3a1c6c211841f00461c041d083a70c160b94100852f0c1602cc16e865b0562094c37188051fc64bb42788129085e41ac9af80a712e225944b5821909860852172c3a70a8a43340bc832d02f204a40c580b3236e029c1298d2b1a660cfc4ee42dd840243fc32d86e3100a3f8c976816f05ba174412e80918122287a16ec969036e285a158c86d0ba2097410b8a4684030804148422797be089c5df418b8cb6062a143cc9f192a30341a08c9a84ef0a1c545410195162a249bb8a6c81ff2c3417d8b0a81ef03dc6a340fb81f62e844ce40fb820203ec07f8cda84a70b2c66e420b92fe27d486889d483c3082c46b41a383460b7415841a392fe27d41ed89d4829727cc2598967025e271a01fc03f238e317201fc3c90345009e1b28a1c804b1cdc18540238e020074013831b00021c5c011803f075a0ecc0a58025038715b429c84e5045e4e9c76a82d1160e12fc57087b10c0900961308147140619cc03f8145045e009425b81911f720ff48ba80571f3e05840b58df5033a34c2012ca1510fe21ec570914b02560f043b783a90d0219f467386c70b461d3c012414b8e020074013831b00021c5c011803f075a2a2c04ac0950ada139416881d4812b30ec545812b02d500fe1d680011f9a00fc1178ae10cba1b4c40288011fc61f1c7eb86a700fe17449d38b06807f0eb40008fcd0a8a0ecc0a38b0d030e00fc2b693a70eee2cf464a8679126a24dc0bc81811c7e33f409d81c30baa115c0a58b791c6e094c1718622807f30ec64f8a030ce604c437188050e823f8c0cf8feb09ee027464a849109b639dc13b811e8047009c18d870100020eb41d9801d004600fc04a416b94060df201fc7170e0205ac4b391bf1e6606447dc84e707fa27540d781610d063e6c01f416b8e2e1c0407ec1b7037a285452f8f3303223ee427383fd14da06bc0b0868306e200fe03f8ed50b6a12bc01f40958046009c18d870100021c5c00e82e4807f05ac0e94023803a009c18d870100020eb419d83b3028e1c5c0008fcd0a8a05e40c081290a42056c0ac8121004609dc13a803f00fe15b40f0813b01fa271c4178eeb004215ac04a84890fc6352c4ca82d5017500fe88a86830371008e0bc8545030204840ac815b0a4204a41c1826106ba271c418882f13aa1a0c88a807f0ada3b5409d81c31dd600842b58253012a12242d984dd0fc6114c7008cfd1a5e37ac6a58023007d0d7602c817886773f3438b8b9a8637009c380871b000107060e08a8c85b7039c54341f385b627d202dc1f3059100c65d984fc804f016c34e831b00fe15b429c80270e3e00741ae80310da20e944cc80ef0c160652018c0311daa136402b856d053a12fc9d3870100b6009c11783010a721a7438f801d15f631cc0f887b117260cea1aec03100b61a7418d807f1daa136402b856d053a12fc9d38701004e08bc18085390e3e00741c183af06ba0e240f88cf10cae0cea1c4c5cf26ba4df219dc4e5067640fc09f85850b1a4f7c2d58b2b0a3a1bcc027823b26fa38fa1aec417160d0c6e02d8031004e1a7438f801d0e020c6c117865b06ba0e1c1d2860b26ee392419b906b142a07c4536438795f629e40f88f9b0d06312a1bdd02b18e50d765b1834d05f50c6e32d8383048a4bac67883af0252173c2e98179063628aa17dd37715dd0bbe32d8f6f19e220042e987c716ba1a0c88342698596027c70b860f1a2100c602d869d0e020074013871f04d20bbc1ae807f1daa12fc2b6853905f60e9413b8031031206f48a28ccb100220243d889ef24b227b217dc169075e182c17582fb20d60fec418882f027e0de48df42ef8d3a0bbc03f828912ce0bec13b827501f90bee30580b301f90bbe1bd82ef074a0bec53c42ef875e0bac177935726ee29b44ea8b63036e2bba1bdc65b070633c41d782fb0b9e174c2e8896714562a1416a8f4f149e214c543426980b61a74380801d004e1c7c134835d00fe14e4272837b074a00c40de83870de61d542018405056e0e240ec823f046e17140274387803a009c02d869d0e3e09a4380835d00fe06f43aa838726c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c011801d006e0e0c1d280ef006a28545468573030e1b1491e87fb100a200c7ad87410ebe3a647a991a1149e29b41c0812926ae1de45de8a2b0ea62a2416384df011e1e4404385f3049900d676d85430e021c5c0008179066e1af42e7803b051204e49e681810a4a0534892801d000e00d402882b900020cb409483a501de220c0c391730e8e1f743248641097e18442bf855b0aba157c25a81e1007e046404e80b5033e0e7c3a183b5100e069491e849f193900fe068829b1f3d00d601d87010e2e0004144854302f204e49e68edb066e1af40c081590a420ccc0949125003a001c1d280ef0c16220c01a80211dd6082401f818700a30a14587403f8e0215d426c831f04ce0274778819f0d864f6a01bc03b00661c0438b8001000e00741d78037142a2a3491e87fb0e8a1dec7ad80c6806f150c38b88830e02000481e81791db60604144912506660cdc09c814d02b21af49e6803704ea0b8c16c801d0e2e00fc205870100464ce40288093961e2bec3768aee80a31c040c38051023202e40d28f8b0e8d014626c810f0c5e078467f8dc51a9e087c59f403782f204e401a81931bea008408b80930d6e09fa01ac58d0b2a50342f34033803a001c011803b00662d8c54584b7150e1c0438f803520623ccc1fe84e722f2293c26b8611017207bc43483a5057a21b201acb6315160eb41d78a7903e21b2417b836305c60764028823f046e14e42b693a70b8a0b22019c0070076008c00e8701006609dc2a290cd006a027c1d98d05023e1b440bc8545030204840ac852105c600dca06856d0276033c3918eeb0e4d00de17181790a8a06040908159219a3b6c28f8149234600dc43c80f12771047e08f817b845e2b843f18aac823f316c61d835b16f103c608b811f03d61db426d8237272a17ac1038b79045e2ab204fc1790a8a0a2409c83a500fe4f34077809f045e196c9c98b06813f2c340c381ca806b05e409483ad075e042c144807f25d60a6458640338e3e001e01d8701083e108c38d871d00020e9c00380330c1600041d380350016001409683a1051641d413940898b1a167c337800c8067001c380871b00020e9c1d0803b0016001438e84230046182c09681690066020c13981bb191e034c2b9823c8107359c04191f6806705a426d811f1f023392003c03b0e021c6c38e8423083e001c5b184b70016001426f8001074e0e84152852f006a00cc06f8f6704ba06142e88459068d00d62a084db1d82047c08e855f0f2a06b401a8f028067137c15280df0a5e09742e883470dda29ba003c7010e3600041d3803b083e108c1d0860b0016001438e8007069a018c229854109b621b408f811d01123e043ca8033006a11d407885250a463c2c9a48355065e163c108928b1b9a098c2778e0b0c72399a031c0df00c6285c5498a7b0cfe196c884406383da48f440287a5014e1d22003c03b083e108c380871b00020e841d3800b000a137c38e8063023e04740038795018600d404f935f02f62a0c1238a9a82f71b1491e87fb1eb608cc4a58fc31431027e08f80330002030c1d3860b0742002c04f90730e9a1d5c0fc85eb040a208c5b5822c80c71c0426c84db00c6027e04f80df82fe2a8204fc0df0aa6027c0f6886c813f048c0ce817a80c705e409480630107048c0cd40638002093c436404b8d92408a01dc04b0076008c00e870101061c5c0008b63013e20c44b389f50ae21b1491e87fb1eb6062c1d289e105c208f473684b300c60ada0c5c0ef0166182c05380b182e2337a04fc1bd003a00ec38080830e2e000405883a501de027c0258b63151a48f440288030166182c3d287e119be13443e6947306224dfc22b8a870aea4dca058c083009600ec058410782c6195c1978f1506a21fec1ff8f5b1cda293a058c7010e2e00740de81068107012c01d8023003a1c040418001075a03dc05889f281ef3f3479984d681633f3416b408380962d8c01d8023003a1c0438f808312ce27cc1b589d50b5a42544f08301048a01fa041c03b0e3e012c011801d0e022d8c0d08083074a16b41fe84e722f2225c8d981eb03a60cac11b836305ee06f414b4083875e2d8c0418403147a058c138909514421a5c99a87f9031e06c418080eb00fe49640de8a8b015b40ac542408396c606f45458a7905ee1b241b181d900a23b5425f81fe80a32a2c536868300fe077c2978fbd204620142e785d11fc608fc11d8a8509e20b542a084492155012e025870100021c5c01d8023003a01440de89c706ee27ca02ccb0d06ee2b82028c04b00761c0400087170046007402881b7161a2854570854506be433457740518e02000438b8023003a259c4f98545219a096a025c03b009605a400e91bf037a012e01d804b0e02032434e828902f201fc094818a809700ec00e8b9b0e2e00ec00e87010e3e03242a18179219a04a4023820a80771c0438d8001004602b401d836b074e0e84028871b083e1c0402c8217000a0c0430581bd13be2104025813f19c9016601180ad00760dac1bf8537074e0e840288423083e1c0433f86c520ea0014180860b037a01646728333027e18c4059826680b321b44108083134217440259023027e0ba201dc0ad074e0e840288b630e3a1c6c211841f0e0200ec523897110ce2a0c43282cb013e062436486df100a200c3a08fe30ebe067c13581290486) (ReplayFast.packedGroup 6 0x1a3c78f815b00560cb419b835323e6202c953830d076e15642bf407d803a2c2a011c10900461bb403e4023821206dc3768022810700744f0407d803a2bba031c01d12fd014e00e8b0680871a3c0434023803a275200ac01d13d9002638d8701000200241d383a1002a002c002871b0e3a001c38080230a5e137c005865b0dc620144008fe30f8e13c402184fd085e2a0c06f8189101201dc2a084db1d822a6c2ad8447096a3f941a28472808714bc039807504e604a491f84311706400c632403fa05621b2013ca47048a2f02011c0d3191e2f7c36f8189100a1d043d280a723421d240968caf179a2a82004c3a70e02001c00a860b0016001421186c5001214bc21a825d1f7a1fec7ad88ed0c6a18cc0ce8d2702223832004c3a70e02001c20f871b0e3a00541d0860b001600144418423007e022400491f7008601dc091812d004e4b0c5184009896e2cac0118009005a00a412b404380c604b4041403f874e1c04003841f0e3a00541d0860b00160014211807300d201d421e803f096e51bc0a18022807f17ac362803d007e010c1ea825f0bda398a021c4f3190100fe2f58e551cae18f4703403d897e136491e87fb100a1ea43d28315067a3d6c362843909e6329a011c86d11462f5a00ac71b0e02000401e83a7002a1c7438d8423083e001c30580b30046523c05380431a4e25c450382c7057a05bc1b5899b1382345419c89de804702cc305871d0e3601740028023014e010c6938a07058e40ac4cd807913f5008e436902b004500f601f83a70166182c1d080150e3a1c6c211841f0e021b14029923d00861fec4028f5b0e8200f403e88ed038a184430c808f20ea00142b68ed5053a03d2047c96b03ce257a03ec09113d206240b791a0807b014c01f83a70166182c1d080150e36108c20f8701043201f401e40538d8a00fc1d383a1002a1c7438d8423083e001c380886d08a60204029808f0cfe14cc2e882b12046001432b85390ada0a743ff921908da4292047d1030121014e1d3886d0c160e848db8533056200f60028301007900fe1d383a10846107c02e80050166182c380803f00a601f4436408d825251ba02ec5450ada04f42d8805c80fb48f43fd8f5b11da14bc12e80a70c6a349a029c4530a6617443fa825d000900fe059860b0e3a008c05380431a6627a441e883b07aa4eb44c34023a36e231c04f40158e361c0400080150e3a1c6c21183a70c1602cc011808f000a15b414e9305291d008e01f83a70166182c1d080150e3a1c6c211841f000e015401180050a7215b414e87ff260a21b42298081214a423498b931d08f9008e2b880b30e02008c1668453012221b40968225053d00fe1d380b30c161c7438d8423007e023c002856d053a4c1456581b7135d008e38082cd0d8a0244096853122061b7c0de87fb100a27a44fc8737034e05cc4df8023029a2d32011cf5b0d8a27fc26380530046057201fc3a70742005438e871b0846107c380803f000a08643058361011900fe1668200802b1c6c38080010e3a1c6c211841f000e1c041d083a70c1602cc00a809d0fea0014047803f28de055c45d80e70056025c020858b00fa4c5c166809f91924eb2047c0b30c16027c19a8e490cb6023a04ec45324b21354436855b0b16433c1548ea6807f182c38e87010fea001405982cd032a46da00ac71b0846107c02b809d007e40349d688bb031e005492480ea813b0e9c059860b0e3a1c6c2118007013a3ae476a91eb000a027e982886d20562f7a04ec3a70166182c1d0871b0846001c2ba84dd08a601e4436858b260a47a4666858726161c6201fc3a70166182c38e8423000e1c0401f8eb91daa47ac0029305013900fe1d385450e3a1c6c211841f0e0215d426e845310da0e9c059860b07424c1414e803f0009027616691b6811f2f7c0a78a06807f0b3491e87fb1eb600fc4ff81b7163500fe362861712963be433d803f010f3c7c0ad834a807f27740a7822680772a34543811b151a2a1454488e1150d00d65838b0d20562c2a019c6c5063a1f6c7ad8313129602f4577402382c62692003c033000e00ec011801d0e0200d438b8001007e0e943058ce5066e021c25b90310c5e07840b88d0a810f03bc305808719ca03bc0b4868f02e2029c66f8f81274e0a02043c0f3036a2c3c91e8aef0d8a029c3fd83670d0e3d6c556905103461a1c4198f6b16122394569403f8076001c0198035075e00fc3808717000200741a493390a86220c00081f509ca15b45de866b1daa4e9c094813f207e0a042c3858d2616149c5958f5f08124b8c18c856b013a06149ed819e807f1c0438b801d036a00de0008b0f06ea2bea01ac03302d2001c01d8023003a1c0438f8035006e3ccc0c883fd09ce45e401f805b89ae0dba01fc3a50c1646cc672832d087500de01b81b500b100de1d280ef0c16339419681d5045e0dfc1b5888110fa2ab457780a726ae1a5c9bc83f702ca194c05840358076001c019871f02d2008c00e83ad075e00d425b81f100ae00dc1b182e303b202ac11b91051df605840d8811d03561bcc2bb84db085900de0b482f706ce316a01ac007007600cc1d783ad00460074380810b006a08bc1bf836b048a2ab4577807f05c6076481d85390ada4e9c02d823e806b00740ea4033800e00ec00e870100661c5c070870100661c5c000830f0d3a)) (q (ReplayFast.packedGroup 6 0x29c0598cbd004a008403f80298ada0b440304025814e32f450a8967062215d416840218cb600c200cc009001a1a7438f80030026001c02a87010042006403f830100c2425429b8009000e015438081bd13c227541b581510d0645148b688050cae0092010ca1512ce29e48a284d1008e028440281290f4a1cbc7f18497093611fc240842f150e480414181df00fe293c7a582c5150a4d0c0814019848a00e2006c00300260024380800d00020eb438b8a8b161a3ccc02d8094801b000c00480070e02010c01b83a501de0134014871f0a860034587802106e648f440187e10d8a150c142807d00ee136c7608531025a3d24556855b0cae0b1c40592510b9e2c249a68640801b0e94004860b01de12dc818862f03c2003464e8113181d003625b80092062078431783a50e3e182c077801306da05bc6c98333066e0a34006801880432bbc58786c5247a1a1c05387fb10663d6c5848f6b0dce13640108ad2805303bc38b8935161a24dc0c883fd09ce2cac2b481af0c1646cc016802904cd01360048037074a03bc021800300261c0402681bd237e27cc4ea81910e2e07cc362923d0d0e1fec0538f5b106642cc7b589ef076a450c15b404d809a1c5c2d68b0c809b1c7c0b68060806f010c0018009075e013402e805100121c0438f8357006d017600480070e02017438b8935161a31e425b86c90312326c2b79145047a130c3fd807f10de14e42b687ff0c361474606405d8012001c380871f2672220c2a1803703ea12dc2b687ff177a19ac14e93a71daa04dc3668281021a04542c693df0b56149c23e85991ebe1024150917d040a2dd45b98b7b01d22d72028c71703e22c32026c0090086000c38081bd00c627cc38b81d105c1010e001801300121c045458a150e2e2a34362804302da29b436f86870ff63d6c374894b1ed60ed454380f9149d010e00980090e2e2a340018a150e0229e41d78189008612dc543808b110a0962021c00914f21c5c5468543000e1c044b380430d1e058c08386bd009a28ac04082cf08e2119c1a78528809b058c34788cb0462293c1a983d3014a39b2021ca790dda29b2010c61101b20b4a001c01d0006068400980090e020c0a001c0130012000c38080430001000e00480030026010c00483a501de004c380871f036e00848f281870ae61b1491e87fb100a200c7ad87410fc23a647e181b514da293c8d09357025228ac5de82c71512494426f84f3150e1e44542847f1fc9000e0048013036e000c021c717004706d454540038012004c8f287010012004c1d78261075a0c3c0da8a79247a1fec3a2877b1eb6000a010c1a1237d004e00e8023000e008400483b3075a01d403985450e02000438b8fcd02f617ac3808b79192a2c3426685d5002615b42ba8a030ce639c2009cb79192a17542668c3b0af6045408884d919361114289933d193e30340098b3d2729008e0108009000e0ecc1d680230d3a1c0438f8fcd006601fc2b685450ffe139476a804324b221cc5bb8b3d0eee04a4023801504b62532019c0330866271a021c0570a8a13942b687ff1daa1374232806508d6483490c9201264e04d419881770de61b52019c1b715c2003c098826e8047008400483ad0e020cec00040218012001c38080210d3a1c7c011801d045e00cc03a869d006a3f34025807e8047007400480210d3a1c7c0218fcd1e320e9400387010166013434e854500fe15b43ff813d25ee114c011404d8166015432d86e310020134011c60b01de029c011807919f20d62026c7c70fce086c2699350808700740214049900a3f8c04692ec80870024010869d0e3e001c38080430092012e025837b122a245c03c807116ce0134625836926ed012e04692ea80870024010869d000e010c024c05d00fd010e380865b0a5e1514021807902124bac7b7812910023c7c3e381b905de409c13d81b71329010e32d854506f64bac0948f1f008606dc815801480872bbc0298afb0d0614cc2e8804a804727b40db8b068043002400387010042008c0398075006622e402183a500921c5c00e80ef19422dec64b8431099a175419287dd20a90126305801d0bd62de464a8c9f0baa489a021c70100921c5c02184b724de00741434049803a4ce465084f3192d010e00e810b192a012464f403380ea02fa011c021004600cc79e8129003a1c5c0048701008e27d2019c01d00120084011870113e6023402340238012008c38b801d2385008e00e8b9a8043151400480070dca1c7c0cb80230042021c019801d024d00ce003807500121c0436286e5003a48f402887fb1eb63f0c0af402180121b9438f90df000e017c03a806900e6220c18785450e020ebc04480330d1e4fb478f815b008637d4010832d066e1034128835310160b640fb8f7528990226372888328ba00749f786ed122900ce00486e5075e09840798701003a024c01987fb247900ce00e87450ef63d6c0018fc31895008e01183a500121b9438f8545000e1c04043803328da3c4c79e89ab05d60e3c19981050c16099c00e80ee810f1a3c22f8f1f02b60be419b8306806702cc30586e5003a03bc1058033036e2c2414284d50621008e00486e50e3e151400380231e7a055c1968337010e1a3c3508353239e202a043c023003a0024372871f1e7a04a4380804705c1008e00486e50e3e151400387010046) (q (ReplayFast.packedGroup 6 0x12fc017803d1e963cec400924b08de0e8c046403d8e0a32ba01cc0270116001c00580050006452400483a1074e182c0698039086200f423780a700be1b0425f8d8f093634d43d081111e763ff40bc403d89e6001201cc883001600148a48caf12822a4c2a286c11d461c1401e40278116001c0058005000600240138001005e23bc0da8f3b007220040d4808d81a61b82013c08b000e002c0028003229200241d083a7004e11bc5df8bdf01a60352016c0a720ae4682013c0a7025a009c218802d223a154c3dc87a30931009e09684df195e32043628189036a468458a8739096e009a003c009000e281c04580030e0a00041d386fd1359022e004801d1946001c4f980030116327c3f484db09b20232045c01d0012000c00389f31946023c0458a8a811f0074a3e9149011b326c4518c948117002400e800713e6000c0da8b0d096e4524132408989da007409680a8810f029c03cc4c109421e7424a40098e1e002202ec1450ce604ba016c43100ed0026000800300ba002401683a1074e4524005800500f21b04139860b025205e40ce80818222350203cc02102fd01de09689090e7a4682016c00900ba0074001802d194245248158c9680130174000800300120e841d391490016001429786c5059a196c12e8fbd258e201440183b51fc61d7c21282b905ce0b7c76480a7002e09b41358b690442090c5a0400980ba000c004800304710026362801d09da359c7de812d100a3f8c03b800922920bfa03bc01d002e4524542405d8002001c001805d074e02cc03b8669135d01de00380030136000c000805d074e02cc362865b1f7a20147f18f4b0c16490c43640758c1602cc921895c80bb0074003800313ea026c00e86c5106220bc26f84ed1ace3ef432d82f1025a1fec40283b512ce3d6c7f193ad11da3d2c031861113da061c14984a113dd004e22287d4801b12042608946800f000c8cf800d00ba004c000800700ea01b62a28003018a055c8cc8180800f0034009800100ea001c00986730002028402e80031fc2157c002800d1652145c20e802f058a34a2017c661005d004e050800700ba00140798003074e02cc0368d8f002611bc69b886c8027001c02e806d01e60e9c059800d0142000c009860b1a8201d60db8038804f12846534013874e0e840018fe10abe1514062815704062d8ca3780270172015401581331242038c009406d81e6001c1d380b301420174006800308a621b43058d41036e00e4594841d25e50176006806d000206f402e406d800e000c1d380a101e602cc3058d41037a017a035c0b30e0a1892030ca670cc243bc549402780063f842af8b29018a145c20e82a701ad0036006870f0001003638780f30006009c00383a70166001432d80a1001a21b422981e4804f1c3c03f800701e600041d083a70166018432d800d004d0186079800700020e9c059807f0d8a196c36e88051fc6005c436800d8006028c0364007800601ac003801d233e327c65186c50d82018427987cd192a135464d400780d600740038003001a01ce8cf8ca0801b1c3c050854504de04a40db8f25161d001e001919f0e1201ac00e807500e61514079800d036e042403e82c1000d01d6384800080e7007438480f3074a03bc0538003179501b66a18ab91a8101ae00e82d7003a06f45468709003a06f40358a79031203cc00180c9233e01fc26f919f151a1b2c17a8fbd076a0f4c3fd9135149e128416d406b803a0b5c001801d01e606f4546870300d60e94000406b951a1c0c37e80ee80d3182c9a9406588521a3c0ad832f06a647cc09240618e0a328a02fc70f00bb1c1455040598aaa1b8202bc705161d0146345854300061afa026c705162d01260018f108087007434781070d7500e63828b22806f25f4018c70f048900be3828c48805b000c8cf4029961e2c1c58488e11615009626c8e6080334b6454f849320de075a009cc8b19020bf4643400d8a8a000499c8009194224c463b89330cfe062400680cb1e3e3da49108129181612cc87980a111ce2032006c0012672002463b8189126624c4650854518b23cac406873b28de04a4099819f24420772004c0491f79001e06d88c101b9000e00e8009001a1a7438f80030026001c3808019028e0ecc1d68025005212dc79983fd0322015c02d8f9f1656070c035806d140619cc2f5937d1c8500a6014869d15c2016409581c302d500a634e8a151e66016c0e18100804b1a7438f8025005a1394014402d8d3a19cc0a281bd0295009634e871f0e0228544b380f70d3a03f200cc009001a1a743808019005a00941d280ef004201fc0038701014e1cfc2b68539274e3b5479a84bf025205f2012c02d00320024006869d0e3e000c0038701075e00c425b8057004a01fc27285390ada1ffc9d38ed5053a3cd40888115066e4864366802f0b0e163413f851d16561bc404c402580120064006869d0e3e1c040038013000600b401881f1004900c629b869d00aa2bec010914500fe20143cd93a71daa014c25f84d90ba23fd4584402d80320024006869d0e3e000c00980070e02285425b8a87098600b453c83a507fa45e4077860b020a043485c402d898621543648189228a20243fd84df10de01fc30d85390ada1ffc28e8a4e804b09141c3836b18950066004800d0d3a1c7c00180130e0200641d280ef0c16) (ReplayFast.packedGroup 6 0x2600380290006467ca2f80050abe00f40048027229212dc8ae8071152a2a6c1a08a58804f002401e8029000e517c2af8f670006467c0029463097e009c03287b500e602340e392471652031479e806d0a2e12a4015804123aa107425681770d1a1a2402f89fb18ca310464180a1058a0bcc691408d92e22a5453480a10cc243ba039c029000601943da8007004e002401e945f0abe3d9c8cf800528c612fc1d083a7172202cc30580731e7a0cdc830808d18c901ce4b892d9014234d2032c027005252940034027801200f401480070006467c00284df28c612fc26a8027153625c42b784810142125c3ce802d15060e8c1d0821d028a01ca016c6c900c9009e014800316520fb400380711e7a03148cf946309aa009c1094009807a00a4003945f0abe3d9c001919f000a518c25f81690012452425b915d025a023c0a28001012210c488e87b90f7a1e8c3a1802d08de0e8c194920319123d1462240918c5e31946548c131882186c7a28d930842320a047c029000e000c8cf8005007a00248a484b728be157c8ae812d1ece518c25f83a1074e0ca4046843121fa03942a9807708dd02366418c13010a21b2004c003000e00a401e945f0abe3d9c8cf800528c612fc00484dd0f6a02340de89df13f627443308f45249606fa046c3a1074e06f44ef89c113d602144d740098052001c001919f000a04b401e853128be157c7b39463097e135400481bd13be28044e884810cc23d1489089eb014e0e8c4d7400988a6000c003802928c60e9c059860b10da029c0044071a8c6071c08680c4807b00e401e84b7000e00a4a2f855f22ba000c8a4919f000a518c25f83a1074e2e443058071011a3e945478a7b14a21c14147408da292518c06181c7018a51fc1244071825a02344368705039100f601c803d00e200a4003945f0abe3d9c001919f000a518c25f83a1074e023c26e87b500860244049c70500e9024683083371e79023ea2f855f1ece467c0029463097e04b426e87b50086023688e8f3b10020112021c9a713ae278c04289b8807b00e40388029000e517c2af8f670006518c1d083a7016613740de80430c1600f42378a390dda28ea038c0390052114c00183a70166182c43680a700e101ce059860b1a2901c63828d4080cb06243c840439652031428b841d095e010a02fd0610d6216dc33b40438e0a076a01ec70526a50026697816f02e234540048cde80772c24a148052805300740018029007a0eb461e803b161e010c64b805f036e27d4a3e8fe10d8232742b684bf0902328409890fc80bf007401d81c080870074587807100c900ee00e8c3d007603147f0946d017215b465081310086325c88e87b30f721ea43d181cd193a51f44fa80a10e91010e00e8c3d1fc215b46508131018a1b048a484d524ce27d49f1821322f602840f08d1680770074039801d00762a3201ec01d0052001c2a1800300ae328426f8043161e15cc0328071192e14b4218808d13ea00f4a3e86c118ba327425f81530902111402f8bd9155d023600e85ee80e300740db89f500d3136c3604065803a0702021c01d0052001c02b8ca1127224ec2a1800300861b040628b631e7a009ca2e83cd2845015e3358091011d010e00e8029151a000c01dc03b096e452464e9203192d00ee00e81f3005300a401cc705000100be8cf8254802b007400a81bd150900a600e80070006010c0178197007600e4a3e91490052015c00e81828073001c021802f0076065c001806900ca01c404686c5036e005401c84f2811b014c362943480e3007404686c5036e06e415180390d0e01c2046c01d15de1b14343870510660a8c584403b803a001c00186c1165203145b18f3d004e4664020810d066e0ccc26e91d50d72039c11a8409074a0e3c077860b04cd00be021801d007600bc50a8a6d00af1c14868402f800e00ec017800300ae4524046808f8cd6025a02bc03b005e007400184ed229206d402b82848077010c00e8007000600bc25b914925ea467c25f808f0e0a00ea047c01d011e32644518c92811f007409686c50e0a011407287fb18aa0634648402f80860074001808f14da259c38286ed005e29e2047c0070126023c04a9485012f150c001856d207e16ac35c4095811e06f400a80390f75024e32b866b290a14c409681bd007213d2048c0030fd2486423486b8811f010c00e800300ca06f4047868713a9023e00e81bd054600e43628071906627ba032c01d014e02840778039074a0b82022c7052479010e003854300061a3c35f86bb065e0cdc021803d02b61e6479e83530462011411581fd0b96019423880710af2156405b4043800e1a3c2a180030d76195c1de8571003a010c045808f142a2a2438286c5030e137c78a87fb100a3d6c25087911fc63a64543847f1e96293c7f28a84811f001c021868f0a86000c35d8657077a3d1c046c1b500f9022e00e8bb680d312cc0db807c8087001c347854300061aec197816306a6010c25b91491092177a021c00702da150c001801d00d229e4382804280d305b41de8571037a020c25980390d8a08f202fc481088a13043df88ae807b3f842ac91490a863bfc214815b1f7e5142013c003004d00e638982ba805f0e94059806901dd009e360946f16c6002619b9082800f022c003800b000a000c8a48009004e00e4000805f0d82)))) (q (q (ReplayFast.packedGroup 6 0x74276808902d5001e01880010006001c0048fe128fa01a4360919f0aba12fc00a8051216e425c2038ee1066e42ea00ac01d1936325403f8481088a10c4296832121fa2abc30881290baa1bdc3098b788013001c0188001000600240209097080e199419b898d003a06dc7f086c1105e20c42ae84dd178a42da004c0070a8a00740008003001201442fb9097080e195c19b8f3d00c6003c26880150092014c877807c802b21f4440868b0f0217645568f7109920b3c310861f05da03b405d8d46801315140b48031003a0004001893513e62c3449b8297014200247ff86c1018a0f348e88305181a0bb462d919900ce2de2003c01d000200540038019009202ba00cc0310031001e00a800700620074000800309da00642a1868b00a217dc2e781b52292006c54284cd086214b473084d926d62a1a00cc01d0045005600380010006005411c8049003201f200ac00700620074000800309da00542a1868b0bee007c00d8019142a478c029812d099a009401d401f800645240034015961a0abc8a484b7050d001e00f801d000600bc018801d0002000c2768007002a10c401689f312ce150c34580510bee006c09685cf224605c471b402d802a10c426684ed09be007400080030142012c0de802d0a861a2c2fb801b142a01ac69a8a4f016609d41628e0a800f137c018801d0002000c2a09039054616042ac84bf005a27cc4bf868b00a217dc00380090bc2176402789d5136e2654176805f857e00a2016c01d014206f450a8a8b150e51842b7848114f2125c016879c8097007416b403180061a7411c8031197e00c400e804b205606dc4f6404b8cb6012c2a2852f0062007438781b70dc620144008fe30f8e4bb409490c71e3e265481389d4809700c40d0870f0605007e00e81b5003d00c634e800304721a7400e800309da00c4025805f00d200d202fc01d0062012c50a870f0041012e001806f0006452400e902b0e1e008454240318062018c0258545003a13b434e80350e1e011c09490c71e3e09ec07f404b803a033450a4031800200c45b18fcd003a1c3c0254031803a017c07783a500ca020c018896680cb00740018065037a0a8c056406b880a189c073900680cb00740008003037a00245438a4f0e1e214a02fc001000609841d780b30c160fd42719409112e158c0e940578d3a04b402b82231b0101760008fcd0759005e32d846f10da005c79d88011ede477202ccc5728d2315202bc16909da0172026c04d036e27fa026c187036e3f0436489e8808b2a0454c8a930d9213047e04041803a2cd2006c6611886003461f402b8cc2197454e40138862004a014c1e91ba9009e133833503f5006600192f509b245242a1800100a21a2c9fc855d0dee17dc34a8559164e19c47ff8009075e013c75d862d0b0e179c17181d90645002620282ad0a1a15f2003c54300022fcc2a381cf041d000600180070052009c97a919f097e001400c802b000213640048c450262198401ed11d21fa3cec2a89116801310c4240800920c2195c8388f4a80130874a1440018006001c0148027003200ac8cf8005001206d400092f5097e150c0db89d112e204c433081b3223a492c4ef87b308de1dec1d189eb23e21be2004c003000e00a40048027003200ac8cf800525ea12fc57581310cc244749258f3b159620041d193e5160900ae00c84530052001c001919f000a137c97a84bf004e00241d083a7172200ac26c860b086200f40c381b51cd611bc92580a70cae1b648308079153500f65828acb163a1b240c48086805700a41d380070032000c8cf800525ea12fc0138009005606d401e89af008225c201ec003000e002401392f5097e00a48cf800500320e9c0db802b93122b2c0de924b2092287a00cc029000e000c8cf800525ea12fc01380090a8600ac0008045229213640268c411952061c0988661090206d400c803d03662f4c19483a302ce320a022c02b0006467c0148007000a4bd425f80270012150c0228187036e27ec4e882a30262198450081b5090225c401e81b3135e277c1d1816713d5011625f8989162e2bac05082a30262198458e8481092e1e9c3d18743100601640cf402b8052001c001919f000a137c97a84bf004e00241d083a710da00ac8a484d9162e320c65480a7030e00e63648fc0805700a41d3886d0742001c001919f000a137c97a84bf004e0024053802b131227ec4f5818705461b247e08a008057009c003800325ea00242a181b7162e06f40158a1e804f009c01c403d814e42448d04027804e001c014800307420e9c02b8b91000a137c022803d030e4bd425f886d014e01ac26c86c5036a3f0463e8a8f0e0a133c3768c5e808b000c00392f50052015c00284df004e2e441d383a1008a002402f803d886200f202fcafd1302062426c8b11009a2022022c045014203cc01380290006467c00284310072001c0148003074e2e4430580b31a6901160db8027001200a4003804d000206f41d08a1715fa133c3768af080834124925403d8c163e82013c0070052150c0019149004e00f497a870500020e9c0158092807b009c00480070a86000c36292f5054612fc02287050ff600040db9405143200aea2d83370d721aec2388eda804f000c01491490ae2001c97a919f054612fc00281bd0d8a011438287fb000208f4a0283a113c9) (q (ReplayFast.packedGroup 5 0x50e425f8d8f16661f1400c8477000a137c05383430d923f046348085182d006e8fb860b08ee029c00d8077036a097a00dc4df1526011421884cd041900662f5846f10da3b247fb40178006001c004800107420e9c00b860b000e000c36083a70016001432d870f20563a1c4368337014e02040bc40178c16002c0028b27002e029c005800522922c9c26f865b0e1e40ac0108e8704de285c53d90e1033243c44048e6b091a2a3c26c8e78801300040038b27000600248cf85450b0250e400c8025003e0e8c00d8987146a273c4f4816713b9006e0508b2708ee12fc00284df036e050400d90ef09aa2c52012c0070006467c00c8673000a007c0128a35004714bc00180230e1e1b8c0ce8e68804b000c05080238cb61c3c6a1827d1d0d007e00c80070006002400083b107ca109400ec0010006001c955869125660f94a1c8fe10abe15748cf8e5b0a3e0c2414a839e8033001c00480030a8a160425f800128723f842ae919f000a2c9c1d083a70c1602cc00c84d50182363c00e91b70c16029c0598d3504be10c40db8042803b00fc053870f1a81006600383a70742002400185450b0212fc8cf800509be000459384dd08a621b400c80a708ee013400dcb1b00722c0a00cc00700120e9c00185450b021374229886d0166182c0538d411a5e1a8c34f8d3b1a7e11c498340098006467c0008007164e000c0028009028e4b5c00c81450ce6050400d805719e5006e5078a1d12b204c43878046803305143398d09036e06d40988661229a25ba004c007000a0004593800307420e9c004400f80060a8a004c0b30c16003c00481bd006e261a007c1b7036a01d4387896e801328744ac8a0b0e1e4d4a003c001000e051c00e8003075a2c9400786710012299485b8943076a184400c8fe128fa01a4360856d097e006c0c3801f18b2302ca438c98803f061c00e801f0cc204c402c8153007a301c83f8c90803f30dc1908c34803701f4584832100a5006653283b5003a467c00c8187036a29b4527815320fe4bd426c8a868033007450a8ae100fa04ac8a492f509b200ea004c671003a00247f0947d00d215b403f8035197e30ec64a8c9b002b04c4a14400f8006000400383ad164a0054532894328c20e44045800f233e29940a390b70a8617dc00c9481003a06dc4e389ed0cc204c4266803c80331a2c00e878105560bb40db89d5136e017c4ca400f828e42dc2a185f714ca1a2c00e888110fa018c00784d100321e0484b80530cae08a4877807d0ada1f4a00ccad305662bbc55682ab05da00a200ac007075a00740008003001201745cd919f003a01fc387803280132c9400e805b0472) (ReplayFast.packedGroup 4 0x517c97a88f5166615642ae84bf083a0fac85b8ee1234a0b0c02a8111001b099c4ed886c80170024003854300021c843328657080e0e9c00185f71e521a2c59380b300165264007945f25ea23d4006855d09ba10741f790b7234a2f14013886a801f00040048543000e0e9c39086571e52061c0da88f5036e0ed41f7896512ba0c9c4af400d80120004001800728be157485b88f507de10741d380b30a861c8419a805108a6003c2ec886d1d76099a005c007001200041f588f480130024001801f0d8212fc0008007003251f400d8017028e4b5c005800522922c9c00983a3001a2ba458a801516350036006801d026200f4640816718c5007661f8b5718861754466400d801a411a009c0030002001c00480172292007c00c85eb0d8212fca3e801b001619cc00283b10c164acc00e86110026198470b8e7d0c763a1a009cc3f0026310a00fc001000e002400b800b028e4b5c00d8005164e007c1d1802115d22bdc50e8f45160500860da8a6714ea2a040158166803f005c0038009001600040a2801b000600148a48b270762182c8fb92ab07ca029c28d84250b02045425f906b00c1006e0038009002e002c339800700160014001865b0e1e008c8ad401996661f1200bc0070012002c00280032292000459383a1074e005c00d947d0d82))) (q (ReplayFast.packedGroup 3 0x2602009c013026235da009c1b7139100461628316801f055496b817510e20b0a006c0090a86001c001800100162994a2f85590d164bd40a390b70d7e1a541f7919f212e101c33b85970c5a135477084af09b2107496b8f29076217dc5938145001e0b0c13c80fb212e195c006906b12b1003e008807b03c64c92006c1b51a0606dc4b2816712c5002e00180090a8600042fb80071e520e9c02880490e42173c0028657066a0cdc0058fe10d82444c0bc855d11ea12fc0598055216e10741f791a50019002e00180090a8600042fb800b0012001c2a180010e420cd432b84070092001402885cf074e3ca434580032292) (q (ReplayFast.packedGroup 1 0xfbc8cf945f25ea425c35f8407000a156425f865727e2173c34a86770b2e18b426c84d509563b84294800d001e05e402a81e313b6004c5718ad50022) (ReplayFast.packedGroup 0 0x3800100123ca43458543164e000c2fb800b028e299496b90b7083a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37607 : (runProg 6 (evenMask 217) (s37607,get4 s37607 0) p37607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h78 h92 h94 h102 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37607 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,Z4888,Z988,Z988⟩,⟨Z1616,Z5536,Z1616,Z1616⟩,⟨(R u113 Z2720 113),(R (R Z7648 u54 54) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z192,Z4216,Z192,Z192⟩,⟨Z1148,Z5009,Z1148,Z1148⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5722,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u43 Z3007 43),Z7847,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u16 Z370 16),Z4470,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1292,Z5262,Z1292,Z1292⟩,⟨Z2206,Z6862,Z2206,Z2206⟩,Z3264⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4775,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1436,Z5387,Z1436,Z1436⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7255 u92 92),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3992,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,Z4937,Z1004,Z1004⟩,⟨Z1660,Z5587,Z1660,Z1660⟩,⟨Z2828,(R Z7695 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4276,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1185,Z5055,Z1185,Z1185⟩,⟨Z2017,Z5778,Z2017,Z2017⟩,Z3067⟩,⟨⟨(R u65 Z434 65),Z4542,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5302,Z1323,Z1323⟩,⟨(R u107 Z2234 107),(R Z6967 u54 54),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3325⟩,⟨⟨Z724,Z4801,Z724,Z724⟩,⟨(R u94 Z1546 94),Z5430,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2521 113),(R Z7401 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z4959,Z1042,Z1042⟩,⟨(R Z1782 u102 102),Z5624,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 (R Z2862 u54 54) 56),(R Z7760 u92 92),(R u56 (R Z2862 u54 54) 56),(R u56 (R Z2862 u54 54) 56)⟩⟩,⟨⟨Z315,Z4334,Z315,Z315⟩,⟨Z1209,Z5212,Z1209,Z1209⟩,⟨(R u38 Z2050 38),Z6429,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z3104 u92 92)⟩,⟨⟨(R Z506 u78 78),Z4610,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,Z5331,Z1362,Z1362⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7033 u54 54),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3456⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4825,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1578,Z5463,Z1578,Z1578⟩,⟨(R u113 Z2603 113),(R Z7452 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3718⟩⟩,⟨⟨⟨Z173,Z4110,Z173,Z173⟩,⟨Z1095,Z4982,Z1095,Z1095⟩,⟨Z1867,Z5674,Z1867,Z1867⟩,⟨(R u62 Z2965 62),(R Z7819 u54 54),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z343,Z4396,Z343,Z343⟩,⟨Z1238,Z5237,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6736,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u54 54) 62)⟩,⟨⟨(R u107 Z556 107),Z4738,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1418,Z5357,Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z7200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3533⟩,⟨⟨Z932,Z4849,Z932,Z932⟩,⟨Z1600,Z5509,Z1600,Z1600⟩,⟨Z2674,Z7545,Z2674,Z2674⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z4921,Z992,Z992⟩,⟨Z1620,Z5544,Z1620,Z1620⟩,⟨(R (R Z2782 u120 120) u126 126),Z7664,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z5015,Z1160,Z1160⟩,⟨(R u109 Z1931 109),Z5737,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z383,Z4480,Z383,Z383⟩,⟨Z1304,Z5270,Z1304,Z1304⟩,⟨(R u43 Z2213 43),Z6875,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4783,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1490 u30 30),Z5402,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2508 113),Z7277,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z4941,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5595,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2834 u120 120),Z7711,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z276,Z4302,Z276,Z276⟩,⟨Z1190,Z5196,Z1190,Z1190⟩,⟨Z2026,Z5801,Z2026,Z2026⟩,Z3075⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R Z1333 u30 30),Z5315,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6980,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3353⟩,⟨⟨Z767,Z4806,Z767,Z767⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5436,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u113 Z2550 113),Z7423,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1063,Z4966,Z1063,Z1063⟩,⟨(R u107 Z1818 107),Z5651,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 (R Z2866 u54 54) 56),(R (R Z7764 u54 54) u92 92),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨Z328,Z4360,Z328,Z328⟩,⟨(R u56 Z1216 56),Z5219,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2056,(R Z6549 u92 92),Z2056,Z2056⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R Z510 u78 78),Z4664,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1385,Z5339,Z1385,Z1385⟩,⟨(R u107 Z2277 107),Z7125,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4829,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,Z5470,Z1582,Z1582⟩,⟨(R u113 Z2614 113),Z7467,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨Z178,Z4192,Z178,Z178⟩,⟨Z1107,Z4990,Z1107,Z1107⟩,⟨Z1875,Z5690,Z1875,Z1875⟩,⟨Z2987,(R Z7828 u54 54),Z2987,Z2987⟩⟩,⟨⟨Z347,Z4412,Z347,Z347⟩,⟨(R Z1249 u120 120),Z5244,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3234⟩,⟨⟨Z565,Z4742,Z565,Z565⟩,⟨Z1422,Z5364,Z1422,Z1422⟩,⟨(R u109 Z2327 109),Z7226,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3557⟩,⟨⟨Z941,Z4856,Z941,Z941⟩,⟨Z1604,Z5518,Z1604,Z1604⟩,⟨Z2678,(R Z7574 u54 54),Z2678,Z2678⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,Z4925,Z996,Z996⟩,⟨Z1624,Z5553,Z1624,Z1624⟩,⟨Z2787,Z7679,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z231 65),Z4250,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1173,Z5023,Z1173,Z1173⟩,⟨(R u38 Z1956 38),Z5754,(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u107 Z3037 107)⟩,⟨⟨Z392,Z4510,Z392,Z392⟩,⟨Z1309,Z5278,Z1309,Z1309⟩,⟨(R u43 Z2222 43),Z6905,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 Z3277 62)⟩,⟨⟨(R u109 Z660 109),Z4787,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1495 94),Z5418,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u113 Z2512 113),Z7285,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨(R u38 Z1742 38),Z5605,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R Z2838 u120 120),(R Z7745 u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4314,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1196,Z5201,Z1196,Z1196⟩,⟨Z2038,Z5840,Z2038,Z2038⟩,Z3080⟩,⟨⟨(R u14 Z478 14),Z4566,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1343,Z5320,Z1343,Z1343⟩,⟨(R u43 Z2246 43),(R Z6999 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3432⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4813,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),Z5443,(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R u113 Z2554 113),(R Z7434 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1071,Z4970,Z1071,Z1071⟩,⟨Z1833,Z5660,Z1833,Z1833⟩,⟨(R u113 Z2928 113),Z7798,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z332,Z4372,Z332,Z332⟩,⟨(R u56 Z1221 56),Z5224,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z6658 u54 54),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z522 43),Z4691,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1409 u92 92),Z5343,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2309 45),(R Z7159 u54 54),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4837,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,Z5478,Z1586,Z1586⟩,⟨(R u56 Z2645 56),(R Z7502 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3741⟩⟩,⟨⟨⟨Z182,Z4202,Z182,Z182⟩,⟨(R u94 Z1129 94),Z4995,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1882,Z5706,Z1882,Z1882⟩,⟨(R Z2994 u126 126),Z7835,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z352,Z4430,Z352,Z352⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨(R Z2176 u46 46),(R Z6796 u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3241⟩,⟨⟨(R u16 Z582 16),Z4750,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1426,Z5372,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7236,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3572⟩,⟨⟨Z970,Z4862,Z970,Z970⟩,⟨Z1608,Z5523,Z1608,Z1608⟩,⟨(R u49 Z2699 49),Z7624,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,Z4930,Z1000,Z1000⟩,⟨(R u16 Z1642 16),Z5571,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2796 56),(R Z7684 u54 54),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4256,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,Z5039,Z1181,Z1181⟩,⟨(R (R (R u38 Z1968 38) u46 46) u54 54),Z5768,(R (R (R u38 Z1968 38) u46 46) u54 54),(R (R (R u38 Z1968 38) u46 46) u54 54)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z401 u80 80),Z4520,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1316,Z5292,Z1316,Z1316⟩,⟨(R u107 Z2228 107),Z6916,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3297⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z4796,(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u94 Z1501 94),Z5422,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2516 113),Z7290,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1037 u92 92),Z4954,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1777,Z5611,Z1777,Z1777⟩,⟨(R u56 Z2850 56),(R Z7753 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z300,Z4329,Z300,Z300⟩,⟨Z1201,Z5208,Z1201,Z1201⟩,⟨(R Z2046 u111 111),(R Z6013 u54 54),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z3100 u92 92)⟩,⟨⟨Z499,Z4586,Z499,Z499⟩,⟨Z1353,Z5327,Z1353,Z1353⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7023 u54 54),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3451⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4817,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1574,Z5451,Z1574,Z1574⟩,⟨(R u113 Z2558 113),(R Z7445 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3712⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,⟨Z1090,Z4978,Z1090,Z1090⟩,⟨Z1858,Z5666,Z1858,Z1858⟩,⟨Z2950,Z7809,Z2950,Z2950⟩⟩,⟨⟨Z336,Z4384,Z336,Z336⟩,⟨Z1230,Z5232,Z1230,Z1230⟩,⟨(R u112 Z2084 112),Z6709,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u62 Z3159 62)⟩,⟨⟨(R u107 Z547 107),Z4734,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,Z5351,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z7190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3524⟩,⟨⟨Z920,Z4842,Z920,Z920⟩,⟨Z1590,Z5493,Z1590,Z1590⟩,⟨Z2662,(R Z7526 u92 92),Z2662,Z2662⟩,Z3774⟩⟩,⟨⟨⟨Z187,Z4212,Z187,Z187⟩,⟨(R u94 Z1138 94),Z5002,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1887,Z5714,Z1887,Z1887⟩,⟨(R Z2998 u126 126),(R Z7839 u54 54),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z359,Z4458,Z359,Z359⟩,⟨Z1281,Z5257,Z1281,Z1281⟩,⟨Z2202,(R Z6825 u54 54),Z2202,Z2202⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4771,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1430,Z5379,Z1430,Z1430⟩,⟨(R u112 (R Z2482 u111 111) 112),Z7246,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3581⟩,⟨⟨Z983,Z4873,Z983,Z983⟩,⟨Z1612,Z5531,Z1612,Z1612⟩,⟨(R u113 Z2713 113),(R Z7633 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z4891,Z989,Z989⟩,⟨Z1617,Z5539,Z1617,Z1617⟩,⟨(R u113 Z2725 113),(R Z7649 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z193,Z4220,Z193,Z193⟩,⟨Z1151,Z5011,Z1151,Z1151⟩,⟨(R u45 (R u38 Z1898 38) 45),Z5724,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u43 Z3009 43),(R Z7849 u54 54),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z376,Z4472,Z376,Z376⟩,⟨Z1293,Z5265,Z1293,Z1293⟩,⟨(R u43 Z2210 43),Z6864,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u62 Z3265 62)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4777,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1466,Z5389,Z1466,Z1466⟩,⟨(R u49 Z2505 49),(R Z7256 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3996,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z4938,Z1005,Z1005⟩,⟨(R u94 Z1666 94),Z5588,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2830,(R Z7696 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u38 Z263 38),Z4288,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1186,Z5193,Z1186,Z1186⟩,⟨Z2018,Z5787,Z2018,Z2018⟩,Z3070⟩,⟨⟨(R u65 Z437 65),Z4544,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,Z5311,Z1327,Z1327⟩,⟨(R u107 Z2238 107),Z6971,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3328⟩,⟨⟨(R u16 Z732 16),Z4802,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1547 94),Z5431,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u49 Z2526 49),Z7406,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨Z1784,Z5635,Z1784,Z1784⟩,⟨(R u56 (R Z2863 u54 54) 56),(R Z7761 u92 92),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z318,Z4336,Z318,Z318⟩,⟨(R u56 Z1210 56),Z5213,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 (R u38 Z2052 38) 56),Z6470,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,Z3105⟩,⟨⟨(R Z507 u78 78),Z4612,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1371,Z5333,Z1371,Z1371⟩,⟨(R u112 (R u107 Z2274 107) 112),Z7036,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3458⟩,⟨⟨(R u16 Z794 16),Z4826,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1579,Z5464,Z1579,Z1579⟩,⟨(R u113 Z2604 113),(R Z7464 u54 54),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩⟩,⟨⟨⟨Z175,Z4112,Z175,Z175⟩,⟨Z1096,Z4984,Z1096,Z1096⟩,⟨Z1869,Z5677,Z1869,Z1869⟩,⟨Z2975,(R Z7823 u54 54),Z2975,Z2975⟩⟩,⟨⟨Z344,Z4398,Z344,Z344⟩,⟨Z1239,Z5238,Z1239,Z1239⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6754 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u62 (R (R (R Z3184 u30 30) u46 46) u54 54) 62)⟩,⟨⟨(R u107 Z557 107),Z4739,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,Z5360,Z1419,Z1419⟩,⟨(R u109 Z2324 109),Z7201,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3540⟩,⟨⟨Z933,Z4850,Z933,Z933⟩,⟨Z1601,Z5510,Z1601,Z1601⟩,⟨(R Z2675 u120 120),Z7558,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4922,Z993,Z993⟩,⟨Z1621,Z5545,Z1621,Z1621⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7669 u54 54),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4242,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1162,Z5018,Z1162,Z1162⟩,⟨(R Z1939 u102 102),Z5740,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u107 Z3031 107)⟩,⟨⟨Z385,Z4488,Z385,Z385⟩,⟨Z1305,Z5271,Z1305,Z1305⟩,⟨(R u43 Z2214 43),(R Z6878 u54 54),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3271⟩,⟨⟨(R u45 Z634 45),Z4784,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1491 u30 30),Z5405,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2509 113),(R Z7279 u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z4942,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5597,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2835 u120 120),(R Z7729 u54 54),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z285,Z4304,Z285,Z285⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨Z2028,Z5804,Z2028,Z2028⟩,Z3076⟩,⟨⟨(R u14 Z471 14),Z4556,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u94 Z1338 94),Z5316,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2242,(R Z6988 u54 54),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4807,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u94 Z1567 94) u126 126),Z5437,(R (R u94 Z1567 94) u126 126),(R (R u94 Z1567 94) u126 126)⟩,⟨(R u113 Z2551 113),(R Z7424 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z4967,Z1065,Z1065⟩,⟨(R u107 Z1819 107),Z5653,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2916,(R (R Z7765 u54 54) u92 92),Z2916,Z2916⟩⟩,⟨⟨Z329,Z4366,Z329,Z329⟩,⟨(R u56 Z1217 56),Z5221,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2059 56),(R (R Z6553 u54 54) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z511 u78 78),Z4672,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1403,Z5340,Z1403,Z1403⟩,⟨(R u107 Z2278 107),(R (R Z7133 u54 54) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4831,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,Z5472,Z1583,Z1583⟩,⟨(R u113 Z2616 113),(R Z7479 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩⟩,⟨⟨⟨Z179,Z4194,Z179,Z179⟩,⟨(R (R Z1119 u30 30) u54 54),Z4991,(R (R Z1119 u30 30) u54 54),(R (R Z1119 u30 30) u54 54)⟩,⟨Z1876,Z5692,Z1876,Z1876⟩,⟨Z2988,(R Z7829 u54 54),Z2988,Z2988⟩⟩,⟨⟨Z349,Z4418,Z349,Z349⟩,⟨(R Z1251 u120 120),Z5246,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6781,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3235⟩,⟨⟨Z573,Z4744,Z573,Z573⟩,⟨Z1423,Z5366,Z1423,Z1423⟩,⟨(R (R u109 Z2328 109) u111 111),Z7227,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3566⟩,⟨⟨Z959,Z4858,Z959,Z959⟩,⟨Z1605,Z5520,Z1605,Z1605⟩,⟨(R Z2679 u120 120),(R (R Z7593 u54 54) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z4926,Z997,Z997⟩,⟨Z1625,Z5558,Z1625,Z1625⟩,⟨(R u56 Z2790 56),Z7681,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4251,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1177,Z5026,Z1177,Z1177⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),Z5755,(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,(R u107 Z3041 107)⟩,⟨⟨Z395,Z4512,Z395,Z395⟩,⟨Z1310,Z5279,Z1310,Z1310⟩,⟨(R u43 Z2223 43),(R Z6907 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨(R u109 Z663 109),Z4788,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1496 94),Z5419,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u113 Z2513 113),(R Z7287 u54 54),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z4951,Z1031,Z1031⟩,⟨(R u38 Z1743 38),Z5607,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u56 Z2846 56),(R Z7746 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4316,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1197,Z5202,Z1197,Z1197⟩,⟨Z2041,Z5842,Z2041,Z2041⟩,Z3089⟩,⟨⟨Z488,Z4568,Z488,Z488⟩,⟨(R u94 Z1350 94),Z5321,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2250 43),(R Z7012 u54 54),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3433⟩,⟨⟨(R Z776 u111 111),Z4814,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),Z5444,(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨(R u113 Z2555 113),(R Z7440 u54 54),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3707⟩⟩,⟨⟨⟨Z139,Z4080,Z139,Z139⟩,⟨Z1076,Z4972,Z1076,Z1076⟩,⟨Z1837,Z5662,Z1837,Z1837⟩,⟨(R u113 Z2934 113),Z7803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z333,Z4374,Z333,Z333⟩,⟨Z1222,Z5225,Z1222,Z1222⟩,⟨(R u56 Z2068 56),Z6677,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z531 43),Z4692,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1410 u92 92),Z5345,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2310 45),Z7164,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4838,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,Z5480,Z1587,Z1587⟩,⟨(R u56 Z2646 56),Z7507,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3756⟩⟩,⟨⟨⟨Z184,Z4204,Z184,Z184⟩,⟨(R u94 Z1132 94),Z4996,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1884,Z5708,Z1884,Z1884⟩,⟨(R Z2995 u126 126),Z7836,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z353,Z4432,Z353,Z353⟩,⟨Z1255,Z5251,Z1255,Z1255⟩,⟨(R Z2177 u46 46),Z6801,(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3244⟩,⟨⟨Z589,Z4768,Z589,Z589⟩,⟨Z1427,Z5373,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7237,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3574⟩,⟨⟨Z971,Z4865,Z971,Z971⟩,⟨Z1609,Z5525,Z1609,Z1609⟩,⟨(R u49 Z2700 49),(R Z7627 u54 54),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,Z4931,Z1001,Z1001⟩,⟨(R Z1647 u30 30),Z5574,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2797 56),Z7686,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z244,Z4258,Z244,Z244⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),Z5771,(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,Z3047⟩,⟨⟨(R Z403 u80 80),Z4528,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1317,Z5295,Z1317,Z1317⟩,⟨(R u107 Z2229 107),(R Z6942 u54 54),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u112 Z3300 112)⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4798,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1506,Z5424,Z1506,Z1506⟩,⟨(R u113 Z2517 113),Z7291,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u92 92),Z4955,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1778 u102 102),Z5614,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2858 56),(R Z7754 u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z308,Z4330,Z308,Z308⟩,⟨Z1204,Z5209,Z1204,Z1204⟩,⟨(R Z2047 u111 111),(R Z6085 u54 54),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z3101 u92 92)⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R Z1357 u92 92),Z5328,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2270 107),(R Z7027 u54 54),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3452⟩,⟨⟨(R u16 Z782 16),Z4819,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1575,Z5453,Z1575,Z1575⟩,⟨Z2574,(R Z7448 u92 92),Z2574,Z2574⟩,Z3713⟩⟩,⟨⟨⟨Z161,Z4096,Z161,Z161⟩,⟨Z1091,Z4979,Z1091,Z1091⟩,⟨Z1859,Z5669,Z1859,Z1859⟩,⟨(R u62 Z2958 62),Z7811,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z340,Z4386,Z340,Z340⟩,⟨Z1232,Z5234,Z1232,Z1232⟩,⟨(R u112 Z2093 112),Z6713,(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u62 (R (R Z3179 u46 46) u54 54) 62)⟩,⟨⟨(R u107 Z548 107),Z4735,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,Z5352,Z1415,Z1415⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3525⟩,⟨⟨Z923,Z4843,Z923,Z923⟩,⟨Z1591,Z5496,Z1591,Z1591⟩,⟨Z2663,(R (R Z7527 u54 54) u92 92),Z2663,Z2663⟩,Z3826⟩⟩,⟨⟨⟨Z189,Z4213,Z189,Z189⟩,⟨(R u94 Z1139 94),Z5003,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1888,Z5716,Z1888,Z1888⟩,⟨Z2999,(R Z7843 u54 54),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z361 16),Z4460,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1283,Z5258,Z1283,Z1283⟩,⟨Z2203,(R Z6843 u92 92),Z2203,Z2203⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z613 u80 80),Z4772,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1431,Z5381,Z1431,Z1431⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7247,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3589⟩,⟨⟨Z984,Z4875,Z984,Z984⟩,⟨Z1613,Z5532,Z1613,Z1613⟩,⟨(R u113 Z2714 113),(R Z7639 u54 54),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z4893,Z990,Z990⟩,⟨Z1618,Z5541,Z1618,Z1618⟩,⟨(R u113 Z2726 113),(R Z7651 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4228,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1152,Z5012,Z1152,Z1152⟩,⟨(R u45 (R u38 Z1899 38) 45),Z5732,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u43 Z3011 43),(R Z7850 u54 54),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z380,Z4474,Z380,Z380⟩,⟨Z1301,Z5267,Z1301,Z1301⟩,⟨(R u43 Z2211 43),(R Z6870 u54 54),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u62 (R u56 Z3266 56) 62)⟩,⟨⟨Z618,Z4778,Z618,Z618⟩,⟨Z1477,Z5397,Z1477,Z1477⟩,⟨(R u113 Z2506 113),Z7270,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z4939,Z1006,Z1006⟩,⟨(R (R Z1676 u80 80) u92 92),Z5589,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2831,(R Z7708 u54 54),Z2831,Z2831⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4290,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1187,Z5194,Z1187,Z1187⟩,⟨Z2020,Z5796,Z2020,Z2020⟩,Z3073⟩,⟨⟨(R u65 Z440 65),Z4550,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1329 u30 30),Z5313,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2239 107),(R Z6972 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3335⟩,⟨⟨Z750,Z4803,Z750,Z750⟩,⟨(R u94 Z1550 94),Z5432,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2532 49),(R Z7419 u54 54),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1056,Z4963,Z1056,Z1056⟩,⟨(R u43 Z1789 43),Z5637,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 (R Z2864 u54 54) 56),(R Z7762 u92 92),(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩,⟨⟨Z320,Z4344,Z320,Z320⟩,⟨(R u56 Z1211 56),Z5215,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u38 Z2053 38),(R Z6477 u54 54),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R Z508 u78 78),Z4620,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1383,Z5334,Z1383,Z1383⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7092,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4827,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,Z5466,Z1580,Z1580⟩,⟨(R u113 Z2605 113),Z7465,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3722⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,⟨Z1098,Z4985,Z1098,Z1098⟩,⟨Z1870,Z5679,Z1870,Z1870⟩,⟨Z2976,Z7826,Z2976,Z2976⟩⟩,⟨⟨Z345,Z4400,Z345,Z345⟩,⟨Z1241,Z5240,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6760 u54 54),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3211⟩,⟨⟨(R u107 Z558 107),Z4740,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1420,Z5362,Z1420,Z1420⟩,⟨(R u109 Z2325 109),(R Z7223 u54 54),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3546⟩,⟨⟨Z934,Z4852,Z934,Z934⟩,⟨Z1602,Z5514,Z1602,Z1602⟩,⟨(R Z2676 u120 120),Z7560,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z994,Z4923,Z994,Z994⟩,⟨Z1622,Z5548,Z1622,Z1622⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7674 u54 54),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4244,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1163,Z5020,Z1163,Z1163⟩,⟨(R u38 Z1944 38),Z5742,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u107 Z3033 107)⟩,⟨⟨Z386,Z4490,Z386,Z386⟩,⟨Z1306,Z5274,Z1306,Z1306⟩,⟨(R u43 Z2216 43),(R Z6880 u54 54),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u109 Z657 109),Z4785,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1493 94),Z5407,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u113 Z2510 113),Z7280,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z4943,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5598,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2836 u120 120),(R Z7743 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4310,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1193,Z5198,Z1193,Z1193⟩,⟨Z2029,Z5806,Z2029,Z2029⟩,Z3077⟩,⟨⟨(R u14 Z472 14),Z4562,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u94 Z1339 94),Z5317,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2244 43),(R Z6993 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3393⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4810,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),Z5440,(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨(R u113 Z2552 113),Z7429,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1068,Z4968,Z1068,Z1068⟩,⟨(R u107 Z1827 107),Z5656,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2921 113),(R Z7766 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z330,Z4368,Z330,Z330⟩,⟨(R u56 Z1219 56),Z5222,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 (R u38 Z2061 38) 56),(R (R Z6554 u54 54) u92 92),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,(R u109 Z3143 109)⟩,⟨⟨Z512,Z4684,Z512,Z512⟩,⟨(R Z1407 u92 92),Z5341,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),(R Z7134 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4832,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,Z5474,Z1584,Z1584⟩,⟨(R u113 Z2617 113),(R Z7484 u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3738⟩⟩,⟨⟨⟨Z180,Z4196,Z180,Z180⟩,⟨(R (R Z1121 u30 30) u54 54),Z4992,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z1879,Z5695,Z1879,Z1879⟩,⟨Z2992,(R Z7833 u54 54),Z2992,Z2992⟩⟩,⟨⟨Z350,Z4420,Z350,Z350⟩,⟨(R Z1252 u120 120),Z5247,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2155,Z6788,Z2155,Z2155⟩,Z3236⟩,⟨⟨(R u16 Z576 16),Z4745,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1424,Z5367,Z1424,Z1424⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7228 u92 92),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3569⟩,⟨⟨Z967,Z4859,Z967,Z967⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R Z2680 u120 120),(R Z7596 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4927,Z998,Z998⟩,⟨(R u16 Z1631 16),Z5566,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u56 Z2793 56),(R Z7682 u54 54),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4252,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1178,Z5028,Z1178,Z1178⟩,⟨(R (R u38 Z1965 38) u46 46),Z5758,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,(R u107 Z3042 107)⟩,⟨⟨Z398,Z4514,Z398,Z398⟩,⟨Z1311,Z5282,Z1311,Z1311⟩,⟨(R u43 Z2224 43),(R Z6913 u54 54),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u109 Z664 109),Z4789,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1497 94),Z5420,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2514 113),(R Z7288 u54 54),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,Z4952,Z1034,Z1034⟩,⟨Z1755,Z5608,Z1755,Z1755⟩,⟨(R u56 Z2847 56),(R Z7747 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4322,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1198,Z5205,Z1198,Z1198⟩,⟨(R Z2043 u111 111),Z5851,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3092⟩,⟨⟨Z489,Z4578,Z489,Z489⟩,⟨(R u94 Z1351 94),Z5324,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2251 43),(R Z7018 u54 54),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3436⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4815,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1572,Z5445,Z1572,Z1572⟩,⟨(R u113 Z2556 113),Z7442,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨Z1083,Z4973,Z1083,Z1083⟩,⟨Z1847,Z5663,Z1847,Z1847⟩,⟨Z2942,(R Z7804 u54 54),Z2942,Z2942⟩⟩,⟨⟨Z334,Z4378,Z334,Z334⟩,⟨Z1228,Z5226,Z1228,Z1228⟩,⟨(R u112 Z2080 112),Z6685,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z542 107),Z4726,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1411 u92 92),Z5346,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2311 45),(R Z7167 u54 54),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3519⟩,⟨⟨Z883,Z4839,Z883,Z883⟩,⟨Z1588,Z5488,Z1588,Z1588⟩,⟨(R u56 Z2647 56),(R Z7508 u54 54),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3763⟩⟩,⟨⟨⟨Z185,Z4206,Z185,Z185⟩,⟨(R u94 Z1135 94),Z4999,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1885,Z5710,Z1885,Z1885⟩,⟨Z2996,(R Z7837 u54 54),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z355 16),Z4444,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1258,Z5252,Z1258,Z1258⟩,⟨(R Z2178 u46 46),(R Z6819 u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3246⟩,⟨⟨Z593,Z4769,Z593,Z593⟩,⟨Z1428,Z5375,Z1428,Z1428⟩,⟨(R u112 Z2475 112),(R Z7238 u92 92),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3575⟩,⟨⟨Z979,Z4867,Z979,Z979⟩,⟨Z1610,Z5526,Z1610,Z1610⟩,⟨(R u113 Z2708 113),(R Z7628 u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z4934,Z1002,Z1002⟩,⟨(R u94 Z1653 94),Z5576,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2807,(R Z7689 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨Z1183,Z5044,Z1183,Z1183⟩,⟨Z1996,Z5773,Z1996,Z1996⟩,Z3052⟩,⟨⟨(R Z404 u80 80),Z4530,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨(R u107 Z2230 107),Z6947,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u112 Z3309 112)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4799,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1507,Z5425,Z1507,Z1507⟩,⟨(R u113 Z2518 113),Z7292,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩⟩,⟨⟨⟨Z87,Z4040,Z87,Z87⟩,⟨(R Z1040 u92 92),Z4956,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1779 u102 102),Z5616,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2859 56),(R (R Z7755 u54 54) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z309,Z4331,Z309,Z309⟩,⟨(R u56 Z1205 56),Z5210,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2048 u111 111),(R Z6086 u54 54),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z3102 u92 92)⟩,⟨⟨Z501,Z4596,Z501,Z501⟩,⟨Z1360,Z5329,Z1360,Z1360⟩,⟨(R u107 Z2271 107),(R Z7031 u54 54),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3454⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4820,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1576,Z5455,Z1576,Z1576⟩,⟨(R u49 Z2579 49),(R (R Z7449 u54 54) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3715⟩⟩,⟨⟨⟨Z164,Z4098,Z164,Z164⟩,⟨Z1093,Z4980,Z1093,Z1093⟩,⟨Z1862,Z5671,Z1862,Z1862⟩,⟨(R u62 Z2959 62),(R Z7812 u54 54),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z341,Z4388,Z341,Z341⟩,⟨Z1233,Z5235,Z1233,Z1233⟩,⟨(R (R Z2098 u102 102) u120 120),Z6719,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(R u62 (R (R Z3181 u30 30) u46 46) 62)⟩,⟨⟨(R u107 Z551 107),Z4736,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,Z5353,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z7192 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3527⟩,⟨⟨Z930,Z4846,Z930,Z930⟩,⟨Z1592,Z5498,Z1592,Z1592⟩,⟨Z2669,(R Z7542 u54 54),Z2669,Z2669⟩,Z3827⟩⟩,⟨⟨⟨Z190,Z4214,Z190,Z190⟩,⟨(R u94 Z1141 94),Z5005,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1889,Z5718,Z1889,Z1889⟩,⟨(R u43 Z3002 43),(R Z7844 u54 54),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u16 Z364 16),Z4466,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1284,Z5259,Z1284,Z1284⟩,⟨Z2204,(R (R Z6844 u54 54) u92 92),Z2204,Z2204⟩,(R Z3262 u111 111)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4773,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1432,Z5383,Z1432,Z1432⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z7249 u92 92),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3591⟩,⟨⟨Z985,Z4883,Z985,Z985⟩,⟨Z1614,Z5533,Z1614,Z1614⟩,⟨(R u113 Z2718 113),(R Z7644 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z4902,Z991,Z991⟩,⟨Z1619,Z5542,Z1619,Z1619⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7663 u54 54),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z4230,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,Z5014,Z1155,Z1155⟩,⟨(R u109 Z1930 109),Z5735,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u43 Z3018 43),(R Z7851 u54 54),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z382,Z4476,Z382,Z382⟩,⟨Z1302,Z5268,Z1302,Z1302⟩,⟨(R u43 Z2212 43),(R Z6874 u54 54),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 Z3268 62)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4781,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1489 u30 30),Z5400,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2507 113),Z7271,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,Z4940,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5591,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2833,Z7709,Z2833,Z2833⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4292,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1188,Z5195,Z1188,Z1188⟩,⟨Z2021,Z5799,Z2021,Z2021⟩,Z3074⟩,⟨⟨Z455,Z4552,Z455,Z455⟩,⟨(R Z1330 u30 30),Z5314,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6978 u54 54),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3337⟩,⟨⟨Z764,Z4804,Z764,Z764⟩,⟨(R u94 Z1556 94),Z5433,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u113 Z2549 113),Z7422,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,Z4965,Z1057,Z1057⟩,⟨(R u107 Z1815 107),Z5642,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2865 56),(R (R Z7763 u54 54) u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z323,Z4358,Z323,Z323⟩,⟨(R u56 Z1214 56),Z5216,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2055 56),(R Z6538 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z509,Z4652,Z509,Z509⟩,⟨Z1384,Z5337,Z1384,Z1384⟩,⟨(R u107 Z2276 107),(R Z7114 u54 54),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4828,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1581,Z5467,Z1581,Z1581⟩,⟨(R u113 Z2613 113),Z7466,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨Z177,Z4120,Z177,Z177⟩,⟨Z1101,Z4988,Z1101,Z1101⟩,⟨Z1873,Z5687,Z1873,Z1873⟩,⟨Z2986,(R Z7827 u54 54),Z2986,Z2986⟩⟩,⟨⟨Z346,Z4410,Z346,Z346⟩,⟨Z1244,Z5241,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6762,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3232⟩,⟨⟨Z559,Z4741,Z559,Z559⟩,⟨Z1421,Z5363,Z1421,Z1421⟩,⟨(R u109 Z2326 109),Z7225,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3551⟩,⟨⟨Z936,Z4853,Z936,Z936⟩,⟨Z1603,Z5515,Z1603,Z1603⟩,⟨(R Z2677 u120 120),(R Z7561 u54 54),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z4924,Z995,Z995⟩,⟨Z1623,Z5550,Z1623,Z1623⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7678 u54 54),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4249,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,Z5022,Z1164,Z1164⟩,⟨(R u38 Z1950 38),Z5751,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u107 Z3035 107)⟩,⟨⟨Z389,Z4492,Z389,Z389⟩,⟨Z1307,Z5276,Z1307,Z1307⟩,⟨(R u43 Z2217 43),Z6889,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u62 (R u56 Z3275 56) 62)⟩,⟨⟨(R u109 Z659 109),Z4786,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1494 94),Z5416,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u113 Z2511 113),(R Z7283 u54 54),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,Z4946,Z1022,Z1022⟩,⟨Z1731,Z5602,Z1731,Z1731⟩,⟨(R Z2837 u120 120),(R (R Z7744 u54 54) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4312,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1195,Z5199,Z1195,Z1195⟩,⟨Z2032,Z5815,Z2032,Z2032⟩,Z3078⟩,⟨⟨Z475,Z4564,Z475,Z475⟩,⟨(R u94 Z1340 94),Z5318,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2245 43),(R (R Z6997 u54 54) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3397⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4812,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),Z5442,(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨(R u113 Z2553 113),(R Z7430 u54 54),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,Z4969,Z1070,Z1070⟩,⟨(R u107 Z1828 107),Z5657,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2924 113),(R Z7768 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z331,Z4370,Z331,Z331⟩,⟨(R u56 Z1220 56),Z5223,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u38 Z2062 38),Z6609,(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z519 43),Z4689,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1408 u92 92),Z5342,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2307 45),Z7149,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4835,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,Z5475,Z1585,Z1585⟩,⟨Z2628,(R Z7485 u54 54),Z2628,Z2628⟩,Z3739⟩⟩,⟨⟨⟨Z181,Z4200,Z181,Z181⟩,⟨(R u94 Z1123 94),Z4993,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1880,Z5697,Z1880,Z1880⟩,⟨(R Z2993 u126 126),Z7834,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z351,Z4428,Z351,Z351⟩,⟨(R Z1253 u120 120),Z5248,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2175,Z6794,Z2175,Z2175⟩,Z3237⟩,⟨⟨(R u16 Z577 16),Z4748,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1425,Z5370,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7234 u54 54),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3570⟩,⟨⟨Z968,Z4861,Z968,Z968⟩,⟨Z1607,Z5522,Z1607,Z1607⟩,⟨(R u49 Z2694 49),(R Z7608 u54 54),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z4928,Z999,Z999⟩,⟨(R u16 Z1633 16),Z5569,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2795 56),(R Z7683 u54 54),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4254,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1180,Z5036,Z1180,Z1180⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),Z5760,(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z400 u80 80),Z4516,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1315,Z5284,Z1315,Z1315⟩,⟨(R u43 Z2225 43),Z6914,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u112 Z3296 112)⟩,⟨⟨(R Z665 u78 78),Z4793,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1500 94),Z5421,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u113 Z2515 113),(R Z7289 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u92 92),Z4953,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1772,Z5610,Z1772,Z1772⟩,⟨(R u56 Z2849 56),(R (R Z7750 u54 54) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4324,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1199,Z5207,Z1199,Z1199⟩,⟨(R Z2044 u111 111),Z5861,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3099⟩,⟨⟨Z495,Z4580,Z495,Z495⟩,⟨(R u94 Z1352 94),Z5326,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2252 43),Z7021,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3437⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4816,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1573,Z5448,Z1573,Z1573⟩,⟨(R u113 Z2557 113),Z7443,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3710⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,⟨Z1089,Z4976,Z1089,Z1089⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨Z2946,(R Z7808 u54 54),Z2946,Z2946⟩⟩,⟨⟨Z335,Z4380,Z335,Z335⟩,⟨Z1229,Z5229,Z1229,Z1229⟩,⟨Z2082,(R Z6697 u54 54),Z2082,Z2082⟩,(R Z3153 u126 126)⟩,⟨⟨(R u107 Z545 107),Z4728,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z5349,Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7168 u54 54),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3521⟩,⟨⟨Z906,Z4840,Z906,Z906⟩,⟨Z1589,Z5491,Z1589,Z1589⟩,⟨Z2648,(R Z7523 u92 92),Z2648,Z2648⟩,Z3773⟩⟩,⟨⟨⟨Z186,Z4208,Z186,Z186⟩,⟨(R u94 Z1136 94),Z5001,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1886,Z5711,Z1886,Z1886⟩,⟨(R Z2997 u126 126),(R Z7838 u54 54),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z358 16),Z4448,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1278,Z5255,Z1278,Z1278⟩,⟨(R Z2180 u46 46),Z6824,(R Z2180 u46 46),(R Z2180 u46 46)⟩,(R Z3258 u111 111)⟩,⟨⟨Z606,Z4770,Z606,Z606⟩,⟨Z1429,Z5376,Z1429,Z1429⟩,⟨(R u112 Z2478 112),(R Z7244 u54 54),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3579⟩,⟨⟨Z980,Z4870,Z980,Z980⟩,⟨Z1611,Z5529,Z1611,Z1611⟩,⟨(R u113 Z2712 113),(R Z7629 u54 54),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z4936,Z1003,Z1003⟩,⟨(R u94 Z1655 94),Z5585,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨Z2827,(R (R Z7693 u54 54) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z261 14),Z4270,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1184,Z5046,Z1184,Z1184⟩,⟨Z2006,Z5776,Z2006,Z2006⟩,Z3065⟩,⟨⟨(R Z405 u80 80),Z4532,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,Z5300,Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z6959,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),Z4800,(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨Z1518,Z5428,Z1518,Z1518⟩,⟨(R u113 Z2519 113),Z7399,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u92 92),Z4957,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1780 u102 102),Z5622,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 (R Z2861 u54 54) 56),(R (R Z7759 u54 54) u92 92),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z310,Z4332,Z310,Z310⟩,⟨(R u56 Z1208 56),Z5211,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2049,Z6089,Z2049,Z2049⟩,(R Z3103 u92 92)⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨Z1361,Z5330,Z1361,Z1361⟩,⟨(R u107 Z2272 107),(R Z7032 u54 54),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3455⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4823,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1577,Z5461,Z1577,Z1577⟩,⟨(R u113 Z2602 113),(R Z7451 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,⟨Z1094,Z4981,Z1094,Z1094⟩,⟨Z1863,Z5673,Z1863,Z1863⟩,⟨Z2962,Z7817,Z2962,Z2962⟩⟩,⟨⟨Z342,Z4394,Z342,Z342⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6727 u54 54),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u62 (R (R (R Z3182 u30 30) u46 46) u54 54) 62)⟩,⟨⟨(R u107 Z554 107),Z4737,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1417,Z5356,Z1417,Z1417⟩,⟨(R u109 Z2317 109),(R Z7198 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3531⟩,⟨⟨Z931,Z4848,Z931,Z931⟩,⟨Z1599,Z5507,Z1599,Z1599⟩,⟨Z2670,Z7543,Z2670,Z2670⟩,Z3828⟩⟩,⟨⟨⟨Z191,Z4215,Z191,Z191⟩,⟨Z1144,Z5006,Z1144,Z1144⟩,⟨Z1890,Z5719,Z1890,Z1890⟩,⟨(R u43 Z3005 43),(R Z7845 u54 54),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z367 16),Z4468,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1286,Z5261,Z1286,Z1286⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z615 u92 92),Z4774,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1433,Z5384,Z1433,Z1433⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (R Z7253 u54 54) u92 92),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3596⟩,⟨⟨Z986,Z4886,Z986,Z986⟩,⟨Z1615,Z5535,Z1615,Z1615⟩,⟨(R u113 Z2719 113),(R Z7647 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37607 ok37607)
