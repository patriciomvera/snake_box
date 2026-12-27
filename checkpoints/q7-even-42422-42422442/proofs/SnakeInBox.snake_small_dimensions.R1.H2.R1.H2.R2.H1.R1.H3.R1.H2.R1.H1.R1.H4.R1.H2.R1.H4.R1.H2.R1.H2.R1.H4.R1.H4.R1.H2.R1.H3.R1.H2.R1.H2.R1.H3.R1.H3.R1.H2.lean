import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s25782 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 927833887449874460) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638307647519) (lf 864793391492759610) (lf 34638307647519) (lf 34638307647519)) (node (lf 12986944728738600517712) (lf 9002857875967457067046) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403029131) (lf 107212048367632) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 6641584558137745408030) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 950363987596787772) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491)) (node (node (lf 114909770817679) (lf 123158389571680) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318524526761) (lf 837761897721184296) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 1044923083876270092) (lf 1712209) (lf 1712209)) (lf 16443662549)) (node (node (lf 7969714099905612644488) (lf 927825091356753944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282405033) (lf 7822347324439237607470) (lf 12282405033) (lf 12282405033)) (node (lf 1827015) (lf 8560081965106489327636) (lf 1827015) (lf 1827015)) (lf 3227925))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 11879653543) (lf 954858784151683100) (lf 11879653543) (lf 11879653543)) (node (lf 864796144030826654) (lf 900825487046672448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925315) (lf 9003074050948594499626) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 107212987891742) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 8264952079822667284510) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 6936642379230459625480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906676909)) (node (node (lf 12013723795) (lf 6420223621556246741008) (lf 12013723795) (lf 12013723795)) (node (lf 32439284424723) (lf 954855488435683368) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436416017) (lf 7231916387398939181068) (lf 5436416017) (lf 5436416017)) (lf 2056315)) (node (node (lf 10478164998020038606860) (lf 8264916047727113371672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 33539064487979) (lf 8264979113515059462196) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 846768000148668454) (lf 14564368585) (lf 14564368585)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 1008906378532012060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 869299194305052832) (lf 927851482454802504) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2007269) (lf 7674701321951836094524) (lf 2007269) (lf 2007269))) (node (node (lf 96217938927759) (lf 927848737836482614) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221931) (lf 918821193455861790) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827885064449117683724) (lf 7674638242969750470664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449976937)) (node (node (lf 810731505810817156) (lf 6863008529720864587792) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387141674136125460) (lf 864785694508711980) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 696403) (lf 846764700405825550) (lf 696403) (lf 696403)) (lf 1126034063100707004)) (node (node (lf 88521357598865) (lf 819738703521300504) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221977629) (lf 927840487741177908) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810643) (lf 1071953479075741744) (lf 1810643) (lf 1810643)) (lf 3424565))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 918844280247222300) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 113258154360910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870068535266164902)) (node (node (lf 26939175854089) (lf 105561572532288) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 783718702595293224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 9002947931467330224136) (lf 1695823) (lf 1695823)) (lf 8255348851)) (node (node (lf 12282159251) (lf 8265069165716397735952) (lf 12282159251) (lf 12282159251)) (node (lf 16443154581) (lf 810743598491795502) (lf 16443154581) (lf 16443154581)) (node (lf 778329) (lf 801728704534691860) (lf 778329) (lf 778329)) (lf 3227907)) (node (node (lf 417827) (lf 954846691940007960) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 900819989085880374) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1062977066146562152) (lf 6241820701) (lf 6241820701)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 810742494416699420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106115691405495) (lf 8265060181606887161914) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764448) (lf 6936768498711723900970) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624270987) (lf 1008913529116033048) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 7527028273677414498334) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135164195684672269221896) (lf 6493884492663606050824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819)) (node (node (lf 114910844559497) (lf 7822104113566684741648) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783057) (lf 7527172394363048755240) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523155985) (lf 6494001588452941152268) (lf 44535523155985) (lf 44535523155985)) (lf 16443416757)) (node (node (lf 3959676955) (lf 711652312061558808) (lf 3959676955) (lf 3959676955)) (node (lf 12282306713) (lf 954858786567913518) (lf 12282306713) (lf 12282306713)) (node (lf 9076798002143725928598) (lf 7010564470111323176980) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3424537))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 1450153) (lf 819754091852234780) (lf 1450153) (lf 1450153)) (node (lf 4362592317) (lf 927847084810944576) (lf 4362592317) (lf 4362592317)) (node (lf 7315726437) (lf 7674692308155511570480) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891648401546) (lf 107213658980392) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 7379517371482252951582) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 792721504474628104) (lf 13893214411) (lf 13893214411)) (lf 8523735147)) (node (node (lf 29139004497941) (lf 756683910288834576) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619602099) (lf 7527055302971760164908) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858316945) (lf 9002803818478277361676) (lf 114912858316945) (lf 114912858316945)) (lf 2056379)) (node (node (lf 10551960965571011592206) (lf 783709906502271000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399648939) (lf 864790092555223092) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 846770199171924010) (lf 14564270233) (lf 14564270233)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 900822184887795740) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663171) (lf 109959619477576) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8560172059089269456956) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 927848738104918074) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 954849990474891294) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 7010609499510527197192) (lf 130306155323595) (lf 130306155323595)) (lf 7449944113)) (node (node (lf 954862087250813060) (lf 8264979093723850162192) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170901) (lf 900814491930394668) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 6936741461720796839950) (lf 1728659) (lf 1728659)) (lf 115457101795695841518534718)) (node (node (lf 123705863954577) (lf 8264979098121896673304) (lf 123705863954577) (lf 123705863954577)) (node (lf 11658630518499585654812) (lf 1008905280631341108) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 2056415) (lf 936852087324147772) (lf 2056415) (lf 2056415)) (lf 3408183))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350157) (lf 1008918473160097820) (lf 33538393350157) (lf 33538393350157)) (node (lf 6912811079) (lf 123153759010912) (lf 6912811079) (lf 6912811079)) (lf 7047028777)) (node (node (lf 44531361882121) (lf 109964250038344) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189333009) (lf 7822230227550390878248) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465358) (lf 720657313635139596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515)) (node (node (lf 1253401) (lf 954842294296150032) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 819750798149206062) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680007) (lf 1044923084413141012) (lf 680007) (lf 680007)) (lf 3482023)) (node (node (lf 15369412741) (lf 83571340410904) (lf 15369412741) (lf 15369412741)) (node (lf 69823350956091) (lf 918834387998048310) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843421) (lf 6494019617145101828134) (lf 1843421) (lf 1843421)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 927836086473162780) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 927843786276061242) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 7010609518202224869418) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 107212585287704) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488486540) (lf 774706005379743774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 8707493781512778776584) (lf 128107132035269) (lf 128107132035269)) (lf 9224444023324234301610)) (node (node (lf 7674638256168252850316) (lf 810727101253779472) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7084346957107568115856) (lf 900812292907139112) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53331750412305) (lf 6567806579146423091212) (lf 53331750412305) (lf 53331750412305)) (lf 8523800631)) (node (node (lf 12550627475) (lf 7379454317788934766616) (lf 12550627475) (lf 12550627475)) (node (lf 12953395353) (lf 95665968316462) (lf 12953395353) (lf 12953395353)) (node (lf 8120901717) (lf 8781505944386189901844) (lf 8120901717) (lf 8120901717)) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 1908905) (lf 927840484519739420) (lf 1908905) (lf 1908905)) (node (lf 12953575613) (lf 1008911878103760960) (lf 12953575613) (lf 12953575613)) (node (lf 15906709733) (lf 9002857881465015205936) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204107) (lf 107213927415852) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049810447) (lf 837756400163045406) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921925) (lf 1062937482117349384) (lf 44535388921925) (lf 44535388921925)) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 774698309201002512) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089973376620331187) (lf 810742499382820908) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709085556937) (lf 8560136003903971360780) (lf 123709085556937) (lf 123709085556937)) (lf 16443613405)) (node (node (lf 86441664369572064459407374) (lf 7527082313574408159256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 900818889574252596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007709) (lf 1062942981286101034) (lf 1007709) (lf 1007709)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 1008908577555300380) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 97926681079912863791333380) (lf 954875279242330188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8707908141265799938108) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842263877932630150) (lf 918841539252813888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 86869875294238) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 9002857859474782650376) (lf 121510062301325) (lf 121510062301325)) (lf 7315726385)) (node (node (lf 3691175955) (lf 8265006115321614434320) (lf 3691175955) (lf 3691175955)) (node (lf 134702322573461) (lf 927836089292013612) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 7674692289463813898254) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1040481)) (node (node (lf 123708011454617) (lf 864774699795087384) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559227) (lf 7527109351664846848054) (lf 12953559227) (lf 12953559227)) (node (lf 1663131) (lf 1098981673909780540) (lf 1663131) (lf 1663131)) (lf 3522871))) (node (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532865974057410572) (lf 113258154016796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 15503794375) (lf 936823495659749384) (lf 15503794375) (lf 15503794375)) (lf 128108541542600)) (node (node (lf 10035389090457605750796) (lf 954876383787122766) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288719377) (lf 6863008542915004121128) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 7231790286609372577804) (lf 131405666967751) (lf 131405666967751)) (lf 66528306159701)) (node (node (lf 10330573011789929414664) (lf 711652306021744664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388631) (lf 7600923345159537033262) (lf 12282388631) (lf 12282388631)) (node (lf 103367511432038938879508502) (lf 6494001592850987663380) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3178765)) (node (node (lf 125356406538372) (lf 918821190502694940) (lf 125356406538372) (lf 125356406538372)) (node (lf 35738356146207) (lf 954863184614424630) (lf 35738356146207) (lf 35738356146207)) (node (lf 794719) (lf 7010555472807673069606) (lf 794719) (lf 794719)) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 819750793317302300) (lf 11879653543) (lf 11879653543)) (node (lf 105015911243935) (lf 1008908579166224442) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925351) (lf 8707709972986590625834) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 13087211548) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349391) (lf 6862999530218191224862) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 7674485120582419595272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429720636300764741676)) (node (node (lf 1812111379) (lf 6198817656675055681552) (lf 1812111379) (lf 1812111379)) (node (lf 864788446778294416) (lf 927833890268758056) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223437) (lf 9002776796880513089548) (lf 6510223437) (lf 6510223437)) (lf 8121147509)) (node (node (lf 33537050976269) (lf 756688308335345688) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565197238424) (lf 8264961099116549947444) (lf 105565197238424) (lf 105565197238424)) (node (lf 8120901705) (lf 8560226080294565445652) (lf 8120901705) (lf 8120901705)) (lf 3490077))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289417) (lf 837769590141796380) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691323553) (lf 918844283200045128) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 8781695110963702595632) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863553039) (lf 1008913530995081268) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585039) (lf 900806794946347038) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132458639373) (lf 6936741458422261956616) (lf 51132458639373) (lf 51132458639373)) (lf 131407344877774)) (node (node (lf 117110136283283) (lf 6715425569931664982032) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 819749698637578284) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 8707908114877520871436) (lf 941365585509941392) (lf 941365585509941392)) (lf 137455329968348)) (node (node (lf 8191210140627843104918) (lf 810731504266543128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 918833288083767348) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007691) (lf 855780696961564720) (lf 1007691) (lf 1007691)) (lf 3162419))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944579064422538) (lf 927847081589604380) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 125908377215173) (lf 112158642733132) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 8781713156148537688168) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 105561169854499) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 6862972514117985091624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 8560172030501967134728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 860209)) (node (node (lf 10671562903) (lf 900799098364952592) (lf 10671562903) (lf 10671562903)) (node (lf 2007221) (lf 1008900882584829996) (lf 2007221) (lf 2007221)) (node (lf 8117540287063797563540) (lf 8781587005880947834894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 991297)) (node (node (lf 1008911880453079184) (lf 918817894920978456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953559221) (lf 837769594705231926) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1071961175657136190) (lf 6510321749) (lf 6510321749)) (lf 3506491))) (node (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 12684992683) (lf 123153356161052) (lf 12684992683) (lf 12684992683)) (node (lf 57729259987013) (lf 792714903848091668) (lf 57729259987013) (lf 57729259987013)) (lf 128108407095464)) (node (node (lf 88520417992845) (lf 1008922877850550356) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416572945) (lf 7379535391378320605224) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 792721504743063564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 64328208916533)) (node (node (lf 88520954912905) (lf 837753097467166744) (lf 88520954912905) (lf 88520954912905)) (node (lf 16577388711) (lf 900815591442022446) (lf 16577388711) (lf 16577388711)) (node (lf 2023641) (lf 6936741465019331723284) (lf 2023641) (lf 2023641)) (lf 3440913)) (node (node (lf 88859811084653856798556166) (lf 86869874556956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 100064014827574) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 7231970444888118886438) (lf 1843423) (lf 1843423)) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 1008898681950502940) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 7822320309438543102010) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890896033) (lf 8781505954281794551846) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476770955) (lf 107212048416784) (lf 11476770955) (lf 11476770955)) (node (lf 12685025453) (lf 6862945487022662680606) (lf 12685025453) (lf 12685025453)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 97316510998665) (lf 13087260792) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783085) (lf 837761898123837480) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523156041) (lf 1062937482385784844) (lf 44535523156041) (lf 44535523156041)) (lf 16443662517)) (node (node (lf 1269787) (lf 1008889885857382424) (lf 1269787) (lf 1269787)) (node (lf 12282405017) (lf 927837188803641390) (lf 12282405017) (lf 12282405017)) (node (lf 2023623) (lf 8707655917696434176020) (lf 2023623) (lf 2023623)) (lf 3293461))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 1008901980485435420) (lf 97318121824393) (lf 97318121824393)) (node (lf 860289795624386718) (lf 918839885153534016) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1990851) (lf 6936777509209513541680) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 107212987940894) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 810734802398773278) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 7674512142180183867400) (lf 1663051) (lf 1663051)) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 6862945479326081286160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 1008898683561574440) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223377) (lf 7674638245168773726220) (lf 6510223377) (lf 6510223377)) (lf 8523833403)) (node (node (lf 85837127663780156267462668) (lf 774702706844860440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67624193450035) (lf 837768494790950964) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 1071947981517602854) (lf 14564368537) (lf 14564368537)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 100063611633692) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 565315) (lf 954873080219074632) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 8560145037491505184828) (lf 1876165) (lf 1876165))) (node (node (lf 113810124972175) (lf 1008913531129298998) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 918821193858514974) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 8560081958509419560968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 909421)) (node (node (lf 954846693886673028) (lf 8264961079325340647440) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950764785684) (lf 864785694911365164) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1745107) (lf 855771899660582926) (lf 1745107) (lf 1745107)) (lf 134156258083004)) (node (node (lf 106113677910169) (lf 7379535382582227583000) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221912093) (lf 8265096207105371308084) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810635) (lf 1098975076840013872) (lf 1810635) (lf 1810635)) (lf 3506485))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 109959216431132) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670172895966150788) (lf 1008922872817385556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841)) (node (node (lf 44531361898505) (lf 107215269642304) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 6862999535715749363752) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 8781695088973470040072) (lf 43435743043599) (lf 43435743043599)) (lf 7852679219)) (node (node (lf 10671546503) (lf 927820696129224720) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 810743598894448686) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 846764700808478740) (lf 729159) (lf 729159)) (lf 3252619)) (node (node (lf 12148121769) (lf 954846692342661144) (lf 12148121769) (lf 12148121769)) (node (lf 35738356244535) (lf 900819989488533558) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 1071984265401319528) (lf 6241755165) (lf 6241755165)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999046) (lf 819749693805658140) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115691405487) (lf 918836586618650682) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714698912) (lf 7231916403891613597738) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476885643) (lf 83570937061400) (lf 11476885643) (lf 11476885643)) (node (lf 12684992653) (lf 7600815249972386922526) (lf 12684992653) (lf 12684992653)) (node (lf 99135754527527676485877768) (lf 6936606350433440595976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787)) (node (node (lf 114910844690577) (lf 8264825971336519286800) (lf 114910844690577) (lf 114910844690577)) (node (lf 106114751766697) (lf 7822320299542938452008) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465225) (lf 6936723446222775697420) (lf 5436465225) (lf 5436465225)) (lf 1103514964915290292)) (node (node (lf 10671579283) (lf 711652312464211992) (lf 10671579283) (lf 10671579283)) (node (lf 12953493673) (lf 954858786970566702) (lf 12953493673) (lf 12953493673)) (node (lf 1777753) (lf 7010609506107596963860) (lf 1777753) (lf 1777753)) (lf 3473689))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 11879653513) (lf 864790088797028380) (lf 11879653513) (lf 11879653513)) (node (lf 4362592305) (lf 954868682172563520) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 8560136023695180660784) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 918828887084204067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810471) (lf 819742001653530654) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772278987) (lf 846764700003172360) (lf 15772278987) (lf 15772278987)) (lf 8523735119)) (node (node (lf 46731190542357) (lf 756683910691487760) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945179827) (lf 7379508371979579588652) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573321) (lf 7010609501709550452748) (lf 123709085573321) (lf 123709085573321)) (lf 16846315707)) (node (node (lf 10551960982613777399830) (lf 6715425574329711493144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399583387) (lf 864790092957876276) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627771322520) (lf 855777398426681386) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 918836583665713180) (lf 102815948431499) (lf 102815948431499)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8560226102284798001212) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198828687) (lf 1008913531397734458) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 954849990877544478) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 7231970428395444469768) (lf 114912724082829) (lf 114912724082829)) (lf 909393)) (node (node (lf 1237015) (lf 837748703581650960) (lf 1237015) (lf 1237015)) (node (lf 16443154611) (lf 7600977387255553949740) (lf 16443154611) (lf 16443154611)) (node (lf 1744981) (lf 6936768483318561112078) (lf 1744981) (lf 1744981)) (lf 1040505)) (node (node (lf 123708011454623) (lf 837753101628162072) (lf 123708011454623) (lf 123708011454623)) (node (lf 11658617006051033448476) (lf 1008905281033994292) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1826971) (lf 1044938478381236284) (lf 1826971) (lf 1826971)) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477755949) (lf 112158239719452) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528711) (lf 630578720192692232) (lf 4899528711) (lf 4899528711)) (lf 66527500509225)) (node (node (lf 44533509398541) (lf 1008918479804039244) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719401) (lf 8264952085320225423400) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 6272559594774731063308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315699)) (node (node (lf 1261021641035644936) (lf 1008885489422041104) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503480342) (lf 8264979110216524578862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974919) (lf 1062937482922655764) (lf 974919) (lf 974919)) (lf 3514795)) (node (node (lf 98967590600836) (lf 819741997224149020) (lf 98967590600836) (lf 98967590600836)) (node (lf 35738356211759) (lf 927841586850152502) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 6936741474914936373286) (lf 14832804045) (lf 14832804045)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 954857684640038940) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691307167) (lf 8265096210403906191418) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925349) (lf 7231970447087142141994) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559941) (lf 113262784528412) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 774706005782396958) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 8781280757807751200776) (lf 114912455598217) (lf 114912455598217)) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 1008885487810871312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 864788446912544936) (lf 8265060171711282511912) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436465169) (lf 6936741460621285212172) (lf 5436465169) (lf 5436465169)) (lf 16577880247)) (node (node (lf 12550627467) (lf 7527028270378879615000) (lf 12550627467) (lf 12550627467)) (node (lf 105565331554456) (lf 7379517383576880857140) (lf 105565331554456) (lf 105565331554456)) (node (lf 5973385241) (lf 9002866873271107174420) (lf 5973385241) (lf 5973385241)) (lf 3391773))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 15637749897) (lf 1008905279020367900) (lf 15637749897) (lf 15637749897)) (node (lf 106115691421873) (lf 105561572966464) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443580645) (lf 8560172052492199690288) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204103) (lf 1008913530592428078) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637770711055) (lf 837756400565698590) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 1071944681372106760) (lf 59928551710789) (lf 59928551710789)) (lf 69826438094895)) (node (node (lf 83418980840614172431630340) (lf 8264925050528321617936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1089971177462849682) (lf 7379517379178834346028) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724066449) (lf 8707709956493916209164) (lf 114912724066449) (lf 114912724066449)) (lf 16443613373)) (node (node (lf 88521357615247) (lf 7600869289869380583448) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150619963546) (lf 900818889976905780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761883) (lf 1071950180540858410) (lf 761883) (lf 761883)) (lf 3195179))) (node (node (node (lf 40133315338245) (lf 3178869) (lf 40133315338245) (lf 40133315338245)) (node (lf 1053944579064430763) (lf 102262634922012) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 97926681115941660810297348) (lf 954875279644983372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8781695117560772362300) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842271574581174410) (lf 927848738507571264) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458746023) (lf 7527046293573482151976) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 7674701293364533772296) (lf 130306155323533) (lf 130306155323533)) (lf 893009)) (node (node (lf 3691241495) (lf 864770301345923088) (lf 3691241495) (lf 3691241495)) (node (lf 1548469) (lf 927836089694666796) (lf 1548469) (lf 1548469)) (node (lf 102762974726248130400632852) (lf 8560136005003482988558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1040449)) (node (node (lf 123708011454609) (lf 7822320290746845429784) (lf 123708011454609) (lf 123708011454609)) (node (lf 103916399665325) (lf 7600896327959819272246) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056347) (lf 882809991307231294) (lf 2056347) (lf 2056347)) (lf 3359035))) (node (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686315) (lf 1008922871206674460) (lf 11879686315) (lf 11879686315)) (node (lf 15503843527) (lf 1044909887320645640) (lf 15503843527) (lf 15503843527)) (lf 128108541542568)) (node (node (lf 10035389090457605750792) (lf 1008919579315667022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288703017) (lf 819747499211669544) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 8707529812508821061644) (lf 131405666967695) (lf 131405666967695)) (lf 64329148440629)) (node (node (lf 1261056275853262856) (lf 774702701744455704) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16577388723) (lf 864786794020339758) (lf 16577388723) (lf 16577388723)) (node (lf 1777875) (lf 6936723450620822208532) (lf 1777875) (lf 1777875)) (lf 3244301)) (node (node (lf 125356406571140) (lf 954849988058529820) (lf 125356406571140) (lf 125356406571140)) (node (lf 69823350956063) (lf 954863185017077814) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 8560081975002093977638) (lf 778319) (lf 778319)) (lf 3260741)))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 1384615) (lf 837765192095219740) (lf 1384615) (lf 1384615)) (node (lf 105015642808479) (lf 1008908579568877626) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990887) (lf 8781496949281563050026) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 13087260700) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060971) (lf 7379508364282998194206) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 8781289765007005958152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726093)) (node (node (lf 3422724115) (lf 6641539514444890226704) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 927833890671411240) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 6567833600744187363340) (lf 53331750395921) (lf 53331750395921)) (lf 8121147497)) (node (node (lf 10478020865789331144716) (lf 756688308737998872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1531963) (lf 819754096281436212) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 8781695095570539806740) (lf 5973286937) (lf 5973286937)) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 900819985864507420) (lf 15637749897) (lf 15637749897)) (node (lf 12953559217) (lf 918844283602698312) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 8781713125362212110384) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 98964099989539) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 900806795349000222) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 7674611221371986198536) (lf 59928551661581) (lf 59928551661581)) (lf 131407344877742)) (node (node (lf 117108257235077) (lf 8264952072126085890064) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524299827) (lf 837764096744439852) (lf 64325524299827) (lf 64325524299827)) (node (lf 1008921229322190992) (lf 720657313769357326) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 137455329968316)) (node (node (lf 8191210140627843104910) (lf 6863008534118911098904) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026781) (lf 918833288486420532) (lf 35738222026781) (lf 35738222026781)) (node (lf 614427) (lf 882802294725836848) (lf 614427) (lf 614427)) (lf 3227955))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 1008911876090232860) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 954876378753957966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015)) (node (node (lf 9346855575561) (lf 105561169879104) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 7379481348182792060968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 8560226073697495678984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 663601)) (node (node (lf 10268893319) (lf 900799098767605776) (lf 10268893319) (lf 10268893319)) (node (lf 16443154581) (lf 1008900882987483180) (lf 16443154581) (lf 16443154581)) (node (lf 9003002018649834406036) (lf 8781695092272004923406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8120967233)) (node (node (lf 1008911880453030032) (lf 918817895323631640) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1044942876427747396) (lf 6510321741) (lf 6510321741)) (lf 3522875))) (node (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 11611234445) (lf 123153758814236) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 127554087092307) (lf 40136939708425) (lf 40136939708425)) (lf 7449976939)) (node (node (lf 114908697059469) (lf 116561319755860) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477609) (lf 7527109343968265453608) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 846764700271607820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 112434528969722038816768052)) (node (node (lf 10805780629) (lf 864774695634042904) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841255) (lf 8265060175009817395246) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 8707628896098669903892) (lf 1777815) (lf 1777815)) (lf 3457297)) (node (node (lf 88859811120682653817520134) (lf 783718697226534940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576082975) (lf 7379562422871689527354) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827023) (lf 7674692302657953431590) (lf 1827023) (lf 1827023)) (lf 3424585))))) (node (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 92367030124572) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216672799) (lf 900822188109135930) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764496) (lf 8781695105466144456742) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 878307490654584856) (lf 13624254603) (lf 13624254603)) (node (lf 11879686285) (lf 7084306415907579953182) (lf 11879686285) (lf 11879686285)) (node (lf 57729796874249) (lf 720652915320127496) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 114909770817677) (lf 6198790635077291409424) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318524526737) (lf 7379562412976084877352) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412365) (lf 1071944681640542220) (lf 53331750412365) (lf 53331750412365)) (lf 16443547861)) (node (node (lf 2080612379) (lf 83570937004056) (lf 2080612379) (lf 2080612379)) (node (lf 12953510057) (lf 927837189206294574) (lf 12953510057) (lf 12953510057)) (node (lf 1630359) (lf 8781442893991406600212) (lf 1630359) (lf 1630359)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 95665565057052) (lf 11342766217) (lf 11342766217)) (node (lf 1581121) (lf 918839885556187200) (lf 1581121) (lf 1581121)) (node (lf 1089999768121016514) (lf 7010609521500759752752) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 774698310208405636) (lf 927848736896958504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060943) (lf 810734802801426462) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231115) (lf 8559955857719852957704) (lf 5302231115) (lf 5302231115)) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 7379454313390888255504) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 1008898683964227624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858317001) (lf 8560081960708442816524) (lf 114912858317001) (lf 114912858317001)) (lf 2056435)) (node (node (lf 10478164998020038557708) (lf 774702707247513624) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124558541550665754) (lf 837768495193604148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 792727003643379754) (lf 15101272265) (lf 15101272265)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 100064014286876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 954873080621727816) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 8707718990081450033212) (lf 1892455) (lf 1892455))) (node (node (lf 113811198713999) (lf 107214598504502) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 927828392710619166) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 6936777487219280986120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449976881)) (node (node (lf 954862087250813074) (lf 819734305072136208) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1387172460931489812) (lf 7822320301741961707564) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1728707) (lf 1071944681774759950) (lf 1728707) (lf 1728707)) (lf 8523800639)) (node (node (lf 123705863954585) (lf 7527109335172172431384) (lf 123705863954585) (lf 123705863954585)) (node (lf 33538661785629) (lf 954862085102796852) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056413) (lf 846774597218435122) (lf 2056413) (lf 2056413)) (lf 3522869))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723179) (lf 109959619084316) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630279) (lf 1008922873220038740) (lf 1630279) (lf 1630279)) (lf 8121032777)) (node (node (lf 44533509398543) (lf 927851487487967304) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365801) (lf 7379508369780556333096) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465414) (lf 720654015100207116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577896691)) (node (node (lf 12282224791) (lf 927820696531877904) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 8264961095818015064110) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974937) (lf 855771900063236116) (lf 974937) (lf 974937)) (lf 3293443)) (node (node (lf 11611218053) (lf 1008889887468552216) (lf 11611218053) (lf 11611218053)) (node (lf 35738356244527) (lf 8265060179407863906358) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 1071986464424575084) (lf 15101305045) (lf 15101305045)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 900814488306286620) (lf 1384489) (lf 1384489)) (node (lf 106115691405471) (lf 918836587021303866) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976446263456) (lf 8707655929791062081578) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624500363) (lf 83570937323544) (lf 13624500363) (lf 13624500363)) (node (lf 15906349229) (lf 756691606870229022) (lf 15906349229) (lf 15906349229)) (node (lf 99135754527527676485861384) (lf 7674476113383164837896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155)) (node (node (lf 6493974569610265067656) (lf 684626316250775568) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751766673) (lf 8265042157312772997160) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523123217) (lf 8560036924712169029644) (lf 44535523123217) (lf 44535523123217)) (lf 8523817079)) (node (node (lf 10671579275) (lf 6420223625954293252120) (lf 10671579275) (lf 10671579275)) (node (lf 12953493657) (lf 1008901982096457774) (lf 12953493657) (lf 12953493657)) (node (lf 6510288981) (lf 8560136008302017871892) (lf 6510288981) (lf 6510288981)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 15637815465) (lf 900818886352863260) (lf 15637815465) (lf 15637815465)) (node (lf 4362575921) (lf 954868682575216704) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 8707709976285125509168) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401540) (lf 918828887084392492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770743823) (lf 819742002056183838) (lf 34637770743823) (lf 34637770743823)) (node (lf 8634004080183119200394) (lf 855771899257929736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523735087)) (node (node (lf 46732801155093) (lf 7527046280379342618640) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213631667) (lf 7527082324569524437036) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 7231970430594467725324) (lf 114912858284177) (lf 114912858284177)) (lf 16846332141)) (node (node (lf 10551960982613777399822) (lf 6862999526919656341528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 7527172400960118521908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778333) (lf 882798996190953514) (lf 778333) (lf 778333)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 927843783054671900) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 927853681478058060) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 8707800054874742849596) (lf 6912794663) (lf 6912794663))) (node (node (lf 6420178585566483398790) (lf 107214866939962) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 1008893186003435550) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 7674692286165279014920) (lf 130306155323589) (lf 130306155323589)) (lf 909361)) (node (node (lf 2080579607) (lf 837748703984304144) (lf 2080579607) (lf 2080579607)) (node (lf 12148170901) (lf 918828890037256236) (lf 12148170901) (lf 12148170901)) (node (lf 64327135043605) (lf 7010555459613533536270) (lf 64327135043605) (lf 64327135043605)) (lf 8523817057)) (node (node (lf 106113677861009) (lf 837753102030815256) (lf 106113677861009) (lf 106113677861009)) (node (lf 11658630518499183001628) (lf 98964503199796) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1728667) (lf 1062952876890751036) (lf 1728667) (lf 1728667)) (lf 3473719))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 112158642372636) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 950340894362599432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608430249)) (node (node (lf 44533509398537) (lf 112163273244748) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622097) (lf 810740299956912168) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405666967755) (lf 6493920523659648335884) (lf 131405666967755) (lf 131405666967755)) (lf 9224480056519836713138)) (node (node (lf 10330573011789929414664) (lf 1008885489824694288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292339) (lf 837765196256067630) (lf 12819292339) (lf 12819292339)) (node (lf 581655) (lf 1071944682177413140) (lf 581655) (lf 581655)) (lf 3547567)) (node (node (lf 125356406571176) (lf 864777994168942620) (lf 125356406571176) (lf 125356406571176)) (node (lf 35738356211743) (lf 927841587252805686) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 8560054953404329705510) (lf 1810645) (lf 1810645)) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 94566053412892) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309487) (lf 954865383637680186) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990885) (lf 7674692304856976687146) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 123158389325852) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349415) (lf 783713205037154334) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668971721) (lf 720654014831771656) (lf 128107668971721) (lf 128107668971721)) (lf 7315742797)) (node (node (lf 7674638256168252833928) (lf 79172890492944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 797232803100295312) (lf 918826691014000680) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436448841) (lf 7231889365801174908940) (lf 5436448841) (lf 5436448841)) (lf 16577781943)) (node (node (lf 837756402512576650) (lf 7822176175558769311768) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100067639099544) (lf 7527091336166825705524) (lf 100067639099544) (lf 100067639099544)) (node (lf 8120967257) (lf 7674728321559367811092) (lf 8120967257) (lf 8120967257)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 98964099989532) (lf 11879653513) (lf 11879653513)) (node (lf 12953575601) (lf 7600977402648716738632) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 8707746005082144538672) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 107214061633582) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585063) (lf 864777997927317534) (lf 61027123585063) (lf 61027123585063)) (node (lf 42336231399437) (lf 6936723444023752441864) (lf 42336231399437) (lf 42336231399437)) (lf 131407411798191)) (node (node (lf 83418980840616371454885892) (lf 783705508053106704) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1089973376486105234) (lf 7527091331768779194412) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 123709085556881) (lf 8781496932788888633356) (lf 123709085556881) (lf 123709085556881)) (lf 16443482301)) (node (node (lf 105014166282383) (lf 8264952076524132401176) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 7822338320538517733428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 680011) (lf 1098971778305130538) (lf 680011) (lf 680011)) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3228021) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981860438154) (lf 102263037575196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 97926681115943859833552900) (lf 1008918474770874444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 9003056046445689634876) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842271574581174406) (lf 954870336271843392) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 774711502937882664) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 8560145008904202862600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 892977)) (node (node (lf 3691175943) (lf 864770301748576272) (lf 3691175943) (lf 3691175943)) (node (lf 12685058197) (lf 954857687056285740) (lf 12685058197) (lf 12685058197)) (node (lf 102762974708232082422267924) (lf 8781496933888400261134) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523620417)) (node (node (lf 864779649745617040) (lf 900803496411463704) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12685107381) (lf 8264979114614571089974) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956932425629850) (lf 1044939577892864062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391803))) (node (node (node (lf 7379454317793767399556) (lf 3408255) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 116556286296092) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893165191) (lf 950362884998135822) (lf 13893165191) (lf 13893165191)) (lf 1049465172316979368)) (node (node (lf 10035389090457605734408) (lf 113262784872526) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 819747499614322728) (lf 35737416605713) (lf 35737416605713)) (node (lf 113813078204559) (lf 9002677717688710758412) (lf 113813078204559) (lf 113813078204559)) (lf 66528306045013)) (node (node (lf 1261056275853246472) (lf 810731499300290584) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819292327) (lf 864786794422992942) (lf 12819292327) (lf 12819292327)) (node (lf 1827033) (lf 8560036929110215540756) (lf 1827033) (lf 1827033)) (lf 3375377)) (node (node (lf 30239724216359) (lf 1008893184392282140) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 1008906380142968886) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 6936777503711955402790) (lf 1040479) (lf 1040479)) (lf 3162439)))) (node (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 900815587817930780) (lf 11342766217) (lf 11342766217)) (node (lf 864796144299327662) (lf 102263038083130) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892547) (lf 9002857878166480322602) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136196747268) (lf 810734797835231262) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34637904994343) (lf 7527082316872943042590) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 720657313366704136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726061)) (node (node (lf 10403094675) (lf 711647914015047696) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 8265096200508301541416) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 6936768482219049484300) (lf 5436448785) (lf 5436448785)) (lf 8121131113)) (node (node (lf 10478164980977407000588) (lf 6715389545532692463640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638710399027) (lf 819754096684089396) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 765703206855852070) (lf 8120901657) (lf 8120901657)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 918834384642424860) (lf 1400875) (lf 1400875)) (node (lf 12953559201) (lf 7822347338732888768584) (lf 12953559201) (lf 12953559201)) (node (lf 1941733) (lf 7010609522600271380530) (lf 1941733) (lf 1941733))) (node (node (lf 87420906365067) (lf 98964100112436) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155307) (lf 7600977379558972555294) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947140) (lf 6936768480020026228744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131407344681134)) (node (node (lf 117110136316053) (lf 810727105817378832) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412501) (lf 837764097147093036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322158224) (lf 747685508603494414) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 137455329837244)) (node (node (lf 8191210140627843072142) (lf 8264961083723387158552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504349) (lf 8265069185507607035956) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608356753915930) (lf 1044931881311469616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 105561169854492) (lf 33538393350187) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 954876379156611150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781927)) (node (node (lf 26939175854093) (lf 107215269593152) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 7822203205952626606120) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 8707800026287440527368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577299093589848621104)) (node (node (lf 12282175639) (lf 918813496874467344) (lf 12282175639) (lf 12282175639)) (node (lf 12685058197) (lf 94566456688684) (lf 12685058197) (lf 12685058197)) (node (lf 9002984002601856041108) (lf 765699907515662356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 794689)) (node (node (lf 319523) (lf 927825094175735832) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 864791192066850870) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1062957274937262148) (lf 6510321693) (lf 6510321693)) (lf 3178813))) (node (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 15906218155) (lf 8456699932) (lf 15906218155) (lf 15906218155)) (node (lf 44535120453641) (lf 130852622024787) (lf 44535120453641) (lf 44535120453641)) (lf 7315742763)) (node (node (lf 88520417992841) (lf 116561319805012) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288670225) (lf 7600896320263237877800) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 855771899526365196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13724904574675183108148)) (node (node (lf 10268876937) (lf 900803493189877784) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 918829989548884014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 6936768486617095995412) (lf 1728711) (lf 1728711)) (lf 3522833)) (node (node (lf 88859811120685952352403462) (lf 900812289282998300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705583) (lf 7600923351756606799930) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826975) (lf 8560136018197622521894) (lf 1826975) (lf 1826975)) (lf 3457353))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 92367432777756) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 69823216607263) (lf 900822188511789114) (lf 69823216607263) (lf 69823216607263)) (node (lf 8302034753247350751392) (lf 6567833617236861780010) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476787339) (lf 927848735823216664) (lf 11476787339) (lf 11476787339)) (node (lf 15906250925) (lf 7379454321087469649950) (lf 15906250925) (lf 15906250925)) (node (lf 99135754527527676485877828) (lf 6124949611188743929864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987)) (node (node (lf 114910844559501) (lf 6641512492847125954576) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751783081) (lf 864783495888109608) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465229) (lf 1098966279404814348) (lf 5436465229) (lf 5436465229)) (lf 16443547829)) (node (node (lf 3959660571) (lf 83571339657240) (lf 3959660571) (lf 3959660571)) (node (lf 12953510041) (lf 8265096203806836424750) (lf 12953510041) (lf 12953510041)) (node (lf 2023575) (lf 9002803822876323872788) (lf 2023575) (lf 2023575)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 95665967710236) (lf 15637749927) (lf 15637749927)) (node (lf 35738356260913) (lf 927847084408291392) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 7231970450385677025328) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 1008913530189774888) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743847) (lf 6863008537417445982238) (lf 34637770743847) (lf 34637770743847)) (node (lf 5167996939) (lf 765699906710355976) (lf 5167996939) (lf 5167996939)) (lf 1957999)) (node (node (lf 46731190509587) (lf 7822176171160722800656) (lf 46731190509587) (lf 46731190509587)) (node (lf 92487031319405306755432466) (lf 92367433433128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573325) (lf 8707655913298387664908) (lf 123709085573325) (lf 123709085573325)) (lf 2056427)) (node (node (lf 1302559) (lf 783709906099617816) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 8265006135112823734324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 801734202898137130) (lf 15101272217) (lf 15101272217)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 864793387331960860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 1008916275747618888) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 8781505966376422457404) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 878307492936286266) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 8265096195010743402526) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 7674647250169005228040) (lf 114912724082885) (lf 114912724082885)) (lf 909417)) (node (node (lf 954862087049461892) (lf 819734305474789392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482931) (lf 900814491527741484) (lf 1482931) (lf 1482931)) (node (lf 1990867) (lf 6936723447322287325198) (lf 1990867) (lf 1990867)) (lf 8523735103)) (node (node (lf 106113677910161) (lf 7822257240352062128152) (lf 106113677910161) (lf 106113677910161)) (node (lf 95507501207548606221221916) (lf 954862085505450036) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1810587) (lf 882808891795603516) (lf 1810587) (lf 1810587)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 954875276826345500) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198343) (lf 116556689244244) (lf 5302198343) (lf 5302198343)) (lf 8121032745)) (node (node (lf 26939175837705) (lf 109964249989192) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 7527082322370501181480) (lf 35737416622125) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 6936615359831718608908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846332147)) (node (node (lf 12282159239) (lf 954842293893496848) (lf 12282159239) (lf 12282159239)) (node (lf 11437512784544503578646) (lf 819750797746552878) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729111) (lf 936836693356052500) (lf 729111) (lf 729111)) (lf 3318163)) (node (node (lf 12148121733) (lf 1008889887871205400) (lf 12148121733) (lf 12148121733)) (node (lf 35738356244511) (lf 918834387595395126) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 1099008062188847212) (lf 15101305037) (lf 15101305037)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 918828887084204060) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372719) (lf 927843785873408058) (lf 106115691372719) (lf 106115691372719)) (node (lf 106994141370981130044981282) (lf 9002803834970951778346) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 107212585238552) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 756691607272882206) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035271) (lf 8559919828922833928200) (lf 128107132035271) (lf 128107132035271)) (lf 15772246187)) (node (node (lf 7674638247921714299016) (lf 684626316653428752) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751733905) (lf 900812292504485928) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223439) (lf 6494019602851450667020) (lf 6510223439) (lf 6510223439)) (lf 8121147447)) (node (node (lf 12550660251) (lf 6862945483724127797272) (lf 12550660251) (lf 12550660251)) (node (lf 12148088985) (lf 1008901982499110958) (lf 12148088985) (lf 12148088985)) (node (lf 5973385289) (lf 8781496937186935144468) (lf 5973385289) (lf 5973385289)) (lf 3522841))) (node (node (node (lf 1155205) (lf 3391835) (lf 1155205) (lf 1155205)) (node (lf 1384585) (lf 918833285130780700) (lf 1384585) (lf 1384585)) (node (lf 1441187619047702576) (lf 1008911877701107776) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 8781496952580097933360) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 7822257243650597011486) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679437) (lf 1044923083607834632) (lf 1679437) (lf 1679437)) (lf 7449731119)) (node (node (lf 46731190509573) (lf 774698308798349328) (lf 46731190509573) (lf 46731190509573)) (node (lf 837769598330101906) (lf 810742498980167724) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 123709085573265) (lf 7674692288364302270476) (lf 123709085573265) (lf 123709085573265)) (lf 16846266557)) (node (node (lf 10551960982613777367054) (lf 7379508360984463310872) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 7822320306140008218676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761931) (lf 1044928582776586282) (lf 761931) (lf 761931)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 954865381221548060) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734143692805) (lf 8265096220299510841420) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 8781587031169715273788) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 107214866989114) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904783) (lf 1008893186406088734) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 8560136001704948105224) (lf 114912724033677) (lf 114912724033677)) (lf 893033)) (node (node (lf 3691192343) (lf 7527136352371890192400) (lf 3691192343) (lf 3691192343)) (node (lf 16443154611) (lf 918828890439909420) (lf 16443154611) (lf 16443154611)) (node (lf 102762974726248130400632900) (lf 7010609502809062080526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523817025)) (node (node (lf 123705863905425) (lf 864774699392434200) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557187757) (lf 7379535399074901999670) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056395) (lf 1071960076145508412) (lf 2056395) (lf 2056395)) (lf 3506487))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723149) (lf 113257751363612) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181639) (lf 936823494854443016) (lf 13893181639) (lf 13893181639)) (lf 128108474212521)) (node (node (lf 10035389073414974177288) (lf 112163273293900) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362477615) (lf 810740300359565352) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300559) (lf 6936642381429482881036) (lf 114912858300559) (lf 114912858300559)) (lf 2007157)) (node (node (lf 1261056275853262868) (lf 79173293899792) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12282388647) (lf 837765196658720814) (lf 12282388647) (lf 12282388647)) (node (lf 974871) (lf 1098966279941685268) (lf 974871) (lf 974871)) (lf 3178761)) (node (node (lf 125355869667460) (lf 900806791724777500) (lf 125355869667460) (lf 125355869667460)) (node (lf 69823350956087) (lf 8265096208204882935862) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 6936768496512700645414) (lf 1810637) (lf 1810637)) (lf 3195205)))) (node (node (node (node (lf 873778601320824964) (lf 3391829) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1333122667527872550) (lf 94566456066076) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 105015911309471) (lf 954865384040333370) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 8560136020396645777450) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 8053612572) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994347) (lf 6715425577628246376478) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 6936615357632695353352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315497005)) (node (node (lf 1543675923) (lf 79173293146128) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912512144) (lf 918826691416653864) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 44535388905489) (lf 8707628891700623392780) (lf 44535388905489) (lf 44535388905489)) (lf 135805928259766)) (node (node (lf 15944730714125) (lf 8264898033328603856920) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565331456152) (lf 7600878312461798129716) (lf 105565331456152) (lf 105565331456152)) (node (lf 6510288921) (lf 8560172037099036901396) (lf 6510288921) (lf 6510288921)) (lf 3473693))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 98964502642716) (lf 15637815465) (lf 15637815465)) (node (lf 12953575585) (lf 8265060189303468556360) (lf 12953575585) (lf 12953575585)) (node (lf 1908965) (lf 8707908134668730171440) (lf 1908965) (lf 1908965))) (node (node (lf 43432789811215) (lf 927848737702264884) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 864777998329970718) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 7674593206973476683784) (lf 44535388872717) (lf 44535388872717)) (lf 131407143362735)) (node (node (lf 83418980840616371656237060) (lf 783705508455759888) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 819749698234925100) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 9002857861673805905932) (lf 123709085524113) (lf 123709085524113)) (lf 15906611389)) (node (node (lf 8191075032088930599054) (lf 810731503863889944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 679963) (lf 846773497706807344) (lf 679963) (lf 679963)) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 900825483422728220) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 117111747322053) (lf 1008918475173527628) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 8781713131959281877052) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574514024582) (lf 1008913531800387648) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 774711503340535848) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 860241)) (node (node (lf 10268893331) (lf 7822320286348798918672) (lf 10268893331) (lf 10268893331)) (node (lf 1482901) (lf 954857687458938924) (lf 1482901) (lf 1482901)) (node (lf 9003002018649834406084) (lf 8781532962685419290638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991329)) (node (node (lf 1008894837821472912) (lf 900803496814116888) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685107373) (lf 837769594302578742) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1062953976402378814) (lf 1810525) (lf 1810525)) (lf 3440955))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 116556688949276) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 87970863013908) (lf 1646665) (lf 1646665)) (lf 128108541313192)) (node (node (lf 79724190736521) (lf 113262784921678) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288702993) (lf 7084387486198430908456) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 765699906978791436) (lf 131405532717199) (lf 131405532717199)) (lf 66528305913909)) (node (node (lf 10268893333) (lf 819738698689249304) (lf 10268893333) (lf 10268893333)) (node (lf 12282290327) (lf 900815591039369262) (lf 12282290327) (lf 12282290327)) (node (lf 1777863) (lf 6494019607249497178132) (lf 1777863) (lf 1777863)) (lf 3408145)) (node (node (lf 88859811120685952419553314) (lf 86869471903772) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148511) (lf 1008906380545622070) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 7010609516003201613862) (lf 778271) (lf 778271)) (lf 3375433)))) (node (node (node (node (lf 1409392645) (lf 3539285) (lf 1409392645) (lf 1409392645)) (node (lf 15637749927) (lf 918829986595848220) (lf 15637749927) (lf 15637749927)) (node (lf 864796144299327646) (lf 900825486644019264) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 8707746001783609655338) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 927848736225869854) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 7600869293167915466782) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 6493920521460625080328) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906676941)) (node (node (lf 12013707411) (lf 711647914417700880) (lf 12013707411) (lf 12013707411)) (node (lf 32439150206995) (lf 954855488033030184) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510223433) (lf 7010555458514021908492) (lf 6510223433) (lf 6510223433)) (lf 13872496543863466164312)) (node (node (lf 10478164998020038606868) (lf 7379472332187444281368) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638710399019) (lf 7084387492795500675124) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 792724804620124198) (lf 15101272277) (lf 15101272277)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 954863182198259740) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953460897) (lf 8265069196502723313736) (lf 12953460897) (lf 12953460897)) (node (lf 16443547845) (lf 8560136024794692288562) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 107214464286772) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510351) (lf 8265060166213724373022) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 7010555456314998652936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 131407076245678)) (node (node (lf 117110136283269) (lf 810727106220032016) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299797) (lf 7527136367765052981292) (lf 64325524299797) (lf 64325524299797)) (node (lf 1008921229187940496) (lf 792721504877281294) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 137454792966332)) (node (node (lf 8191210140077751713934) (lf 819738703118647320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064438813) (lf 927840487338524724) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827037) (lf 1062946279820984368) (lf 1827037) (lf 1827037)) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 105561572507676) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 1008919574282502222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959)) (node (node (lf 44531361898509) (lf 105561572507683) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 783718702192640040) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 8781587002582412951560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1990771)) (node (node (lf 10671546515) (lf 918813497277120528) (lf 10671546515) (lf 10671546515)) (node (lf 16443220149) (lf 8264952088618760306734) (lf 16443220149) (lf 16443220149)) (node (lf 9003002017000365523092) (lf 792721505279934484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 352291) (lf 8265096191712208519192) (lf 352291) (lf 352291)) (node (lf 864795044787683500) (lf 864791192469504054) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6241820749) (lf 1071964474192019524) (lf 6241820749) (lf 6241820749)) (lf 3244349))) (node (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 6420223629252828135454) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729259986953) (lf 950362886608748582) (lf 57729259986953) (lf 57729259986953)) (lf 7449960523)) (node (node (lf 97317584773263) (lf 123158389522528) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362477585) (lf 8264979106917989695528) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092016033906830) (lf 882793497290637324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724918087123332661300)) (node (node (lf 14563942553) (lf 918817891967795224) (lf 14563942553) (lf 14563942553)) (node (lf 12953510069) (lf 918829989951537198) (lf 12953510069) (lf 12953510069)) (node (lf 1728663) (lf 7674638249566820237332) (lf 1728663) (lf 1728663)) (lf 3178773)) (node (node (lf 100617059377319) (lf 918826688060915740) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 864793391090106426) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 8781496947082539794470) (lf 1843297) (lf 1843297)) (lf 3539273))))))
set_option maxRecDepth 524288 in
private def p25782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33321d4c33703ee0e740f8803319460d3419f8ccd051a137a1cec63d07390e7e7598cda869b07dc19b81ed0c7a189a0fbc1f7041a19ec120839b066e007c660821b046232dc66d8649069a19040f98007003200bc01b803303fa323466b8ca3198e110c3158339199a0e7c65d8e9f04be13621cfc67b04820e6c19b864103e600bc6468037000a007c66082570d0a337413683a8869b08c466d81f719c20f1c663834d199a0cfc1cf43c78462336c0fb833d073f328c19b803307910d360fb867b04820e6c19b8eb1066e07dc33d824107360e141ef41f78cf6090400f8cc1078e32ec0fb8cc70462336c1a68ccd051a3aca1a6c39b066e0e7c669836d06620cbc374811f19c20cfc65141f7878e32ec12d867b04820c741d08ccd05160a346468cdd00f219f465d820d003e086c1188cb71d3e336c32481f7069a091234cc86b0f5119ee0ee8cb70436077c65d833709be0dee31e827d03d9090619b801f1982090c120825b03da07ac31e802f19ba09b46464241866e090c00f8cc109be18f40f681f1051a0a3c13e8007006633346468cbb19460cfc19c819919c2331c374833306f607a43d8875f0fba09021ceccdd003e0e746604647806e190c0f8462799ba0cdc00f8cc103da0e7631b839c89bf007c66e86d51981136675b84bb0e6633721d4ccd7191a337404e84bb07510f2600f88ad198107a612d801f03d233021bdccbb19823a7c14b837b19a50f1e13e8cdd003e3304118839d8da2336a121c23119b6007c36c8cc0848310b41e441e983d2090c646867d051e33720f4c07904be090200fc01f03d10d363d5886d0f65091e0cc807904c60f1c12082470fb90cd622280370c86117a15ec445006e190c23042bb8ece1e0a123c86b0f61027626f85c309b1007e1438283050a09cc66e8ccd191a32ec15d82bd19ae190c00f822903e1007e15e8cd70c860a1c66e8283199a0a14646827319760aec33e825b066e0d5c651801f068e331a00fc01f0332111403c81df0742046c12387b10ebe1dc43bf809d026a12bc2a58462857b0a146468273197601e41438cdd0cfa077c1418ccd04b618b425d82bd066a331c1d082470f621d7c4238698866b0084221834d069e328c67081990a9a027422a877310b61fc215ec285191a00841438cdd097618b42218283199a09cc65d82bb00f219f40ef825b045207c430a864119c21a6442388490ebe1d8c3d887f1048e11541cd83a10a9a331c4968ca2857701e433e81df04b6001c00c803703ce00cc66b8ca3088618b425d8199013a1dc43b9875f0ec61ec43f8824708aa0e6c1d0854d198e33840fec6e9066907a611488ab19ae214c0028019005e00cc6468ca303d207b419b834706b20d4c6638ce1199a078408d86e30a9a066409a877f0ebe1ee4193839b07420e7465d8cd3057a09420f4c033194600bc6468019000e001422186130c2a189c31b863d0c8207a466d8cdd19c212ec2a684550fda1fc43af87630f52210c42481fd197619f4133869883fb095414982c1057e0aec66f8c99196e19ec323803d03ba183c0fe86e306c60ccc6634853845222ac66b81eb03de0cdc1ab834706b20d4c30986271946331c6708ccd023615340f086e30dfa214c3af87b9064e0e6c1d0839d1976334c15e8252915700dc32181ee87532cb41d481f303da3304118821b1156336a594c68f011a095a1d4cb29194608a40f681eb0c2619040028ce104ae0cf419f8cc707523332594c03315a708a40f5492d823e0cd2456ceb503e522ae5948cb704222b4c5968649052622ac4568007003200bc01b8033191a24b466b8ca30c563adc65d82d1167d3ade03c8eb70ebe1ea43d881f704820d8c18e839b065e331a75bc7710fda02740988454967f1b2466f4ad384222b4c1a9838b199a10b459f4b29996e0b8c5948e9f053e0a8464c8cdf010e1a2c12a4eb58c7a3ace3688cdc9d630cbc19880070c2a07ca496cc8d05c6326408780dd12593abe2f2859f0c0d3ab63ba8eab90e61e72754c64f1cdd3a9e31d873881ab15c43d088631049034e069800b01a93a96374834f0e153a8e3a58c2090cf24f44db80571761219601c864903f11ff656a8669168d1dae043868504b119e633c8a870cce2ae23b4c86510ce1da43b587fd0f1a122c2b681709d4321443fe4e9f996e330414a8cba9d3b17e42d285370c0d19e63348665151919de33c86110ced3a6e2fc85430b3e162274cc5f90a4e12a427d46898d0e1ae2250c18d002d126e250857709351a1e34486870ba93a5e43788169d2b17842a88e93833a3a4640c8e8f90c61e52746c5dd033a1804745c79310de20ea744c4a5097d3a1e1148dba9d0b08a467c4e838b4a17e42958e7d0b861812740c64f0d7514962fd846f0952149427d4e7f8e5209241eb83b29cfb11bc2fc852b09f539ee2fc85310bce181254ac7290e811afe2058a948d7b1afc30c86bc9cf305cc43dc79d10e61e121d7c7a5108221ea1d2c187077a0e921d5c3ab0116095a1d6c3af0ba60eb273bc30f061239d60f78e73800a0952738c15f031606fa737c6330ce139b634d869f0c4939ae17f851d012e03c2734c5f7030a3972733c69d0d421892732c18f0371398e18e83669cc3053c09681709cbf22fc3124e5d87da02122b0c5410ac216b42a9408582a606aa040c081010a175272dc11f0665) (q (ReplayFast.packedGroup 6 0x1fac3cd4f1d8bc204ac0b58871165907060ac81c100ce06023eac79519ba05aa3c6c78d0fa9156e39183f90ab53c1e02c8f069e371a4c39f413d8b4604f278cc5410aa13c5e04b81a0925b04a42f1859b12593c560a681290bc23c4e37b87829e231784787c12b0f053c3602c80f48fc71d8c3f14f039e062d74785c75916813c266c08d25033238aa783cee101e63c163fd88630ef13c0e3a98b409e030edc0cf4eff88ce122a5a1c80b0ee92d065a1874b16813b4e2f18ed29dfb18f421647738bc21dca77dc44d090d3be6098819e86770cf419d819e906f1e843e5836a8ecb000441b8764827b1c2409e4ef7829a05ba77ac05502e53bce4988097169d02162fb840501093bc62fb840101093bbe3b187769ddb3a843c5481d908220723bec7eb0ef93bae66e877890a704a40b5480b90e6202a0bac72907aa214a0b5c1750ace05aa774c4031db93b9e2f48ec38bf20714761483f8a2217742f884a51dc61dd43bd887310a2202c41f84e70ac61802772c5410b2204c437b85e10aa5115e2a184569dc7025c28480f09dc319ac2cc805908ce1434245484f90a2213a2abc5ef0e71116622c8556803f150c2f68709003d3af62c98ebc827b150c2f6813c9dbf0ba46f84edd83ea0daa76dc12b033d3a3e438816e8f13178c04b87891d1e067276cc5fd02ca063c0df4ed78cca122a76ac187077a04a40cf4ed3812e0672768c1310bc21bdc3b94ecf8bc204ac0a687829d9b17142e383b08f7317f43dc4ecb8bf23b0a423c5c70b7e211a031ce9710bd017e031805f002d3b263e48ec790de1f52762c541089a153a3e3c8730f8d3b0e2d386089d83119c410c873104215c2408c85110213afe02b817289731c2425c4ebd825605ba3afc5f90ebd2b5e3878e6295ab2b543a58ad68ab70c741d2413d827a156a66bc3d119ad3aee02b816c9d7318dc0f64eb78bfa10347324eb5818a149226cc54309b11e9e3f587a69d67179c29a86069d5f174c39e4e9f8f420d9c3e5c8630f9533860b78cdf907a3376431878899b717a466bc7290e79334e2b8878510e62082663c33b10e61f1c1b3484b829e0fdc663479d90961e72663c5970be2062403a81aa998310c46b14cbb802202aa65bc2b11c5d328e2a1855a88af115c2ab4c998a5212a426b4c718a86155a637c14d0b2605ba59fc11f065d2cb60c383bb033d24b60b788ad833e21c63b187868e7706140a6873b035501d643d816e80e701cc001807490af17a439e485582561dce2a0877290a70ca41d8484b90e620e2424c5fd0822211e0b281b8908721043cc819e9033063405e81b68f07164c2a087828fa31fac3e847e990821fa23f8c68504a91f7e43988708fbb036c0ce47bb831e17f473283b102be059419947b9882e0594732420384060df23d9c5f707ce06240d547b1891a1ea640b879390de1fe23c7c86310311e3643788748f07154c0b78781902e21bc3c3477f902e21bc3cf47738aa61dc640c88630f2a067a3b6c0b701e51d9e42087a48ec721bc3c9475f8bd218223a1c1851cd21cee0cf86e18f3a21cc3c846df82b23992340c5f91d5d19f62cb86008cf706340dc465f80ba1ea4435876e8cbb197c32e85888c4f1a2c35d404f8cbe013a30fc8410f19137e31886a4848b1a14041828104ad02b632d86ba815302a400280ac80fb1a04158807d048913662f2855a88a7021c22944b98bda1cf225ac34b08ab1ba41994453857e0952213c63107510f3631886a50c3219ca1e5c22104150db601681408487110c2a6845283ef18c4339404f809e082a0f4c1930322005a00cc243003104de39483b4826b187c35d4117884a0e4a04ec03306ba07ca00fc5a10ab5006600f8cc10032096c04e81ef03da00bc646826906a6333204ec019003e330431e8cdd04da09ac6468ccd00f30d4c123401980f2333404e8ce103d2001c00c802f191a00dc66b8033022e328a08cc86b0f71045e2a6862f033207dc00f8cc118e231bc08b83cd0796109c1cd8cd30232090408d8cc7068e0db419741198dbe1b8c663834706da0cca08bc54d0c5e110c3ef87630f021fc442a8135026e114c22a86fd022e04642cd84b9096a1b842de883508c705cc193c76d0f1d07a603c809d03d210b2120c6fd026a0aec42c41e988c6328c03c8ccd013a33840fb863d03de07c413e83471976090466381df07421b8c08d832703d21eec42d87b488c70d5c0f8863d013a01e4216c73b0b8a1d0a1e4c04b0b110f1e22284628753193c339439f8fe60d3e425885680f30d4c00f8cc100f218dc31e839e848f00bc14581ea80f30274670864719ae18bc22181ed03e209e4145828d003200cc65d8241191a337465181df00f219f425d854d048a11543d8886b0fd902763208247013a33341af827903d9079e0248208813b091c1ce827b0c8209f41a78c8d19ba07dc01b81e70066335c04e8ca309760664517439d8c820e72123c641048e0e761ac81ec869f0d640f8424789be32ec320828d199a091c1cd83a1198e0d3c0fe834d800e07c2123c359048d090665d801f19823a7c14c824100923262123c28f191a0a346668cbb03be19040fb801f198207c40018033194609042168246848332ec00f8cc105263a7c14d82090cb6337a0fbc3370cf609041cd81f7069a0e740f880070752338426f81fd04fa0a346638cbb0742) (ReplayFast.packedGroup 6 0x6740578b531d323bca3eec14d030a164c09585e11f32154c40a881f1d561e6c3ee81a88eff337475d46a98dde3d32326c58f1ec90c8e0c285a51cf618145a6852b012e3d9c5a8432183561dfc2a940919fe60242049c02f014902467f78b58807f0fe439181870e2217d40a7812b0bc215040b787850f0e1f1c3ef88210ec63a5c1b3836b0e92067478c8321064600fc32686a901260244317860ea01318c421650079f1213aa802c6390dd21c2a0b6ccdd02d9400e3e38784a00311242ea4fff817606a223cc4790e3d3ff602c80f29ff717643004ff98aee13e27fbca151feb1d2c50b4ff38eae1d445ae4ff1880202d40d74fef8e962d6a7f6c14d025a05bc3c187850b663aac0424175831e05d2337c02f03e519b6336866f0c493eb605b8fad09d13fae05b81a89f4306247d04fe98d563cda7f3c0550cf93f966518c710e7204ec22fc63b08bd3f8e387871e9fc33ea44064fdf889a04c44204fdd8262205a7edc51d094a02dc0d4879f0f46200c40884c30d8613a27ecc18501093f5e0c281aa9ecf02dc7b34fd58a9e3d8c2624fd38f223aac4058fb19f6206a27e8cee30d8a130a7e7ceab03593f3603f80a49f97194c73745b98b72130a7e4c4a510511176018845c88c300c431f84609f8f02dc0d64fc588ce3cda7e1c1bf018f031c06480169f83030c0894fbf89ba1d027dec72907aa1d027ddc79d0c013ee639086930e71152619685489f6f190c1e34fb39f66154a7dacf191f673a5c41d86009f6315b42734f1b9e36130a7d7c3f703123aca7d6c5bb03513eae2f48f969f531d8c0ce4fa780ae05aa7d2c7290e7d3e8e04b8f808f6311342ef87b11e31338667086009f430ffc7914f9f829e05c27cec14d016e05b47cdccdd10b53e667a385529f2f169430444dd8b9e13727cac02b00d93e4e0a6859d094a02dc0d487a10f4620bc66e881102de13a427381250ad6328c37786c70e3d3e462618f8f900e1e5a7c6c06d1f1700340a04f8990221e8a7c3cc71099a10b27c2c0af01dd3e0e26a803108c13e062f18763100606742dd84be86571c4c19585489eff15c4750848a9efb00440a04f7b804a135a42dc7a1101e216a7bcc56d09111a1e34384f709593dde23784fa9eeb053c0b94f7388ce139a7b8c02b08b905860b381609edf05340c281a89edb1cbc2ea4f6b90723da675581a89ecf067437081a89ecb113478c84bd1ec7201c40d48178bbe113440b8f189ec3167c3af4f5f890e1e4c25e4f5d88ce3b5a7adc82310ee1d227acc47b1e313d5e31f845e9eab12a427c4f538bd2182a7a8c6af09d53d3e2dd84e68f531ea42444f4d8d2610b273bc5e3025639da307c7650c1d3d2e2d286049e931b042724f478f0205b27a2c5e50b3e18127a1c68b04ad3d0601b864303e53cde25284e49e0f17747524ee99016139274acc71194604fc22f4e8d806a117a73bc44d1e32207c1938ebc9cc3179c30248738d561392437c14f1d7921b62f08ea5107a21ae66e8ebc90cb009c015855890c7059c022858882c3058400b4861897a1394405880090b717cc79b48558d061a92428c50d1e0d1cee2fb873a908b178442a47698b361da2420c5411d2920d62f88e8c90670c3473b48318e223ba23f5c5931cc11afe1098864864b103435f41ad8bee06b20f0c1e1064907e60ee81f888a3110c22845558a821552273c5f309cd154e2a085528a9f15042a741b18bee06c20d4c5f7035106be2fb81ae8e9317d43a444eb8be613aa272c5f309c913a62f984e88f6f1fac3db47db8fd61f6a3e2c7eb0f8920ae420882a8feb21043fa479990821e62000c85b00011fbe43687ee900f2144403477b90a21dea3d7c8510f5d208e4318822905f218c43047c190c61f02413c86f104d200e43788028f7f21bc3df482990e620a23e9c8730fa511b6435846c8c1f211430745bd906a16f2416c8310b7920ae41985bc905320b42de4827905e16f22b8c8270ae120964158570904720942b847f5905215c23b0c8230ae111b63fa846c80031d8400041fb83ba07ea759c153035717dc0d54ea58b2e18062f8860086e30d2c374812106e20cca22bc5a10bd6115a72ec5f71cb911662f684588cf717e475941c18b5207020efc5fd0cf501f60ef807c8ddb1904752445b888a116a230c44508c115262a386ec82471524091460b8bf2182a304c5f90c11181e2fc86068c0b17e4302455f8a86157a2acc5430ab115762a1855c895b1124256445d888a117222fc44508bd13ee2fd84fa8c1b17e430644fd8bf613f227cc5fb09f113fe2fd84fe837b17f40de41b78bfa06da732c5fd1cc906e62fe81b8837717f40dd4f2d8b4a3cb276cc4171db139ee2d28e7a9ce317f47384f3f80e619dc6614f3d82ca106c0dfc5fd037d3cee2ec87829e7311c42c44f37835216ec2734f3588de14b424f467d829e165c2f8817319be19f2799c4a909b53cc6028817088b3150c38284589e2704b478948198bfa2062797c14f0f053cb62fc85e70a62181a3c9c7931005205e3d48486817f205c2b7886f0f0e05c2031c0630e3d02f605e80bf002d3cae456816a9e5312a4793c5e70a4e1352792c1c50f711b7e2fc81c50dbd3c8e2fb814d03553c862f0812b16593c7e39387250c491fee29484d48fd3218c3fd45518a8204ac5968e910aa11e963d287e9085d1f8e3f1842e8f37))) (q (q (ReplayFast.packedGroup 6 0x1bbc2f48cd71f2e182c09585930bc2053c2278ba3117a22ec8388bcd0e460fe443b87110e92192c01f893c8c9714bc3558bbe889f17a43af857b19ae04ac2278c1d077a0c74325867f99823592325cc1d07c20fdc56881b9031641e2227c75f0af617a466b8f97025617841b2864b07c20fe40dc8c050306174c227873d0f2a3c02325c14f1f2e04ac2c9854102aa30143258e771815192e7cb8c050e22053c30585270fa2303a227c7110bea053c2c9854119ba1e3c4118f590fd50556388815486cb1c440a7906d02a22ac40aac31d1d9105460958593030a01d203dc9e1130a26fc03d908d130a26dc4f081310bc21d7c2bd858b13d23adc2a989890efe205203dc9b7137e272c18e83bd030e04c42f085411116223440e86f30df217a43af8f970b1627544f485f50e22156c39183f90fb61f5c3ec882b10fa207c3e587990e923c641b283670346192c33f844f02a2055403d860e903b272c18e83bd026217841a187c3103a154c2c5875e8b5b0e441c289110b5a42142aa85e90262178437b901f00c63e5c84850938a5e182a848c665211f1d2c4eb508d8dde422e2f48cd6a1133adc2bd875ea10b0e442d6871b8e96261a2d6c71b0b5a41fe3a58a768b5b0e14488871b0dee04b43a585aca0d7053c0a689eaa05f3e5c2eb87828b5b1674522870f029e17a47cb8a650cca11e42d68062a0271c3c3868a4498f331743578b8a8f7b104c06081bc8e371c6c1c2874b0bd23e5c6228bf3029e1c3c332874b20d61c6c48881290b3a41cc1c2860b0c1214042bd8eb7205e305c1de901320fe25a418785350a5e314c62e8467094a31e43de834098f317cc405882109ca1b3463c50138e3e404c1a1506b8e3641ac841c74b159541ae841859d122204a477b87851d561c6c839838b070a17a482284771f5e3f6460b866507a241ac66b50838e3617a47cb8bcf8e96311238dc911025216741c28ee5103e0c9c38d8ef710de2aa63a58aac8e3724441c28bcf0bc21bdc09485e90c1618242bd871b0cca018a38dc50108ee3b9440f879b064e1bdc2ce856b0e1e1c3438d8aa9128e3f7429a9040979f244409483850bd22f3a669c59d1f312f3e772881f0f8a1bdc7cb86090af63adc831874b180e0c741de83429553178409487dd02d63b5402b8bcf1d6e2aa263bc14f02523e6463b8cd2a0ff015c64e871d047635a2760c14f0be63b025cec7e90e3a121a518cd6904763272517c5a5145b14dc3064911a0fe16442a0839107160e142f4860b1f2e14045ce8a2912ea28b4387814f0cca420c48880571efe28c42938a2f089a12343ff83271ee93dfe2f984671efd420e28085410a6a14bc5178a31089a17cc23384871d4215c25cec5e920fe41cc1c8838b070a420c5ce904d0bc217a47cb860b0716053c095908510de1e0c3c390310e3a1d8c0c38d69033a08dc11d8d5f01ce3272842c12b0bc242143a590878cca2eca842c5010b22421478c881b1d421d2c5d9893f090e14bc2338bc0a10b1d2c5d9893f089a14d45dd40638b22018c2a9506ba0d635a2841ccd70dde420c5cec74b1739420e8268f0f8bc2053c7875081830a3c8a83fc38b209141f629a860aa0f7167402b8f74a0f30cbc6b04ad782a62b5a83bc7670f9d41d680381b09fab177c2268fd4a0e70e441c5814495af0fdc56b407582a601d47594f9d88ce3e72808d011068541c65d889b70b2633743c781711e32219c2268535177141be2bd8608a0db0fe42028ab0a0d74024338861b0e1541a67188d2904c6383a833c03320cb19040f950638e962f8a82ac74b183516565f786f7173111fe2ca905488f3150423c8815103e3a5c410832710be05c423f871ea0c32f543a68bd8a0bf053403a8f22a0bb00d41e34113818a044a82dc711137d3e7e2ef84a5102e1b3c7b24f5b88ce3d6a3e8c5f50a02119c4128571064e1f444088f9f06ce015c18e894b0a6a1aac79b8c0aa0b31d2c4e045558e96278a23cc5410ac2155482c81710f0a0c9c410886908f1416623d84831042217438f4f9d80ae3e7282bc153029e262282ac5910b3a277a329c5df0aa5123e24a848f0b11194632986510b11414e28a87b0a0a327842cb8c62a09f053403a504d8e9626e2825c74b154941263a58bc6a08f200c26150458e962fca821c5df09863d8c2a950418e962fa281fc74b17ed40f681b903ba05240e63a88bcca01318cc8045037979640d63a58bc8a0671d2c49f503197461d2c5d2502f97e60c7460b502b8c7a40aa816c7d1103d40ae14781f2a0531d5c3a58bcaa04f1c343878946a04b053c0b75023889a3c62810c70d0e1e2fca80fc70d0e1e270280ec70d0e1e2fda80dc14d1555406614087f0a02f102c80ac2490765404e3e28868a02320743e1500f87f22b5a806c14f20170c741fc87111d93156c76483669fef26dc4378b9a9fdf339464a80e71a7d3e66094816e9ecf1d8c0d04719829a1c647d04ef38f3a3fea0a4c05502d505160a4800702891dfe7558fd88e3321ac3d0432386462d5c3a58b5489c721ec7d74323968202440e581d31fee138c3a589a31522164c09585e90bc2053449787dd0dde335c59d83231f422d1c3bf87a089c717a42f085410396074c4d28931152604ac2c987dd0bee06140a686ef16ba1bdc59883d90e7a1c8438c8ebd0f0a1e1c755882910421d8c0d4846509c6) (ReplayFast.packedGroup 6 0x1e1c3778763100610b476a86931832335c2f78c55012e06742dd851d0985117633f838520e600fc03d8391089e28ec22e8a9908820c2c5ac83c51ac52a660a785971f32358c66e83c5107a1104783830b061e148c497467f870a41cc01f807b0722113c51d845d17ea2fc42c6867f077a0f145eb8b370e520c2c22081c7128a1aa45f38a4f8bde28fe351873e8cff358c21f81c71afa222c4a2445d87c210dc206815517ae0ef433f4155829e05546338c69183a164c48d4155829e1c440aa8c150ac23af422e867e947701ec1c8803f13ca28c63a889e88d5316342f0851b012e180441a883b0b76200c74b84c30d52154a4f9c14f123527be37b8ee502620ef418e9010923704a42ee89119d1e3b5245ec4f30a7522ee28d8ce0913b0094053488d894a13a2445c5dd111605ac07680e70c023a2c0d2488b8bba1e1c66e8763107a06940758f0680f700fc1c2807b0eae40fa03dc391007e01ea3b9c74b13cd0d963a5896c80f711fc03d814f1f321e1c74b8ee50e961d5c632407b8e961d5c4f3403fa0e60e441c5838500f610fc21e843703960d9401f888b0ee62aa4446874b131522362ce814f1f321e1c74b8ee521051dce1b2877320b216740a6812902de1e1c74b8ee520891dce1b2888d10e606140e984250e96278c48789cd0b221bdc2f08ee502621dcc2f48729103e0f1439f879b06460674351809713b522364398153030a074c212859d1f3204a403a8787080a10043b18e971dca305c4b48b8b0bd2335c394873f0c721c2c37483ad04920c8c1e280950335222e01f838507160e44839807b087e10f421b83650396222c4b889f313d627e42ce906b0dee04b438785f50f0611e42ef89ef1cf627c2445c5f7111628fc4bb8a450b221bdc096906b0e1a1e0c23c85df147639ec51e488b90e62234445871a911b1bbc37b908b149d222e2ce81530e1e17dc83f812d1fda1e0c23c85df14ca39ec536487395ae20ae83b8fae807f0e141c5839120e601ec21f843d086e0d9401f877e904b09241d6477f8e9628da01fc38507160e44839807b087e10f421b8365209a0e141c5839120e601ec21f843d086e0d940e5823b007e412237cc191066508ee0a7814d152d00fe09585e1070a0e2c1c8907300f610fc21e843706ca16740e981cb02de1e0c3c287870dde3aac3b18e971e32110c11d889d152e246c2f48cd7153200fc552423b870a0e2c1c8907300f610fc21e843706ca074c0c281a9033a08ec49c8fd9127d08ee06d80dd193e1c7411d8d8086cb074c0e58365136e2f1451a8ff7154624f423e85e102561e143c381851d561d8c0d4819d016e037c04b80dd177e2ee42938d7e86cb074c0e58425089e17a41b28a751486261453e89f720d6164c388840502de3fb46c5845d998e1e121b2c45d08fa1be4394877f0bc23af43c387631daa2f5c1b28c1c8eff2fc46338ac9182a10140aa46f988fa1cf439f86ef0c721c2c374856117e2319c56484051b1605541e28c15064616b613e83ac8ac317843c1447d829e406a22ec9e1137e262448685e120ae06144f48fd9080a1e7c6c581550ec60f144e5819d06461ca404b873f0d462762227c44f14ea04b44c2444f825204c44f0407b870a0e2c1c885ad00f6113c53a8a35148615042c9814f08ba1bbc2f48cd70c163e5c5298a63063a29f42fa871107f20d9c3e7861f0fea1fac233805714de14bc48a445d94ea28d4096859308ba24543258a2f14d6298c2ef8653102a202c23e8f530a0214bc40b881d14dd11f65178a6308ce1f5c537445d829e29d451a812d0b26150422e8a6300ae05c43c383271d2e15842a986530bae29ac305852714de119c412871114f9117653a8a35025a40ba227c38507160e442d6807b089e1be422e8fab0b2604ac2f08553103e0c9c7978be11f4e251222ec38507160e4483985ad00f61be4227830f145e192c2c9812b0bc2154c40a880b08ba2f845f38bf908ca1f5c5f544658a2a1294233887288bb28bc3258593025617842a9881f064e3bdc40a880b1d2e15040a7817100a211943bf8aa315822ae423e844d0a2a3f7422e881d8a2a12947a48f648eff17845e68c4918b214543bf8c61094a119c7b284e50d823f723bfc52f1f811196517864b0fbe1f4c2fa87110ec2119423e877f030e156c39183f9176220a43a4846709461a9c5df852f09f111f655c805108ee119c23e847b08bb2b14297845c8eff0144325877f08ee119c23e847b103a117608a845d1b2920762979089181d1dfe3af857b0b4a3adc60246f9889e0e141c5839120e616b403d8bc502521be44b3830f0efd1f6e21881b88faf14bc7a9477f9ade357c2f48f970db21b346b48ea91ad91be65e281290bd23e5c3bf8c42889f0e141c5839120e616b403d844f178a04a437c8f2d0c96310c4b3877f80ae28c464e86d9046a357a37cc38507160e4483985ad00f6113c5f8814f178a04a462885e30df2259c04b8ce901520c2c6af877f1592319c3eb900b18291f5e20687d1879e11023bfc185033a1e443ca8eab19ba06a4070816a8df33d4c297853718b6310c233859b18ce316c2f9871118ed1bce06081ba889f0e141c5839120e616b4227807a8c97179c83e444f8256178437785e90ebe3e5c66b857b089e2fe45f08bd71736061c1de8f2b0cfe015c1fe83ff128a2d9c3de8aaa889f)) (q (ReplayFast.packedGroup 6 0xd643854bbb8eae29025cdca050eae280a3fecad50cce1ff25cbd06117ad2e560bc806a972718f40f74b598b1a3eca59dc1c303712b162c68ef29533025c07a4a978a4e1812528c1d10ebd28ee3418a2984b61a924fac64103d926ae37b89aa93e7402433949e782561aa24efc02f03d526f601d8394936702141ca49b19ece1e7a4d7c5ed0e0a3a9c63849ab9dca04c43e2c81f0f8a0d1249ccb290d160eac2ea491b8d16094a483c22b03d522ee5e48c19063a2fd2421c14f0f87165c48d43438686210c3e148978022051a445c5911da1219e33380628feb1bdc03147eb8c7a07b20d2c5e30136068a0cdc19b0b66069226ad01f20b502161c58085207613523edc75717351f26019855e8f0700cc01b85588dd7411c41d423b8b6a1392042c03b07220e2c1c285e50b3e1bac0e581d31e8a08ec4db8b9b146a2a8c23e893d030a021473d852b0f062ee45df844b016e15640d481250ed5021655189b71762219c2cd81730f0a3aac0428bcc8f0706142808e7b0a562ee45df80970bc6129425f80b71ed2200211dc6eb03960e2c825838b0f9200ec3c186eb07220e2c1c2904d0e963d1428085e50b3e04942ac844b03a6072c11d903302a61f6c7a285010b3e17945d98e7b0a562eec7c98bc08edf1e8c40887a10bee1dba11dc9ab127208ec7a285010b3e17943ed8b931cf614ac5ca8f93172d1f6e2ce866500ae05cc776848c8f0700ec3758f4503a6072c1c8838b070a1e0c4d58a29152e24e411d8767030a1e143c38eab0ec606a476980b7172a149c5cb47838396412c3c187c9830a1dfa3c1cf4503a61e0c483859d00ea101449f478382a61c3c3c1808502a61c3c3c181a9016e28dc4dc87670f0e1d8c7698bbb0a4e2f023c1c7a119ba1d9c3d188110f3e1d8c3d085f70a0225d476989b11cf6149c4d789b30b321dbe05b8467104616d4273476b8f3e025c2f18fa88ecf16740b746eb9ec200ea01acc71006a328a358c18f03ad00d601a81408cff17142e383b28c3f33f401f8dd68be317440df45958a3a025c69144d5871640da25bc29f1b45128630c8670806300b40188558817b017405e4163902215c205ec0bd00f701740de81bb02c6128201fc02f205500ee01d803f07220e2c03d847b936e1d5c4da446d838e1034220444f8b9e13520afc18f037505562bd8585093901ee1c5807b007e00ec81b407b807641cc1c583850b2e1d5c5cd8bc5029e176451a812b1d7a1e1c66e8e97107a3c647fd844b0a021b6c28c85230a1e147c5dc893d177e2ec42f7830f0a4a12a46af80f909ad00ee0aa875700f629d40aa807b20e60e441c58385041a113c5218985029e19fc529884b13ee1bac5218a53109627dc18e85d90b1a17c425b803b00ba0cbc6c483f914f901760c5815f037100ee18e814f112e15041f08413144a29f4388872306ce1f243e787cb1d2e187c3fa88771e321fac3a4803b003a11ec02e86b10d6611b43b744b79486294c42589f7029e16546b08a6b065e17bc0c5815f0fb612da375c5d90b1a071c0b7891519ba20f429186008cff0e444c283851486053c2ec858d0f0605bc3778cdd19ae20f42f786010a3229aa2cac5d90b1a22ea0aac07b007e055453c44b786621bac374873c86770fdc0a98ad703121f3c3b381b083bf10340dd415580f600fc1c8898300f600fc1c8838b070a055419d8a730dee04b439483d1148227d40a7840d031e1e0c1d885d703be335a19dca73025a11fc19d816f0f0a1f1c5208a7b201e294219dc14f1481055601f8385072201ec0aa8a7283bf401439f415594821bdc23f8fed14f501ee01f839107160e1403d818502aa11fc0ef84b702a60cec094816f00ea1e1c2028e971dca319219dc15313ce277c2f0813106751586772902d15ad12de4de8bef0b2a0534094856083bf1d5c0aac07b030a0e441c2844f02aa17740ef89bf17e205342cb891b02de3cec5eb878719ba1bbc66b87631d2e20f42f7819d1e323c1c25b8be683bf0e4403d81a720ae05542ee844f030a41cc0ef867f0b2e01d40b783e10f0e2a643b18f008cff0e4403d81a720ae05542ee844f0cfd077e1c8807b034e415c0aa85dd089e077c33fc9e10b1a0cec4f4445d8b1a17743cf8eab0ec63a5c41c819d1e3212dc300433b830a1c442028fd90f3e1e843b18e970f96154c19d836683bf00fc03d81a70722075c21f905702aa177422781850b2e05bc3c2878719ba3aac3b1883d0352067478380af011e1404117810e82ab0e4403d803f070a2fd44f28c6302a21014634407b807e41cc1c8838500f6113c51d845d087a077c5fa83d1183205541fc8c6883bf1174218843b087a28ec1c8807b089e41cc1c28597076e357c44583db07a2077c4a289f31295077e33f814b029e11f43de81df166e2f5c5b38251047e357233fcd5f0b2e177448d816f15622cec3c38cdd0ec620f40d28f07011e097c1368501022235746b580c10ed5117651d839100f6113c01f838508ba2b34564847d0b2e246c75e856115623374377883d19ae3c1c2f785191581117651d839100f6113c01f90730cfe053c22e843f038e2b142cb8f9919ba20f47838b590db635f25acca3b007e01ec1c8844f0cfe11740e38ac5029e165c7cc8cdd107a3c1c21f8425078a0c8c83985190a461b6c369895d0d46360a562c14f18c625ac2f08ebd0ac2) (ReplayFast.packedGroup 6 0x5c47768efea24700b40a1512190261e9c0d4511d8a16119c05d911ca23f21c477b43ab8d0a0eaa88ec3fb0d5e41d27a8c4671ea1446e0a68e79035144662d781a08d0314d434051178bc6026c0d050f9a1f206b2125c24b07693f1e0c48fc6a22b02540d043d3882a0f4c412454f889a153c7e251138062029a7e2c5031f8944462528f8f097d443e2be85d49613199c3328b08a1e3028c08a4fcf9f9e1f820ffc1ff07313f4e05b84a51fa606827c8c0971f223c5a2a7d0f10a9d2be63338af88a9f16442ef854ea21b129487d4f398e2a3ce2885c7070e06189277dc5151df5440e28e8099220643ea884c5a521ed12b634784aca20f142474442ed85da03c226cc59f09b144162d2846f0a561262881c0f10efa2022880c729076639fc12786a4a1ff1dd407850fd824a2112879c59f0062435278fcf1f21e543ee28e80990d2e130a87ccead01e116e62fb84a5016e14242dc81a90ad2209c3cf50f78a56181287ac6310ce11eb625290a08cbf1afc01c865e8ecb1d943d64075829a01d47598e9f86723a7a853c5070176429a879c73f0e7a1c0473350f19022206a79bc811105920a6252880b105215a479b50ef822a13cc08650ed805e42ea3e2c61d0c461c5c3e250eb8c2e1874338507f8c3a111c310844920fd4176308905ca1d32fdc2008b8ea1cf01040664909932a01644844fb7806e3eda872c44d1bb5438e22689c6a1c3015c57c50df8c7e116a86ec35721b700cc0f841138a5a044a86cc0332181435e38a87131ccd091612282d88cbb0814103804d0cb943562cf84d91eae2112262c68504ad130626085af0989434e86983ff07ee2fda869cc1b080a2f52572c66715c90d261d983b50812047c1a48332a1a32c8417e8968a19f047c1d850cd84ee19fa865c0b505e203c2864c63d03e1404680883ff080a2502863c04100d53ece4f1844d13ad0a1632082851f6543160a68fea8aeb15d42ea50c38d0a094a860c63d03e542fe12583b2a17b191c24d50bb8c8207c285cc7a119ba426285bc4e3213142d61fd8fa89f0b01447c250b3815e13fa858c3ad06de0b6a857c4fd09fe11bc29f50ad816a06b2855c23f074d42a633286671249429e357888ca14b000c00280cc8b73129405b81a91f12139a2d8c5b10b713c4e2ef8f129d371c542398e9a9c6b2a4c5a980b71261327e387870d17bd31de12b861303e51f1622385450b11027e64f866b18ed005e04f80a1002d194e3e286529a5334a42a68cec9c3f38d4136825f1c3d38d671a82671c15428e3f581ed0c821ce2718ce271c6215346be508b99920854721507980ce422c83c50a18a82177c413406182b601840c0509f8832057a732c4191cc941be0dd81bd0b8e41ba7bbc52d1eed181e2d2852b0c0d42760b2841b0379426e29786070aee15ec27d85d1036d408e2ef90229e2f178c78b4f99829e3e6284cc59d1de9414e2c790528f63163c3d848178b1e205a84bc59d1fc530de2878c36972b009c5ca4b598bb22d62828c47f20a13fc60a98ff0a02f0f3c80b4f758b3a3dd254bc5e7152d2cee0ac8b3a998f020c66349078052241a3dec1c70f7905d620b81749f6b16342ec8fb4838705640e148458b3e2112528c5a714a1419e1b0906688b3168422c44b98e520f5425c509583a23d820e1c1c31d6d1a1e2ea80890d0d21862528860a123063c2fe87290bde1752846c18f036d422e30e86170ce53c9e22284491e4d42162cf85e518e101a622284470c3a185c2d28537092e12640348672a0c314cc830507f8d7613fa83ec22b03dd41e622284470b521272839c5170f3941c63cd81a2a0db19d4038866b20d7016c65243218bc20c827e3c3ff1f8d1bae2ed8505094a1bac6f25061888a111c03385a909314126824875b20b71d54481504991ba1d344715047830e1a2a819d0330c4a406c3a88902a08b0ef40c3819e9d173c1c7458ed4958b2b140d543218262061419050338c4a406c47f502f8136066a816c1f3061607c2815c40b0881406e3ab874b1201207623385e30b3611340958f19102e2054405881c908b17942ac468b8b262112168c0870d160b4280cc65513e5405632a81f6a02325341fb8946a01f1d5c56850059eb21d447fdc74b171920ce31e868510653fde04190188d7f077435f4fed808601aa7eec2570c42005a5c9c02f17253f5604182509f8318dc7d9c02f03dd3ea60c48f229f4f186435245c98b96172480a4ec99d920b627c9c65b0415296e52d8a5d0e9a297a0f0c6e3023607827b3c7e91dfd3d9632d82069eb32e443ab8b8e809301241024f498086082279dc04304093cbe32a82088b7f0f742e485bf06b21cf2780c3af0e913bce1ff8b069da3196c1044ec98cb61ae256ccad915c20ffc53f42c985921af2754c6830d713a9e2fd86bc9d1f06142ee819c9bcb16347fd4dd78cb6079a229c68504ee114a6cac49306690b4616882548de7104c3794d8b8b4e073c33d4d898d5e143c27446f3838e1bca6b7c0cb1db130d628c8c34986f141c2858c36986b143c28f8c349acb154c7488ed28f3b163c7ea46018ac615b4300879d035535860b28411038e06f267ec6850c7a09f43524b0d8cce19945864ce19bca37043688de2998f09ec01780aa9983230c44488951e1e23e231fc63b0c7e10b264fc66713f931de33289fc95cb19945724bc58c82)))) (q (q (ReplayFast.packedGroup 6 0x179443290d4873f18bc1cf46018c02249c02d805512ad180648489d2869719dc319837106961ba433986510b421c2a1cfc54d04860e7c37f45d98a9a090c1cf86fa891f184c35d4377891e19da141c57b06ee0132030c0610eb21d5c3a58c30809f0a0c1a981ec809b013c105804d0b11161631b86728ac32d8c5b0874d16bd12de2b08dc1096e35122b0c561054a0adc6cf45619a7e0a8469e406f801600140374537946e28d43a68a328317002c002806a8247062c0914133823604ca24ac4950ced0d460e48a2e865f14dc7a541c1839e3b2a0adc59b1d7d055e05b8ffd21fd05560e88eca829732a436c8cae826f202c7558185227504862f184d9210a049422591110335047e297858481f711c424e40d786a2396a033c4ab09fd018603087530eba31a2030cf4f185d005e03381cd061a44c41c6839101f6070c1e784410816005c086811d00c2035a08ec0051615005e07d81cd061a0f3c08f839120f20e34898806721e2028400b8147023a331c09b4061800600340a38060823f0e441c3838d039a019c2d4811f0302055c19986150c36191c0aa411fa2620e3408f8033028d03ee1c680fb02b60734517903681f716a403381cd061a43c48988391070e41e40a5801701420e340a3800d0bb205dc092815b011e0cbc0908a2f03821ef405e84310ac203ec5fa8c19117629e45018b8c8ac32f945348c09145a2dea0e0c1cd145e0e1c0ad913100ce0c3487881c118aa2f945348abf1812158462741c1839a28bc0a59131072241e400b830d00ce43c40ad808f065e0e1c0e08601159907060e68a2f024a023c0e08ac717de29cc609818915ae178c1de81a30f321f3a0e0c1250381005e03385a900c206040ab801683831bdc2ef81cd145e407443340fb8b52019c0e68121038205643de8147203a003408e85d9036e03ec52085df0dee018c33190bc94832fbc5398c13170e28b618e8a03877a07d46fa460197ea3064634916114f10cbe2d481cd071a0e44516832e8bb72c5419dc74b162d0cbe58e8b131646280c5758aff0bbe04c477283bd030e0b3e838881e8297073418683db0882019c0e6830d071a0e441c3810d21e244c40ad80af022a14dc296907907b6176c19782cf02950cbe5508bbd176e2f0c5d085f70c0212942a085df03121e7c4138723179504861978b3f024206020a5c0670b5207340c0814b061a0e341c8838720f20f6c2ed815b2262045429b810d015e2b145cc833b17ea29045ea8acf17dd2e6653d8c6518d2306c567c3bd13550cee19d874b18310cee19d900b14f12b16566862b8e962b3a2edc30d039a019c08685db038118065cc862b1741176e167803301791766105905d22cd056e898803b22620734033830d21e241e48b1814b02ae056c00b81150a5a17643ab83db0bb618040ac875115a1180608a8501021a02bc0c281a908821e8c1f088110c022b14628912d18b5176e3a88a7c8bb317642ed85dd14cd458e0e680670b5206040199162a2cf013c105865509392c2e0438b0aa2c7458c35083db22cb45442165163871a07c28b0c15320150556033867302a9457e32381f10c6e12728aec08704b144c622c85ed226204f41c881f0a2b7456c5918751164d456e3ab874b16494566864829103d537c61758df0a1b700a47b6c63703e11fbe04382508f571cdc7b646bf8dd20cc2315c18902a60fdc0d8436186c2436a228c62b0d7e11443f787aa859f00cc86481f10522184c04382cf04b1455e0738caaa2ab3b94098881f0f36066a8a9c5670ada122a346c5a10f0513f6346825688eb13e427e8475019945461ac90baa29f0d4c0f541f9807a0a7c0fc421d80860874038514d82521cea182c3d706093ec64058eab1f61426e5a18ee29f673ecc4ed4fd1823a05024d9c9b307251616061909b0392170c2e384fb0b0a06da274c4a50a1202dc2f18097030a06a4274879f0f46200c3bd8fd09c07100c0fa8e028c53006c31484bb090611428a5c27d2181438602a90e08d1f1a3c12a51498256417a8a3c12b0e7545163a88bdea2871aac6004ffd90163aac7d642f985f23ff24dec9bd0725426e0e4909aa047163c81140618b52018223cc59b08f135962f08d649f3f142c7cf4fe58bda3f923b7c50d0edd39de2c98e769fbf163c7ef481d8a0e20728a0c47309fd44fe1c28073003144862b5874889d302dc89084e8a27b168424e4b0ba1920a42493c92700ae2c2a182c249060a0a42887c6ab17053d3e3a88c329a9b1d4463047178a463f9a33ec05b0cf906be4058eab016e06bc0d6856d1e9d195e32b871685db02d41764741816a3532383c7410e0618943838740a0031514800460f8952443c27f44a7894e183a7d6c0b71f5a15b4275513b894a3ec605b8fb0a2730f140d243af875e06c2896c4a52259080e20a82028aa704ac2a95137811e44b289ac3dd168144ce092801ea1c70efc88b43359946157c2d08334878f18ec1e3482587ae20927abc5591eae328a736c03303d51d061958e6d0e81376e3328dda938b438c4e240d7821a045429680d6a26316a43c1512f860a0432896c10d022a02bc28084e6a2571c2426c43d386520f4a894c5e30e75449e0c2812920bd15263808548a24b28dc0968a76a1e314cc8784ef18f360692244c4670a06122276ec15308023b7241bc15308023bc40fa88369ddb) (q (ReplayFast.packedGroup 6 0x90e0c2905e8483166c3d2422b825a3d2a105c5e3229907ee1aa912a83c300ec21b8f60828f0bfc37f40d388ea034a099c2c51da100e601790bf06ba04ca011c0230072099c130826504b6051c6e391071b6d051e0a38cff1d0a22aa0a3c3530cde091c3218e86804700e4133826104b6008c3678353028e33e43688dbc828f0d4c1148a03048e3402099c0a9014a134400881470282040e2d18c7080df0dd47b24023807209841328db704521a4c120802f007209941308db70c5a096c0f58fc1050a0cdc6e58dd100de358c01183471b8a1b8c08184770e3a1762081c71d0dc6008c2a6862d03c21bec241885919560aec081813302d201ca0f0c023073d01be12d802f03f500e6349825b00de11dc3148dad007209046d4802f04d63694114834f03d604661ab8d5c807318a46d6806f0d26096c1a983cb007208a411540399b6a0d4c316847703d6091c0f68003000e00cc0148cf70c22185431b8d5d194e12ec6d7854d04861fb434c8119007236d432482131b3a082c1b1836f03c2369a324cae708ae2ba21a7c023069d090e01182428c5300dc12d864303e622ac11483531b4a09ac6d4406f920e08a4483869304b601bc6d78a031f821cc2037c25b00de0cf601981fb86ae07aa037c06f194e096c4558dad0906007448386931aba0d3c1208cf7097618a43f68699229e001c1a989f503da36d430a854d0dfa00e619e8da706660d8c1b78d9d0072192410981fa8dfb2ebc5d685eb8bd61f221a7c8ab1b5a18b4017828503d636d419b854d04861fcc1a786fd0dc60d1c6d349078d26096c85e8da5215a09ac0178da9229e08ae1158da48da318dc337422b84621b446d7406f80de36941358da9045e08aa07bc0f71f9908ae12d8029229d01be12d80290d26241c115806f0e630d4c120406f820601ba317c06d00160292037c06f01490e6611b83988797096c4fa86410cde0f2c11490bc879708a485642419b8633ec67b82651a05013e1208d5f04b6013c6e183cb06a6241a1e5ccb104ce329a027c2411abe096c31e8311194e098c0278caa862300a483e424184b60c446e190f70e623edc12082630622371c6e18d5f04b6358c8969118862309043988d5f15a644dc87f82671ad63edc6ee8a671bcd090612087311f6e36b400d8d5f04b608a40278353087607ac30886370c7a19045698311000636bc6d88db51aba0a4c24184bb0a9a2ed4228833d1b3a369c1b783ca84831cc47db8dad1abe096c6e18da90c7a44c46da862f04521fac86e83471aba369c0cc8240a26344c46e151378c7a013a898c25b1abe44b61ac82290fd54466131863d14ce013c6e850ff8c82013a398cd5f21fe1904398804f1b851cc612d87310e121cb411490a2a223444404a809914d5441e11488aaa1ff357c6e68ad384b62b4c6e190f786ae436286acdaf04c6372a569c03306ba2b4a6e6c5ed0669370e6e18db104c637326e1c26f04ce36a26afc25b21aa43c46af90f70c7a370c04e80370052441c12f8d5d1b5a329c07387331b6a153487f8908a223257404d8914a20f43c46af90f721aa441c3998d06a20f43c46af90f71b8600dc67f825b21aa18f404e8ce90a9a441c17b8908a20f1bbc87fc7370f9143de87b826904be36a287bccfb04ba33da6e1c25b21ee43526afd0f121aa369467c8d5f04c61cdc6db4d5f99f2098c6db873304b618f404e8d5f1b8643de1a990c09b87370c3e480371b76299e2a68909012a026453350f184b602a286ac25b217a02a485650bf86be4192120c54d0046046c371833d048142f685e826d04ce369285ecdb104be36fa856ccf91a06098467b50ab816e061404a82f501e2426e3ba87771f621d8c88c508d839241d283cc1c90f713d2e7a590228f9300dc3e450758182427239dc5e102560f9c1dd873aa0e3119c25291371d114176233850d09d51b7e20c86de86571c94195500b8bde1a8c3e742e787860b9c2174fd382563c627dfc59b20bd3d3e1fe88ba9e9720544058fc49cef053473b40bd818202f401888650219154e2f085529e3b16ec8214ef982523afe3ea819a9d7305ac73cc1252255358638490849ab704ac2c98d649aaf17942cf90f69a7f1c043948e5b076134f600580a699b7179c29384d6998f1784095819c99370f5c39e4c4f9dde066a354c09703360edc3544c3183961d7a617c5e3012e441a609c0571e3930262f685d48c1f17bc3074bef875a0ecc0c8845497cb17a430242ed97863ab41764bd5830a025c2848fd297870fc48564bbd8182427a516c14d145921ae4358794976f0ff435987230e912e862f786a31f7d2e6627986bc970f2e1c1fd83fd151d2e1e541840716050d86320836096f7061405b911a963b129484d84e69627356c6ab8483193518ee1ec87090bda3d14842842d0e7a18ec26687270d492a4e549874b15212c2e1ea8cda95af0fb41f38bd6958f128c87d41b18e1e054c1fb8599016e06243b781b0811302240684abf99f2036c6544a738cd22562534c5e91d9529060618d60945b01542c98e791f51280e1168eb893a7114c216496983d242fa4b3c4670a1a02dc83a49578bc23be2493c5131ff9013e114804e83bf072c0ef491182b20714846490992d21d2c4b348bb830e0efc8554867831e106473f47cf8e520f5c39f47a58252244237fc7a51d65198e4328f568ca3) (ReplayFast.packedGroup 6 0x408a0c0c0dd190905f650e8a1f089a28820b8c1870b36113404b812b1081058e2f9817c80bf017c0b881c70826058c5c7811f18622e142d2859f0c962de45c58b7f103a289a0b1c1710826058c7fd417d8a06119c2a085df089a1d84410857110061fdc408848882c7071c3258a2f1ec2047c02f8411082630c42c585f50e962d9c5bb8b7d17062e240a7871108ce11942a0816280bf017c20989a90e96269a0b8c4130eae05c2091c3591dfa07ba02fc38d081a104c02f8b6f16da1d345288b6a80bf1044209805f16d22d9c528874d16c9017e209812300be2d820b8c7511721017e209805f02e22892091c413024605f45288b5e82fb048c209874d16c5048e02f841313de289c02f89ef08261d345288a2280bf1044209847500be2da43a68b6680bf104c206847500be2dbc3a68b6c80bf26c41c88413082210340e38475071a21942a185fd0b4619740ac87c5086210d440c85ed13a62d8c570831d077a05f40c08ca300be1afc091417d82fa2cfc6628e23041e37d24e9c75108e926c62098475144e1d34512486597161d345c44475882629447fd8b8e82e327bc0b88b90809b071c2fe80c1177a1bcc3de830908ea17340c6857b0b0e013430c865b04ae0b7a23ac1c701822ef4379830905b20b840c68f4288db063c3948eb7081a0f440dd83b1076611d4236486390c621940354703815e39aa195c703065526960a78e62934302dc17f84e90ada2c724cfc801098526760ac8e64805b00b465d814292e7053427444898912014483847a98bc2166c3d48fd28edf119c35580b7200e3faa2dbc76f104616dc7f54931825a3bda497c59b1d75241e05b850d08ce05347cd815a90b3179c0aa4831812e3392415c78320c91ff62f08eda8feb178c04b8185136239723f9c5bb1dd11fb669a86c31a651cc60c280b50e611f660c2868a8f1b1e343a440d78dd2035a1afc35f13e91f0e0a788308f63009c7c647a587fe45323cccb9d101d1cc6178809721f11bfe02b8467017214340798b4309d51a666f78d4b05523822324c1850b264522321c5971f31156e0a78ef488eb0dc44e9435d972a009c7c543239dba41dc7f842bb82a620ac1b340bf8e123732048c0bf012105c62ad8187077a1f643cc8956817f0aec05f835d15aa3d841918f030bd21d7c5288f970c16162c2808475166e2d544d18b47029e04ac02d81710f0e3a5c8118b4d0a4e1ff47768b5088eb0aec2f48f971e0629441918f61017e0d7456a84750cd61c745998b451e1e267a23ac2bb1ec2192415d85e90c1614041ae80bf1e0629447cb875f06462b5423a899d16661bf402d8b350c96125432144758bd2182c2808f9714a20d7456a86ff0d321bf423a46ff8bd23e5c39886ff0d311cc652884748dff1d7c2f4860b06ba125438785410a02162c7cb8a5115aa053c02d8f7f0dfe192c3168b4a8dff2b5402d86428dfb016c09587b08dc704c43714323857602fc1ae8323084a29a41cb432386462d0237dc05b1efd1a663a58b488c931d2c5ab4323857602fc1ae8a51142a2b542f48f97141a19ac30585010ebe3d8450985910a82282c387839512e6053c1ec805b1efe2844316852700e6125450790df089a336215dc35d1e063fcc15d80bf064607440484323884a0e544d0863b06450aee1ae80bf02d20e541cb8425064618ec048422b8fd627d421640bf8c920aec05f822b01210e7e02a8f2a845717a434c8f96817f08ac7fa82bb0c920e1c1bf822b06ba2b541cf89a516622d242ce81290cd6016c04886991ec22d5c77280bf0dc717843fa469983962a4a15dc649070e08ac23a822b1fea1a6415d822b0e960534115859d0c920dfc1ae8ad516622d2459e81291e2a19ac02d876716ae1e2c19385ed1d4221a466b86ef0e3e15ac24585011e8a024234cc14d034e19241bf822b1fea06141cf8b3102523c543b38b570f0a17b475581a901220cbc6ab8e34873f1d2c11542bb8c920dfc115869905763fd40a68189034e1d2c59881291e2a1f0c3b38b5716b61e142f28d57065e3aac71a81a8857708ac34c859d034e19241bf839f16922cac50683ff05750e7e34c864906fe08ac1ae8ad500b60e7c7fa46d182b621ec7d0439f829a16740b987850f0e3aac3b18fa116623c543e18ed516ae2d6c2f18f610b3e2d3c0e98a97073d1a66324838708ea08aa324cf0b045518a67e7842e84573c0c1ae8091070e268c1bf842515aa17a41158b510c5a24bc02a864906460bf431446498bd21d7c3058f97092a1ff4321c073195d18b60e99092845717a44d18b2f16ba18b4355822a8c5b268c5978ad5125e01543168a91029a28540c281291fd621ec0b5462d95aa268c4978055165e30c40e58a150b4a167c0948073028a3272115c1d3065e3d843258b4716aa08ac5a646299ec2355c21f80730cee1ff466145d980aa13460c4911a86bb0d741c28f02897717848a343cb8bc62f521aec35d07223c0a1aec09106ba0e4c4de89b31ec23d140e581d315260f2c5ae8b3713462854497840520ae04a47eb818505761e7c2cd8763168e3b4c2988b4c87970f2c3a58b3887970f2c23ac74b13490f2e7b081cb1526054c0e9859f0b3a1d2c50b89310252061477b87850f0e3aac3b18feb1da62d4c54b8b4e873f2d2450b893116a6015c5bd435d87163c0a1a7c86f10e23c8215dc1291526))) (q (q (ReplayFast.packedGroup 6 0x3aac40581d103be22d411a88a11b1202bc0af840d01a108d60a681851ffd077e476850511323c1c41e8cdd177a228411a88bf0472077c46242398012185c1c083d303dd08d62cb823483a3223c476888700d601a447f850511323c1c41e8cdd0b2e1884311861d0c2e07440e388a103be23141bf8e5f046b04a477b41df91da141478388391d563f6448141d1910e01ac03488ff01a3416c46e40699132223c476806911ce207454888fa80d7069c4668887088a0024223801311020744068889903be237428982ff00d608e447680a70832268404b85a5114233e43dc8397046a08dc24e423980d6221c0d388cd03a20344440888f0012004c0078f2d11ce01b402b82391142033c595423988921514848406b83be069c46681d1089215140ea909103a2077c0ea888111ba221c0d388cd01a20bfc28988990012004c47680a7012e10642d2806b0c06224a035c4450012111c0078d230932125c11c806a8833226444088ed012e002400980a7110e0744289888f001e239c036853915c1077e068800f0026077c06781a7119a0e6e0e5908883bf221c0d388cd110203441cd81df1142240c44c818503a2223c0a6888101a2221c310861d0d72144c27486ab0ede356434488ec873702bc05b88a103bf063c0ef40d1834e23341cd88a1031e03440578887110202e445a8419037e15ec84f88ff03a2223c2248545212229a444c81db11da23ec1e889e681a30e6c450888103a2223c47f88870a22069c46684490a8a004c007864301a242444498867113223b42f688b11e0e025c41f88fb107604ac375876304d6066a321c1a7119a0e6c4508ed9118a22040e8888f11fe221c28888991e0e177441e8fe719ba22a4321888d106202140ed488d834e23341cd88a111fe22640e8888f110e22042888f071072202c22485450d4e223484888ec9063427c6a288b50d66240a1cdc88103a2223c47f88870a2202dc0a68899030a3dac78341d19426221c1cd88a1001e004c06781d1114a22644408009002620c447641d1910e0744355890283a30e6c45081d111ba221c0078013019e188430e86b91132220405b844505fe144c4d089271ab223b43ba853101e6239c875805116251a2629888e68737069c4668013001e2a4c47f81c51222267406841a78c42188c30e86172066221c47488f1034e228448186ab0c42187435c8a511862072c2d290eb11ce3d8447d84450012003c6ef8de3089a120c4768cb30c9601b20d3c8e911321884311861d0c2e40cc0098015034e0e6c0ca88f111d2221c00485450c3a17e45288a910bd2223c47d81430d12240c09586ab1f4235b445381d311012cae05b8c949063029c4184b1d83a63d82574c1d30c952b9e2ee8eda91d323c4443901b14a21d2c44d8a910e96002400a81430bd2224447e812b15ce3e5c87588e90cca35a2573c12b0b3a072c0e988a31106413c4644ae180ae3232534c5ed088a002400a855914d231c256ac23f15a9299e4248a6695ab07d41728de895a71d3c4804a938bfe284a548c44500120054422908514d31c240a04a6782b21f12478c8f114ce1d4c4814a678eb223c2510c1c90c95287e2268550942f178c7c844e78a0612942338fc5142e139a2ecc59d0bb1285e15b82a5056237a2508c5a7039e1d7a4b3c1c90d0123de4229067210923d60c4911c91e731cc7bf48f191ba23963a588e2914f02dc3918513114d234e1ed8ba09193062486248c1838e41d245bcfbb1fad22b63618966906302dc41845b9829a16e2453c7a710fa1e8c40886ab07fe448427548a58bce3b2a0f1c8af03c6229a44fc185115a3bda449c72911251f563ea8ed2910f23d4443875911a5224e2fe818f2001221e47a88f7142e23d447b88931182221a449c89311ea229447b8169116e0f4439484450012188c00a86170e7a0504422870a9127229439488c9110e23944788a1f14221bbc51088f30bf24004449818f1d9e227a50fc8f511ee285e2f488b69423335c45248e589722292464c8f711ea230652888b78e9a23ca452c8f711ea28844798a51110e167445b88c10bd2005446480090c3a185c00783f911262844121889f03963d847cb814311ca00ec83688a4916f285c1bf88b6942f11140048015066e287c4788a21142e23ca510c8f70e9a23d250fc3370a96002430b803b03e108ce11990da943b0ff46c8446d838e11b250bc845212a0502509c6230c2e188430e903294231114092812b108a23c23b5c1850ed63f5a507d0e1139928361df911493a71ca44e9405398521abc5ba400180a60002505cad118b20f2c6304a038eea3b8a4fac5dd1d1527be88f819a93a73b3439f49b18f063db249bc3f107ca2b4476c8c1c90cb08bc8a84761886e017c2098f590ea21d2c02f84131719122686a8d0080bf3eac244805f08261d2c5bc44898826017c5bb85a51861017e20988651722104c432805f126e1d8424489b116fe29444d48171144d26c620988650bce26c40aa89a89363179c208841310ca2da4387866500be24dc29087610b1e15040a780571efe2e14293860a90cb104c208874b16ce1c4424487230bea1d842c7854107c229442f489a70c16053c4328527221e3d6c5c1486588261d2c02f8935134e2df40b88a248ec33d8420986bf971615c63a58b88891310342098b6f0e962db223ac58f1e8e) (ReplayFast.packedGroup 6 0xddc3fd82839622015c141460786fe2bcc1c6899912522b7c59386ad08061d446ec8b230d7a181c3fd8b0f00ae32b2440c993089a26523fdc337071a021403947899a82066469d449d893a3f6227cce970aa50ebe27c84fb0d4e02bc1d787488d53178c3a1468f82561e2475e451b89521fea1dcc51b1bca04c441d87630d51095612a83c10772294a12aca3507762e8a129cad715560f8c558419384aa1a3c12981930ba91a1e85e90ac837f1a1c0df487f82ca106c7e144d9a10a3a3426c46739d22408a32fc6111f4d00ae351802a89b717bc26d401b8036197a303c5e90c0d135e490898d14fe27ec3ee8adc845b18dc1168672851b17bc26b409d8c7a0a3404e447fa0a211fc2c6859313c9219636a86c31b8121062cf8034873f04a41cf483f8f22255a41cc0051ef920c602b8a98905304a402b8ebe8cfb147c33e4635861a0242319c6350c6631c23e2c1870bc619343c88ed48edf16bc76a4739816a18a2398c32f03a91cae15482b11bfd1bae32385588b8332f41098e2a846737dc7128211041e390c1198cc88aeb149c2548f831e650b2e16587ee8927124c7b843c787ba0242015c02b078d123e2e08573087e182200ec483003910862b9857484df09746994265884209bc68782651a3909be13782671c1110866938e0d04c638b2163c6eb184906d6308848e801f003c00980cc81ff06d41638439084206d4163843901fe07541c483168e27163c76247078a3a1cc227ac5fb0afa13d42ea46eb8eb231620ecc06503b1180e0068011019904ce11181328b0f34a4690445188a238e43678e3a88a31b0c3638e368507199465741e385ee078a08ec5870505007600e845080ff01fc08e43eb88ce180a13cc27907d51b262ce90248287166c0a146c58b263f4a328c59f0ca1017e0e5805e80df0b4c03745538b26154a10ec0290439141639585048d8341fc00a43ab8052219213fc27f075512b61478b92811b0234256468f811a1a3a344cf2700291a062f787068cf7166c776467585ee440a326c5f31051190e20a90b08c07163c7cf45d78b463f922a4c5df0c9915162cb8ef68a0b1c4c2a442038e2a080a274c5e521e512763708f168933177445b449787864452240c3d9205110ce4dc812b146d10ae3a58759175504ce0218132883b10743b08422882f0b546eb43eb86a60afa182c2f301210b460028013010e01ea15fc1ed03d6184c0028256831b1fbc128818d037503261ed830500ba0fac16887ef010e032415f84fd04ae3f7430c8685085600ec2f687390d1a39bc20b442b87b60fac04382570d0a1fbc15f82d10c32184c339841799c2105c36286c91bc1105e6df86c11b790fae18283db0bfa06ec2e385cd0ba6063449c825108760b821cbc99b0ea2265a182c3db08661d8420987ef123612da173c2e71b460a6c6ce42e785420a546d941a79b4236dc1508dce82b3102c0aac3090881050e2868f9c80d7402c5a040658bd2182c5f285a703a900560ac81a700ca188430e86b9072e00543a5889a802b17a40aa806b00ca221c7658009002a2a440a182e711c6221446a86ab025635b2173ca910bd2335c377874b11223b3c47e41a7872e069c4728064834f01943ab81a683c7025407841a782aa0f44394806b034e24042f48a5103a6226c39e8a911122220c37787dd11f9069e3a5806482b3406c0324155834e0554032406b80ca069c03581558e96233a035ca9302aa01ac444830500ca002431180150c2e225420c88f9028604ac0ac88d703c61ee420b8ed902ea076c07f88b90e161bdc6c9842b1b0d078e44a8889083223e409584490a8a4244475859d11863304387814f204a1bdc3c2878719ba22e43e387630fca078c4598867115e0f0c81741e387d60dac17381f503c505660328a9302aa01ac44483050012005420c8143112a23e409581591186053c0c78729081a0f441d8831b12021c3444985d70892151484888eb0b3a221c8128f0f0f0a1e1c37787c710060d9c20188b30de621fc284848082b3106447c84490a8a424447588950012188c00986170f7205d40e388b90e1621fc05386f7012e33d2035c06b0609055618285fd02b2055424b85a71e4a1f1224bc30502aa070c549806515a6235a0aac3051526069c46581a7119e01940aa874f118d05562fe85a7038a299c2e381548903221c25280971e9a130a20cc5ed11250e5e3ac8064860b01943a588a2832f3f1440688030bc612942f9844d1e9642840cb84be8473074c51741df8f9e02420d6c18503590746048816d878642aa068c4050e223c047ec406b8bd2224a034c6691dfd01960d384490a8a2334034806521222282032c89901a20194447814d00d201ac2228009089200540c28a9311fe14d433d85e70d023cb42c584d711f6050c473808f025621046638d670f2a12040b6415f81461a8c18240d19132240c032888f00d201ac2228449030a2a4c47f85350bce074c26b88dd011e028c1f988b11e460f0c3cf84bb0ec623ec87e819a80cb01a40358d8b11fe01940e6904880cb01ac034906111ce187430b8065115219d4068406580d601a483080651206239c44384450c42187487586b90d56377c6f18483196501a65098069142201aa068c903110e188430e86b90d5619a46f14069910e23b4252806b034e2334447806911fe141444c8f071072)) (q (ReplayFast.packedGroup 6 0x1b4463348279212015c440851d012e1d2c4138bf311ae21ec7ba4827829a242445f83850d03426477586808b7317a4316856991aa316a06ac0d5059f30543a58c1681ab0ebc46781891102178c06a89090b7223ea06ac189110212942f988cf119a178c0e98a2f0ebe3d4c28080d50e4623e47d0879f0f46209c40885691fd103562c585f315963114633814d08ce199447a8b8b06120b3c22083e1081e00ec24a8fa9204231ec06a42cf87b20f6c5e382cf012124060e58413019641ba47ec3bd0f4916e639185b911f123ee4b98aca91f31d2c56448eb8a12193246bcacb1f5e2fca467c185030e2aba465cb8b046a3172429c5c30b9e1cf22adc55b20061f0a2aac18721c50626457818910b2232a0c4c189119a179c73d864b0c1624241d7855511ae015c45a85372016134c0488095119e32122aac3af116a23342f381890c16149c28086090b16192c4848e7b0aaa1344429874b1886316c02b86ab118a02bc05c88e780be41ba429cc4518ce317402b86651dfe1ffc193907b17e60dfc4298bc68aab0624466864b1212179c30585271cf615544738c1518b6319c45388c88aab300c2aa8c3c8313062446b88cc91d3402c04848d79cf623920c4c189119a072c268418991ae12a40c488cd0bce074c54b89090aee162c74c80af075e015c39484210306446a473c90711a906264668e7b031223965e78c428aab23244538c44831323340e581d31cf6235c29384a9152e15dc2c58e99015e0ebc0c484d1a1062b221d7c55513c106264848057029a134447281890e9630520c4c1890e460ffc1d748e59212015c386871117e2148489f44d189a2305a471c8a71f8d235e46681d31212072c46b89e11592241c62d48d7919a074c48481cb0aaa2354483908291ab1d2c62e48cf807601ca466c8af11973194463c74b18c52316290846720ba203c40987e90efa122c36c80f2918704a449748bf870a2c82101c15d040522e60cd88b79dde03d245aca770e9629d2340c909164243447864415830e283205dc0bb1ea1080e394841506520f5410183ad049e1a02459c4ff002922c604a819a915f1d443ab8c6685130a2418a488198a21d2c62945d5830a04a47df457d9d5a3dba27ac881132101a62cd805b00d10226025857d0baa13d404444cf908a133c7a243b58e52335c2e383b4914b030c21148a39e2604b42b78062911f012479d810c8f5b4304832842c854b386c1528d488e5f157c01d471384623f0212bc2570121187e27e873e847f0f6411f8a088ac30044048453787a23e92288c5df0e2512062ce912688f727144e142d18bda1c94380873c859f0f146338c5313c6026c423429f830a05344358cc684ff0efc823426f8be61eb2136d06904da34dc12f8e1c84db09a412e8d1884d709ac108820f191d09ae64382151a1909966448d090426349212bc26504ae09ac12f826e84d7095c70c82691a2d095e135826d04c2344a123c29f1bd508f62a18c08802308fc008823d07b2095c52890350ea208f211fc23d07b21d2c51a423d87b228dc00889b914a22f2c3ab8bcc837704c42f082cf1dc9031e0988129138d01ee063807a831b168c41540358a2a1134260401187b20634008904b154500461ec843b086202144518187087a0f441db823f15de08f4123801105e63692008c72f0e661cdc0b4843d07a20f6c1ec83b71652131413f8011037610845e58035111e2f1a123c08504f2008c6d8423d887a0f6411e82cb048e1a1a165c3db07b21faa11fc7231f420ffc3cf8db91d8e0e9c12f82610c3d06ee2f484210ebd0636218818d0bd20f6c21e808507b230c42bd82ca831b22bc1ec847b07b214dc1ec90371146061c0c6843b115e10f41e883db076e1774168883b0ec6068411f81bb01910b4621e83d91e0e26cc84e88c101960b443a6848085a3144449e423f887a0f6c1ec90bd010a1faa0c6c8a3087a0f441ed83d905a222c40c68561047e2292458c3d907b610f424082d18bd230c42bd8085059706e42e990a284af1d2c4db41bb859617f416881bb037a021412b85cd0c320472457ca5107b222bc240c3d909022f32457d02911531d445e445118a222efa452c3fd1b55228e1e883d9206120ae2f68f411055157e2f6855e914335dc1368cea9137383c68c826d1c41225e44b825f04ce360a44bcced04c233ca415c82b18e122560178fcc89770ffc25d48938d063a02448c12b1359223e2cb812b223e2b9a446c011000e0292444c005112d221e320866e910b1d345114883812a4552423c1290b3a27ba30ac43d1ec1181e25684d7871600fa24cc2490121123e0a6859709310a0e03986770505116e2e985c7147d04d630d813486ef18540f841e78c0e10ec21a8377091e0c2c186830308b629447b089bd0ebe17a42bc857b0e7a1cfc37782770d421c2c30d86e906fa0eb40f3906f170e135a303c377091e0c2c181845b14a23d844de85d310921ca45c38ad8891f0c2c8ad445b8616456c2478387086a0c0c186830b108e17a47b08f970c1601cc33b8cad1baa181c33c81b50d7a2e642938d4308b6374c2418adb016a2492423c84720de3e5c30586771732181e6ec86c71ba916fe38887a10f962692247c30b22b60ddc1858a5107290dde2df8303061a0c2c21a86070e961d5c1c68b25133624ac247875f0bd215e42bd85a50c16) (ReplayFast.packedGroup 6 0x2e44568818507e21ce22a8c3c11799125e2f481c112dd107e1f88ad085f70e2417d43ef8d66174217cc42505f10d46223844911650be625c839285db1c1454a419f875a1be41d940bb8a86218a05cc4fb002901963a980b905da23ec47c8425033e284403285a705f22b444b78b91183a107c5e18c590f4639ec54b881101763122176c75311f2109405c819f1422019428082f915a225bc5c8818507e21c1c1768c59012a23a20cfc753033d0d3e2f08770833f02e4568819f13d102e61a782f911f210942f48ee7092e1d4c60e89e912de2e441a883bb0256164c16388bf07de02e48848c6086a323e473d85e905f222bc2f08c1d13d225bc6248187077604ac2c9855100ae14843458351089622e43778091011e1afa24bc753092e23e4773834f084a27a44b782c70256233c5fc81751db22f3405783c1117d125e47c8ee705f20d3c4578e7b20160f0c048875306a327a44b78c490256025402b852111710d3e47c811f06a20724325834e87df17842128c1d13d20b1c50f8c48869f23e42128ee70ea627a41638c61103a312217cc75311f20d3c2d38be50a020fbc77388fb0e763074568896f07760f9c20f8c590a4e0be46308bcd035e20fa20fc3bb0a0223e404b83cb1e2e31843c887950f2e14ac75587e9100e31243d9858f089a00d42b686d085f30fbc47c834f1dce169c5f2873b12de107c5688e7b0a4e312463080b705f222d220fcad1183a0f9c1dd88fb11f21784212841f17f2125c0a987f516ba31641ee86a31cf6149c7228c49115a31821a7c3ef0dbe1d4c1f7834f02ca106c39d88f90bc215042128c1d13d225bc0c383bb1e421a2c3c886ef11ca304c62448e58bd216942b88e7b17ca31841638501094a241c7dc8a16916b0e04593473b91f217a40e083ef11f20d3c84686df8ea630744f4873b15a10d3e3a98c1d069e27a21f7c75307dd13464728b2687df23e41f786df15a206142d384250bd22f940e0850112de13445e683c112060b1c04b89a11fbe22d2481c8f917ca140454b900b18c242ac5ae44d191f20fbc2f481c112de169c5f285010e521b7c568842507aa2c2c39f86ef0d261344163809713421e7445acc610a563122268c8f907de17a40e0896f0e521b7c56889030bc2080c45a8bf9092e2d721f7c9e911f2067c56884d112de04ac43388cf16ba10cc5fc87971ade3b643bd8c61015e144c0f143e987de0fa45eb40bb81763182483c5f31f910d3e1a78bf89203171c75748fb830a061c55848f9884a01820cfc12b033d19ce04b867291eb2fdc59281f5171d239628b8059153119ce339819a8c730eec31c44cb899602a2467c7290bd23c3c46786ef1935235e29180f291ab147454c48b79e72399a20ac8b708291afe35184dd0d7d233e095886f10e210ca214cc4f01e1067e3248429030a17840cf879519ba31ba466c5ef193115d62f38574919714742c780590cd2113454c8f050919231e2938f5485f3144c2c7805905f219a4458cf670ef110ce1e188b10121092e5f48a9717d907a6098843282cf059c0b081e904951dc63b890228dc32b0c54786e1157522fe04b8c4f1cd51b863349052892f061473486e1092d22d61ee8a4e85f70bbc17d8ade902f119c2818816915f0bbc17f89348177142c05d487b8bce149c79947818bc23af43c086c490f3358c6e3854d1ba121ae6a58cb71c110566284815890cb367c6de8213195120b63b19044904f04c41f5473186020242368c6cf090d1afe35185568d2314d47304681829a061409585e110d6067a31cc7e32089180602b850d01e517c635785d1817241722dcc187077606822d8cb41015e078a1e1c3c3012115f63988f968ad315a42be875318cd15f63ac85688ae3032c2f88e7c8ad3017c615874b185913460e48bbc85070a0c27d4235a14e3e2411a44638b3a015c7ae406980d2016c23187fe895712ac34843af880a1c4474f876a80bf017c1d78a510ea2231a1d7c05f14a222bc632405f80be22d2167c5cf0ba2405a141c0af1d563dba06ac0031a79017e02f88cd073603520c4c4070e0d035606a83ae82b3025c2f184a5026e267a06ac8cd00be062444080d512120564268851d012e0a0c35f415980be23340c4888101aa13440c488811212017c1e888cd081600ec39485e90e7e1cf431c91010306025c2f1814d1fb615a4884860100e6062444089090a3a025c33b88e502b21d2c58f82fd0cd2330c6478303015105664848c670d022c8206ac5e907a2074c517862d1ea614040ac82cf11ca15a406a8fc50ae2204c3d3823511f10b3e63c86ab0d5a2e02141c0b50afa432a0d3c4010e0d03565658b8b11963e2405d405f859e233406a81cb0bd23e5c47283af1ea614040c4888100be242429c80571202069c01d867700e632bc3a58669163d069e47283af1212015c04b8c671716199417880f50ef21fa466e9153213200ec141405f831222040e5811f0ad212942f98c310af61ef435e81871ea6178c02f81a70e461aac7e28c7d1e6d069e25285f30a022e2c3578fc51a0a31f44068811020e20b440188650b61017e2528c310af61ef40e58f530a02162c047809b01220f6c186803b0882017c208888f096e069c05781991ee6203c4088cdd10f205bc2b7814f176e2fca06ac2cf075e035446681890b7217a42b4910909a22394484814d104e))))) (q (q (q (ReplayFast.packedGroup 6 0x352222fc45f1c49125e5dd8a4288bf10dc6db44339c4a0a9c21944578d9e38aa120c2411a3910ce10d8dee885f038c6a5442994b610a43ad875514f910a653c874f14f510965128885144d107e005800500e1106e3a58a2687cb18dc1d442998daa1b6472842478532037412342999a62084468542479aa608446a340ed81da352414a8d4681db0a6412340e781da039c69740e587ca33340728c9687cf0f9c6a043f380523fb21f8c4831c4d0fb621683590c8e17bc216873f21da13721e4c8c7019f15dc54b4087810e011e067804707910a867008df90a9a35ca0bec2a102f90a461f68c8b01ba325a12bc29104ad0fb607080e719cd0fa610a820f1bf9011e02380ce87cf038465542a5854a0a6c14c8d5487cb03b40708d5085830b0471686c31c5d0b0636a86cd1cad064e34182770582430c3948192862318f4143831082c7163c0b143e3986e30fc28a8c4a87a71aac53743c7944e1abc53843c394da113453243c18782291c1ff8a5e87830fcc1f38a54877733a467f854d1a0d0e8e0328c23183e2074613437d804635aa17ac0570b361fa466e82f4828305047e890ce804b0094317435584b6019a1a9c1c70f710d0e03280950136253a040c54301010cae8ab8cfa865319a465742ff984e1aac32642fb8d5a1aac5b842f9a2862ff217acf79125d0a2e209825583961102129cdcf055636a20dfc5fd037d093e12784aa848332f406d8d4a847f153c3cc8fc4841717842f1888083fb06d42ba41d19cce1f3a0e2c54d0981029e3d886508063167c2f28031014e20e42744123824607aa026c413009904762bf811c826f142409b419787b608fa0c0c2872259059e2f086c4828f1c2469f412386a6048a09fc503032d0136460804c80730a2c01c41398bf6183a08bcfef157e03840c040818102444a033cf4111ed01963ac80650ad20be410588f91ec2019c0e2813d03a223ec12a81470651019e10581d111f23d1428085e500ce045c384912b210a049422583431f461ddc09f910902720eec0fe413f8ea604fa033c1d1077623e410582f903a23d1403381170e1244ac842812502ce133421683dd012210cc17a87e2841723e47b082ff11f23d8417d820b03920caa105c1d107760be447c820b225604941a186a90651082e47c8f45084a3d840ea852f05f2415c2f2857d03a2019c129850104160d542f182411cd21d0c3cf8eab024a0fc440187e1108a1294217844b0daa12f2120c9891572090455143559582276461c85d51771082e4e58c0b1746082c55842fb91f23d1429a832a85f3019c17d41d191f23d142808f610b3e0d5425c82f9038a019c17d832903a20d0c1e387f483a323e454b900b03a204e208bc067022d0d5647c8f6105f20bfe0e7832a85f71d4c5fc414787da051a17cc06705f105b602b850d01e9059e1f183e91839019e032856900ce23e42f2859f02ce05b484686051d8639ec54b850102720cac17d82ff0e1244ac84284cd06aa10b217fc75304aa30744f48bcd1892061c09480570b36119c0b58f2b0f0a1e2c2d7880b1d4213943638efe85f723e40b3816d211a167c033832b0bca181428085431db2424443382ff015e131c1e180910ab20254092842883ff18cc338416d80ce23e42f2859f084a18147b08691152e140419481d5030a0cac09c813d02da02448058255016e1d4c17f8c1d07ce18a2033c8f902ce0bec2cf806702ea219c415406791f2059c17d83430bca3b0c846842500ce07fc19581fd02710d0e3a98c5883ff1d4c22f41fd894a025c2f188f90b3e1794302850102421bbc3848753183a27a45e682ff030e16e450b81290f221b0c31c8343074623aa09cc75318c1019e2f28ec30b3e29a420d8165019615c474d8e71027221040fe87050e02189435a80670b0607fc1be413f989227a417f851d106104e62f2859f0e1244ac74a813f027226bc2e9887e85f70bec47c84251ec2075409e83c1078f1d4c2a843c191f20bec2128f6103aa0cac19481850bca1d4c62c8a0b05fe3c5c884879718921dec1c484d087771d4c1dd432b8ea625ba17dc8f90bca059c19781c10ea60cac1e083c305f60eee1dd8c1c86571d4c1948185065627a45e68c5918920534496432b89721d4c47c8329225627a460e8c59024a0f9c89443298ea62b4217dc3d317990bbe3cf880d1f59059e032856905f623e42cf83c702ce23e434883e482cf1d4c47c859f05f629a42a185e90bf20bbc1db83bb07861544384912b065604fc8428c1d0652059c7de42ef85f60f1c3a98b9113d2107c177842f0fc23aac8408ad087cb23e42f4842503aa18221e3c75305f623e42cf89e91722117c1f28c5912ce25bc4578497179a1c24895908508ae04941e38c48892f23e42cf8129092e10bc49b8e7b152e02bc6248c610b36015c35788c4892f1f9466e816b00ae39ec624445f877615440ba8c1c87cb178c3a988f917220bec4f4859f0bd20f945e6870902ea44ac8428c1d024a112c59687970ef6201c17786050ebe14040e4896f117e2a6461780af00ae31847418c4887cb23e409482ef08be0f9449b8c1d015e41e445f896e88bf178c47c8639085e30743f390791db21dec381896e878f015c2f486050a02133445c842d012a0f1a0b3c45f0e52059c45b43f193ba04a45df42fb8ea623e424b88f91dce1d4c09e855105f6) (q (ReplayFast.packedGroup 6 0x1aea01ec0610036196c0018683007a01c42208ea90a4a0734294821d021d01c600d801d00061a0c01e8441039a196c31e8ea921ba07dc03b82d11f6e01c410e83ab10a63dda038c5fb021e14b4278807080ef196c341903280e3007400d865b023a151c168805f0b5616243728e310db203aa01ec65b05a61aea010c6830cb606d409a8624803f089c14c401d8436006e01e8003003e018407b801b003a224c35e81b5200a2e6427b84d7004203641c5822f21de10dc038827d01be02e2038cf41051a2152010c003007a018407b801b003a007c26b8b99043e08bc049401d803603dc030803d0006007c34182d7088200ec168801d0c7a08c411790330d6e008408080e88043087c04988bd0a7a13342d080fa803b018401e838b007e000a00dc03d045e03dc030803d041a007c00180710c0e0e141c5803b04820b4410f810f021a10dc00d86bd200a14a467e80ec803701843038241043e043c341829305b209f467e914b21b23d042578529000e007435c83330c8a006c7158d5300ee00846a940718c7a1a0c449864f0d7243d4292885500c201c410f8f77022614b41678437048a043a07bc061007a000c00f868306160c1c18786bd0d76401410f86590cbe03dc2298b99062222542ba857f01fe10e4153411191522f3207bc4a90bde0c1c75384fb09a60c4406d84390552064c63f8c750566320200dc6d900360fc465e40e981d21b6c36b8e2a81d338a436c8e4a81cf30d41f1407184820f9c140843705b100766858d3119160074696403d803e000c213806122b6039c038863d005200f40f7827d01d203dc07e844107560dfc1a382d7076a09ca07bc003003e109c8ad80e70c7a018425680e900e200a40f7827d0d4603b480282d90756437421b81111b2a157c02f8e3105420844075ce491b1a153472a40e98006007c213915b01ce18f4038802903de09f401e84ad00c2087c15b806101da091c8028d1d05b210dc07540e7a2b60184213831101ed037e06f8deb052e37da06fc295053a384205cce2b1c52382465e84850866006a01ec071005207c2010cdfd1c9238fc6c681dd007a07e4221802102361d9200dc0711bde3474715801b1979022e22384490171007e07382990116007c001883300c1022e001801f19fa17bc07483110c7a0184229835104ee039c342821f01be1334264820f060e1fc4861800501161ca466b902d0272108488580fb0a79083e001831101ce456c07bc43f042503ae2128db6811b13bc04640e78006007c31880e70bde0184118827d06f607bc00284c506b2335a074c03f095a0e2c03040e7803e33f40014093812603a471480e7199903a607480eb1979024e68e80e7191501c61f2820f1bdd00ae34e9032803f024c0148253000618f403082ab008203dc15280fd045e0eac86e915903de0e34038801f00560a12152c093045e000c129809300c20aac16680f780520a3c07b409384a6024c14cc2991c5e1b1c71542998d9a1b64729420f87ca0ea2049c0930462456a049c0930006094c03082990656083c80282a5055d083e106863d21ba19dc16d840f086e04542998491079a005c1ca8359003e017c150820f199632842a68cd08127094c04942998462094c00184ad22b6018410f809305d20c64802409380c2024c6db829920090ea61f48cb486cb33bc696854d1a6d0cae147871286330b6c21b832a859b00a4863838d22b10ade1c690c684a70b3415b80610612094a16ec77313c90ade16682b700c20c2480242cd8452000c143863d03de22ac18c8181806610fc00181810abe0a12160c57100ca10a2155c0ed05ba401210fc27b043d0a9621b82e6853310dc16d425384a64012148c757146109ee3a8822d8eae25ba10fc36512d5024e6f78e09055638ba001c09300060b0414c865b043e1612104c65b059a189a072c2a510d5038e07283ed1979036e06d8caa81bf038c06f40038126086411682c50cb608240019164845b153c049865504590906148824084e7229435e4093875209ca041c08304f6024a139c27304620a62212c0dd1a810fb62178e2887cf0f9c6db43a9845209ca153c3a9054e344c0748e14875339040748d2a81b733ec06d8d4081c7038c69780db1aa1038e07480e319cd03fe25c80ff195503b6076869884e709cc1d482998532115c71643a984e60ea416043e58b8208441078cce8427084c6d0428590f2017a139c3ed0aa209cc0308303061a10b42608285098e14fc29d846f086a0eac212813507ca44f45e24425855e1fb42688425012e2df43a58b7e8aa31544216457f995633ec0748dc8898f191c3848fb68983131c26083a9a0120ea22bec1ed03d6184c73944dd8b8a137226dc5cf09b515d66858cb501d237ea2b8c95312aa1d344a842139b96084c655455186b208aa142c2850859153e2a78e510d86394a2a7c6c70d9e395a268c9350eae24ca263c4c71c9a1b3c72544c78da61b5c72844c18982393c3618e4c89831b2c3698e56897332e41538cc881bf333464580df192d0aa615484b91a8e0a9c6a444b985660ab46f542a99a9e37dc1548e108563394c70b82b11aa512ae10382050c22000c0f74253855e03fc1298da0855f12ac1578dff054e386a255ce111c8e0aac6fb42af856a0abc6f542b7856e37fc6f582b11a8d0ade15b872b0556355215bce1b056e) (ReplayFast.packedGroup 6 0x26408e85e30e962eac0948883108e066c2b48ab70f2e063c4038ac70479024e3a582c680d7019408d403d841e0194049803d0bce21640e08953041e0194049803d0b4e2a5c42c8c27007a21642f38ec30126083c035806517fe30cc4718ab480d7083c03280930bce00f442c81c112a6083c0328093007a169c54b8859184e083c10e80650bce00f42d386050a0221641db822100d5087610780650126179c01e8ec310b22ad2107c093007a216452e81130127087403285e7007a169c3028501152e3b0c42c81c11cf60edc107874b03ee255461480b703ba2f7c1108b412016024c3fb8ee1035f0e2458340938e9607dc05b81dd17be06bc49386cd10a20e240494221816e061404a909b03c5087601e885903fb1d6408e41dd88ce16642fb81530e1e16dc42d403d807a192c0e981fd03ba08664c28065139d077601e821903fa192c0e981dc843300f432581d303fa1d644bd41fd807a1a442c5864b0392074c29a8f45076e07f42b4821900ca1784095889f1569086632581d30427044c52e42118ea629720fec03d0a6a3d14108803d0a6a3d140fe86910b16192c0e481d31cf6084c2b48a2b13da295c09686f70bee053423c870d14bd084e1db821304321d3c53b421984321bdc3a78a3684331d3c51b912512621e1c3df834484271d3c4fc41fd807a14d47a281fd042315a432581d303920edc340820f80ca1d2c55b41fd807a0f5429a8f450eb215a42a0864b0392074c4f6814d0bee39ec52b8a470d22162c1e08a5f1f521c3439187a10f4e208c43e84670e92296435383c883ef30843a58c1e819f033c74c41a39ffa1d1c0d7413985e21abc37f40838be6053c3888f990f0a202c11d8820807b020c01e85e70a4e10f43054083807a04e404181fd13ba243473d89d50a1a0edc4f483d107b20f6c21e89cb136e268c7b08187012a017c35585e10262068c3c8876310160bbc1f7905d03ee2622100c74b1399036e1ed809111060042041c139007a179c73d83b703fa0f441ec83db087a0244305875f1ec20044280857b00be0514094808312de256406d894b201a251420881bd015e258c4b7894b0bc204a423386ab09d620b44064083812a33a4269808306f907de05781f683fb04e401e83b703f30f6c21e80911ec200444d5805e83ef072c4734139827207664c3874b130904e609c89151cf6298c02b803d07b2065c21e8f6100be0514096803b14c601cc33b8a05036719a46524139807a179c73d8197087a182c7b0850100be032c09c81938e9629c209cc13902871d2c48b4139825a1bdc2ce80570cca19ec3b480fb8ade1c7a065c74b14c900f62f38e7b0bf200f41e4852709522a5c3058f4503b215cc2bb8e990366032c3d581fc807b04cc03281f70266019401e81d51ec215a473d812b01f604cc01e81d51ec215a473d81390286064a01ec13300ca00f40fbc9cf03bb01940d0c74b13a100f60998065007a254c0c9c06503031d2c4aa403d826601940c98c2700ca39ec60f8c330d5606842b480651cf6307c23380570a420edc01e8ba902523be40b580950f0a1e1c5a0880b0ec6402c272876f17fd00f601e85b3030106860328c330d56119c02b8521076e06820c0c06507aa0f740c08bfe834304ac2f0816b1e561fcc3c241938266019473d8139028615a40c9852100ae0194231874b0ffe0c9c3be907b17be0684600818700ca05ac01e812917550686032900b0b623b620a1c0650286064e3a58c2883032d0417b80e48287148403283b708c61d2c3fc87631d2e1ff4772818717560f54600403d80ca0edc1ee912b1682049404a816b10e200f209cc0651d4504ce08d8a5d023b1d2c52f411b8eb2044e3a98a7c81ff119c02b850d0f5103ee4a98c1f184e050c55a40f79f2a3dea022c0451d3103a64648ead01d103b639183a681d73b2416f40e98a261db2072c0950829038e2cc8ed6807b00f40d040df85ea1e5201ec19b0bc200f206dc91512de247425d894a818329f452983ff13ed02e630984a080a70bec02940ad80b611d2049ca851de62bda03dca7d14d6298c53783d31e9501de4e88681156d017602c8cae8087017403d403d9cf215a2015c52100ae0062010c0c1225d007e4a98c1f0a2e308a00ec01d00aa01644ea401d92b2016c486401b94c6016c4c240038036007400f80030042086414382c30625008610c82870fd60b0c1bf84aa803f006c00e801f082e01da00fc01b0006007c11380ad0531007e00d801d05aa007a00ec01b004200f4111802b0266010c7978003003a0c5c18a8277200a0ac421f86c71b9d00f600d8021008600ac01e8f491e5e196c14c403d80360894010c02b003a000c010821f007a0a24001801d0042024c10f403d8482036c21f83168043006c110802b0006008401e40ad8d0602b201ec01b04420074120821e805701840158303060e000c31e81ef11560602015c0610036000c01e802b003a087c049829900863e4c1c383f28057006c11280610036080400e8003043e038c12084d30a7e00ec1688459005602a2049c4ad048100f601e8003202a006a01ec227003500867fb801b0d8200840729004803b000c01e801d095900f6030803d003a006c186830909560dfc1154077a0320a62038c68504fa18f473a403d8036000c01e801d202a0a6201ec01b0cb6000c341803d058a))) (q (q (ReplayFast.packedGroup 6 0x2020c6c58f1df5050e2ef814283131c8c7a740598a0601620c0c001051505e609e818c80d3166c034415d85fa232a0a1c6f7114504be290846281131604044412784d60992090c3d1076904763ab8c1c80df0a4403787570ea20dfc10f85dd17f21c5c1c58b2680df1d5c23680ed038e0dfc19b8003200a1d4460e8bf9077e2d7431a8441010a2c9c17581f51b3e4064037888f051e114208dc52517d1044e3598e0281e30efc001401f8136155434b801e81df144c11040ed87b20386000806081bf1d5c4e740db90ea2eda05ec7ef04a23f5420f810c81672b0c7d78be881630fe438887230d5a02c2054c2f700ae148407240998b8e15ec05e40938aa6017a040c2f7013202dc25280f10cea1dd42d98fb080fb11342c78467047d016622685df015100f6528897e803f3e3c01a4001807a0edc00f80810126000411c81d3163a017c105854100b217a41e883db1ea618b404885010022026c09880b3089a408c40d881f100e1e6c744807d227102ce6248c41180a17d425281870e463bc42de407d830e23ec08f8c0e80b300f400f809300022c74105805f03a602041db8c590bd20f641e88a510ebe18b40a28bb9181601644ec857b189a04c480687bd0d562f9c35e8b7d08222872000c093000201f430a890880fb00f4040800112ba024c00f83b70bd20f441ed8a51087a3e5c4a58091121a01f44ac40938102007c0328001007a0edc4a98c23186617a40e0832f139e307c0498c2b1e8a3d8429781c9184e2ad42328185101a204c3b187a7222e3e845a083d717fd024e032832f183e07044e78c230256024c84983a2812701940e4834f030a2ad2040c01f076e07e42f4801f00ca00f41db80db03820cbc06f85691e8a3d8429781c90126178c3a581f713a230a455b8599016602045d540df8bd2036c19781c1003e019401e83b701261d2c61089d1103a30a408f807681b7007c0328001030102ce7a28501076e0f7438480910136048203ec18700f902c63c688ba810304a444f407d889a04ac0b38e910349007e000803d003e01f404040a988ce2182040c91514fa28d42f481c1065e26141088b1d0c5a29d4096807a80fb07f400f8001007a17a4528843d1f2e3d8402f81430c5a1d2c5368a65130e29c489283ea803f0f6410983d903f900060008615003d016662c89d91582302c3d28bb8803f00045288001003e016402f803d01b201f40a283db087a02a40488011222204c4674407d87b2000202cca51007a29ac1ec80d907b617a421e8f53032e02a450a805f130a05147cb9111025a298c02b844d1906124c678401f80022944000803d076e007c1e883db0bd210f43af8f530122017c7cb858b0a02004404c85df0dee016403e8ee50376206c2dd8187100e11ec25f407d92fa1a5c3ce405980221bdc1db812d0ca5007e000803d076e220406d803d110200041ec83db0bd2065c21e8f970dee25fc5368a61025a17d43868479029e053451e89f11092174c1c290a2800300f41db801f0b4e016406f8c2311ba236446d8c3314ba025c7738be5156a14041e58185184e3c5c24e852b0f221e543cb8bdd183e3aac3e987df0fd2201c0c48b7301c230ac09e8ba9010202c405980ef07be2ffc12d872307fe03b41d28fd7063e159c2b6856f0e921b1c03e848b00021ed2077c15d1d36169c5f2852b007a1ca428289af0bae189439986b5049d020601e8c2314ba025c2d38ee7156a06141db83cb184e2f942958c1f1e2e1e5c40380e11856213c3bd87911d5614040d680f107fe1b640408bfe81c300d47ef8697226a2ea206fc11300b3007c2d3803d076e1d643a58c2514be237c47080970bd23b9c3af8be5156e14041e5818518523c5c29587950f2e30843f4878f0ef6201c427866521962dd408d8c2d027a037c5d5808107be30044398bdf02ba3a6c0ff80ef00b205ec2744059991e01640708b0706023492077cc2101de01640d740818b4e2f9429580d90a0217a404b85e3007a17e439483d70102175c5a0873305ee1a5c87d81e30dba34e425180af0d4e3f2c27f411b8cca166404b85e3089a19cc77d8511006a12fc097812708d211ac37a86f10d2a129a06fc1790cc501ae0c2849c803f01ac08e8c3302362ffc39185f5139e00f461180d9076e29742f18097030e3c5c3c887950f2e1e6c3c7877b0336007c60f817100ae15a406f83dd1752029c018812918d60bd42de844b096642143998c90833729742f185f5139e066c2b48f450a0214ac17f419b812e178c2a081670b7a241c22584b1184e3a0c7c29104823b01ac0d0820f00d6046c1db819b07ba047404b81fb0ad23d14280821d0446061c78b87950fd233743a581f70cca2eac02b915319a5088e5cf882917f508767a28501012e178c2f491090e962eac6008c2902523b5409087950dde1f041a241fb812e45543a58baa8337083c035811b076e0f7c0fd8b41013215a42ef811d025619cc0cd87950f2e3374403886f029208745ed8381160908762f491090e964434614420f807a024a06fcf450a02036401e83b707be2d041a1912b0e120494842819b0896037a089c0650225046e035811b139e00f46118a5d012e178c1db85e907ae0f545a08ba90252066c3cb8807041e307c884910d184d083e04b88291751046e03581a100d600f42fc83b707aa1ca41eb8b410126) (ReplayFast.packedGroup 6 0x17b408d81bf01120d2c33040d58096102403ac729079e2404216827d0765012e39483cf0096102c73f81911201012e39483cf009610d421f80cd17de09dc4e986e90f76012c21a80cd079e1ca45f7827713a612d4028873f0bd210fc30180cd2016079c39483cf0e7e274c2e185ed0cfe003437480d704ea1c2c0da90af00ea00440899005158a02d43c48ce4819b0f3c66b90cd0859012e02580510199034e23884730a7103361ca807f94a2456a025c051026a0f3c02880d500fe033480590a521ce012c1ca8a51028e04ec06941478b52457a069d0a50a7e034c8a8885282833b3466b413b836a07c206ac05101aa04d60e1839482272584499896d0226250a06ac6c100a20e5406a8ea7026a06d432b813b0e16150c2d185ed0f9e399c32c858902ee1baa09dc051036a04d41e7842d0282045e13e812081ab01441ca8a510276402c21b814714a23cec10280d5022e087a0a3c4b7200901d603a814682830d34199413b80a20e541e7813b0e520f3c0dd83b10b961734028839514a211040bf865d028106ee028839514a20f3c006813b0283401410f82e90282004456281bb080e1d020a0c0750281011e2fc85430b3e3d142798046844b2a7c54d881d1539088e55d805b0dc1081e48286491231077605b81dc83cb1dfc51a40cd80fe03320ddcb8f12da23d48748ede801b081c102861b001a0cca0cfc98b155a1c5c48f414794fa290c48a89f7144a1c441914141828e27da013c0270281051e52181471449002e009800a8277168c111813a8017002c0028968828f10040fa8df080a30f3c01d8385071601442f281e10e520792028c051011b01d453e875114f101d63ab874b14f5014601d838b070a0f3c2f6872900a207840f2405180a206ec03a840d158901d601d85ed0e5201440dd854306160e44042838b070a0f3c03a82dd200a335c168900b0f9e04a40cf8281158a17f40c7846d047a0ec40a3821f063612d41b88e71037e02341128c5505e21652112d03f203a1b240a787850f8e0d9c1b482b5053a361203ac729070a0644112405183760e44042838500760f3c0c285ed044e0f8420581e105a2402c3e7869d0006401416e8129224e420403a858b0b361e8447f8bf518aa311c66e81a7046a19b40b5821f00a2317a113c03b0bda1ca41c58385079e079616887cf04fa067a03ad01d207e1674200807483230f3c1249017075a064425a41bb83ca06ea112c03b0bda335a0f2c1e5007617b41c8808507160e141e78cd70e521c040cf8249044a165c14842258bfe07e414890050802449a0f2c1ad042200ec2f687cf0d3a335c382900b079e0b441f08729072202141128a6904620eac0f2827d0c4a089c7ab8471093e0a44280848e844f0e441c58fd1069108962c591270521088e32383612176156400384551d9904ee2d1864702061574766813b06ee396a007c00f0d8108865728aed0cd22ec210ec75713d1084e0a688c2841f19ac57c4011835a08440c2805f03fe066c09880110772163429187570ea22d6441a8fb518b21bbc04780950896234c04841fd87b615820edc1db0005004613d805f041e04c4008858d0bfe1ca41e88003078a02441868a4f037606143a881fd03f2054c10981cd08820f84759832108ba1bdc62c42138022017c0ff81bb137a07f61e88751070e07f2108c751201d083e0ff819a8417269c4cc8837137d07fe02f8751071a03b40d6900f03fb1d5c4f4814d1d9e21b43c0829f0dde140428c844b011e214c1468c5883f71d5c55841db878a0242008c18300be00442ee85ff0ea21d5c0dd821f179a04c482287910ec63aac41d8faf1bca07e428785190a3e318462c8c491d6a0e1c80290b5052106ee3ab8751037500462ff833700220244076805f0b1a1d443ab81bb071a0a440958ecf0dde10b43518c590a323c1c66f8ef683772b440d6c5ff00de0182021c4130085037e0d6819a818742a4539406f80de0e4403780c3038617fc06f83db035f06bc0cd41a1877a000a01fc03f21da10b206fc06f0186037c218822a81bf2cec2e985c72145030e1c6806f8342037c2cb85ff0186019403785dd03b60b040dd914483b7037c0d085ff018601bc0ed87b9058201943a8852313ea300206fc06500de037a078c757175101be14880c301e201bc2ff85970bba087c0dd81f98ea21d5c5fc41bb9f32337441e85231d49065e3a8894680df01bc061829101e2065c3ed80850bba1d4438b8aee81e30a440d08129018617fc07883d11db202bc00183c50122219c1c2821f200a456c174814900aa1e2c3bd88d681e3068414880c30bfe087c07881af800606b61de81838ea20472078c5dd0bfe0edc21e884903060e7c1c2915a8023004407841a180de066e2ff903a832f1d4449f411b883217b473382ed0c49030e0cb8291034201bc23687510eae2f342cb85dd0336030c08d8f991086337441e8ea50a3e146460385251819046e0cd8bd913ea147c28c811b17c5066e2cb85dd03363e644218cdd182220f42878ea483372f640cd8bec834b1a8c21641a1838e01bc3dc8a4105221d443ab8d4d179a30740cdc50f13e901460288f3480df01bc0cbc5ff00c102660e384130f7a0264379406f8bfe01bc14880ed0bba1d5c3a8838b02aa0dfc0cb821e82ab104c0e38154832f2c9c38b8bf880fb140c03e40818a0e)) (q (ReplayFast.packedGroup 6 0x44ac02f400d80e617a4028837f071a0f6c106800b001a011c0ec8055004e1d2c52183f905fa012c4fb81cb18623d4c7cb84950ff6298c066c6690177335421a8cc280970bf402a85e9145a03a402f8a6f1e8a44ac6b091090a4e18fc746402781fa294a006c05100e617a41bf838d041a002c48b8a5514fa261c01380550096199c4fc81cb18623d4c7cb84950ff6330c21a8303001a3352039c08d00a20dfc1ed800b00e6033405d8187043e01543a8874b17ea033c02f8709085a1a8c05f8c55024a1f52067c14f1e1e1a3c37781a518a902ee3a580ba819b0e3406b407380160f6c028808d06fe0e34039818701ae033402a80cf00be1c2406e8c6917ee3dd417e878b0ef610b435188d518ad03760d685dd0b2e067c0a6817309c607e2067c37f07b6152c0ff8bf7029e3c3c34786ef034a315a066c22d12d900fe01f897512ee25c4388831d057501ce60d8bd9129a27342ee871680a30f6c106800b00a210d421f8303019a29442f4875f1ea63d847cb849500be051403980cf003a0374086810f044232ba087c3bd02623282086cba3180a04c40d940dd944a29f45298a6307fa19a466a40cf841a01cc06780dd0e9607a45678bb3210e41ac4dc40dd81ba1c3407986e3206103ce106820e81bb0834039894d141e199c65740cf841a01cc04f871b03ca011c02a812d194903361ed800b019a037404640cd80160f6c08b808c80eb046c001405187b6083400580cd00a203cc5288395003223ec067820d14a20e5400c85e900ea26dc49e8bcd15463e840a687a1114e33745df815b22122ec203ac20d14a20e5400c83bd021e01d4088810d131104461de83ff05fa117a03ac3bd041a29441ca80190bd217e448e890d07fe12ec094905f00be162c7b0843700e9043e10689e912de0436094805505fa35f465e835d1b6d033e47d8ba31296272c558812902921e143c38eab0ec643147b78ed3181e02bc0678c0a81e7014406683db0016037605d81a1022102ee60e8751183101463a5805080eb08341ca8e2504660de480c80bb2115014600580cd02760144087820d072a00642f48075154a26e449f866705fa0154074810d178101d61ed80cd02760144005810f030e08341ca80190bd20ef4445805f0a86167c7a28f610a0210dc089807500aa04a40b58ef90f161dec04382fd01e5021e04780af01ba09041ae8d7c80eb17a42fc820d00ea199c17e8e2b0cee27cc80c91090e2a193c16d808705c1044e487891f0b3a04a444f85e312be1a8c3c19164821f08341ca80190e962acc5d2894d139a061409480550b3a3c540b58b7b00be1e1c608859f0ec62a5c7698c0c80a303341ed800b024e04ec06683db0016043c09a874d0006045408983bd00a226d209ac1af026904ee06683db0016294408b413580060ef45e54127835a0476001905502370ef48144117800640a41de810f8e96043a08ac003077a2a82089c003077a24ea087c11d18350336106800b019a0e5404685e90032043c53e80c114a624544fb89850e4605347d080550f421e9c66e887d02e6056c2b28a630e9244241e9410f841a03341ca808d003217a4005871b008e03f43a58055041a009c4fc866701d229c4086d1091e7d03f63a58a5481cf28dc43989f8819b29440464075931626a41fd82e91c490066000801880a33e840a690b88097245c522898702a642da01fc3ff07f227aa013c2fd122d00662088254801b003450c83fd1489005e8068942801b00341fa840314a9003650d83f9144d002e005830d00a20f3c01f8409001e00348ad400f83a61102006c03f06fe1024006800b061a01441e7800f1cfe1724124882502be17341a5836f05b2110407c80fd0202031400181270c8e0d8424d80e7003202340cc8d99042a35fa007c3cf007e10241bf800b06a6003c00686ef061a1ca402880170bda023480280d7004e0bac02590ed22a20d84784868d0cd22c34623404b8bda19dc2d089b0804f066c10885970252449c2a287850f0e33747558763107a3dbc7478f07015e0ab415982b90546023c280810f004e36146b882091aed00fe007800d00a200a61ac8394802f017c046801101ae3b3c562400f80a229448ad800b00a2005c33b81cd14a20e1c1c6800d061a0f3c007840b007e4544014888f200a0bac432400f80160734025400d801a0f3c03a842d081201440078394801b01d466b85e9079e10b421b84090816002c1868051071a005c33b800d22b600fc13e90c90052043408a8b99200a0b9c432400d879e10b4186888f001a0a04090404b861a1f42023c9170e962452005c00b06b2002c1e7842d001f0d1c08b400b879e012c204800b087e033402385e91ec2003c3e740478016012c21f8387008e17b414387ce81af0a4416e40478812033437787b900be087c046801105ba1f74562400f8d4209dc385832d0759002e0258409001e0924412836f05b20dcc1e786431cfe219c394800b070e035c02386ed1201035e43383cf03ae110206aca050e96281a044c9990e96266a007c04b08120f3c8058729001602242fc85e907361f3c00790d701aa150c2cf8f4505a2074406985890f06058206ac3cf0096102404485e90f9e1a8406a870b065a16b2044c04b08120f3c220900b01aa0e1c394805103ae1ac42fe8ed902ca0ecc1d8824d0dd20dcc1b786ed0a86) (ReplayFast.packedGroup 6 0x468ad8011011a00341ed800b007e31a460c8723003a0e341bf8bf50e22012c1fc802110ee1d243568155171900860e389e5029e23fc1868cdd0f961f0c5c680990086017c23f80208097279439188ff07b62b341ff864901a2017c35386ad0d561c241688b8d18be10b44298e67018a450201fc011011a00341ed830d0096071c028803f00ea0dfc80e903f01ae0554220814f200a0f840fa836b0f9a1ebc0fa866705d6085a010c0a102563cc4010405187b6002c1c6811c80970044046804b0c560f6c005905500ea0dfc0c390d3207e035c0a8859d00be417c3848050809702341ed838d0006046c01fc01100164152008d15b011a004403783db0016012c3ab805506fe00fa02ac395030607e410885dd0ea2087433e884b22663122028c125085a1a8c05f404b87b6002c1c681ae807f060c0d09038803b06845e4400d8016007401f804b001a00ec1c280850722167c7a285011862014402a8129010e25145fc8aab08fa0ffc039876b0b362f9c2988be0810f14042cf859d155201ce09483bd030e3bdc44f91270f0a16bc2f183ff20223ec41254055a0b226fa028c9bb17ae250455381290b3a061477b87850f0e3aac3b190c51da62f4c2938bd0801b012c006805106fe2bcc3a58af480a300742f48a51007e0004006805100aa01cc2cf8f61186210fc04380b51f421e8466e874b12522bb410988a7161e442458c4087830e2c9c4958a8f15de16740a68129077a05bc4238785010e3da2039c05f007e178400e805500a2061c5288001001a0e5403980bb01822bb447e8a8c8183061c38c8a81077a222a05dc0bb029a2a3a02ac01d14a200340444051803a012c01f800d0016248c578805115c601cc0948b011506167478a81851dee017c3c287871e8a3aac3b190c51da62bf42938afa809700fc00e800100160d8c025803b071602141c881e10b3e3d1461882d1066201541de831d1c7a0fe41fb898b15a2053c09487670f0e1efc1a0405580aa053c09480c10e96252c55884050ed6449c605859b0a623012060c94d183a2acc3b381850f0a1e1c7558763218a3b4c60885271819015610089ca8097007402580fd00a902d63a58a8c80ab012c01f8055030e00745288001001a002c02f80b5029e04ac05d83f90e2203040e58c3103ce15ec0c08f0f1d7a1bbc3c28787085a24043e387630d3a06dc1b387fd22ba0e8408c40c18c92053c1038f0f0d1e1bbc0d28a88817724ac788868f0dde069458b40b594a2022202ac00d00162c043a58b02807f01541c2803f148602ce3a58a44807f007402a803b0b3e0e44042838b070a002c6188027007e02cc4fb80c114fa16fc7d740b38e96039a01fc03f130d01ce0e581e70031015600680d48097007452883630729007600583db00960e14042801d092e06845cb401d80960c2c042801d07b6002c04680550342017682a8c1880ab05a40d688430b2e075c0fd844107c2449a025c00d22b50076006801d07160e341cb401d8016003400e83db009602141c880550eae06844e5405583422722028caf1070e263a025c00b001a00740258b0107b60684576404b87b60034005804b0eae0684575404b95fe1d34581401d97360e444c287571305003600680730bd201441bf820d00160174025801d00aa02d405d8bd701662aac0e58c311ea63e5c24a87fb06522f82059c3ff01663e8205dc05100e6003402e804b003a015406180b50bd2083400582fd0176072c6188f531f2e162c24a87fb0ab6052c65783030cd22dda05dc38d15620fe406686770ff619e405d40cd9f2e39ec21b843f158232fc04b818b113a347a061c4051fb202ce32487a100be337475c401d8bd20dfc1c6820d00161d2c4e589bf05fa0fe40598989039630c47a98f97092a1fec4ea801d019902ce005838d13961c8c0c382fd06fe26fc26a820d04163f640688303114e1b1c4ee91090cee1fec00e8cc2809701740288073001a17a41bf838d041a002c05980b5129625141fc804b123a072c6188f531f2e12543fd801d0186335421a876105d6330a025c94b0e4625142f480d100961aac2cd89632212256205ac74b00b902ce3a5890c80bb0144039800d0bd20dfc106800b019e017402a80b317f2307417e80b515a2072c6188f531f2e12543fd8329189102d60a78faf01d21e846308cdd2212056c62440b3801a002c0288073019e017402a85e906fe0f6c10680dd0166199c05a8aad039630c47a98f97092a1fec65740b586fe199c17e8055041a176407480b517da2da488483030cee1fec66140b380160f6c028837f00e60034067805d01ba01542f4820d029e02cc0e58c311ea63d847cb849500be1fec788871d195d02ce02a8f750f0a3aac19388690f161dec17e8667212e1bbc21686a311aa02ca06ec05517b20bf43338f750f160c9c3bd8869212e1bbc21686a311aa303202ec00b00a201cc00680cf0bd20e3410689e90cce03744c581cb18623d4c7cb84950ff601744eb40dd871a002c4e689e90cce0dfc80f89c107b6054c1fb80dd00be03f61ab912a81bb3f5c3d0882f0f3e200c2c8871f0dde10b434986a313b6147404b81c50ed5033e2f4837f071a0834487896f128e053c2ce90270cce012c48f81cb18623d4c7b08f970a02125402f87fb12b6016c47986fd12ca149c4af404ba022090c0a88047824a)))) (q (q (ReplayFast.packedGroup 6 0x16942f4800b01220b9403d84090052335a03fc9db0c922b0a026c03d03a61d7c2d28001001e2ba458e803b00be004c00580910736013400c8761017a0b94255807b181a2b545f4407b813600b41df89cd0096301a01ec001001e0f8458e81d30ebe16945748f530a5e00ec02f801300160244044812b0c9200f41cd804d00321d8405e84ab0bb601ec588881d163501ee03d874b161d01ee81188150fa6202c0c484e715f900b66be802d1a39004e1c8807f071a004c03d8a510016076c046407b88760834005838d0fd601ec1c6809d0046083400585ef11561374851409d80f6083403c407b80f60e3410681cd00160afc815857c8133083404f866914c501ee1c6820d001601ea011c0a50016024421e80ed013202b401983d118ee008a04cc099007602ac00580ed1e82157a04cc0ab001603b47a08e6d0abe029403c800b01da39b421d80ab1e820274048805f01320f4413c4099816a226c04c854d114102d613082670b0d02ae21e80a507a2002c04880ab004502961e8843d014a027400580ed110e024421d80b38d0e02ae005835f043600ec85f8007000a03b459484fd01921cd441581950841029604e81fd01560f4421d800b01da3d0400080910abe023401d805f02620afc03c80a481570f4400580ed006610f404e8091015a02ac63b843b0d0d02b644481791071029644b8d7a813b0b2c39987370076027419a40a18002215a04cce1f1a29024e22d80908117002c18240878b8a113a03dc7eb03d600bc12b4015974e01945194013942240f2004ca13088a00242cf8f61108a05ec53440098116005400486210c46004c30e8617206617a404c874b0142024c344807b0a4e1a8c05280870c1502862f480150012004c005862d014a01ec47740998bd20054004844711da2264344807b0a4e3a6435180650c163f340e988dc812723b43ac88d08117185c30e86230c4240cc4788001095e1884311861700161a945e2842c810f041407c808a80f70054222844919b501d62698e6080e7059420881bc80df159c07d405d8d9a1b5472c4027827a17b41c4802680ab0974675854d1a29014613482631aee1534705404b8a2a19a437e40478c92011c121404382563c746ad403f8bda3c7a013c5a30c8e1e0c85d81028043178477281311d2500763778709012500462c886f702623592006c94d0e96252a005c0110076003458e80850716002c1ed801d00060ef406f805c803b0044006803b163a0232008c00d00222c7402f81d3003a00845028a510bd22ba44cc8e9d0c5a2c54587881d1631008600e800d00222c7402f81d30042009c2f48ae91d3a18b419d803f103a1d2c58d403f8e962c4201eca89150e19e440b8a8a804f2c7402f8001061a08e44fe85e915d2437c3168677013e27fc0138a0080432c740e980010472294457490df132213d433b8dda803b00340088b1d00be0074010803d0086164c095803f030e0dfc2a081d300020c342f4800f15d23d4c74e862d07c21404324804900962f8440e8bea8097053c0568ab9189231043b087230e2209bc06d404997ce316461c8c4d029e1c4433486fa808700fc1c681d30bd22ba474e862d13b227a44ea89dd0e461aac09f403f86fe0e342a081d3163a000418685910bd2003c574875f1ea63a7486f83e10a021254021812b0c92012401f866b0df900fe2f481d31d3a418c3a5814f0e1e074c3af8f53092a15ec2f4862d1d3a2ba4000830d001e164400582230cce060401f404983a617a474e8ae90092410402d8ae903a617a474e8b090ebe3d4c24a85010af618b4000830d001e002c387814f007e3dfc0c08abc80931d2c61d40438086423c33590e480871d2c4ed403d80420dfc1c6800d00222c7402f81d3061a00f44c28a43029e17a45748e9d0c5a29ac53e8a6314de1c440b1403d80420dfc1c6800d00222c7402f854103a6000418685910bd22ba43af8f531d3a18b486f8501092a027c01e90130166053c065805b1efe064a01fc3e10846107435e881903ea0dac3e3885d0e3e1bbc21689010d3a06dc12c80491bda381414d8df2807b00f44be8981004f113403e86cd1c65008600e800d00222c7402f81d300020c340108395004e00fc2f4800f15d23d4c74e862d00320f8428080430c9219e455c86fd1581010e4db89d913aa209c4ee403f807e009c1ca8b1d00be074c00085e9001e2ba474e862d00320f843248acf044900fe0138b1d00be2b3c8264027804e261451a8b1d00be04b40e985e915d23a74316807a804f0e5458e81450e362c7402f81d3000217a40078ae90ebe3d4c74e862d21be103c1ba8495013e1af4013812d03c9009e6c08d971aea05f46cd402194a2004200ec00d00222c7402f81d3061a002c00e838d06fe008401389cb17ae04ac0a785e915d23a7460580ad1809009e1bf838d03a60004186800b0bd2003c3af8f531d3a0f8424a80f3040204ac324802706b635a2013c5e90c5a00540e9875f1ea612542bd85790aee00041868e9d15d210b4480873d0e4a009c0c081b70d7a01243308e66804f1d2c1114021963a017c0e98a5312f228e4387814f0bd22ba474e862d149629240b18a4c803b00340088b1d00be074c000830d001600745288395028a17a4007875f1ea63a7400c83e1092a00846b480f30cf219244e54021818e224200ec00b004d) (q (ReplayFast.packedGroup 6 0x22c46144025806601843ac874b007a39ec0fb8e7b011e1bbc52f804712aa0264290802b004a133c384836c80570bdc52f808f000217a42d38ec3152e01d455b8c290e7e03bc0ab8729077e0be2012ca5f185a17844aa852105ee02644e8802522461f7402b812b00562adc0728c6d0156424460040479b1614d451089d11e8a2adc61681850aa63a44663403d811e1bbc03085e90eb21d2c163869721e200de19781f70a2a1e742b4870906a900ce0308001014210b439380330c7a28a2019c0330e961d6403080a10e523004000842d09a601d473d8f450b4e07dc52f8c2d13a2061c1df85e1007a04ac795805712a900ce3a58759006601840508729180200042168a5f077e00dc0238049001e14d401e80ac8093025417b82371a3900f652f864b0392073c03b4037800234c404a800f0c9607240e78535156e27447a28681185900ce03080a10e5230043938001085a28a4163900914be0efc04d8d30805b10ac5e68753175100a634b8c1f185641cc226858f006a177c40288090f1e1edc78c833f04e100764a98513184d00665d5874b1751005e37380270e15005661489550a123092007c00712a9003622886d900b9001e00387530e96254a003c74b122a003c002874b0d361a7c003800b002a087c01e893d121a25642cd800d12123d847a281cb0a02149c48e8963029a1aac2338083128a01a41c28928801b003c002874b000e243400a893d0252002c1e2821f0002152c0a28017123a072c1cd8f53001a149c8068963128a1aac03980190592363a00bc5e10016005400780050e9624f41e28007121a17bc3ec88fd0dde335c00640158e961d444b5804b121203b400780050e9617bc003800b121a005c4808cd7001a0efc25d891d03960dfc61889450af602c400a40178e96001c486804b0dde007440a8eab002e00341bf839b128a3f6448e4017921209fc00540158ec206e2007c007001e000400a802907a20e1400b874d032e252c48688431229005e4858913002e2522007c42d0122087a003ca51043d0016007843d007e00dc31e8cfd001e181c21b8033000a0e140168007096a0eb201bc43f001f33f40074033801601ec1c58066805b002c1d6867f068e00b4042400f8092002c3038023001e028c2f48f9721ea18f451d804e805b002c3e48037006600b402f40498016008c001c003009a0122027c04f1a0a1b1c244409180160d640488355007502ee0578f3c816b408c7b18034816714340ee406d870e01b2034c50b00d102b67a28568813f307c0328a6280db0e0c5d4404581c21ccc076809f087a1cd429b80b28083179c23b80d902d212a4293802b008203dc03640418082011202dc5fd00b500560768001015a07f400a40ad81da1d740fe80f0800b0014005403d84b600f2023c25b008d024612d839c80130024048400b80160242012c25b004902ae12d84ca814b293c04840a384b6197a04fc25b110d027612d882a8133096c446408d84b6137a045c25b1e81022612d866e810b096c860407f84b61faa03dc25b03e501c612d81ec80cf096c0f740638d46024202dc1651e710166000863f0e0a421202ac4a30b9e3c6a028c0a30121012e005863a8093021401f400584520e2c01d8085070a096c758825b00ce000c02880550f5a17b40028049005e012c19c8d7704c633b202ac25b20ce4364216405184b6019c001825d04d2096c3d685ed000a00bc019804900960ce4675404d878a0232025c04b1a360974688404b84d2098c7034049898a187a023c6771cf60f3201fc00b00520e7401f87eb085900fe005812300160e7401f83470052001421680470fe2102c0a04047807e0d1c005839d024100fe005833d11560e742af8029012200fc002802f085a131402f802d087e21e41dd82631b5a35742a68db4805b09b40168e3106ca097c6bc854d1c2500fe0058122807b39ec352402d80a201542c34029887610f41e880ed001602443f589df057e1a1a004c009007d006e004820280271bbc031400f8472003c184801b0d7a004c1878b1d03a600047a98ae921be041c08480290cee002c0488de31bbe32cc682848301362c2461c40298d8e19dc00580911a021b0c86a80711bc1006e0e987d68027074c3eb802d047200a4007830f0612074c00986bd1ea619dc04c8109007a1ab43a5801b19c500f620d8a24805b074c3258029001e0c3c18489fb0d5a08e44fe8b1d00be074c005809113fe1a5c02c87d7140100a611c8b1d00be004c4c38593001e0c3c503830905c6074c005809114ca016c3348ae914da0f0c2ef85150d2e12343fc87e91006213425e86dd09461a9c1e3852f1ff21832007c00f163a00ec06a8239001e02640e98b1d007619dc0458dbc801f002c048803d05e6000400783e1163a017c00981d315d21d7c2d28f530a5e00f401480470c9214042c5805f02561504000800b01221d2c024809b009600b455c83bf07363012024c04900322b02023c00b0122011c3a589d8808f1a5c3a589d513ba1aac02c4029807a2c7400081d30ebe169457490df00be004c0058091005204ac7d982f31b7500a601e8001001e0f840e9875f0b4a162c5748b1d0076017c009800b0122013403f8029008e0bcc03d404787c2102c20483251352011c1ca402980262c7402f81d315d2000400783e1007a013403f803b0ebe) (ReplayFast.packedGroup 6 0x136402b8709005a00c40538c8b192632441de84ed0e5a2ffc0c7823c8037178c25284c3100220144058cdd09ca15b42b1816e803317a4032812b0b26006404f91091cf60cbc613801d1846001c252904300361bbc0c380a10e522ffa00cc12b0bc2019405a8c23002e1bbc2a9881b103e3a843bd83270f360064003852100ae24bc07a86d922a500660328a21156a06140ce40178bc2019400080a1085a1ca40318bff077e12ec55a8a210152003a00ac00900260864030813300ca17a461986a70d56309c88483c903ee308c00a8569089a00d47b18166802b04cc03280610bd2002461986ab184e44240fb86a707921ab45b986cb0d8e1b34009821900b23d1426c852f0e12001c0168031014e015c09488b91912323c1e287310ced004e030813300ca17a40048c330002169c77381c117ca2ad400385010026308c04b8017184e44240fb801521e21a5c00f813d003200b4363803c803f00240998065186601842f481c1000e3b9c55a85a717ca14040098c23002e309c88481f7002a0bdc34b80970ad200a4839801f005a1bbc5858bfe803304cc03280090026308c03085e918663b9c55a81c1000e169c5f28501002e309c88481f7002a1a5c87880970002016409e802d078a34cc51d8d34802f025c35581590daa055a00ac1330012019461980610bd2070400380131846025c2d38be50a023b9c55a801517fe077c394869301421bbc3ce8569027a00b40138bdd00d63f640a983ae802b04cc0048065186601842f481c1000e004c61180971dce2ad40c283ff002a1b1c36180170f3e1d8c4018f17006a0ef42b4813d0059005e04b80651dce2ad40c28fd903562f742b68017004e15a200bc0350f26063200ac00902660194619872300c23b9c55a83ff0bd207040038013184606140688bdd002e06ac2b78749002a21d200bc00902660194619872300c23b9c55a85e901a22f740e080070026308c0c2879f002b1d8c78b83bd00d9004e099806500c2169c5f28501001230cc2f481c1000e3b9c55a8e7b152e07dc61386ab016e068c82e87751026078c3d388e91f8e2ffa004c74b0eb2297c3a580610eb200243328c211cf60b1c2f491091852129419789550e3a1b5c36386cf02b2178c04b8ab709863b9c400880513a2202c66e878f09ca154c2b685690ece00460928129225600b2004c0610bd21d643a58a5f002e0b1c0089109065e30a44aa800913a23b0c55b8159016e04dc36a8a0280131d2c3ac8a5f002e0b1c03085e900220cbc4aa80971f2e442400a85a5003200040b481d5002615a42a180590012016c5ef80210e1244ac638812508961b247c087868043006403085e900220cbc7cb816903aa1694009856900b20004004854300b60e4a009c0610bd200441978f9702d207543a5875912aa44246148a5f002e0b1c2f1812b028600b400d8187180205d45858c9f0025006e09585410bc63b4c6ad87910dde241c39080a080231d2c00b82c70eb2297c03085e903ee00840128c2d003602843948c010056004400781c10392274473b8ab680231d2c3ac806114be005c16381f7004a30b400d80a10e5230040c3815d02e2004458389d1071e00b2015c60b1d9614bc4e8817112a9006e3ac874b004a30b40fb8017058e1bbc2888e9710be166440d8ea100360632012c0210eb207dc2cc874b002e0b1c28a8a5f0bc6006403080010bd201647a2800909b214bc06986ef0e1225540168097004a27447618027156e2f7c0c281531fc6069c42e885f16ea3aac40186b703520154859402580ae04a43b4806f004900863ac81f70b321d2c52f8017058e178c00c8061000217a461480210ad23d8402c8f450012136429c86190e12070408581c9020200b44e88ab70252120411a889f07c22dd41de80eb09323002010c467094a166428a844d00fa1b0c7af40178e961d6452f801900c200042f488e900c6024c73d8c01085a07dc0c38017011e01444aa8033185200ac4e88ec3156e06c45ef8027185a00841c1802c806739ec79485271e8a1182015c52100c21d643a5812f0fee1ffc015877d0d9a05b200bc75900c239ec0fb859900020064031842d0dde1d2c4748c010126029452f85e910f6137426d8c29089618fc280853508ce121c3fb87f90ffe3a5c193877d002e3d847658c2d0aa6274200bc74b0eb2255440585f116ea01842f4802b0d9a00cc4e88ec3156e06c45ef8383002d00ce4aa816920f618040ea80bb17bd00ae40585f116ea119c2cc905d124e13940578ab70b6a3cf47738c9f17be3b044e840258b3a11dc02b815b09b21e2c19386ef1d4221a4071801b8ad61c7a00cc74b00360b1c34b802500661bbc03080010bd21d6452f809b0056255428e80371d862adc0408c29221207dc3ce8569027a006401ec3c51a6234cc05c808c806f1d2c00d82c70eb200cc01589550a3a297c04d86970dde27442ce80370e12010c61640378e961d64019801b058e00ac4aa82f714be026c0128061000200b41e28d3107323472015c74b0eb2297c04d86970dde01842f48036803700cc37780610eb21d2c52f801b001e362c29a8a2113a23d1455b8ecf1859006e3a5875914be018473d81f70b3217a404a82f70a4200ac4e885a71d862a5c55b8c2901de02cc0ab83bf078a2f7c0298c01003600b2015c52105ee0254020805701ea))) (q (q (ReplayFast.packedGroup 4 0x6a003c009002608640998065186601840008015011e00640038097012a308c05280631cf610b426e887b03ee112c613859b00ae04e407f86ab003723145b98569015e1c2400f4019802a023c00480130432018409980650bd20cbc0fb8017184e047c2978ab51e8a18142b485770256006461185152046152440a84a3050500662f4852f1e8a0cbc15e88cc802f002400982190266019403085e9065e07dc2cd8c330bea119c00c86911442167c55a8569029a06142a080170dde154c40a8eab10421d14791401989c2002400982190266019403085e9065e07dc2cd8c3318460e8c2328569101e3d840088cdd03923bdc55a40158012004c10c8061026601942f48c33003215a47b08f45002200540078535065e07242978c2303ee2ad461385e308ca06147f0401580c204cc00480651866004c10c80190ad23d1400a8c270a4e007200ac0130266018400480651866086400c856901b200447a285010b3e00542f480010036308c73d81f70b36015c09c88c516e602bc00f87091f0d007e099806500c239ec0fb84670012004c10c859b1ec207547a285010002167c619802d01062f7479e809d012500460048013043204cc0088060803b004c0998061001201946198219003215a47b080d903aa3d1402c80150bd200042fc910903ee) (ReplayFast.packedGroup 3 0x4cc0328c330bd2004c10c80070d2610b439f86ef0e522ffc008800f002a005c613401580ca047c2978ab51e8a3e842b484f90f3d0046099800900ca01842f48001000e1a4c39f872917fe061c36986cf0daa004c10c80150032309c88481f700ae03d43bb87790ec61fa466e8cc722a615a4008892e803300540048013043204cc03280610bd2000400386930e7e1ca45ff81870e4210b437786d30d9e1b0c36a8019013e39ec6118d5b0f8a15a4384802c8033166c02b88b102d900560048013043204cc06c806100ca17a400080070d261cfc21686c3011e025c6118e7b10f613740fb8c270896166c02b813901fe)) (q (ReplayFast.packedGroup 2 0x2a002c007001e03b40058045000a003c005804501da022c01185ef0aae1c9c26e80870012022400686110d72146c01c8010800b0214002807e8023003c02280ed01161cbc03c4005800a17ac01d400f88760382000c00b06aa0004005803b00e1000600086411df90026017863700f5001e00480610002) (ReplayFast.packedGroup 0 0x1c01f800307160002001c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25782 : (runProg 6 (evenMask 217) (s25782,get4 s25782 0) p25782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h82 h92 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s25782 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5081 u78 78),Z969,Z969⟩,⟨Z1589,(R Z5716 u127 127),Z1589,Z1589⟩,⟨(R Z2457 u16 16),Z7537,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4040 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,Z5195,Z1131,Z1131⟩,⟨Z1850,Z6570,Z1850,Z1850⟩,(R u49 Z2694 49)⟩,⟨⟨Z388,(R Z4708 u127 127),Z388,Z388⟩,⟨Z1228,(R Z5370 u124 124),Z1228,Z1228⟩,⟨Z2049,(R Z6927 u16 16),Z2049,Z2049⟩,(R u126 Z2978 126)⟩,⟨⟨Z613,(R Z4914 u78 78),Z613,Z613⟩,⟨(R u92 Z1441 92),Z5566,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2235 107),Z7233,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1020 92),(R Z5109 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1623 u127 127),(R Z5760 u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2516 113),Z7628,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,(R Z4244 u124 124),Z285,Z285⟩,⟨Z1155,Z5242,Z1155,Z1155⟩,⟨Z1889,Z6755,Z1889,Z1889⟩,(R u126 Z2778 126)⟩,⟨⟨(R u65 Z446 65),Z4785,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1266,(R Z5407 u127 127),Z1266,Z1266⟩,⟨(R u56 Z2068 56),Z6975,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3105⟩,⟨⟨(R Z695 u16 16),Z4961,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1471,Z5603,Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R Z7311 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R Z5133 u78 78),Z1063,Z1063⟩,⟨(R Z1675 u128 128),(R Z5799 u124 124),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7770,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z334,Z4488,Z334,Z334⟩,⟨Z1178,(R Z5289 u124 124),Z1178,Z1178⟩,⟨Z1966,Z6823,Z1966,Z1966⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z506 u78 78),Z4838,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1328 u18 18) u28 28),(R Z5470 u124 124),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7059 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3209 126)⟩,⟨⟨Z808,(R Z5001 u127 127),Z808,Z808⟩,⟨Z1531,(R Z5637 u127 127),Z1531,Z1531⟩,⟨(R u109 Z2314 109),(R Z7340 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3566⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨Z1099,(R Z5157 u78 78),Z1099,Z1099⟩,⟨Z1781,(R (R Z5851 u124 124) u127 127),Z1781,Z1781⟩,Z2626⟩,⟨⟨Z359,(R Z4587 u127 127),Z359,Z359⟩,⟨Z1199,(R Z5339 u127 127),Z1199,Z1199⟩,⟨Z1996,Z6872,Z1996,Z1996⟩,(R u49 Z2898 49)⟩,⟨⟨(R u107 Z554 107),Z4884,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u82 Z1353 82),(R Z5518 u124 124),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u43 Z2211 43),(R Z7177 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5044 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,(R Z5677 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2336 45),(R Z7388 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u81 81),(R Z5089 u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1599,Z5727,Z1599,Z1599⟩,⟨(R Z2484 u128 128),Z7569,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1137,Z5200,Z1137,Z1137⟩,⟨Z1859,Z6719,Z1859,Z1859⟩,(R u113 Z2719 113)⟩,⟨⟨Z398,Z4745,Z398,Z398⟩,⟨Z1235,Z5382,Z1235,Z1235⟩,⟨Z2053,Z6947,Z2053,Z2053⟩,(R u126 Z2991 126)⟩,⟨⟨(R u45 Z634 45),(R Z4934 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1447 92),(R Z5574 u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2241 107),Z7240,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3434⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3722,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u92 (R u82 Z1026 82) 92),(R Z5115 u78 78),(R u92 (R u82 Z1026 82) 92),(R u92 (R u82 Z1026 82) 92)⟩,⟨(R u64 Z1629 64),(R Z5773 u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2523 49),Z7654,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4304 u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,Z5249,Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z6767 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2789 56)⟩,⟨⟨Z471,(R Z4796 u124 124),Z471,Z471⟩,⟨Z1281,Z5423,Z1281,Z1281⟩,⟨Z2079,Z6980,Z2079,Z2079⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z746 u16 16),(R Z4978 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,(R Z5614 u124 124),Z1497,Z1497⟩,⟨(R u107 Z2277 107),(R Z7323 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R Z5139 u78 78),Z1070,Z1070⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5815 u124 124) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z7777,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z4528,Z343,Z343⟩,⟨Z1184,(R Z5300 u124 124),Z1184,Z1184⟩,⟨Z1972,Z6848,Z1972,Z1972⟩,(R u56 Z2847 56)⟩,⟨⟨(R Z511 u78 78),Z4854,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1336 92),(R Z5480 u127 127),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7098,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3237⟩,⟨⟨Z812,Z5007,Z812,Z812⟩,⟨(R Z1543 u62 62),(R Z5644 u124 124),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u109 Z2320 109),(R Z7364 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3574⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,⟨Z1109,(R Z5167 u78 78),Z1109,Z1109⟩,⟨(R u43 Z1792 43),(R (R Z5867 u124 124) u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u56 Z2647 56)⟩,⟨⟨Z366,(R Z4620 u127 127),Z366,Z366⟩,⟨Z1207,Z5346,Z1207,Z1207⟩,⟨Z2020,(R Z6901 u16 16),Z2020,Z2020⟩,(R u113 Z2928 113)⟩,⟨⟨Z565,(R Z4893 u127 127),Z565,Z565⟩,⟨(R Z1384 u28 28),(R Z5531 u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2216 43),(R Z7183 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3335⟩,⟨⟨(R u82 Z929 82),(R (R Z5055 u124 124) u127 127),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1576,(R Z5686 u127 127),Z1576,Z1576⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7489,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R Z5095 u78 78),Z996,Z996⟩,⟨Z1604,(R Z5737 u127 127),Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z7597,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,(R Z4120 u127 127),Z249,Z249⟩,⟨Z1145,(R Z5219 u124 124),Z1145,Z1145⟩,⟨Z1875,Z6727,Z1875,Z1875⟩,Z2731⟩,⟨⟨Z403,(R Z4755 u78 78),Z403,Z403⟩,⟨Z1248,(R Z5389 u127 127),Z1248,Z1248⟩,⟨Z2058,Z6960,Z2058,Z2058⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z663 109),Z4943,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1456 92),(R (R Z5585 u124 124) u127 127),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2245 43),Z7269,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u82 Z1030 82) 92),(R Z5120 u78 78),(R u92 (R u82 Z1030 82) 92),(R u92 (R u82 Z1030 82) 92)⟩,⟨(R u92 Z1652 92),(R Z5782 u127 127),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2549 113),Z7658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z302,(R Z4360 u124 124),Z302,Z302⟩,⟨Z1164,(R Z5265 u124 124),Z1164,Z1164⟩,⟨Z1944,(R Z6775 u16 16),Z1944,Z1944⟩,Z2805⟩,⟨⟨Z478,(R Z4812 u127 127),Z478,Z478⟩,⟨(R Z1302 u81 81),(R Z5442 u127 127),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2086,Z7004,Z2086,Z2086⟩,(R u126 Z3201 126)⟩,⟨⟨Z750,Z4983,Z750,Z750⟩,⟨Z1515,(R Z5622 u124 124),Z1515,Z1515⟩,⟨(R u45 Z2300 45),(R Z7328 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R Z1089 u81 81),(R Z5143 u78 78),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1754,(R Z5825 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z7787,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z349,Z4560,Z349,Z349⟩,⟨Z1190,(R (R Z5311 u124 124) u127 127),Z1190,Z1190⟩,⟨Z1984,Z6854,Z1984,Z1984⟩,(R u56 Z2853 56)⟩,⟨⟨(R u43 Z528 43),Z4863,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1343,(R Z5491 u124 124),Z1343,Z1343⟩,⟨Z2177,Z7139,Z2177,Z2177⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z822,(R Z5020 u127 127),Z822,Z822⟩,⟨(R u126 Z1549 126),Z5655,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2326 109),(R Z7368 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3579⟩⟩,⟨⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R Z1121 u18 18),(R (R Z5177 u78 78) u127 127),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u107 Z1818 107),Z6007,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z377 u16 16),Z4652,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1211 56),Z5352,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2028,Z6910,Z2028,Z2028⟩,Z2949⟩,⟨⟨(R Z589 u28 28),(R Z4904 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1389 92),Z5544,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2225 43),Z7203,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3372⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z5065 u78 78),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1580,(R Z5695 u124 124),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7504,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u82 Z1016 82),(R Z5103 u78 78),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1612,(R Z5744 u124 124),Z1612,Z1612⟩,⟨(R u113 Z2511 113),Z7601,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,(R (R Z4180 u78 78) u124 124),Z263,Z263⟩,⟨Z1151,Z5236,Z1151,Z1151⟩,⟨Z1885,Z6742,Z1885,Z1885⟩,(R Z2759 u62 62)⟩,⟨⟨(R u1 Z411 1),Z4768,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1253 u120 120),(R Z5400 u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2063 56),Z6969,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u64 Z3053 64)⟩,⟨⟨Z688,(R Z4949 u124 124),Z688,Z688⟩,⟨(R (R u92 Z1465 92) u124 124),Z5593,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u43 Z2250 43),Z7278,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1034,(R Z5127 u78 78),Z1034,Z1034⟩,⟨Z1659,(R Z5793 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2553 113),Z7679,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z310,Z4452,Z310,Z310⟩,⟨Z1168,(R Z5282 u124 124),Z1168,Z1168⟩,⟨Z1961,Z6809,Z1961,Z1961⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z495,Z4826,Z495,Z495⟩,⟨Z1313,(R Z5453 u127 127),Z1313,Z1313⟩,⟨(R Z2098 u120 120),Z7027,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z773,(R Z4990 u127 127),Z773,Z773⟩,⟨Z1520,(R Z5629 u124 124),Z1520,Z1520⟩,⟨(R u45 Z2309 45),(R Z7335 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3553⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨(R Z1094 u81 81),(R Z5150 u78 78),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1771,(R (R Z5836 u124 124) u127 127),Z1771,Z1771⟩,⟨(R u113 Z2613 113),Z7843,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,(R Z4577 u124 124),Z353,Z353⟩,⟨Z1195,Z5329,Z1195,Z1195⟩,⟨Z1992,Z6864,Z1992,Z1992⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R u107 Z545 107),(R Z4873 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 (R u82 Z1348 82) 92),(R Z5500 u124 124),(R u92 (R u82 Z1348 82) 92),(R u92 (R u82 Z1348 82) 92)⟩,⟨Z2203,Z7160,Z2203,Z2203⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z827 u78 78),(R Z5033 u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u126 Z1558 126),(R Z5662 u127 127),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u45 Z2330 45),(R Z7374 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1126 82),(R (R Z5184 u78 78) u124 124),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1840,Z6185,Z1840,Z1840⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z381,Z4676,Z381,Z381⟩,⟨Z1218,Z5364,Z1218,Z1218⟩,⟨Z2043,(R Z6920 u16 16),Z2043,Z2043⟩,Z2966⟩,⟨⟨Z602,(R Z4910 u78 78),Z602,Z602⟩,⟨(R u92 Z1395 92),(R Z5558 u127 127),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2229 107),Z7218,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3394⟩,⟨⟨Z959,(R (R Z5072 u78 78) u127 127),Z959,Z959⟩,⟨Z1585,(R (R Z5706 u124 124) u127 127),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7532,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5083 u78 78),Z980,Z980⟩,⟨Z1590,Z5719,Z1590,Z1590⟩,⟨Z2476,Z7543,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z226 65),(R Z4048 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1132 82),Z5197,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1853,Z6714,Z1853,Z1853⟩,(R u113 Z2708 113)⟩,⟨⟨Z391,(R (R Z4728 u124 124) u127 127),Z391,Z391⟩,⟨Z1229,(R Z5372 u127 127),Z1229,Z1229⟩,⟨Z2050,(R Z6928 u16 16),Z2050,Z2050⟩,(R u126 Z2979 126)⟩,⟨⟨Z618,(R Z4916 u78 78),Z618,Z618⟩,⟨(R u92 Z1442 92),(R Z5569 u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2238 107),Z7234,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,(R Z5110 u78 78),Z1021,Z1021⟩,⟨(R Z1624 u127 127),(R Z5765 u124 124),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2518 113),Z7634,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,(R Z4252 u127 127),Z289,Z289⟩,⟨Z1156,(R Z5244 u124 124),Z1156,Z1156⟩,⟨Z1890,Z6758,Z1890,Z1890⟩,(R u126 Z2780 126)⟩,⟨⟨Z455,Z4788,Z455,Z455⟩,⟨Z1267,(R Z5409 u124 124),Z1267,Z1267⟩,⟨(R u56 Z2069 56),Z6976,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u45 Z3121 45)⟩,⟨⟨Z696,(R Z4963 u124 124),Z696,Z696⟩,⟨Z1479,(R Z5605 u124 124),Z1479,Z1479⟩,⟨(R u107 Z2272 107),(R Z7317 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R (R Z5135 u78 78) u124 124),Z1064,Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5804 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7771,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z335,Z4496,Z335,Z335⟩,⟨Z1180,(R Z5291 u127 127),Z1180,Z1180⟩,⟨Z1967,Z6824,Z1967,Z1967⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨(R Z507 u78 78),Z4844,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1330 u28 28),(R Z5472 u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z809,Z5003,Z809,Z809⟩,⟨Z1533,Z5638,Z1533,Z1533⟩,⟨(R u109 Z2315 109),(R Z7341 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3569⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,⟨Z1103,(R (R Z5162 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1782,(R Z5854 u124 124),Z1782,Z1782⟩,Z2628⟩,⟨⟨Z360,(R Z4588 u127 127),Z360,Z360⟩,⟨Z1201,Z5341,Z1201,Z1201⟩,⟨Z2009,Z6875,Z2009,Z2009⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z556 107),(R Z4886 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,(R Z5520 u127 127),Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z7179 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3322⟩,⟨⟨(R u82 Z920 82),(R Z5046 u127 127),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1573,(R Z5679 u127 127),Z1573,Z1573⟩,⟨(R u45 Z2338 45),(R Z7389 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u81 81),(R Z5090 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1600,(R Z5729 u124 124),Z1600,Z1600⟩,⟨(R Z2485 u128 128),Z7571,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4109 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1138 82),Z5201,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1862,Z6722,Z1862,Z1862⟩,(R u113 Z2720 113)⟩,⟨⟨Z399,Z4746,Z399,Z399⟩,⟨Z1238,Z5384,Z1238,Z1238⟩,⟨(R u56 Z2055 56),Z6950,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u109 Z657 109),(R Z4936 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1450 92),(R Z5576 u127 127),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2242,Z7257,Z2242,Z2242⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1027 82),(R Z5117 u78 78),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u64 Z1634 64),(R Z5776 u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2525 49),Z7655,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4337,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R Z5255 u124 124),Z1161,Z1161⟩,⟨(R u109 Z1930 109),(R Z6770 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2795 56)⟩,⟨⟨Z472,(R Z4798 u127 127),Z472,Z472⟩,⟨Z1284,Z5434,Z1284,Z1284⟩,⟨Z2080,Z7001,Z2080,Z2080⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z747 u16 16),Z4979,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R Z5616 u127 127),Z1500,Z1500⟩,⟨(R Z2294 u124 124),(R Z7324 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R Z5140 u78 78),Z1076,Z1076⟩,⟨Z1731,Z5818,Z1731,Z1731⟩,⟨(R u49 Z2588 49),Z7782,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z346,Z4536,Z346,Z346⟩,⟨Z1186,(R Z5302 u127 127),Z1186,Z1186⟩,⟨Z1973,Z6849,Z1973,Z1973⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z512,(R Z4856 u124 124),Z512,Z512⟩,⟨(R u92 Z1337 92),Z5481,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2155,Z7109,Z2155,Z2155⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z813,(R Z5009 u124 124),Z813,Z813⟩,⟨(R Z1544 u62 62),(R Z5646 u127 127),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 Z2321 109),(R Z7365 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3575⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,⟨Z1110,(R (R Z5169 u78 78) u124 124),Z1110,Z1110⟩,⟨(R u43 Z1793 43),Z5953,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2648⟩,⟨⟨Z369,Z4632,Z369,Z369⟩,⟨(R u56 Z1208 56),Z5347,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2021,Z6904,Z2021,Z2021⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4895 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5537,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2222 43),(R Z7184 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3337⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R Z5061 u78 78),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1577,(R Z5690 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2360 109),Z7492,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R Z5096 u78 78),Z999,Z999⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7598,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z258,(R Z4164 u78 78),Z258,Z258⟩,⟨Z1148,(R Z5221 u127 127),Z1148,Z1148⟩,⟨Z1876,Z6728,Z1876,Z1876⟩,Z2734⟩,⟨⟨Z404,(R Z4763 u78 78),Z404,Z404⟩,⟨(R Z1249 u120 120),Z5392,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2059 56),Z6962,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z664 109),Z4944,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5589,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u43 Z2246 43),Z7270,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3452⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3739,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1031 82),(R Z5122 u78 78),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1653,(R (R Z5787 u124 124) u127 127),Z1653,Z1653⟩,⟨(R u113 Z2550 113),Z7668,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z305,Z4404,Z305,Z305⟩,⟨Z1165,(R Z5267 u127 127),Z1165,Z1165⟩,⟨Z1949,(R Z6776 u16 16),Z1949,Z1949⟩,Z2807⟩,⟨⟨Z483,Z4821,Z483,Z483⟩,⟨(R Z1304 u81 81),Z5445,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2088,Z7005,Z2088,Z2088⟩,(R u126 Z3202 126)⟩,⟨⟨Z752,Z4984,Z752,Z752⟩,⟨Z1516,(R Z5624 u127 127),Z1516,Z1516⟩,⟨(R u45 Z2301 45),(R Z7329 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3519⟩⟩,⟨⟨⟨Z154,Z3842,Z154,Z154⟩,⟨(R Z1090 u81 81),(R (R Z5145 u78 78) u124 124),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1755,(R Z5827 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z7788,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z350,Z4564,Z350,Z350⟩,⟨Z1192,Z5319,Z1192,Z1192⟩,⟨Z1985,Z6857,Z1985,Z1985⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R u43 Z531 43),(R Z4865 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R u82 Z1344 82) 92),(R Z5493 u127 127),(R u92 (R u82 Z1344 82) 92),(R u92 (R u82 Z1344 82) 92)⟩,⟨Z2178,Z7140,Z2178,Z2178⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z823,Z5023,Z823,Z823⟩,⟨Z1550,Z5656,Z1550,Z1550⟩,⟨(R u109 Z2327 109),(R Z7370 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3589⟩⟩,⟨⟨⟨Z192,Z3881,Z192,Z192⟩,⟨(R u82 Z1122 82),(R Z5178 u78 78),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u107 Z1827 107),Z6009,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R Z378 u16 16),Z4656,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1214 56),(R Z5360 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2032,Z6913,Z2032,Z2032⟩,Z2956⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4906 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1390 92),(R Z5548 u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2226 107),Z7206,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3375⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z5067 u78 78),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1582,(R Z5697 u127 127),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7507,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u82 Z1017 82) 92),(R Z5104 u78 78),(R u92 (R u82 Z1017 82) 92),(R u92 (R u82 Z1017 82) 92)⟩,⟨Z1615,(R Z5746 u127 127),Z1615,Z1615⟩,⟨(R u113 Z2512 113),Z7602,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,(R (R Z4188 u78 78) u127 127),Z267,Z267⟩,⟨Z1152,Z5238,Z1152,Z1152⟩,⟨Z1886,Z6745,Z1886,Z1886⟩,(R u126 Z2768 126)⟩,⟨⟨(R u1 Z414 1),Z4771,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R Z5402 u127 127),Z1254,Z1254⟩,⟨Z2064,Z6971,Z2064,Z2064⟩,(R u64 Z3057 64)⟩,⟨⟨(R Z692 u16 16),(R Z4951 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1466,(R Z5595 u124 124),Z1466,Z1466⟩,⟨(R u43 Z2251 43),Z7284,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1035 92),(R Z5129 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u92 Z1662 92),(R Z5795 u127 127),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2554 113),Z7682,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,(R Z4457 u124 124),Z320,Z320⟩,⟨Z1175,(R Z5284 u127 127),Z1175,Z1175⟩,⟨Z1962,Z6812,Z1962,Z1962⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z500,Z4833,Z500,Z500⟩,⟨Z1314,(R Z5461 u124 124),Z1314,Z1314⟩,⟨(R Z2099 u120 120),(R Z7037 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z774,Z4991,Z774,Z774⟩,⟨Z1522,(R Z5631 u127 127),Z1522,Z1522⟩,⟨(R u45 Z2310 45),(R Z7336 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3557⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1095,(R Z5152 u78 78),Z1095,Z1095⟩,⟨Z1778,(R Z5840 u124 124),Z1778,Z1778⟩,(R u113 Z2614 113)⟩,⟨⟨Z354,(R Z4579 u124 124),Z354,Z354⟩,⟨Z1196,Z5331,Z1196,Z1196⟩,⟨Z1993,Z6869,Z1993,Z1993⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨(R u107 Z547 107),(R Z4875 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1349 92),(R Z5502 u127 127),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2204,Z7164,Z2204,Z2204⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z829 u78 78),(R Z5035 u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u126 Z1560 126),Z5663,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2331 45),(R Z7378 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1127 82),(R (R Z5186 u78 78) u127 127),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1841,(R Z6273 u16 16),Z1841,Z1841⟩,(R u49 Z2682 49)⟩,⟨⟨Z383,(R Z4684 u124 124),Z383,Z383⟩,⟨(R u56 Z1219 56),Z5365,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2044,(R Z6923 u16 16),Z2044,Z2044⟩,Z2970⟩,⟨⟨(R u92 Z603 92),(R Z4911 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1397,Z5561,Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z7223,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3395⟩,⟨⟨Z960,(R Z5074 u78 78),Z960,Z960⟩,⟨Z1586,Z5708,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7533,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u81 81),(R (R Z5085 u78 78) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1591,(R Z5722 u124 124),Z1591,Z1591⟩,⟨(R Z2482 u128 128),Z7558,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z4084,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1133 82),Z5198,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1856,(R Z6715 u16 16),Z1856,Z1856⟩,(R u113 Z2714 113)⟩,⟨⟨Z394,Z4735,Z394,Z394⟩,⟨Z1230,Z5373,Z1230,Z1230⟩,⟨Z2051,(R Z6929 u16 16),Z2051,Z2051⟩,(R u126 Z2989 126)⟩,⟨⟨(R u45 Z622 45),(R (R Z4918 u78 78) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1444 92),(R Z5571 u127 127),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2239 107),Z7235,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1023 92),(R (R Z5112 u78 78) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1625,(R Z5767 u127 127),Z1625,Z1625⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7652,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4288,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1158,(R Z5246 u127 127),Z1158,Z1158⟩,⟨(R u45 Z1892 45),Z6759,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2783 u120 120)⟩,⟨⟨Z459,Z4790,Z459,Z459⟩,⟨Z1278,(R Z5411 u127 127),Z1278,Z1278⟩,⟨Z2076,Z6977,Z2076,Z2076⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z697 u16 16),(R Z4965 u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1489,(R Z5607 u127 127),Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R Z7320 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R (R Z5137 u78 78) u127 127),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5806 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z7772,Z2575,Z2575⟩⟩,⟨⟨Z336,(R Z4504 u124 124),Z336,Z336⟩,⟨Z1181,(R Z5295 u124 124),Z1181,Z1181⟩,⟨Z1969,Z6830,Z1969,Z1969⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z508 u78 78),(R Z4846 u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1333 u18 18) u28 28),Z5475,(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7065 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3218 64)⟩,⟨⟨Z810,Z5004,Z810,Z810⟩,⟨Z1536,(R Z5640 u124 124),Z1536,Z1536⟩,⟨(R u109 Z2316 109),(R Z7344 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3570⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨Z1104,(R (R Z5164 u78 78) u127 127),Z1104,Z1104⟩,⟨Z1784,(R Z5856 u127 127),Z1784,Z1784⟩,(R u56 Z2645 56)⟩,⟨⟨Z363,Z4596,Z363,Z363⟩,⟨Z1202,Z5343,Z1202,Z1202⟩,⟨Z2017,(R Z6885 u16 16),Z2017,Z2017⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z557 107),(R Z4888 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1382 u28 28),Z5527,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2213 43),(R Z7180 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3325⟩,⟨⟨(R u82 Z921 82),(R Z5048 u124 124),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1574,Z5682,Z1574,Z1574⟩,⟨(R u109 Z2356 109),(R Z7392 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5093 u78 78),Z989,Z989⟩,⟨Z1601,(R Z5731 u127 127),Z1601,Z1601⟩,⟨(R Z2486 u128 128),Z7574,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4111 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1139 82),(R Z5205 u124 124),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1863,Z6725,Z1863,Z1863⟩,(R u113 Z2725 113)⟩,⟨⟨Z400,(R Z4748 u124 124),Z400,Z400⟩,⟨Z1241,Z5385,Z1241,Z1241⟩,⟨Z2056,Z6954,Z2056,Z2056⟩,(R u43 Z3005 43)⟩,⟨⟨(R u109 Z659 109),Z4938,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1451 92),(R Z5578 u124 124),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2243 43),Z7260,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1028 82),(R Z5118 u78 78),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u64 Z1640 64),(R Z5778 u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2528 49),Z7656,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4339,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1162,(R Z5257 u127 127),Z1162,Z1162⟩,⟨Z1939,(R Z6771 u16 16),Z1939,Z1939⟩,(R u56 Z2796 56)⟩,⟨⟨Z475,Z4805,Z475,Z475⟩,⟨Z1293,Z5435,Z1293,Z1293⟩,⟨Z2082,Z7002,Z2082,Z2082⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z748 u16 16),Z4980,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,Z5617,Z1513,Z1513⟩,⟨(R u45 Z2297 45),(R Z7325 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1077,(R Z5141 u78 78),Z1077,Z1077⟩,⟨Z1742,(R Z5820 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2591 49),Z7783,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z347,(R Z4544 u124 124),Z347,Z347⟩,⟨Z1187,(R Z5304 u124 124),Z1187,Z1187⟩,⟨Z1981,Z6850,Z1981,Z1981⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨(R u43 Z519 43),(R Z4858 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u82 Z1341 82),(R Z5485 u124 124),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2175,Z7110,Z2175,Z2175⟩,(R u64 Z3270 64)⟩,⟨⟨Z820,(R Z5011 u127 127),Z820,Z820⟩,⟨(R Z1545 u62 62),(R (R Z5651 u124 124) u127 127),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2324 109),(R Z7366 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3577⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨Z1111,(R (R Z5171 u78 78) u127 127),Z1111,Z1111⟩,⟨Z1807,Z5962,Z1807,Z1807⟩,Z2664⟩,⟨⟨Z372,(R Z4640 u124 124),Z372,Z372⟩,⟨Z1209,(R Z5349 u124 124),Z1209,Z1209⟩,⟨Z2025,Z6905,Z2025,Z2025⟩,Z2942⟩,⟨⟨(R Z587 u16 16),(R Z4897 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1387 92),(R Z5539 u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2223 43),(R Z7185 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3339⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z5063 u78 78),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1578,(R Z5692 u127 127),Z1578,Z1578⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7496,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R (R Z5099 u78 78) u124 124),Z1008,Z1008⟩,⟨Z1609,(R Z5740 u124 124),Z1609,Z1609⟩,⟨(R u113 Z2508 113),Z7599,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,(R Z4172 u78 78),Z261,Z261⟩,⟨Z1149,(R Z5234 u127 127),Z1149,Z1149⟩,⟨Z1880,(R Z6732 u16 16),Z1880,Z1880⟩,(R u56 Z2737 56)⟩,⟨⟨Z405,(R (R Z4765 u78 78) u124 124),Z405,Z405⟩,⟨(R Z1250 u120 120),(R Z5394 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2061 56),Z6964,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z665 u78 78),Z4946,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u92 Z1463 92) u124 124),Z5590,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u43 Z2248 43),Z7272,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1032 92),(R (R Z5124 u78 78) u124 124),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u92 Z1656 92),Z5789,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2551 113),Z7669,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,(R Z4412 u124 124),Z308,Z308⟩,⟨Z1166,(R Z5274 u124 124),Z1166,Z1166⟩,⟨Z1950,Z6797,Z1950,Z1950⟩,Z2829⟩,⟨⟨Z484,(R Z4823 u124 124),Z484,Z484⟩,⟨(R Z1305 u81 81),Z5446,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2090,Z7006,Z2090,Z2090⟩,(R u126 Z3203 126)⟩,⟨⟨Z758,Z4986,Z758,Z758⟩,⟨Z1517,Z5626,Z1517,Z1517⟩,⟨(R u45 Z2306 45),(R Z7330 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3521⟩⟩,⟨⟨⟨Z158,Z3845,Z158,Z158⟩,⟨(R Z1091 u81 81),(R (R Z5147 u78 78) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1756,(R Z5829 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z7789,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z351,Z4568,Z351,Z351⟩,⟨Z1193,(R Z5324 u124 124),Z1193,Z1193⟩,⟨Z1990,Z6858,Z1990,Z1990⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R u43 Z532 43),(R Z4867 u127 127),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1345 92),(R Z5496 u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2179,Z7142,Z2179,Z2179⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z824 u78 78),(R Z5026 u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u126 Z1552 126),Z5658,(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u109 Z2328 109),(R Z7372 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3591⟩⟩,⟨⟨⟨Z193,Z3882,Z193,Z193⟩,⟨Z1124,(R (R Z5180 u78 78) u124 124),Z1124,Z1124⟩,⟨(R u107 Z1828 107),Z6134,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z379 u16 16),(R Z4664 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1215,(R Z5362 u127 127),Z1215,Z1215⟩,⟨Z2035,Z6915,Z2035,Z2035⟩,Z2960⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4908 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),(R Z5550 u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2227 107),Z7210,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3392⟩,⟨⟨Z941,(R Z5068 u78 78),Z941,Z941⟩,⟨Z1583,(R Z5699 u124 124),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7513,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1018 82),(R Z5106 u78 78),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1620 u127 127),(R (R Z5751 u124 124) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2513 113),Z7603,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z272,Z4201,Z272,Z272⟩,⟨Z1153,Z5239,Z1153,Z1153⟩,⟨Z1887,(R Z6748 u16 16),Z1887,Z1887⟩,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z437 65),(R Z4781 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,Z5403,Z1255,Z1255⟩,⟨(R u56 Z2065 56),Z6973,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z693 u16 16),Z4954,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1467,(R Z5597 u127 127),Z1467,Z1467⟩,⟨(R u43 Z2252 43),(R Z7307 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z5130 u78 78),Z1042,Z1042⟩,⟨(R u92 Z1663 92),Z5796,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 (R u82 Z2555 82) 113),Z7697,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z328,(R Z4459 u124 124),Z328,Z328⟩,⟨Z1176,Z5285,Z1176,Z1176⟩,⟨Z1964,Z6820,Z1964,Z1964⟩,(R (R Z2837 u120 120) u127 127)⟩,⟨⟨Z501,(R Z4835 u124 124),Z501,Z501⟩,⟨Z1317,(R Z5463 u127 127),Z1317,Z1317⟩,⟨(R Z2100 u120 120),(R Z7054 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z775,Z4997,Z775,Z775⟩,⟨Z1525,Z5633,Z1525,Z1525⟩,⟨(R u45 Z2312 45),(R Z7338 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3563⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨Z1097,(R (R Z5154 u78 78) u124 124),Z1097,Z1097⟩,⟨Z1779,(R Z5842 u127 127),Z1779,Z1779⟩,(R u113 Z2616 113)⟩,⟨⟨Z356,(R Z4580 u124 124),Z356,Z356⟩,⟨Z1197,Z5334,Z1197,Z1197⟩,⟨Z1994,Z6870,Z1994,Z1994⟩,(R u56 Z2863 56)⟩,⟨⟨(R u107 Z548 107),(R Z4880 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u82 Z1350 82),(R (R Z5507 u124 124) u127 127),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2205,(R Z7175 u16 16),Z2205,Z2205⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5039 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 Z1563 126),(R Z5669 u124 124),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u45 Z2333 45),(R Z7379 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1128 82),(R (R (R Z5191 u78 78) u124 124) u127 127),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1844,(R Z6281 u16 16),Z1844,Z1844⟩,(R u49 Z2688 49)⟩,⟨⟨Z384,(R Z4692 u127 127),Z384,Z384⟩,⟨(R u56 Z1220 56),Z5366,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2046,(R Z6924 u16 16),Z2046,Z2046⟩,(R Z2971 u62 62)⟩,⟨⟨(R u92 Z605 92),(R Z4912 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R Z5563 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z7229,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3399⟩,⟨⟨Z962,(R Z5079 u78 78),Z962,Z962⟩,⟨Z1587,Z5710,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7534,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u81 81),(R (R Z5087 u78 78) u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1592,(R Z5724 u127 127),Z1592,Z1592⟩,⟨Z2483,Z7567,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z232 65),Z4096,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1134 82),Z5199,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1858,Z6717,Z1858,Z1858⟩,(R u113 Z2718 113)⟩,⟨⟨Z395,Z4738,Z395,Z395⟩,⟨Z1232,(R Z5381 u127 127),Z1232,Z1232⟩,⟨(R u56 Z2052 56),(R Z6930 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u45 Z628 45),(R (R Z4920 u78 78) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1445 92),Z5572,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2240 107),Z7236,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1024 92),(R (R Z5114 u78 78) u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1627,(R Z5771 u124 124),Z1627,Z1627⟩,⟨Z2522,Z7653,Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z4296,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1159,Z5247,Z1159,Z1159⟩,⟨(R u45 Z1899 45),(R Z6766 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2787⟩,⟨⟨Z466,Z4793,Z466,Z466⟩,⟨Z1279,(R (R Z5416 u124 124) u127 127),Z1279,Z1279⟩,⟨Z2077,Z6978,Z2077,Z2077⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z724,(R Z4976 u124 124),Z724,Z724⟩,⟨Z1490,Z5612,Z1490,Z1490⟩,⟨(R u107 Z2275 107),(R Z7321 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1067,(R Z5138 u78 78),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5808 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z7773,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z4516,Z340,Z340⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨Z1970,Z6833,Z1970,Z1970⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R Z510 u78 78),(R Z4848 u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 (R u82 Z1335 82) 92),(R Z5478 u124 124),(R u92 (R u82 Z1335 82) 92),(R u92 (R u82 Z1335 82) 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7086,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3220 64)⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨Z1540,(R Z5642 u127 127),Z1540,Z1540⟩,⟨(R u109 Z2317 109),(R Z7363 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z1105,(R Z5166 u78 78),Z1105,Z1105⟩,⟨(R u43 Z1789 43),(R (R Z5861 u124 124) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2646 56)⟩,⟨⟨Z365,(R Z4612 u124 124),Z365,Z365⟩,⟨Z1203,Z5344,Z1203,Z1203⟩,⟨Z2018,Z6892,Z2018,Z2018⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z558 107),(R Z4891 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1383 u28 28),(R Z5529 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2214 43),(R Z7182 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3326⟩,⟨⟨(R u82 Z926 82),(R Z5050 u127 127),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1575,(R Z5684 u124 124),Z1575,Z1575⟩,⟨(R u109 Z2357 109),(R Z7393 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,(R Z5094 u78 78),Z995,Z995⟩,⟨Z1603,(R Z5735 u124 124),Z1603,Z1603⟩,⟨(R u49 Z2505 49),Z7576,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R Z4112 u124 124),Z247,Z247⟩,⟨(R u82 Z1140 82),(R Z5207 u127 127),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1869,Z6726,Z1869,Z1869⟩,(R u113 Z2726 113)⟩,⟨⟨Z402,(R Z4750 u127 127),Z402,Z402⟩,⟨Z1244,(R Z5387 u124 124),Z1244,Z1244⟩,⟨(R u56 Z2057 56),Z6959,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z660 109),Z4941,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1453 92),(R Z5580 u127 127),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2244 43),Z7262,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3439⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3735,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u92 (R u82 Z1029 82) 92),(R Z5119 u78 78),(R u92 (R u82 Z1029 82) 92),(R u92 (R u82 Z1029 82) 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5780 u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2530 49),Z7657,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨Z1163,Z5262,Z1163,Z1163⟩,⟨Z1943,(R Z6774 u16 16),Z1943,Z1943⟩,(R u56 Z2797 56)⟩,⟨⟨Z477,(R Z4810 u124 124),Z477,Z477⟩,⟨(R Z1301 u81 81),(R Z5440 u124 124),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2084,Z7003,Z2084,Z2084⟩,(R u126 Z3193 126)⟩,⟨⟨(R Z749 u16 16),Z4982,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,Z5619,Z1514,Z1514⟩,⟨(R u45 Z2299 45),(R Z7327 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,(R Z5142 u78 78),Z1083,Z1083⟩,⟨Z1746,Z5823,Z1746,Z1746⟩,⟨(R u113 Z2602 113),Z7784,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,(R Z4552 u127 127),Z348,Z348⟩,⟨Z1188,(R Z5306 u127 127),Z1188,Z1188⟩,⟨Z1982,Z6851,Z1982,Z1982⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨(R u43 Z522 43),Z4860,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u82 Z1342 82),(R Z5487 u127 127),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2176,Z7137,Z2176,Z2176⟩,(R u64 Z3271 64)⟩,⟨⟨Z821,(R Z5018 u124 124),Z821,Z821⟩,⟨Z1547,Z5654,Z1547,Z1547⟩,⟨(R u109 Z2325 109),(R Z7367 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3578⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,⟨Z1115,(R (R Z5175 u78 78) u124 124),Z1115,Z1115⟩,⟨(R u107 Z1815 107),Z6005,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2670⟩,⟨⟨(R Z375 u16 16),(R Z4648 u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1210 56),(R Z5351 u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2026,Z6908,Z2026,Z2026⟩,Z2946⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4902 u124 124) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R Z5541 u127 127),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2224 43),(R Z7186 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3351⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z5064 u78 78),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1579,Z5693,Z1579,Z1579⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7503,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3708,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1011 u18 18) u28 28),(R (R Z5101 u78 78) u127 127),(R (R Z1011 u18 18) u28 28),(R (R Z1011 u18 18) u28 28)⟩,⟨Z1610,(R Z5742 u127 127),Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z7600,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,(R (R Z4179 u78 78) u124 124),Z262,Z262⟩,⟨Z1150,Z5235,Z1150,Z1150⟩,⟨Z1884,Z6739,Z1884,Z1884⟩,(R u56 Z2750 56)⟩,⟨⟨(R u1 Z408 1),(R (R Z4767 u78 78) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1252 u120 120),(R Z5396 u127 127),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2062,Z6967,Z2062,Z2062⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z676,Z4947,Z676,Z676⟩,⟨(R (R u92 Z1464 92) u124 124),Z5591,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u43 Z2249 43),Z7273,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3455⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3756,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u92 Z1033 92),(R (R Z5126 u78 78) u127 127),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u92 Z1657 92),Z5791,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 (R u82 Z2552 82) 113),Z7678,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z309,Z4444,Z309,Z309⟩,⟨Z1167,(R Z5276 u127 127),Z1167,Z1167⟩,⟨Z1956,Z6800,Z1956,Z1956⟩,Z2832⟩,⟨⟨Z485,(R Z4825 u127 127),Z485,Z485⟩,⟨Z1307,(R Z5451 u124 124),Z1307,Z1307⟩,⟨Z2093,Z7007,Z2093,Z2093⟩,(R u126 Z3204 126)⟩,⟨⟨Z772,(R Z4988 u124 124),Z772,Z772⟩,⟨Z1519,Z5627,Z1519,Z1519⟩,⟨(R u45 Z2308 45),(R Z7334 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3534⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨(R Z1093 u81 81),(R Z5148 u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1768,(R Z5831 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2612 113),Z7791,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z352,Z4572,Z352,Z352⟩,⟨Z1194,(R Z5326 u127 127),Z1194,Z1194⟩,⟨Z1991,Z6863,Z1991,Z1991⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R u107 Z542 107),Z4870,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 (R u82 Z1347 82) 92),(R Z5498 u127 127),(R u92 (R u82 Z1347 82) 92),(R u92 (R u82 Z1347 82) 92)⟩,⟨Z2202,Z7155,Z2202,Z2202⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z825 u78 78),(R Z5028 u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u126 Z1554 126),(R Z5660 u124 124),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨Z2329,(R Z7373 u16 16),Z2329,Z2329⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R (R Z5182 u78 78) u127 127),Z1125,Z1125⟩,⟨Z1837,(R Z6169 u16 16),Z1837,Z1837⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z380,(R Z4672 u127 127),Z380,Z380⟩,⟨(R u56 Z1217 56),Z5363,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2038,(R Z6919 u16 16),Z2038,Z2038⟩,Z2962⟩,⟨⟨(R u92 Z594 92),(R Z4909 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1394 92),(R Z5556 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2228 107),Z7215,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3393⟩,⟨⟨Z958,(R (R Z5070 u78 78) u124 124),Z958,Z958⟩,⟨Z1584,(R Z5701 u127 127),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7531,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1019 82),(R Z5107 u78 78),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1621 u127 127),(R Z5758 u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2515 113),Z7614,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z4228,Z276,Z276⟩,⟨Z1154,Z5240,Z1154,Z1154⟩,⟨Z1888,Z6752,Z1888,Z1888⟩,(R u126 Z2777 126)⟩,⟨⟨(R u65 Z440 65),(R Z4783 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1260,(R Z5405 u124 124),Z1260,Z1260⟩,⟨(R u56 Z2066 56),Z6974,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z694 u16 16),Z4957,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1468,Z5598,Z1468,Z1468⟩,⟨(R u107 Z2269 107),(R Z7308 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1044,(R Z5132 u78 78),Z1044,Z1044⟩,⟨(R u92 Z1668 92),Z5797,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2556 113),Z7700,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,(R Z4460 u124 124),Z331,Z331⟩,⟨Z1177,Z5287,Z1177,Z1177⟩,⟨Z1965,Z6821,Z1965,Z1965⟩,(R (R Z2838 u120 120) u127 127)⟩,⟨⟨Z505,(R Z4837 u127 127),Z505,Z505⟩,⟨Z1326,Z5465,Z1326,Z1326⟩,⟨(R Z2101 u120 120),(R Z7056 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z776,(R Z4999 u124 124),Z776,Z776⟩,⟨Z1527,(R Z5635 u124 124),Z1527,Z1527⟩,⟨(R u109 Z2313 109),(R Z7339 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3564⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,⟨Z1098,(R (R Z5156 u78 78) u127 127),Z1098,Z1098⟩,⟨Z1780,(R Z5844 u124 124),Z1780,Z1780⟩,(R u113 Z2617 113)⟩,⟨⟨Z357,(R Z4585 u127 127),Z357,Z357⟩,⟨Z1198,(R Z5337 u124 124),Z1198,Z1198⟩,⟨Z1995,Z6871,Z1995,Z1995⟩,Z2893⟩,⟨⟨(R u107 Z551 107),(R Z4882 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u82 Z1351 82),Z5516,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2206,(R Z7176 u16 16),Z2206,Z2206⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1566 u78 78),(R Z5671 u127 127),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2334 45),(R Z7380 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,Z5194,Z1130,Z1130⟩,⟨Z1847,Z6366,Z1847,Z1847⟩,(R u49 Z2693 49)⟩,⟨⟨Z387,(R Z4700 u124 124),Z387,Z387⟩,⟨(R u56 Z1221 56),Z5368,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2048,(R Z6925 u16 16),Z2048,Z2048⟩,(R Z2972 u62 62)⟩,⟨⟨(R u92 Z610 92),(R Z4913 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1440 92),(R Z5565 u127 127),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2234 107),Z7232,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3412⟩,⟨⟨Z967,(R Z5080 u78 78),Z967,Z967⟩,⟨Z1588,(R Z5714 u124 124),Z1588,Z1588⟩,⟨Z2435,Z7536,Z2435,Z2435⟩,Z3660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25782 ok25782)
