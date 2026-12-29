import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29921 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205711) (lf 12117459623978) (lf 3589)) (node (lf 5299825134215644166) (lf 27686640668) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 64053) (lf 7473264323501086) (lf 64053) (lf 64053)) (node (lf 124651) (lf 9018899852973064) (lf 124651) (lf 124651))) (node (node (lf 20573393543) (lf 214345) (lf 8390122004863024) (lf 20573393543)) (node (lf 22053) (lf 17482433756238) (lf 22053) (lf 22053)) (node (lf 67207856) (lf 8739903875619886) (lf 67207856) (lf 67207856)) (node (lf 65919723) (lf 8314938064915468) (lf 65919723) (lf 65919723))) (node (node (lf 28089589389) (lf 26221289530) (lf 28089589389) (lf 28089589389)) (node (lf 25816292496) (lf 7050088977301528) (lf 25816292496) (lf 25816292496)) (node (lf 62232205) (lf 8883532683341908) (lf 62232205) (lf 62232205)) (node (lf 16271059509) (lf 11701384664078) (lf 16271059509) (lf 16271059509))) (node (node (lf 14955029) (lf 13218341486644) (lf 14955029) (lf 14955029)) (node (lf 16930540709014) (lf 13768878748700) (lf 16930540709014) (lf 16930540709014)) (node (lf 126675) (lf 28369779768) (lf 126675) (lf 126675)) (node (lf 66451131) (lf 7330466055086116) (lf 66451131) (lf 66451131)))) (node (node (node (lf 83595) (lf 206101) (lf 15965762908202) (lf 83595)) (node (lf 86569) (lf 12392092166184) (lf 86569) (lf 86569)) (node (lf 17062196791) (lf 6767791512250408) (lf 17062196791) (lf 17062196791)) (node (lf 62247653) (lf 8387367857063944) (lf 62247653) (lf 62247653))) (node (node (lf 7048438653193348) (lf 218459) (lf 16383181627448) (lf 7048438653193348)) (node (lf 8468059687) (lf 14588952197144) (lf 8468059687) (lf 8468059687)) (node (lf 101959) (lf 8879680097648692) (lf 101959) (lf 101959)) (node (lf 29152815) (lf 12113433092108) (lf 29152815) (lf 29152815))) (node (node (lf 40708755) (lf 13770107686936) (lf 40708755) (lf 40708755)) (node (lf 32664022707) (lf 11566088993820) (lf 32664022707) (lf 32664022707)) (node (lf 6020685853485730830) (lf 14522663326732) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8883537143515316) (lf 8600948797657102) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 49100435) (lf 14594750326842) (lf 49100435) (lf 49100435)) (node (lf 7664325145) (lf 17481623703580) (lf 7664325145) (lf 7664325145)) (node (lf 56994457) (lf 16799283079276) (lf 56994457) (lf 56994457)) (node (lf 17626208790764) (lf 8176265381054500) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 39129733) (lf 197927) (lf 8317828309491754) (lf 39129733)) (node (lf 14103628297) (lf 17065821925422) (lf 14103628297) (lf 14103628297)) (node (lf 25954180767) (lf 8738940997632040) (lf 25954180767) (lf 25954180767)) (node (lf 64869095) (lf 6202226456402956) (lf 64869095) (lf 64869095))) (node (node (lf 72205) (lf 219505) (lf 8601230118017086) (lf 72205)) (node (lf 23802498703) (lf 7048439709847576) (lf 23802498703) (lf 23802498703)) (node (lf 10890807817) (lf 8951423500331062) (lf 10890807817) (lf 10890807817)) (node (lf 17486885526702) (lf 17611010109452) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 24333593235) (lf 26894700572) (lf 24333593235) (lf 24333593235)) (node (lf 14969365) (lf 13766462820380) (lf 14969365) (lf 14969365)) (node (lf 54891153) (lf 28358766612) (lf 54891153) (lf 54891153)) (node (lf 64874167) (lf 8174888844025876) (lf 64874167) (lf 64874167))) (node (node (lf 25543126158) (lf 17344202864712) (lf 25543126158) (lf 25543126158)) (node (lf 15492651) (lf 8737290388000798) (lf 15492651) (lf 15492651)) (node (lf 108187) (lf 9016838268655624) (lf 108187) (lf 108187)) (node (lf 34291441343) (lf 6907841538446374) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 43848327) (lf 214327) (lf 16241447170096) (lf 43848327)) (node (lf 8174891678910600) (lf 17342310447162) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8950050333482142) (lf 6556823522405422) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 33481412297) (lf 11288799365132) (lf 33481412297) (lf 33481412297))) (node (node (lf 27824824975) (lf 212349) (lf 8601373194116200) (lf 27824824975)) (node (lf 8386960926004366) (lf 7471476811786264) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8177645701663940) (lf 8739493974675520) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12956659814027344) (lf 8389842295115788) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 14433815) (lf 14594742986782) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 12805997094940) (lf 93751) (lf 93751)) (node (lf 32939281045) (lf 14523744937002) (lf 32939281045) (lf 32939281045)) (node (lf 34559355625) (lf 7329778860313636) (lf 34559355625) (lf 34559355625))) (node (node (lf 84517) (lf 12802261546008) (lf 84517) (lf 84517)) (node (lf 33339) (lf 7471615056047134) (lf 33339) (lf 33339)) (node (lf 67219664) (lf 9018487536109576) (lf 67219664) (lf 67219664)) (node (lf 33878593) (lf 7331840713066534) (lf 33878593) (lf 33878593))))) (node (node (node (node (lf 9735) (lf 220075) (lf 8174891796815914) (lf 9735)) (node (lf 23532490375) (lf 34129116188) (lf 23532490375) (lf 23532490375)) (node (lf 97855) (lf 8881051534403614) (lf 97855) (lf 97855)) (node (lf 124579) (lf 8174887233413128) (lf 124579) (lf 124579))) (node (node (lf 27017941639) (lf 215375) (lf 16791473516594) (lf 27017941639)) (node (lf 28595725) (lf 17350631946360) (lf 28595725) (lf 28595725)) (node (lf 104131) (lf 6767930561817652) (lf 104131) (lf 104131)) (node (lf 62772939) (lf 6204150601765900) (lf 62772939) (lf 62772939))) (node (node (lf 23794621065) (lf 28505350228) (lf 23794621065) (lf 23794621065)) (node (lf 7933291059) (lf 8879676339552280) (lf 7933291059) (lf 7933291059)) (node (lf 62229133) (lf 14522662278152) (lf 62229133) (lf 62229133)) (node (lf 6705727163172169780) (lf 8385581955961870) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 20574972553) (lf 17478949076020) (lf 20574972553) (lf 20574972553)) (node (lf 8739122741) (lf 17342305170460) (lf 8739122741) (lf 8739122741)) (node (lf 126615) (lf 31730751544) (lf 126615) (lf 126615)) (node (lf 65922747) (lf 8597103459721252) (lf 65922747) (lf 65922747)))) (node (node (node (lf 6836920372497540) (lf 218393) (lf 17615036641322) (lf 6836920372497540)) (node (lf 14103629349) (lf 13766481711144) (lf 14103629349) (lf 14103629349)) (node (lf 8470158879) (lf 8878853853308968) (lf 8470158879) (lf 8470158879)) (node (lf 64346853) (lf 8599298724896776) (lf 64346853) (lf 64346853))) (node (node (lf 71179) (lf 204131) (lf 17623895038008) (lf 71179)) (node (lf 14910510607) (lf 6766277536267288) (lf 14910510607) (lf 14910510607)) (node (lf 52792967) (lf 8954172010985524) (lf 52792967) (lf 52792967)) (node (lf 17074789935) (lf 8174887770284044) (lf 17074789935) (lf 17074789935))) (node (node (lf 7400970914441363) (lf 17343520503832) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8527424074368146) (lf 13215362726940) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 14321487285390) (lf 14525347691532) (lf 14321487285390) (lf 14321487285390)) (node (lf 8883537139837108) (lf 6203739358644244) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 14869) (lf 13769707917376) (lf 14869) (lf 14869)) (node (lf 16257413673) (lf 17482429013020) (lf 16257413673) (lf 16257413673)) (node (lf 65385161) (lf 5216926054750216) (lf 65385161) (lf 65385161)) (node (lf 34426185964) (lf 8388196248887332) (lf 34426185964) (lf 34426185964)))) (node (node (node (lf 43326085) (lf 207143) (lf 8389846321647658) (lf 43326085)) (node (lf 14107824649) (lf 13768092323892) (lf 14107824649) (lf 14107824649)) (node (lf 25684700831) (lf 8739490753450024) (lf 25684700831) (lf 25684700831)) (node (lf 62770887) (lf 8383657542163468) (lf 62770887) (lf 62770887))) (node (node (lf 19364385924) (lf 209269) (lf 8319481066606660) (lf 19364385924)) (node (lf 32124526223) (lf 8878027072098328) (lf 32124526223) (lf 32124526223)) (node (lf 5912387943877872648) (lf 7261199774810170) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29153841) (lf 8316587332369420) (lf 29153841) (lf 29153841))) (node (node (lf 28628560517) (lf 33328787484) (lf 28628560517) (lf 28628560517)) (node (lf 30698021) (lf 17477328719900) (lf 30698021) (lf 30698021)) (node (lf 58963) (lf 14522669618212) (lf 58963) (lf 58963)) (node (lf 8953906156129462) (lf 16237689073684) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 17055257) (lf 17345008171086) (lf 17055257) (lf 17055257)) (node (lf 33738815155) (lf 6556271619103774) (lf 33738815155) (lf 33738815155)) (node (lf 33609585818) (lf 5991532002289672) (lf 33609585818) (lf 33609585818)) (node (lf 17626476174526) (lf 8596691411293222) (lf 17626476174526) (lf 17626476174526)))) (node (node (node (lf 52240007) (lf 205113) (lf 8175854674803760) (lf 52240007)) (node (lf 87595) (lf 14594336663616) (lf 87595) (lf 87595)) (node (lf 33343) (lf 8878992097569838) (lf 33343) (lf 33343)) (node (lf 31332864681) (lf 8174063136557068) (lf 31332864681) (lf 31332864681))) (node (node (lf 27829018251) (lf 210303) (lf 9023998516062316) (lf 27829018251)) (node (lf 25135) (lf 7049401782529048) (lf 25135) (lf 25135)) (node (lf 8177645701663880) (lf 8739906291539008) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12956659544530992) (lf 8601223407130636) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 40185479) (lf 12392097146920) (lf 40185479) (lf 40185479)) (node (lf 8470160935) (lf 14592710305820) (lf 8470160935) (lf 8470160935)) (node (lf 8599858840176788) (lf 14527771484202) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17625670871256) (lf 6204153822991396) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 30780246661) (lf 14588967954456) (lf 30780246661) (lf 30780246661)) (node (lf 15493661) (lf 7260783699850270) (lf 15493661) (lf 15493661)) (node (lf 58987) (lf 7329775102217224) (lf 58987) (lf 58987)) (node (lf 67501817) (lf 8317827772620838) (lf 67501817) (lf 67501817))))) (node (node (node (node (lf 71301) (lf 204041) (lf 9019316733239338) (lf 71301)) (node (lf 31048683143) (lf 12528188943390) (lf 31048683143) (lf 31048683143)) (node (lf 8740695599) (lf 6345166727175208) (lf 8740695599) (lf 8740695599)) (node (lf 27576901) (lf 14311925772296) (lf 27576901) (lf 27576901))) (node (node (lf 22722974341) (lf 212309) (lf 16380765699128) (lf 22722974341)) (node (lf 28598797) (lf 11565283686424) (lf 28598797) (lf 28598797)) (node (lf 5840189336398889988) (lf 8878992902876212) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8812479994762410) (lf 6907838048785420) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 12114126772360) (lf 26212317208) (lf 12114126772360) (lf 12114126772360)) (node (lf 5516420680164066322) (lf 7473263518194712) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31728437388) (lf 14527762571272) (lf 31728437388) (lf 31728437388)) (node (lf 32947153589) (lf 8597100506931214) (lf 32947153589) (lf 32947153589))) (node (node (lf 14863981684872) (lf 14182432414774) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739122713) (lf 14594320924700) (lf 8739122713) (lf 8739122713)) (node (lf 31765077) (lf 15971288404030) (lf 31765077) (lf 31765077)) (node (lf 33880693) (lf 14315683868708) (lf 33880693) (lf 33880693)))) (node (node (node (lf 9703941) (lf 217375) (lf 8316591358901290) (lf 9703941)) (node (lf 7661178377) (lf 17339894528040) (lf 7661178377) (lf 7661178377)) (node (lf 5730834862954798110) (lf 6768203829113896) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 64342693) (lf 8390116636153864) (lf 64342693) (lf 64342693))) (node (node (lf 40704651) (lf 207209) (lf 8598481338927166) (lf 40704651)) (node (lf 14914706959) (lf 8736602387921944) (lf 14914706959) (lf 14914706959)) (node (lf 8106588688450694) (lf 8949636793922614) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 34288291535) (lf 9019312706707468) (lf 34288291535) (lf 34288291535))) (node (node (lf 11416121877) (lf 24201947164) (lf 11416121877) (lf 11416121877)) (node (lf 7664330277) (lf 17063668104220) (lf 7664330277) (lf 7664330277)) (node (lf 107089) (lf 16383592160268) (lf 107089) (lf 107089)) (node (lf 31780455) (lf 8174201649253396) (lf 31780455) (lf 31780455))) (node (node (lf 16530959) (lf 14594751899712) (lf 16530959) (lf 16530959)) (node (lf 5624718865320142888) (lf 17350626701340) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 63069) (lf 6202088480577544) (lf 63069) (lf 63069)) (node (lf 6886012574028577854) (lf 9023164218658852) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 51726981) (lf 203051) (lf 8601227433662506) (lf 51726981)) (node (lf 23800925833) (lf 13218604941366) (lf 23800925833) (lf 23800925833)) (node (lf 34275686047) (lf 8880640559717416) (lf 34275686047) (lf 34275686047)) (node (lf 8671741968485542) (lf 8172963624921100) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9502945590383622) (lf 214393) (lf 8319482677219408) (lf 9502945590383622)) (node (lf 25681548943) (lf 6767377047903256) (lf 25681548943) (lf 25681548943)) (node (lf 31325523593) (lf 8950049647657018) (lf 31325523593) (lf 31325523593)) (node (lf 29139505) (lf 8316999649232908) (lf 29139505) (lf 29139505))) (node (node (lf 14588969297028) (lf 34124351004) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930883221) (lf 13217510218780) (lf 32930883221) (lf 32930883221)) (node (lf 108179) (lf 16246159497252) (lf 108179) (lf 108179)) (node (lf 16271069753) (lf 8389843368857620) (lf 16271069753) (lf 16271069753))) (node (node (lf 18979) (lf 17350645315704) (lf 18979) (lf 18979)) (node (lf 33737762475) (lf 8878440194268190) (lf 33737762475) (lf 33737762475)) (node (lf 48719) (lf 5851894024521736) (lf 48719) (lf 48719)) (node (lf 33881725) (lf 8315628749348902) (lf 33881725) (lf 33881725)))) (node (node (node (lf 70153) (lf 199997) (lf 9020691928090672) (lf 70153)) (node (lf 31590276779) (lf 14183093541960) (lf 31590276779) (lf 31590276779)) (node (lf 33329) (lf 7261198164197422) (lf 33329) (lf 33329)) (node (lf 16042568028328) (lf 9018488072980492) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6132957785691270) (lf 217471) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 33329) (lf 8878989144779800) (lf 33329) (lf 33329)) (node (lf 106187) (lf 8881056097806400) (lf 106187) (lf 106187)) (node (lf 65923827) (lf 6202639041701902) (lf 65923827) (lf 65923827))) (node (node (lf 41758343) (lf 17343524698152) (lf 41758343) (lf 41758343)) (node (lf 25683650215) (lf 12806265531420) (lf 25683650215) (lf 25683650215)) (node (lf 45591) (lf 16383600024618) (lf 45591) (lf 45591)) (node (lf 128635) (lf 7330053738222628) (lf 128635) (lf 128635))) (node (node (lf 15690632610948) (lf 21244165148) (lf 15690632610948) (lf 15690632610948)) (node (lf 32798237) (lf 7261196016713758) (lf 32798237) (lf 32798237)) (node (lf 120549) (lf 6274518809596936) (lf 120549) (lf 120549)) (node (lf 67500737) (lf 8600952018882598) (lf 67500737) (lf 67500737))))) (node (node (node (node (lf 71303) (lf 203023) (lf 8597241703982122) (lf 71303)) (node (lf 8104935923207842) (lf 14589773260830) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062723119) (lf 8737704047041576) (lf 17062723119) (lf 17062723119)) (node (lf 28625445) (lf 7331424369671176) (lf 28625445) (lf 28625445))) (node (node (lf 27022140041) (lf 210263) (lf 16244131530808) (lf 27022140041)) (node (lf 89647) (lf 12802238986264) (lf 89647) (lf 89647)) (node (lf 28641168005) (lf 7050092735397940) (lf 28641168005) (lf 28641168005)) (node (lf 66444005) (lf 8385581687526412) (lf 66444005) (lf 66444005))) (node (node (lf 14317311564936) (lf 13214557423128) (lf 14317311564936) (lf 14317311564936)) (node (lf 32662973107) (lf 8951419473799192) (lf 32662973107) (lf 32662973107)) (node (lf 10622897679) (lf 14518905216012) (lf 10622897679) (lf 10622897679)) (node (lf 34021427893) (lf 8177087061991438) (lf 34021427893) (lf 34021427893))) (node (node (lf 15482395) (lf 13219146793018) (lf 15482395) (lf 15482395)) (node (lf 16255315481) (lf 14183076237340) (lf 16255315481) (lf 16255315481)) (node (lf 31765017) (lf 16386402865235) (lf 31765017) (lf 31765017)) (node (lf 34560407285) (lf 17614231334948) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 9710085) (lf 198949) (lf 8176266186360874) (lf 9710085)) (node (lf 6587435529) (lf 12805214336046) (lf 6587435529) (lf 6587435529)) (node (lf 34276212411) (lf 8949634914874408) (lf 34276212411) (lf 34276212411)) (node (lf 29151847) (lf 9023985094289416) (lf 29151847) (lf 29151847))) (node (node (lf 44899979) (lf 213361) (lf 8599305972654142) (lf 44899979)) (node (lf 25682075307) (lf 6344752262828056) (lf 25682075307) (lf 25682075307)) (node (lf 9816541705) (lf 8738942876680246) (lf 9816541705) (lf 9816541705)) (node (lf 17486886587598) (lf 15961736376332) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4973805503337735172) (lf 26221245468) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 13919765) (lf 12392068042780) (lf 13919765) (lf 13919765)) (node (lf 54894225) (lf 16383592684558) (lf 54894225) (lf 54894225)) (node (lf 66974455) (lf 6907839122527252) (lf 66974455) (lf 66974455))) (node (node (lf 25677344399) (lf 17343530989632) (lf 25677344399) (lf 25677344399)) (node (lf 5624718865319612440) (lf 6555859302240286) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 63003) (lf 7327988395808776) (lf 63003) (lf 63003)) (node (lf 34560931519) (lf 9023576535522340) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 10228231) (lf 202035) (lf 13080339181616) (lf 10228231)) (node (lf 31317117577) (lf 13219141812282) (lf 31317117577) (lf 31317117577)) (node (lf 34275679903) (lf 8953895522463784) (lf 34275679903) (lf 34275679903)) (node (lf 31773225) (lf 5851894561392652) (lf 31773225) (lf 31773225))) (node (node (lf 21378702983) (lf 221561) (lf 8390126299830352) (lf 21378702983)) (node (lf 32128196239) (lf 8878439388961816) (lf 32128196239) (lf 32128196239)) (node (lf 31325522569) (lf 8883529193680954) (lf 31325522569) (lf 31325522569)) (node (lf 28615217) (lf 8177086793555980) (lf 28615217) (lf 28615217))) (node (node (lf 14592728181380) (lf 13216058474526) (lf 14592728181380) (lf 14592728181380)) (node (lf 32796664980) (lf 17065815596060) (lf 32796664980) (lf 32796664980)) (node (lf 6128138514200037396) (lf 28363485222) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6777925770117427256) (lf 9023986704902164) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 84643) (lf 11565310955544) (lf 84643) (lf 84643)) (node (lf 17205419660442) (lf 8738115021727774) (lf 17205419660442) (lf 17205419660442)) (node (lf 67219664) (lf 6907425195051016) (lf 67219664) (lf 67219664)) (node (lf 33881665) (lf 16240104992806) (lf 33881665) (lf 33881665)))) (node (node (node (lf 9293627404848132) (lf 198981) (lf 9021516561817648) (lf 9293627404848132)) (node (lf 16103756350602) (lf 17481628449864) (lf 16103756350602) (lf 16103756350602)) (node (lf 50691248) (lf 8950048037044270) (lf 50691248) (lf 50691248)) (node (lf 29153899) (lf 6696456936770572) (lf 29153899) (lf 29153899))) (node (node (lf 7259959083474566) (lf 42803228) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25950510737) (lf 7471889128649752) (lf 25950510737) (lf 25950510737)) (node (lf 62235339) (lf 8954173621598272) (lf 62235339) (lf 62235339)) (node (lf 8813030826419378) (lf 8385169639098382) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 78361) (lf 13426113413166) (lf 78361) (lf 78361)) (node (lf 25683644055) (lf 17066889341980) (lf 25683644055) (lf 25683644055)) (node (lf 111303) (lf 14527773057072) (lf 111303) (lf 111303)) (node (lf 33355323) (lf 9018903611069476) (lf 33355323) (lf 33355323))) (node (node (lf 7394316839) (lf 24465402908) (lf 7394316839) (lf 7394316839)) (node (lf 33309) (lf 8950045889560606) (lf 33309) (lf 33309)) (node (lf 120551) (lf 7330049980126216) (lf 120551) (lf 120551)) (node (lf 199555) (lf 9023439365003302) (lf 199555) (lf 199555)))))) (node (node (node (node (node (lf 9733) (lf 206083) (lf 6697148158074922) (lf 9733)) (node (lf 5299825683971458054) (lf 28491950108) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 32795165) (lf 8880639217540126) (lf 32795165) (lf 32795165)) (node (lf 120515) (lf 12112896221192) (lf 120515) (lf 120515))) (node (node (lf 22720877191) (lf 216393) (lf 8601228238968880) (lf 22720877191)) (node (lf 11291149) (lf 17070922199124) (lf 11291149) (lf 11291149)) (node (lf 35395) (lf 8880641365023790) (lf 35395) (lf 35395)) (node (lf 62248651) (lf 8385306809617420) (lf 62248651) (lf 62248651))) (node (node (lf 23794622089) (lf 25812607040) (lf 23794622089) (lf 23794622089)) (node (lf 13217941770384) (lf 7261195211407384) (lf 13217941770384) (lf 13217941770384)) (node (lf 62235333) (lf 8954181137791096) (lf 62235333) (lf 62235333)) (node (lf 16807930421) (lf 6907838317220878) (lf 16807930421) (lf 16807930421))) (node (node (lf 7656974857) (lf 14182431890484) (lf 7656974857) (lf 7656974857)) (node (lf 16929599868054) (lf 14181197181980) (lf 16929599868054) (lf 16929599868054)) (node (lf 108183) (lf 28371355704) (lf 108183) (lf 108183)) (node (lf 66975475) (lf 8174890991509540) (lf 66975475) (lf 66975475)))) (node (node (node (lf 99979) (lf 208149) (lf 16240641863722) (lf 99979)) (node (lf 6587436581) (lf 12529531120680) (lf 6587436581) (lf 6587436581)) (node (lf 8471207455) (lf 7049266491058216) (lf 8471207455) (lf 8471207455)) (node (lf 64344805) (lf 8177086256685064) (lf 64344805) (lf 64344805))) (node (node (lf 7048439726935172) (lf 207763) (lf 16248963387448) (lf 7048439726935172)) (node (lf 6319525391) (lf 17062862796824) (lf 6319525391) (lf 6319525391)) (node (lf 20746823) (lf 8950048842350644) (lf 20746823) (lf 20746823)) (node (lf 33349199) (lf 6697144131543052) (lf 33349199) (lf 33349199))) (node (node (lf 47000211) (lf 14182424550424) (lf 47000211) (lf 47000211)) (node (lf 6556824359486610) (lf 11978407427100) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 32132931215) (lf 14523468636172) (lf 32132931215) (lf 32132931215)) (node (lf 8883537143507124) (lf 8390117441460238) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 49100427) (lf 17068651507770) (lf 49100427) (lf 49100427)) (node (lf 16255314473) (lf 14596199980060) (lf 16255314473) (lf 16255314473)) (node (lf 111305) (lf 17623916806252) (lf 111305) (lf 111305)) (node (lf 34426189044) (lf 8317002870458404) (lf 34426189044) (lf 34426189044)))) (node (node (node (lf 43324037) (lf 200999) (lf 8388197054193706) (lf 43324037)) (node (lf 7663276553) (lf 17340699834414) (lf 7663276553) (lf 7663276553)) (node (lf 34276212399) (lf 8879678487035944) (lf 34276212399) (lf 34276212399)) (node (lf 61198023) (lf 6694807669316620) (lf 61198023) (lf 61198023))) (node (node (lf 18420581274628) (lf 199029) (lf 8601367556971582) (lf 18420581274628)) (node (lf 32124526247) (lf 7259545943953432) (lf 32124526247) (lf 32124526247)) (node (lf 14112033289) (lf 8883528656810038) (lf 14112033289) (lf 14112033289)) (node (lf 29153897) (lf 6909212438330380) (lf 29153897) (lf 29153897))) (node (node (lf 28628560531) (lf 27700010012) (lf 28628560531) (lf 28628560531)) (node (lf 30700085) (lf 14178781253660) (lf 30700085) (lf 30700085)) (node (lf 107153) (lf 16246155302932) (lf 107153) (lf 107153)) (node (lf 66973415) (lf 8315626333429780) (lf 66973415) (lf 66973415))) (node (node (lf 13078081645710) (lf 17481641819208) (lf 13078081645710) (lf 13078081645710)) (node (lf 8471209515) (lf 8878027877404702) (lf 8471209515) (lf 8471209515)) (node (lf 128715) (lf 5991119685426184) (lf 128715) (lf 128715)) (node (lf 17626477227246) (lf 7330054006658086) (lf 17626477227246) (lf 17626477227246)))) (node (node (node (lf 52236935) (lf 219447) (lf 16378886647856) (lf 52236935)) (node (lf 15965644998792) (lf 17479749401658) (lf 15965644998792) (lf 15965644998792)) (node (lf 8949980942916766) (lf 6767929756511278) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 33481412265) (lf 6696319497816076) (lf 33481412265) (lf 33481412265))) (node (node (lf 27829019279) (lf 213919) (lf 9023585662327912) (lf 27829019279)) (node (lf 8386960926002318) (lf 8738114216421400) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 7614145052117128) (lf 8880231464079424) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12956659814027312) (lf 8600948529221644) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 14429703) (lf 17068644167710) (lf 14429703) (lf 14429703)) (node (lf 8470687283) (lf 13218315528220) (lf 8470687283) (lf 8470687283)) (node (lf 16796599297220) (lf 28364533802) (lf 16796599297220) (lf 16796599297220)) (node (lf 33484559065) (lf 8174203796737060) (lf 33484559065) (lf 33484559065))) (node (node (lf 5263726380768838660) (lf 13214578409496) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17069597) (lf 8878989950086174) (lf 17069597) (lf 17069597)) (node (lf 52837) (lf 5992768952880136) (lf 52837) (lf 52837)) (node (lf 34560932601) (lf 8176265649489958) (lf 34560932601) (lf 34560932601))))) (node (node (node (node (lf 9739) (lf 222127) (lf 8315629286219818) (lf 9739)) (node (lf 31050257063) (lf 11566116261918) (lf 31050257063) (lf 31050257063)) (node (lf 8740697655) (lf 8951420279105566) (lf 8740697655) (lf 8740697655)) (node (lf 8530729332999330) (lf 8315624722817032) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27022135943) (lf 216399) (lf 8316592432643122) (lf 27022135943)) (node (lf 25125) (lf 17488070900856) (lf 25125) (lf 25125)) (node (lf 100933) (lf 7049405540625460) (lf 100933) (lf 100933)) (node (lf 62772907) (lf 6274519346467852) (lf 62772907) (lf 62772907))) (node (node (lf 28089588361) (lf 33337188472) (lf 28089588361) (lf 28089588361)) (node (lf 15450533427) (lf 8950045084254232) (lf 15450533427) (lf 15450533427)) (node (lf 31730013380) (lf 28355620872) (lf 31730013380) (lf 31730013380)) (node (lf 6705727369733253172) (lf 8596688190067726) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 20574709896) (lf 12806293058614) (lf 20574709896) (lf 20574709896)) (node (lf 7664855577) (lf 17479744648220) (lf 7664855577) (lf 7664855577)) (node (lf 16934037458070) (lf 31999188024) (lf 16934037458070) (lf 16934037458070)) (node (lf 65918651) (lf 9019315927932964) (lf 65918651) (lf 65918651)))) (node (node (node (lf 68101) (lf 220441) (lf 6909216464862250) (lf 68101)) (node (lf 7663276583) (lf 14178798574632) (lf 7663276583) (lf 7663276583)) (node (lf 17062194735) (lf 8949222598010920) (lf 17062194735) (lf 17062194735)) (node (lf 62245573) (lf 9021511193108488) (lf 62245573) (lf 62245573))) (node (node (lf 3938827) (lf 199017) (lf 17624968783928) (lf 3938827)) (node (lf 8468057615) (lf 7047752515075096) (lf 8468057615) (lf 8468057615)) (node (lf 60661447) (lf 6768205708162102) (lf 60661447) (lf 60661447)) (node (lf 34288293583) (lf 8315625259687948) (lf 34288293583) (lf 34288293583))) (node (node (lf 76309) (lf 17480959458328) (lf 76309) (lf 76309)) (node (lf 8527424342803602) (lf 13765120637980) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16383207117966) (lf 14526153000972) (lf 16383207117966) (lf 16383207117966)) (node (lf 126583) (lf 6274108103346196) (lf 126583) (lf 126583))) (node (node (lf 14861) (lf 13770118172736) (lf 14861) (lf 14861)) (node (lf 16257413657) (lf 17070915889180) (lf 16257413657) (lf 16257413657)) (node (lf 56988313) (lf 5779876012365832) (lf 56988313) (lf 56988313)) (node (lf 130687) (lf 8319476771639332) (lf 130687) (lf 130687)))) (node (node (node (lf 51714693) (lf 208167) (lf 8600952555753514) (lf 51714693)) (node (lf 23800925861) (lf 17066627231796) (lf 23800925861) (lf 23800925861)) (node (lf 34275686071) (lf 8880228242853928) (lf 34275686071) (lf 34275686071)) (node (lf 62770855) (lf 5991532539160588) (lf 62770855) (lf 62770855))) (node (node (lf 73231) (lf 203659) (lf 8390124689217604) (lf 73231)) (node (lf 25681548967) (lf 8948395816800280) (lf 25681548967) (lf 25681548967)) (node (lf 5912387943877871624) (lf 7472306008916026) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33873513) (lf 8386956077071372) (lf 33873513) (lf 33873513))) (node (node (lf 28635902613) (lf 33337176092) (lf 28635902613) (lf 28635902613)) (node (lf 30698005) (lf 12392873352220) (lf 30698005) (lf 30698005)) (node (lf 109267) (lf 14523474927652) (lf 109267) (lf 109267)) (node (lf 127609) (lf 16787446984724) (lf 127609) (lf 127609))) (node (node (lf 17054233) (lf 17482447125582) (lf 17054233) (lf 17054233)) (node (lf 25684694683) (lf 6767377853209630) (lf 25684694683) (lf 25684694683)) (node (lf 32815701) (lf 6202638236395528) (lf 32815701) (lf 32815701)) (node (lf 17557085609150) (lf 9018903879504934) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 43855495) (lf 207161) (lf 7331842055243824) (lf 43855495)) (node (lf 15490603) (lf 17068237844544) (lf 15490603) (lf 15490603)) (node (lf 17071673) (lf 6768204634420270) (lf 17071673) (lf 17071673)) (node (lf 33481396905) (lf 8314800625960972) (lf 33481396905) (lf 33481396905))) (node (node (lf 23529856647) (lf 211867) (lf 9023998784497774) (lf 23529856647)) (node (lf 12869161) (lf 7260508016634904) (lf 12869161) (lf 12869161)) (node (lf 8177645701662856) (lf 8880643780942912) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 124531) (lf 9023435875342348) (lf 124531) (lf 124531))) (node (node (lf 48050839) (lf 13425306530856) (lf 48050839) (lf 48050839)) (node (lf 5588619561984091158) (lf 17066620905500) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796195850388) (lf 15965762922026) (lf 16796195850388) (lf 16796195850388)) (node (lf 17144231350488) (lf 6274522567693348) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 30783392389) (lf 17062869135384) (lf 30783392389) (lf 30783392389)) (node (lf 32798261) (lf 8879264827995166) (lf 32798261) (lf 32798261)) (node (lf 58947) (lf 8174200038640648) (lf 58947) (lf 58947)) (node (lf 67501761) (lf 8599302751428646) (lf 67501761) (lf 67501761))))) (node (node (node (node (lf 75397) (lf 206089) (lf 12254898578474) (lf 75397)) (node (lf 24607805063) (lf 12803066852382) (lf 24607805063) (lf 24607805063)) (node (lf 8740695583) (lf 6415535471877160) (lf 8740695583) (lf 8740695583)) (node (lf 27576869) (lf 15961199505416) (lf 27576869) (lf 27576869))) (node (node (lf 27022135941) (lf 217429) (lf 17617720998968) (lf 27022135941)) (node (lf 18957) (lf 11977602119704) (lf 18957) (lf 18957)) (node (lf 11406619796866052) (lf 8949361647578164) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 121453) (lf 7330050516997132) (lf 121453) (lf 121453))) (node (node (lf 14313150027912) (lf 13421544225816) (lf 14313150027912) (lf 14313150027912)) (node (lf 5516420955041973266) (lf 8880638412233752) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 31730010252) (lf 15971274248200) (lf 31730010252) (lf 31730010252)) (node (lf 34022484661) (lf 16236883767310) (lf 34022484661) (lf 34022484661))) (node (node (lf 29031214216) (lf 14594749278262) (lf 29031214216) (lf 29031214216)) (node (lf 16257413687) (lf 17068231524380) (lf 16257413687) (lf 16257413687)) (node (lf 23374361) (lf 16383605267518) (lf 23374361) (lf 23374361)) (node (lf 33880685) (lf 15964957601828) (lf 33880685) (lf 33880685)))) (node (node (node (lf 18092549) (lf 218399) (lf 8386960103603242) (lf 18092549)) (node (lf 14107824679) (lf 17477333482536) (lf 14107824679) (lf 14107824679)) (node (lf 25954186935) (lf 7049678807921704) (lf 25954186935) (lf 25954186935)) (node (lf 60132005) (lf 8601222870259720) (lf 60132005) (lf 60132005))) (node (node (lf 44898955) (lf 209257) (lf 8177093504442430) (lf 44898955)) (node (lf 5444222897855681574) (lf 8877339877325848) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 102985) (lf 7050093003833398) (lf 102985) (lf 102985)) (node (lf 34288291503) (lf 13075507343372) (lf 34288291503) (lf 34288291503))) (node (node (lf 11415071237) (lf 24470383644) (lf 11415071237) (lf 11415071237)) (node (lf 7664330261) (lf 17338547059740) (lf 7664330261) (lf 7664330261)) (node (lf 21274185) (lf 16795909023756) (lf 21274185) (lf 21274185)) (node (lf 31780407) (lf 6204151675507732) (lf 31780407) (lf 31780407))) (node (node (lf 5155429569463331854) (lf 17068242825280) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5624718865320142872) (lf 17488066179100) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 42571) (lf 9638995040264) (lf 42571) (lf 42571)) (node (lf 6886012574026480702) (lf 8390120394250276) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 6907426824589445) (lf 216367) (lf 9023439901874218) (lf 6907426824589445)) (node (lf 31319216807) (lf 14592994486326) (lf 31319216807) (lf 31319216807)) (node (lf 25683648159) (lf 8951009304419368) (lf 25683648159) (lf 25683648159)) (node (lf 119401) (lf 8313701114325004) (lf 119401) (lf 119401))) (node (node (lf 21378702987) (lf 215971) (lf 8389851421921360) (lf 21378702987)) (node (lf 32128196267) (lf 7259958260816920) (lf 32128196267) (lf 32128196267)) (node (lf 31327621829) (lf 8880230658773050) (lf 31327621829) (lf 31327621829)) (node (lf 33872489) (lf 8387368393934860) (lf 33872489) (lf 33872489))) (node (node (lf 14592728181394) (lf 34124367388) (lf 14592728181394) (lf 14592728181394)) (node (lf 32930876053) (lf 13767268129820) (lf 32930876053) (lf 32930876053)) (node (lf 109141) (lf 16383598451748) (lf 109141) (lf 109141)) (node (lf 17345860153) (lf 9023162071175188) (lf 17345860153) (lf 17345860153))) (node (node (lf 20003) (lf 17488621141116) (lf 20003) (lf 20003)) (node (lf 13081846043802) (lf 6556683935967262) (lf 13081846043802) (lf 13081846043802)) (node (lf 65119) (lf 5992631513925640) (lf 65119) (lf 65119)) (node (lf 17347443265) (lf 8315766188303398) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 9804452357) (lf 203071) (lf 8177091625394224) (lf 9804452357)) (node (lf 31590274699) (lf 14595410405448) (lf 31590274699) (lf 31590274699)) (node (lf 66113) (lf 7472304398303278) (lf 66113) (lf 66113)) (node (lf 17073763356840) (lf 5992769489751052) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 7258857692533894) (lf 219519) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 17064489) (lf 8949357889481752) (lf 17064489) (lf 17064489)) (node (lf 120523) (lf 8951424842508352) (lf 120523) (lf 120523)) (node (lf 64349875) (lf 5992632319232014) (lf 64349875) (lf 64349875))) (node (node (lf 48053911) (lf 12392902453294) (lf 48053911) (lf 48053911)) (node (lf 25683650199) (lf 13218583964700) (lf 25683650199) (lf 25683650199)) (node (lf 60999) (lf 16795916888106) (lf 60999) (lf 60999)) (node (lf 33356411) (lf 8174478674646052) (lf 33356411) (lf 33356411))) (node (node (lf 8034428933981316) (lf 22586347548) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 33333) (lf 7472302250819614) (lf 33333) (lf 33333)) (node (lf 124645) (lf 11700579357704) (lf 124645) (lf 124645)) (node (lf 67498689) (lf 9023164487094310) (lf 67498689) (lf 67498689))))) (node (node (node (node (lf 75399) (lf 198933) (lf 13079533875242) (lf 75399)) (node (lf 8104385361822854) (lf 17063674441758) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723103) (lf 8878441536445480) (lf 17062723103) (lf 17062723103)) (node (lf 30722629) (lf 8316586795498504) (lf 30722629) (lf 30722629))) (node (node (lf 27022144137) (lf 214359) (lf 17618526308408) (lf 27022144137)) (node (lf 6589009423) (lf 13214557419544) (lf 6589009423) (lf 6589009423)) (node (lf 60140229) (lf 7261198969503796) (lf 60140229) (lf 60140229)) (node (lf 33885115620) (lf 8596687921632268) (lf 33885115620) (lf 33885115620))) (node (node (lf 14317311563912) (lf 13216056901656) (lf 14317311563912) (lf 14317311563912)) (node (lf 25146254995) (lf 8883524630278168) (lf 25146254995) (lf 25146254995)) (node (lf 6020685853485732934) (lf 14519710525452) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34021419701) (lf 8317824551395342) (lf 34021419701) (lf 34021419701))) (node (node (lf 41760403) (lf 13426116558906) (lf 41760403) (lf 41760403)) (node (lf 8739121705) (lf 14595394670620) (lf 8739121705) (lf 8739121705)) (node (lf 111317) (lf 16798746208360) (lf 111317) (lf 111317)) (node (lf 34560407277) (lf 7331428127767588) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 18098693) (lf 199973) (lf 8598478654572586) (lf 18098693)) (node (lf 14105727525) (lf 13217531199534) (lf 14105727525) (lf 14105727525)) (node (lf 25954184879) (lf 7050091124785192) (lf 25954184879) (lf 25954184879)) (node (lf 27577895) (lf 5780013988191244) (lf 27577895) (lf 27577895))) (node (node (lf 44906123) (lf 215409) (lf 8319480261300286) (lf 44906123)) (node (lf 23802500751) (lf 6415121007530008) (lf 23802500751) (lf 23802500751)) (node (lf 14114132551) (lf 8879680366084150) (lf 14114132551) (lf 14114132551)) (node (lf 17486886587566) (lf 16236615331852) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 4974933052512019460) (lf 25812566044) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 30698035) (lf 12529507520540) (lf 30698035) (lf 30698035)) (node (lf 54894281) (lf 14521860114452) (lf 54894281) (lf 54894281)) (node (lf 65400551) (lf 8315214016566292) (lf 65400551) (lf 65400551))) (node (node (lf 21381065870) (lf 17480969944128) (lf 21381065870) (lf 21381065870)) (node (lf 95803) (lf 6766965536346142) (lf 95803) (lf 95803)) (node (lf 6237280849675981850) (lf 8172413332232200) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34560929519) (lf 9023988852385828) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 10231303) (lf 205107) (lf 13492657614896) (lf 10231303)) (node (lf 31319216777) (lf 13768897630266) (lf 31319216777) (lf 31319216777)) (node (lf 8950050334534830) (lf 8954170400372776) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 27562537) (lf 5992632050796556) (lf 27562537) (lf 27562537))) (node (node (lf 23526186631) (lf 199555) (lf 8390129521055848) (lf 23526186631)) (node (lf 6697148857535630) (lf 6415945641256984) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31329723081) (lf 8954172816291898) (lf 31329723081) (lf 31329723081)) (node (lf 33870417) (lf 8317824282959884) (lf 33870417) (lf 33870417))) (node (node (lf 77335) (lf 13426109218846) (lf 77335) (lf 77335)) (node (lf 16791892478100) (lf 17340694551580) (lf 16791892478100) (lf 16791892478100)) (node (lf 6128983214411523092) (lf 15971282112550) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6777679273082794040) (lf 5992772710976548) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 85667) (lf 11977627819032) (lf 85667) (lf 85667)) (node (lf 17205014647962) (lf 8878852511131678) (lf 17205014647962) (lf 17205014647962)) (node (lf 110800) (lf 7329637663262728) (lf 110800) (lf 110800)) (node (lf 33880697) (lf 8175853332626470) (lf 33880697) (lf 33880697)))) (node (node (node (lf 4758337233296296964) (lf 200005) (lf 8319478382252080) (lf 4758337233296296964)) (node (lf 16105366963338) (lf 14596215711822) (lf 16105366963338) (lf 16105366963338)) (node (lf 34410429616) (lf 8739491558756398) (lf 34410429616) (lf 34410429616)) (node (lf 28628523) (lf 6907563170876428) (lf 28628523) (lf 28628523))) (node (node (lf 7259959083209862) (lf 51191836) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25950507665) (lf 8738526533284888) (lf 25950507665) (lf 25950507665)) (node (lf 54892173) (lf 8881057171548232) (lf 54892173) (lf 54892173)) (node (lf 125557) (lf 5992769758186510) (lf 125557) (lf 125557))) (node (node (lf 6565385) (lf 17343526271022) (lf 6565385) (lf 6565385)) (node (lf 33201942183) (lf 17341768297500) (lf 33201942183) (lf 33201942183)) (node (lf 126681) (lf 16246162642992) (lf 126681) (lf 126681)) (node (lf 66976507) (lf 12116654317604) (lf 66976507) (lf 66976507))) (node (node (lf 7394315783) (lf 25002275868) (lf 7394315783) (lf 7394315783)) (node (lf 64065) (lf 7472852006637598) (lf 64065) (lf 64065)) (node (lf 124647) (lf 8174474916549640) (lf 124647) (lf 124647)) (node (lf 199939) (lf 8601364335746086) (lf 199939) (lf 199939)))))) (node (node (node (node (node (lf 17925) (lf 207763) (lf 6908254392180778) (lf 17925)) (node (lf 5299825684776764422) (lf 33323806748) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 64029) (lf 8951007962242078) (lf 64029) (lf 64029)) (node (lf 120483) (lf 6908249828777992) (lf 120483) (lf 120483))) (node (node (lf 27015844487) (lf 218441) (lf 8601365677923376) (lf 27015844487)) (node (lf 22029) (lf 17345800108116) (lf 22029) (lf 22029)) (node (lf 101059) (lf 8883527583068206) (lf 101059) (lf 101059)) (node (lf 62248619) (lf 8596413043723276) (lf 62248619) (lf 62248619))) (node (node (lf 28089589385) (lf 26222862400) (lf 28089589385) (lf 28089589385)) (node (lf 25816289424) (lf 7472301445513240) (lf 25816289424) (lf 25816289424)) (node (lf 54889101) (lf 14519709476872) (lf 54889101) (lf 54889101)) (node (lf 6705727369736931380) (lf 8174475721856014) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14955017) (lf 17066632212532) (lf 14955017) (lf 14955017)) (node (lf 16930540702870) (lf 14593515615260) (lf 16930540702870) (lf 16930540702870)) (node (lf 126663) (lf 31165818424) (lf 126663) (lf 126663)) (node (lf 66975467) (lf 8315628480913444) (lf 66975467) (lf 66975467)))) (node (node (node (lf 83603) (lf 211225) (lf 16378081341482) (lf 83603)) (node (lf 7661178405) (lf 12804409029672) (lf 7661178405) (lf 7661178405)) (node (lf 17062196783) (lf 7471478959269928) (lf 17062196783) (lf 17062196783)) (node (lf 61196997) (lf 8317823746088968) (lf 61196997) (lf 61196997))) (node (node (lf 7048439728771718) (lf 220075) (lf 16386402865208) (lf 7048439728771718)) (node (lf 14910510631) (lf 17337741752344) (lf 14910510631) (lf 14910510631)) (node (lf 54366919) (lf 8739492364062772) (lf 54366919) (lf 54366919)) (node (lf 33349167) (lf 6908250365648908) (lf 33349167) (lf 33349167))) (node (node (lf 40709779) (lf 14594741413912) (lf 40709779) (lf 40709779)) (node (lf 8527424343074466) (lf 12390725860380) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32132402831) (lf 14523737072652) (lf 32132402831) (lf 32132402831)) (node (lf 8742593090398388) (lf 9023573582732302) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 12803069781130) (lf 17343529416762) (lf 12803069781130) (lf 12803069781130)) (node (lf 16255314457) (lf 17070110579740) (lf 16255314457) (lf 16255314457)) (node (lf 127705) (lf 17624163474515) (lf 127705) (lf 127705)) (node (lf 34426189036) (lf 8177090014781476) (lf 34426189036) (lf 34426189036)))) (node (node (node (lf 51712645) (lf 202023) (lf 9021515756511274) (lf 51712645)) (node (lf 14107828777) (lf 17478138788910) (lf 14107828777) (lf 14107828777)) (node (lf 34276212383) (lf 8950047231737896) (lf 34276212383) (lf 34276212383)) (node (lf 61197991) (lf 8172551308057612) (lf 61197991) (lf 61197991))) (node (node (lf 38083211) (lf 200053) (lf 9023992342046782) (lf 38083211)) (node (lf 25682075279) (lf 7470652178059288) (lf 25682075279) (lf 25682075279)) (node (lf 14114132489) (lf 8954172279420982) (lf 14114132489) (lf 14114132489)) (node (lf 33873517) (lf 7331424906542092) (lf 33873517) (lf 33873517))) (node (node (lf 28635900563) (lf 28496930844) (lf 28635900563) (lf 28635900563)) (node (lf 15718443541) (lf 17065010286620) (lf 15718443541) (lf 15718443541)) (node (lf 54891153) (lf 16795911120916) (lf 54891153) (lf 54891153)) (node (lf 66973367) (lf 12251945788436) (lf 66973367) (lf 66973367))) (node (node (lf 8141337) (lf 14596229081166) (lf 8141337) (lf 8141337)) (node (lf 25684698795) (lf 8948396622106654) (lf 25684698795) (lf 25684698795)) (node (lf 104091) (lf 7328125834763272) (lf 104091) (lf 104091)) (node (lf 17626477227198) (lf 8174478943081510) (lf 17626477227198) (lf 17626477227198)))) (node (node (node (lf 39657095) (lf 198969) (lf 16791205081136) (lf 39657095)) (node (lf 15966585310344) (lf 13769702936640) (lf 15966585310344) (lf 15966585310344)) (node (lf 98881) (lf 7049404735319086) (lf 98881) (lf 98881)) (node (lf 31333388969) (lf 6907425731921932) (lf 31333388969) (lf 31333388969))) (node (node (lf 23529856651) (lf 215421) (lf 9023997979191400) (lf 23529856651)) (node (lf 8386960790473870) (lf 8878851705825304) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 8177095005538440) (lf 8950600208781376) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12956659814015024) (lf 9023160997433356) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 40185491) (lf 17343522076702) (lf 40185491) (lf 40185491)) (node (lf 7664854567) (lf 13768073439260) (lf 7664854567) (lf 7664854567)) (node (lf 14872050501780) (lf 14525355555882) (lf 14872050501780) (lf 14872050501780)) (node (lf 9024343486091480) (lf 8314941286140964) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 24337795717) (lf 13764334227480) (lf 24337795717) (lf 24337795717)) (node (lf 32801339) (lf 8949358694788126) (lf 32801339) (lf 32801339)) (node (lf 54887) (lf 6203875186985992) (lf 54887) (lf 54887)) (node (lf 67501821) (lf 8317003138893862) (lf 67501821) (lf 67501821))))) (node (node (node (node (lf 4650039322884967428) (lf 198921) (lf 8385998030921770) (lf 4650039322884967428)) (node (lf 24606232199) (lf 11978433125406) (lf 24606232199) (lf 24606232199)) (node (lf 8740697631) (lf 8883525435584542) (lf 8740697631) (lf 8740697631)) (node (lf 117349) (lf 9019312169836552) (lf 117349) (lf 117349))) (node (node (lf 20573393541) (lf 218447) (lf 8386961177345074) (lf 20573393541)) (node (lf 25101) (lf 17488607771772) (lf 25101) (lf 25101)) (node (lf 13578310213) (lf 7260511774731316) (lf 13578310213) (lf 13578310213)) (node (lf 65918635) (lf 11701116228620) (lf 65918635) (lf 65918635))) (node (node (lf 28097979021) (lf 33874059388) (lf 28097979021) (lf 28097979021)) (node (lf 5514450355327091730) (lf 7472851201331224) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 27970341004) (lf 14525346642952) (lf 27970341004) (lf 27970341004)) (node (lf 33484564149) (lf 6908250634084366) (lf 33484564149) (lf 33484564149))) (node (node (lf 14863981684872) (lf 13425310200886) (lf 14863981684872) (lf 14863981684872)) (node (lf 16255315509) (lf 13769684058140) (lf 16255315509) (lf 16255315509)) (node (lf 111193) (lf 32804497464) (lf 111193) (lf 111193)) (node (lf 8954181570909370) (lf 12254093272100) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 3412485) (lf 210207) (lf 7331428933073962) (lf 3412485)) (node (lf 6587436553) (lf 14591115438120) (lf 6587436553) (lf 6587436553)) (node (lf 17062194719) (lf 6767928951204904) (lf 17062194719) (lf 17062194719)) (node (lf 62245541) (lf 8319473013542920) (lf 62245541) (lf 62245541))) (node (node (lf 11279883) (lf 201065) (lf 7331843934292030) (lf 11279883)) (node (lf 14914706983) (lf 7258858749180952) (lf 14914706983) (lf 14914706983)) (node (lf 54365831) (lf 8738530559816758) (lf 54365831) (lf 54365831)) (node (lf 34288293551) (lf 8385994004389900) (lf 34288293551) (lf 34288293551))) (node (node (lf 11415071251) (lf 26213891100) (lf 11415071251) (lf 11415071251)) (node (lf 92725) (lf 14177439071260) (lf 92725) (lf 92725)) (node (lf 16383207115918) (lf 15971275296780) (lf 16383207115918) (lf 16383207115918)) (node (lf 31780467) (lf 11289873106964) (lf 31780467) (lf 31780467))) (node (node (lf 7612941) (lf 14182002492992) (lf 7612941) (lf 7612941)) (node (lf 16255308313) (lf 17345794844700) (lf 16255308313) (lf 16255308313)) (node (lf 65385113) (lf 5850244757067784) (lf 65385113) (lf 65385113)) (node (lf 17347436095) (lf 8389845516341284) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 43330181) (lf 197931) (lf 9023165023965226) (lf 43330181)) (node (lf 22726658697) (lf 17341505140788) (lf 22726658697) (lf 22726658697)) (node (lf 25684696735) (lf 8950596987555880) (lf 25684696735) (lf 25684696735)) (node (lf 64868007) (lf 6202638773266444) (lf 64868007) (lf 64868007))) (node (node (lf 6316367371) (lf 211321) (lf 8601230923323460) (lf 6316367371)) (node (lf 23533014671) (lf 6345164579691544) (lf 23533014671) (lf 23533014671)) (node (lf 31325523653) (lf 8738943413551162) (lf 31325523653) (lf 31325523653)) (node (lf 29151825) (lf 8598062311177228) (lf 29151825) (lf 29151825))) (node (node (lf 28635900549) (lf 33865660444) (lf 28635900549) (lf 28635900549)) (node (lf 24340417173) (lf 12530312829980) (lf 24340417173) (lf 24340417173)) (node (lf 108227) (lf 14525353983012) (lf 108227) (lf 108227)) (node (lf 17345866345) (lf 17612083851284) (lf 17345866345) (lf 17345866345))) (node (node (lf 19799807113240) (lf 17345813477460) (lf 19799807113240) (lf 19799807113240)) (node (lf 33738815147) (lf 7048852832017438) (lf 33738815147) (lf 33738815147)) (node (lf 24422941) (lf 7328538151626760) (lf 24422941) (lf 24422941)) (node (lf 131713) (lf 12116922753062) (lf 131713) (lf 131713)))) (node (node (node (lf 52252295) (lf 208185) (lf 8176266991667248) (lf 52252295)) (node (lf 5372024291182003210) (lf 17343115753536) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17068593) (lf 8879266975478830) (lf 17068593) (lf 17068593)) (node (lf 17073763371208) (lf 8385169370662924) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27824823943) (lf 213375) (lf 27824823943) (lf 27824823943)) (node (lf 17064495) (lf 7471614250740760) (lf 17064495) (lf 17064495)) (node (lf 104011) (lf 8951012525644864) (lf 104011) (lf 104011)) (node (lf 30729779) (lf 9023985631160332) (lf 30729779) (lf 30729779))) (node (node (lf 41758355) (lf 13216730873896) (lf 41758355) (lf 41758355)) (node (lf 5588619149531696150) (lf 17341499861020) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 48729) (lf 15971283161130) (lf 48729) (lf 48729)) (node (lf 17625670865112) (lf 11704337454116) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 12392097727620) (lf 17337747044376) (lf 12392097727620) (lf 12392097727620)) (node (lf 30237) (lf 8949633572697118) (lf 30237) (lf 30237)) (node (lf 6381115388755739682) (lf 8314937528044552) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 67500793) (lf 8319477040074790) (lf 67500793) (lf 67500793))))) (node (node (node (node (lf 83589) (lf 208137) (lf 6697285597029418) (lf 83589)) (node (lf 31052357287) (lf 13215383715870) (lf 31052357287) (lf 31052357287)) (node (lf 17062723127) (lf 6556272961281064) (lf 17062723127) (lf 17062723127)) (node (lf 30726757) (lf 16236078460936) (lf 30726757) (lf 30726757))) (node (node (lf 22722978441) (lf 218453) (lf 14319978842168) (lf 22722978441)) (node (lf 55845) (lf 12389920552984) (lf 55845) (lf 55845)) (node (lf 55939781) (lf 6768205439726644) (lf 55939781) (lf 55939781)) (node (lf 64109) (lf 8174475453420556) (lf 64109) (lf 64109))) (node (node (lf 7330463521249416) (lf 13424765463576) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25146780339) (lf 8740313239693336) (lf 25146780339) (lf 25146780339)) (node (lf 106063) (lf 16246152157192) (lf 106063) (lf 106063)) (node (lf 33484556981) (lf 8386956345506830) (lf 33484556981) (lf 33484556981))) (node (node (lf 29031213192) (lf 17343528368182) (lf 29031213192) (lf 29031213192)) (node (lf 7664849433) (lf 17343110479900) (lf 7664849433) (lf 7664849433)) (node (lf 31765065) (lf 16246167885892) (lf 31765065) (lf 31765065)) (node (lf 32828013) (lf 16239836557348) (lf 32828013) (lf 32828013)))) (node (node (node (lf 5511685) (lf 200993) (lf 8598066337709098) (lf 5511685)) (node (lf 14103629321) (lf 12392897472558) (lf 14103629321) (lf 14103629321)) (node (lf 25954186927) (lf 8738528680768552) (lf 25954186927) (lf 25954186927)) (node (lf 8601235784829092) (lf 9023435338471432) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 53287563) (lf 205711) (lf 8317830993846334) (lf 53287563)) (node (lf 5444222897855681550) (lf 8947708622027800) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 10890808901) (lf 7261199237939254) (lf 10890808901) (lf 10890808901)) (node (lf 32138698415) (lf 13487825776652) (lf 32138698415) (lf 32138698415))) (node (node (lf 11422413333) (lf 26220194844) (lf 11422413333) (lf 11422413333)) (node (lf 15718443571) (lf 17475986537500) (lf 15718443571) (lf 15718443571)) (node (lf 54894281) (lf 14519711049742) (lf 54894281) (lf 54894281)) (node (lf 33353271) (lf 6274520420209684) (lf 33353271) (lf 33353271))) (node (node (lf 21381328527) (lf 17068653080640) (lf 21381328527) (lf 21381328527)) (node (lf 5624718383880622104) (lf 17488603052060) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 63059) (lf 6694669693491208) (lf 63059) (lf 63059)) (node (lf 6886012573489609790) (lf 8601226628356132) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 69127) (lf 197939) (lf 9023989657692202) (lf 69127)) (node (lf 23800924809) (lf 17066895667254) (lf 23800924809) (lf 23800924809)) (node (lf 34275684015) (lf 8740315387177000) (lf 34275684015) (lf 34275684015)) (node (lf 27577929) (lf 8595176093132812) (lf 27577929) (lf 27577929))) (node (node (lf 23526186635) (lf 217465) (lf 8600957656027216) (lf 23526186635)) (node (lf 32123999887) (lf 7471064494922776) (lf 32123999887) (lf 32123999887)) (node (lf 28104297097) (lf 8880642975636538) (lf 28104297097) (lf 28104297097)) (node (lf 28627537) (lf 8598474628040716) (lf 28627537) (lf 28627537))) (node (node (lf 7471476828873860) (lf 34142485532) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 24340154516) (lf 14179586563100) (lf 24340154516) (lf 24340154516)) (node (lf 15725791765) (lf 17620549042212) (lf 15725791765) (lf 15725791765)) (node (lf 6777925770117435480) (lf 9023436949084180) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 22051) (lf 20438857752) (lf 22051) (lf 22051)) (node (lf 17205419664554) (lf 6767790170073118) (lf 17205419664554) (lf 17205419664554)) (node (lf 48671) (lf 6203737748031496) (lf 48671) (lf 48671)) (node (lf 33881721) (lf 14315952304166) (lf 33881721) (lf 33881721)))) (node (node (node (lf 9808654857) (lf 205119) (lf 8317829114798128) (lf 9808654857)) (node (lf 12805221467274) (lf 17069311586376) (lf 12805221467274) (lf 12805221467274)) (node (lf 17068593) (lf 8738941802938414) (lf 17068593) (lf 17068593)) (node (lf 17073762832552) (lf 6203875723856908) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 7259957204161670) (lf 21917409304) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25950510761) (lf 6768201681630232) (lf 25950510761) (lf 25950510761)) (node (lf 104075) (lf 8883529998987328) (lf 104075) (lf 104075)) (node (lf 64874163) (lf 7329638468569102) (lf 64874163) (lf 64874163))) (node (node (lf 48049799) (lf 13425308103726) (lf 48049799) (lf 48049799)) (node (lf 33201942195) (lf 13768341875740) (lf 33201942195) (lf 33201942195)) (node (lf 6165082517612825622) (lf 17620550615082) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32831091) (lf 8315216164049956) (lf 32831091) (lf 32831091))) (node (node (lf 15692243223684) (lf 23391656988) (lf 15692243223684) (lf 15692243223684)) (node (lf 17066525) (lf 8738939655454750) (lf 17066525) (lf 17066525)) (node (lf 117443) (lf 6696731277808648) (lf 117443) (lf 117443)) (node (lf 17695063011520) (lf 8390120662685734) (lf 17695063011520) (lf 17695063011520))))) (node (node (node (node (lf 99975) (lf 199957) (lf 13491852308522) (lf 99975)) (node (lf 8104935117636742) (lf 17338552350750) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471211567) (lf 8948810281147432) (lf 8471211567) (lf 8471211567)) (node (lf 30722597) (lf 7331836686534664) (lf 30722597) (lf 30722597))) (node (node (lf 5921439234722948) (lf 218455) (lf 15970863194168) (lf 5921439234722948)) (node (lf 14911036967) (lf 13764315330584) (lf 14911036967) (lf 14911036967)) (node (lf 55937669) (lf 7472305203609652) (lf 55937669) (lf 55937669)) (node (lf 122479) (lf 9018900389843980) (lf 122479) (lf 122479))) (node (node (lf 13380115) (lf 13214558224408) (lf 13380115) (lf 13380115)) (node (lf 32664021683) (lf 8953893374980120) (lf 32664021683) (lf 32664021683)) (node (lf 6020121941324106766) (lf 14521858017292) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32943483573) (lf 8388193296097294) (lf 32943483573) (lf 32943483573))) (node (node (lf 41760395) (lf 13770116599866) (lf 41760395) (lf 41760395)) (node (lf 8739121689) (lf 17069305270300) (lf 8739121689) (lf 8739121689)) (node (lf 56994505) (lf 17623358165075) (lf 56994505) (lf 56994505)) (node (lf 34023009005) (lf 8316590553594916) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 18106885) (lf 204069) (lf 9020691122784298) (lf 18106885)) (node (lf 7661177353) (lf 13767287017518) (lf 7661177353) (lf 7661177353)) (node (lf 25954184863) (lf 7261197358891048) (lf 25954184863) (lf 25954184863)) (node (lf 29150759) (lf 5850382732893196) (lf 29150759) (lf 29150759))) (node (node (lf 53302923) (lf 216433) (lf 8389849006002238) (lf 53302923)) (node (lf 32124526251) (lf 6555858496933912) (lf 32124526251) (lf 32124526251)) (node (lf 14112034313) (lf 8950049110786102) (lf 14112034313) (lf 14112034313)) (node (lf 16455422287022) (lf 16374054809612) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 4974933053048890372) (lf 26222821404) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15717393941) (lf 12804386476060) (lf 15717393941) (lf 15717393941)) (node (lf 54894225) (lf 14522665423892) (lf 54894225) (lf 54894225)) (node (lf 65400503) (lf 8596688995374100) (lf 65400503) (lf 65400503))) (node (node (lf 25543128214) (lf 14183106911304) (lf 25543128214) (lf 25543128214)) (node (lf 16545331) (lf 7048440515153950) (lf 16545331) (lf 16545331)) (node (lf 108235) (lf 8313150821636104) (lf 108235) (lf 108235)) (node (lf 34560929471) (lf 6274522836128806) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 37556871) (lf 207155) (lf 14317294481456) (lf 37556871)) (node (lf 12117354301576) (lf 14593531357242) (lf 12117354301576) (lf 12117354301576)) (node (lf 8950050334534814) (lf 6767792317556782) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 16267907625) (lf 6203738284902412) (lf 16267907625) (lf 16267907625))) (node (node (lf 27821153927) (lf 201607) (lf 8601235755161704) (lf 27821153927)) (node (lf 8386960926004390) (lf 6556683130660888) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 29180138121) (lf 7261750335934528) (lf 29180138121) (lf 29180138121)) (node (lf 33870385) (lf 8388193027661836) (lf 33870385) (lf 33870385))) (node (node (lf 8139287) (lf 13770109259806) (lf 8139287) (lf 8139287)) (node (lf 16791892478100) (lf 17478134029340) (lf 16791892478100) (lf 16791892478100)) (node (lf 6128982939130169364) (lf 16383598976038) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 6777925770114281528) (lf 6203878945082404) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 87715) (lf 12389944682520) (lf 87715) (lf 87715)) (node (lf 8809174868251802) (lf 6556821374921758) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 131288) (lf 8174062599686152) (lf 131288) (lf 131288)) (node (lf 17346916929) (lf 8316590822030374) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 9293627408781830) (lf 204101) (lf 8389847126954032) (lf 9293627408781830)) (node (lf 8245948290253962) (lf 17070116892750) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 67207870) (lf 8880229048160302) (lf 67207870) (lf 67207870)) (node (lf 29152811) (lf 7329775639088140) (lf 29152811) (lf 29152811))) (node (node (lf 19499129481) (lf 26213949470) (lf 19499129481) (lf 19499129481)) (node (lf 25816292520) (lf 8879264022688792) (lf 25816292520) (lf 25816292520)) (node (lf 62232261) (lf 8883531072729160) (lf 62232261) (lf 62232261)) (node (lf 16808995413) (lf 8314938333350926) (lf 16808995413) (lf 16808995413))) (node (node (lf 14955031) (lf 12806024623156) (lf 14955031) (lf 14955031)) (node (lf 13081309170838) (lf 17479207775260) (lf 13081309170838) (lf 13081309170838)) (node (lf 111255) (lf 16795918460976) (lf 111255) (lf 111255)) (node (lf 66451187) (lf 6697147352768548) (lf 66451187) (lf 66451187))) (node (node (lf 5298136284355380230) (lf 25807585308) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 32801309) (lf 8739489411272734) (lf 32801309) (lf 32801309)) (node (lf 118467) (lf 8315212405953544) (lf 118467) (lf 118467)) (node (lf 201607) (lf 9023576803957798) (lf 201607) (lf 201607)))))) (node (node (node (node (node (lf 5639) (lf 209815) (lf 7330466860392490) (lf 5639)) (node (lf 24607806119) (lf 33860679708) (lf 24607806119) (lf 24607806119)) (node (lf 11126791400351772) (lf 8740314044999710) (lf 11126791400351772) (lf 11126791400351772)) (node (lf 124611) (lf 7330462296989704) (lf 124611) (lf 124611))) (node (node (lf 22722974343) (lf 210255) (lf 16241715605554) (lf 22722974343)) (node (lf 55851) (lf 17483239062612) (lf 55851) (lf 55851)) (node (lf 102083) (lf 8954171205679150) (lf 102083) (lf 102083)) (node (lf 65920747) (lf 9018625511934988) (lf 65920747) (lf 65920747))) (node (node (lf 28097979023) (lf 27700043854) (lf 28097979023) (lf 28097979023)) (node (lf 91699) (lf 8738938850148376) (lf 91699) (lf 91699)) (node (lf 62235277) (lf 14522125405192) (lf 62235277) (lf 62235277)) (node (lf 6705586425683814452) (lf 8315213211259918) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 5047131659050690568) (lf 17341510121524) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668436843023510) (lf 17067426214940) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 102039) (lf 31193878584) (lf 102039) (lf 102039)) (node (lf 66975419) (lf 8385997225615396) (lf 66975419) (lf 66975419)))) (node (node (node (lf 99987) (lf 214297) (lf 16790399774762) (lf 99987)) (node (lf 5513169417) (lf 13216725893160) (lf 5513169417) (lf 5513169417)) (node (lf 17062196767) (lf 8738116363905064) (lf 17062196767) (lf 17062196767)) (node (lf 61196965) (lf 8388192490790920) (lf 61196965) (lf 61196965))) (node (node (lf 7048439728771716) (lf 197987) (lf 17623358165048) (lf 7048439728771716)) (node (lf 14914706987) (lf 17475181230104) (lf 14914706987) (lf 14914706987)) (node (lf 60658375) (lf 8883528388374580) (lf 60658375) (lf 60658375)) (node (lf 29138479) (lf 7330462833860620) (lf 29138479) (lf 29138479))) (node (node (lf 47003283) (lf 17068642594840) (lf 47003283) (lf 47003283)) (node (lf 8527149196461202) (lf 12528165338140) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 16383207118022) (lf 28356669452) (lf 16383207118022) (lf 16383207118022)) (node (lf 8883330578753716) (lf 5992633124538388) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 7612941) (lf 17480968371258) (lf 7612941) (lf 7612941)) (node (lf 8739115545) (lf 17344989535260) (lf 8739115545) (lf 8739115545)) (node (lf 111257) (lf 5005819820644360) (lf 111257) (lf 111257)) (node (lf 34022746348) (lf 8317827504185380) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 39131781) (lf 204071) (lf 8319477576945706) (lf 39131781)) (node (lf 14105727497) (lf 13218336505908) (lf 14105727497) (lf 14105727497)) (node (lf 25684700847) (lf 7261747114709032) (lf 25684700847) (lf 25684700847)) (node (lf 64872167) (lf 8313288797461516) (lf 64872167) (lf 64872167))) (node (node (lf 38083205) (lf 205173) (lf 8317831799152708) (lf 38083205)) (node (lf 32128197295) (lf 8737289582694424) (lf 32128197295) (lf 32128197295)) (node (lf 5912387943877872708) (lf 7050093540704314) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29153873) (lf 8175849842965516) (lf 29153873) (lf 29153873))) (node (node (lf 24333593221) (lf 28505319452) (lf 24333593221) (lf 24333593221)) (node (lf 13912597) (lf 17339889242140) (lf 13912597) (lf 13912597)) (node (lf 43603) (lf 17620544847892) (lf 43603) (lf 43603)) (node (lf 64868023) (lf 8597238751192084) (lf 64868023) (lf 64868023))) (node (node (lf 17055261) (lf 17070130262094) (lf 17055261) (lf 17055261)) (node (lf 25684698779) (lf 6345165384997918) (lf 25684698779) (lf 25684698779)) (node (lf 128667) (lf 8313288260590600) (lf 128667) (lf 128667)) (node (lf 17626477223102) (lf 8315216432485414) (lf 17626477223102) (lf 17626477223102)))) (node (node (node (lf 43851399) (lf 201017) (lf 17615841947696) (lf 43851399)) (node (lf 15966585309320) (lf 14182019800128) (lf 15966585309320) (lf 15966585309320)) (node (lf 17071673) (lf 8738254608165934) (lf 17071673) (lf 17071673)) (node (lf 33481411241) (lf 7329638200133644) (lf 33481411241) (lf 33481411241))) (node (node (lf 27824823947) (lf 219517) (lf 8601373730987116) (lf 27824823947)) (node (lf 90673) (lf 6767926803721240) (lf 90673) (lf 90673)) (node (lf 8177644761352328) (lf 7473268886903872) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12956659812966448) (lf 8390117173024780) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 41759383) (lf 17480961031198) (lf 41759383) (lf 41759383)) (node (lf 8470687271) (lf 14180391872540) (lf 8470687271) (lf 8470687271)) (node (lf 16796599297172) (lf 14526160865322) (lf 16796599297172) (lf 16796599297172)) (node (lf 17625670871272) (lf 8385310030842916) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 30783394469) (lf 14176651090968) (lf 30783394469) (lf 30783394469)) (node (lf 30261) (lf 6768202486936606) (lf 30261) (lf 30261)) (node (lf 58983) (lf 11425701448712) (lf 58983) (lf 58983)) (node (lf 34560932545) (lf 8177090283216934) (lf 34560932545) (lf 34560932545))))) (node (node (node (node (lf 69253) (lf 200969) (lf 8597104265027626) (lf 69253)) (node (lf 31052354215) (lf 12390749988894) (lf 31052354215) (lf 31052354215)) (node (lf 17062723131) (lf 8954169058195486) (lf 17062723131) (lf 17062723131)) (node (lf 30724709) (lf 7330599735944200) (lf 30724709) (lf 30724709))) (node (node (lf 22720877189) (lf 211285) (lf 16243326221368) (lf 22720877189)) (node (lf 55857) (lf 10878086297624) (lf 55857) (lf 55857)) (node (lf 11406618186253316) (lf 8738255413472308) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 61707947) (lf 6696731814679564) (lf 61707947) (lf 61707947))) (node (node (lf 28097979017) (lf 34142494846) (lf 28097979017) (lf 28097979017)) (node (lf 5516420955310679586) (lf 8880226095370264) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 31730013324) (lf 14526151952392) (lf 31730013324) (lf 31730013324)) (node (lf 34021435061) (lf 8315625528123406) (lf 34021435061) (lf 34021435061))) (node (node (lf 29031214228) (lf 13426115510326) (lf 29031214228) (lf 29031214228)) (node (lf 8739122729) (lf 14182002491420) (lf 8739122729) (lf 8739122729)) (node (lf 23374409) (lf 15968447276606) (lf 23374409) (lf 23374409)) (node (lf 129661) (lf 8597240898675748) (lf 129661) (lf 129661)))) (node (node (node (lf 5509637) (lf 215327) (lf 8175853869497386) (lf 5509637)) (node (lf 14105727527) (lf 17065016619048) (lf 14105727527) (lf 14105727527)) (node (lf 17062190623) (lf 8738253802859560) (lf 17062190623) (lf 17062190623)) (node (lf 64342725) (lf 8389841758244872) (lf 64342725) (lf 64342725))) (node (node (lf 37558923) (lf 204137) (lf 8317006360119358) (lf 37558923)) (node (lf 14910508559) (lf 7469964983286808) (lf 14910508559) (lf 14910508559)) (node (lf 60657287) (lf 8879268049220662) (lf 60657287) (lf 60657287)) (node (lf 32139746991) (lf 8597100238495756) (lf 32139746991) (lf 32139746991))) (node (node (lf 7121154581) (lf 22591328284) (lf 7121154581) (lf 7121154581)) (node (lf 14969395) (lf 14589757504540) (lf 14969395) (lf 14969395)) (node (lf 16383071587470) (lf 16246153205772) (lf 16383071587470) (lf 16383071587470)) (node (lf 33354359) (lf 8596276678510612) (lf 33354359) (lf 33354359))) (node (node (lf 81439) (lf 14182435036224) (lf 81439) (lf 81439)) (node (lf 5622748059043647512) (lf 17483234322460) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 48733) (lf 5990982246471688) (lf 48733) (lf 48733)) (node (lf 6886012574028586078) (lf 8600951750447140) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 51718789) (lf 199979) (lf 8390121199556650) (lf 51718789)) (node (lf 31317118629) (lf 17478944095284) (lf 31317118629) (lf 31317118629)) (node (lf 34275686063) (lf 8739903070313512) (lf 34275686063) (lf 34275686063)) (node (lf 60657319) (lf 10189287729164) (lf 60657319) (lf 60657319))) (node (node (lf 10615537167) (lf 213369) (lf 9023443391535172) (lf 10615537167)) (node (lf 32123999911) (lf 6556270813797400) (lf 32123999911) (lf 32123999911)) (node (lf 31327621831) (lf 8879680902955066) (lf 31327621831) (lf 31327621831)) (node (lf 29151793) (lf 7331837223405580) (lf 29151793) (lf 29151793))) (node (node (lf 12389946041476) (lf 33874049052) (lf 12389946041476) (lf 12389946041476)) (node (lf 32930883237) (lf 12805191785500) (lf 32930883237) (lf 32930883237)) (node (lf 124627) (lf 15971281588260) (lf 124627) (lf 124627)) (node (lf 17345866297) (lf 8177087867297812) (lf 17345866297) (lf 17345866297))) (node (node (lf 38671498268) (lf 17483252431956) (lf 38671498268) (lf 38671498268)) (node (lf 25145726619) (lf 7259959066123294) (lf 25145726619) (lf 25145726619)) (node (lf 32815645) (lf 8313700577454088) (lf 32815645) (lf 32815645)) (node (lf 17347443321) (lf 8174891259944998) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 6977933276680327) (lf 198973) (lf 8317004481071152) (lf 6977933276680327)) (node (lf 25144678027) (lf 17480554708032) (lf 25144678027) (lf 25144678027)) (node (lf 33337) (lf 7050091930091566) (lf 33337) (lf 33337)) (node (lf 17073763371176) (lf 8596275604768780) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 27829026447) (lf 215423) (lf 27829026447) (lf 27829026447)) (node (lf 25129) (lf 8738251655375896) (lf 25129) (lf 25129)) (node (lf 28089931) (lf 8740318608402496) (lf 28089931) (lf 28089931)) (node (lf 64875251) (lf 5991532807596046) (lf 64875251) (lf 64875251))) (node (node (lf 48049811) (lf 13426111840296) (lf 48049811) (lf 48049811)) (node (lf 5588619561984085014) (lf 17478939338780) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 61017) (lf 16246161070122) (lf 61017) (lf 61017)) (node (lf 17625670340824) (lf 6696735035905060) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 15692244011682) (lf 17475185998872) (lf 15692244011682) (lf 15692244011682)) (node (lf 64059) (lf 7050089782607902) (lf 64059) (lf 64059)) (node (lf 118501) (lf 6204150064894984) (lf 118501) (lf 118501)) (node (lf 34560406209) (lf 8389845784776742) (lf 34560406209) (lf 34560406209))))) (node (node (node (node (lf 99973) (lf 199949) (lf 8315766725174314) (lf 99973)) (node (lf 6415535501558918) (lf 13765139533854) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740691487) (lf 6767379195386920) (lf 8740691487) (lf 8740691487)) (node (lf 28625477) (lf 17610473238536) (lf 28625477) (lf 28625477))) (node (node (lf 27017945737) (lf 221525) (lf 15969252575288) (lf 27017945737)) (node (lf 55821) (lf 12527360030744) (lf 55821) (lf 55821)) (node (lf 52791941) (lf 8879267780785204) (lf 52791941) (lf 52791941)) (node (lf 66444011) (lf 8315212942824460) (lf 66444011) (lf 66444011))) (node (node (lf 14317311564940) (lf 13425302336536) (lf 14317311564940) (lf 14317311564940)) (node (lf 24609384083) (lf 8881050729097240) (lf 24609384083) (lf 24609384083)) (node (lf 14919441935) (lf 16795907975176) (lf 14919441935) (lf 14919441935)) (node (lf 33484548789) (lf 7331837491841038) (lf 33484548789) (lf 33484548789))) (node (node (lf 8141339) (lf 17480967322678) (lf 8141339) (lf 8141339)) (node (lf 16255315497) (lf 17480549957660) (lf 16255315497) (lf 16255315497)) (node (lf 23368217) (lf 16248990390376) (lf 23368217) (lf 23368217)) (node (lf 6849983639570143324) (lf 16789594468388) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 9705989) (lf 205089) (lf 7331841249937450) (lf 9705989)) (node (lf 7663276581) (lf 12530336427054) (lf 7663276581) (lf 7663276581)) (node (lf 25954186911) (lf 8879266170172456) (lf 25954186911) (lf 25954186911)) (node (lf 118375) (lf 9023572777425928) (lf 118375) (lf 118375))) (node (node (lf 40705675) (lf 211313) (lf 8388199738548286) (lf 40705675)) (node (lf 23802500775) (lf 6133646028722200) (lf 23802500775) (lf 23802500775)) (node (lf 14112034373) (lf 7472305472045110) (lf 14112034373) (lf 14112034373)) (node (lf 34288279215) (lf 14312462643212) (lf 34288279215) (lf 34288279215))) (node (node (lf 11422415381) (lf 25007256604) (lf 11422415381) (lf 11422415381)) (node (lf 13919781) (lf 11979749609500) (lf 13919781) (lf 13919781)) (node (lf 107215) (lf 14522663851022) (lf 107215) (lf 107215)) (node (lf 65400563) (lf 11702189970452) (lf 65400563) (lf 65400563))) (node (node (lf 25677346447) (lf 17343120734272) (lf 25677346447) (lf 25677346447)) (node (lf 5624718865320136728) (lf 6133646834028574) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 63051) (lf 6905775927597064) (lf 63051) (lf 63051)) (node (lf 34560931567) (lf 9023439096567844) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 3936775) (lf 199987) (lf 8315767530480688) (lf 3936775)) (node (lf 31319216805) (lf 17479212530742) (lf 31319216805) (lf 31319216805)) (node (lf 34275683999) (lf 8883526777761832) (lf 34275683999) (lf 34275683999)) (node (lf 31773257) (lf 9017388561344524) (lf 31773257) (lf 31773257))) (node (node (lf 27821153931) (lf 219513) (lf 9023170124238928) (lf 27821153931)) (node (lf 25681546895) (lf 8737701899557912) (lf 25681546895) (lf 25681546895)) (node (lf 31329718981) (lf 8881055292500026) (lf 31329718981) (lf 31329718981)) (node (lf 28627505) (lf 9020687096252428) (lf 28627505) (lf 28627505))) (node (node (lf 14592727393412) (lf 13425303909406) (lf 14592727393412) (lf 14592727393412)) (node (lf 32796664996) (lf 14591904996380) (lf 32796664996) (lf 32796664996)) (node (lf 6128983214411523140) (lf 14522670142502) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6777925770117435448) (lf 9023574388038676) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 26147) (lf 10878116183064) (lf 26147) (lf 26147)) (node (lf 17205419664538) (lf 7471477617092638) (lf 17205419664538) (lf 17205419664538)) (node (lf 67482321) (lf 11288262494216) (lf 67482321) (lf 67482321)) (node (lf 17347441217) (lf 15965226037286) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 9291426234108932) (lf 209815) (lf 8388197859500080) (lf 9291426234108932)) (node (lf 16105367754402) (lf 17344189495368) (lf 16105367754402) (lf 16105367754402)) (node (lf 34544647857) (lf 8879679292342318) (lf 34544647857) (lf 34544647857)) (node (lf 120427) (lf 11426238319628) (lf 120427) (lf 120427))) (node (node (lf 7259959083474570) (lf 26212376600) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 23802499729) (lf 7049676660438040) (lf 23802499729) (lf 23802499729)) (node (lf 54367883) (lf 8953898743689280) (lf 54367883) (lf 54367883)) (node (lf 65922739) (lf 8314800894396430) (lf 65922739) (lf 65922739))) (node (node (lf 6414433838244998) (lf 13217511014446) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24608853655) (lf 14592978742300) (lf 24608853655) (lf 24608853655)) (node (lf 111315) (lf 14526162438192) (lf 111315) (lf 111315)) (node (lf 32831035) (lf 8385584908751908) (lf 32831035) (lf 32831035))) (node (node (lf 85543) (lf 24196966428) (lf 85543) (lf 85543)) (node (lf 32801333) (lf 8879677144858654) (lf 32801333) (lf 32801333)) (node (lf 117411) (lf 6907837511914504) (lf 117411) (lf 117411)) (node (lf 197891) (lf 8601226896791590) (lf 197891) (lf 197891))))) (node (node (node (node (lf 75403) (lf 205077) (lf 14316489175082) (lf 75403)) (node (lf 8104935922943110) (lf 17475991305246) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8471211551) (lf 6556685278144552) (lf 8471211551) (lf 8471211551)) (node (lf 26511909) (lf 8316999112361992) (lf 26511909) (lf 26511909))) (node (node (lf 7047339141565572) (lf 210267) (lf 16245742149688) (lf 7047339141565572)) (node (lf 14911036943) (lf 14176633763864) (lf 14911036943) (lf 14911036943)) (node (lf 8036632260609156) (lf 8738942608244788) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29152847) (lf 6274931663331340) (lf 29152847) (lf 29152847))) (node (node (lf 39660179) (lf 13426107645976) (lf 39660179) (lf 39660179)) (node (lf 32662447763) (lf 8954168252889112) (lf 32662447763) (lf 32662447763)) (node (lf 6020685853485732878) (lf 14522126453772) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8883537143515348) (lf 8319473818849294) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 49102491) (lf 14182433463354) (lf 49102491) (lf 49102491)) (node (lf 16257413685) (lf 17344184225820) (lf 16257413685) (lf 16257413685)) (node (lf 65385173) (lf 17623379935336) (lf 65385173) (lf 65385173)) (node (lf 34560404205) (lf 7331840444631076) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 37032581) (lf 207141) (lf 8177090820087850) (lf 37032581)) (node (lf 14107824677) (lf 14591920744494) (lf 14107824677) (lf 14107824677)) (node (lf 34276212407) (lf 7472303592996904) (lf 34276212407) (lf 34276212407)) (node (lf 62771943) (lf 5991120222297100) (lf 62771943) (lf 62771943))) (node (node (lf 7118946179815563) (lf 218023) (lf 8600955240108094) (lf 7118946179815563)) (node (lf 25682075303) (lf 6766964731039768) (lf 25682075303) (lf 25682075303)) (node (lf 14114132549) (lf 8881054755629110) (lf 14114132549) (lf 14114132549)) (node (lf 17486886575278) (lf 16786373242892) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 4974933053049678340) (lf 26886311964) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 14969381) (lf 13216704909340) (lf 14969381) (lf 14969381)) (node (lf 107209) (lf 14523470733332) (lf 107209) (lf 107209)) (node (lf 66973427) (lf 12114506833940) (lf 66973427) (lf 66973427))) (node (node (lf 25543128206) (lf 14595423774792) (lf 25543128206) (lf 25543128206)) (node (lf 16545323) (lf 7259546749259806) (lf 16545323) (lf 16545323)) (node (lf 128723) (lf 8594625800443912) (lf 128723) (lf 128723)) (node (lf 34560925375) (lf 11704605889574) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 39654023) (lf 210231) (lf 15966568214576) (lf 39654023)) (node (lf 15966585310372) (lf 17067432538170) (lf 15966585310372) (lf 15966585310372)) (node (lf 8950050334530718) (lf 8878854658615342) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 6489412817325690920) (lf 6274107029604364) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 23529857679) (lf 211325) (lf 9023448223373416) (lf 23529857679)) (node (lf 8385998717799566) (lf 6767789364766744) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31327621769) (lf 7472856570040384) (lf 31327621769) (lf 31327621769)) (node (lf 27566641) (lf 8319473550413836) (lf 27566641) (lf 27566641))) (node (node (lf 14430743) (lf 14182426123294) (lf 14430743) (lf 14430743)) (node (lf 32796657812) (lf 12531118139420) (lf 32796657812) (lf 32796657812)) (node (lf 32940337813) (lf 14523476500522) (lf 32940337813) (lf 32940337813)) (node (lf 6777925769845846072) (lf 11429459545124) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 91811) (lf 12527383637016) (lf 91811) (lf 91811)) (node (lf 17069621) (lf 6767927609027614) (lf 17069621) (lf 17069621)) (node (lf 131280) (lf 8314800089090056) (lf 131280) (lf 131280)) (node (lf 33880641) (lf 8386959566732326) (lf 33880641) (lf 33880641)))) (node (node (node (lf 9293627408781828) (lf 209221) (lf 9023165829271600) (lf 9293627408781828)) (node (lf 25131) (lf 17344994801742) (lf 25131) (lf 25131)) (node (lf 34410429616) (lf 8950597792862254) (lf 34410429616) (lf 34410429616)) (node (lf 62773995) (lf 8174200575511564) (lf 62773995) (lf 62773995))) (node (node (lf 23794622093) (lf 24201994292) (lf 23794622093) (lf 23794622093)) (node (lf 23802237072) (lf 8949632767390744) (lf 23802237072) (lf 23802237072)) (node (lf 53316237) (lf 8954175500646478) (lf 53316237) (lf 53316237)) (node (lf 16808995381) (lf 6204150870201358) (lf 16808995381) (lf 16808995381))) (node (node (lf 6564361) (lf 13425309676596) (lf 6564361) (lf 6564361)) (node (lf 16930540709030) (lf 13219120837660) (lf 16930540709030) (lf 16930540709030)) (node (lf 108231) (lf 16246163167282) (lf 108231) (lf 108231)) (node (lf 66451179) (lf 6908253586874404) (lf 66451179) (lf 66451179))) (node (node (lf 5299825684777029154) (lf 26881331228) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 27165) (lf 8950595645378590) (lf 27165) (lf 27165)) (node (lf 118435) (lf 8596687384761352) (lf 118435) (lf 118435)) (node (lf 203659) (lf 6274935689863210) (lf 203659) (lf 203659)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b84f23ce87965de40176f481a26e69c220ec827a1b39c320059c4612b8c4e89f83e270e80560248aaa6dc903223b85fa15ca291005dc221b39c320e98c7611980163c78f2a3c89c4a7158c5a23b8d3633b8cfe3429c4e6fc854a4109b8a056a24e4218ffa42787de1365043162860207f900b1429b71005dc223a88c1e0689b9a1198c760058cbe2598ffe385918e40090fa37d81a26e6900a70e890601d8925402c1a2688890a0288c667104fff2a98aaa70e8dd724280a2319893d005dc223a88c1e1b39c323ff9c1e0689b9a0ec915a3fe902e40e90e24628e163828aaa3759c3a0059c4a14b850e3619b726fc9c4e059878a15c8d81005c6c22849b720d68016203877614286566fc803e1dacd0a13d40170d6806a708872209c8016061427b6f481a26e69c22402844212b9c463078ea231d827a2a98aaa70e890a0288c6624f896632f915e40090d21da427b6f4900a12b9c4631d9c223a88c1e1108df60689b9a688904270e890a0288c6609e8cbe2599c4324f8b362b3427b3a88c1e0e99156456915e3fc8ffa400908240e918a43489d6385876200080121fe8279410c1a26e68076245890640284ae7118c767088ea230784420e990423fc90820ff876a4338ffa43d918a2489c42385476b1da9c21710cf1e7108f2a7125c433168d3633f8d0a71050432418c1e410500b0689b9a708a27e70e890630d80762aaa29a7118ea240290823fc904343c8925402dc221198c760e983fe2758532004900909de1e609d500b6e69c2217e88ca1d8a1e643582764029041877c1a26e69b720d69c3a2aa8df60eca1dd8a6e27e0ec8c4e0f88092289a27e70e81a26e68aaa3138ffe70783b20f783e20249b720d6802237da1df688a1de8a4c50a6fc628b46d9099877cd0a13d862a2b596ed40ccc362419c227158f223a78e16463900243e89253ffc3a60689b9a708823a37686ca18890aa3fc90f24618ffe89f9c3a2418c3601d8aaa38389223a58ea22598ce67114fff70886ca0e98dda0689b9a08e862242a8ff2432844212b9c463a8876b8798769068dc220ec809a0689c4a31683e20fa844212584ae196869a1a99bd27119c1e71483a631d86ca3078dda3ff8f1e34d8cfe3429c4e6fc854a1e083fe1878c2b42191ba42b41a30269c220eca28a6dc81a2196869a1a99c1e7148f2a0eb8dda30a8ffe0f88bde2f88c4e7118ea238291863fc908242a90326f4a1de18787761e09bf205984f5877c6c21b1843215f9c3140cc3ae11986ca8a64fff37683ae8a79c21068e28a6dc809a70883b20fa83da2f98c1a3138c6631884967119c526f4a1de6fc81a219a9c1e091a1da0ab829e0b58b420c941a331d9c523a884428a4a2a2110819217d81fe6e2815a15180b6893969662e908a0e38ffe40c81a18a8cc7600f815e6e2a24e4208ff246182ae34a8aa6385629334985ee064816a28561df0ec809a0fa8c4e711a1de8a29b7205984f215e8d86713628b8a49c22196869a1a99c1e7148f2a0eb8dda30aa28a89fa29f110849612b9bd271186ca3a88e0a4618ff242090aa8a6c9d600486218a2c1828a2629710d803213c62930608d2602683b20fa8c66289628f2be87098a2cd26289628727a8a1d8a0cde61944cf30269b9a0249b72015802600889060ec8be22f98c1a3138c5a31883d67119c4a7148aaa24990f23fc90824538cf21449bf133cc4f214c857a15d856e7139b8a6f48cf231c80b60e98bda1028dda1b0864e707627f0ec80a231983e189ec0920646277347817a13d62731a09c2189bcde619480260fa626b36b9c49899e24e6e262636e29c4e897c172896cd1613c6257191864a0098be60fa62532cd8bb5893c3aa02d8546100505b4759059892cc7e33641f33128cd907bc1ee00c81f1891cde61a78e49890c7521c9875655d61cf1cb875a5734d8b362a241872d4965418e065444d8b873a1ba362a1c9890e1ce87061d702c8c7610061cf8738da6361a1d5873e1ce365a1d15fec4ca12e8c4e336577b05e8b9133accea5de8cb25fe623f46a910745f910588ecb462a28bb5710e23a1529c4e25f9c4188edbf225f9bed33accb632b9781339ccea2f78ce588dca962cd8b1588cca6e2788a5126bc166064499b26b899a2c5622f3458d79694da522c5622b34684f1889c7b6888cf163c48c15887c33a01449d731d8405272c9d62bc89c9344cd123438b91886cb560c862172d58325884d1c6448511b0ec83b613150134049119883c94a2788a76294620b3c38f8d881cf023d362033a28f0e3e585aa1ec61ff6f29c061199c11360cd1613e4d7f2fd8c0237b8d7a3e547ab3608bf235f432b2d683250c5c32a2be83151e9c7aa2e387a587ec2da0cd838587dcc4633661f334b8d3230561ef0cf8379184c6121b561eb09a830d2d7cb321cc8eb12b6ca8e2b68b5e2ad47131c4a1ea65c871664f471358395de1c495c587ac73a1c8991d879db9a0c09c21878c16205a8b91877cc0a2f8809a0fa61db091864d) (ReplayFast.packedGroup 6 0x6ed629715d84f18a4cff641c62732808b9189bc94e274626b1149bd1899d84260f87c659c6263091a257023829d879c526140852a6dc9bf2712876b0598769877c9520145c572418aaa2485c530ef8bf2300843e00d8655710c03200f843e2fd86556e6c0066ed807a01b9c3a2849b71464c44a708518f1b19c2142ac662708500f03684393b7d00e4644ecf3b38af63b7509f33f8d3540bc3460d080513fed1ba40b4ff3475919933dccfa7134c2b3008d75249c3421eb40170e986ca187400b3168d35001c0167038c2a427801670383b214684fe1479b726fc9c4a024816634283ea13d84f21dd800671486a61a79b9a7089c1e08e800a2499bd1002c3ae14c909e1108cf61b2861a42b8ffa4219c420ff9c3231e85a671340070059c0e1479c4a13f9bf21469b72708816634283b213d877613c909e1108cf60018ff242090aa0029c1e1e29c32710918e6f45c4314c83a61b383fe0fe8c7a02d9c4e16a9b89463d09e0059c0e249c49e1679c463679c4d002c3ae376918e18740070059c0e2369a220598d0a2849c3a30d89060ec80920fa84f61dd84f214c8006427844233d90ca43c8a0243789266e68aa634d869a3c09c1e2e482421e582a270c82f21b1875d001d09e1108cf6000800600280766e686a61a69c527079c2230d8dda18990aa42b8ff23fe91864219c423828ea2711849e6f486ca0fe5c433c78d35463c6c61b29c321659bd1457cd1a2e450df2418c362aa892542dc9fa2e4509f0059c0e0ec909e0f880921469b71427c01630a9c0d415d1b642a50174059055426cb8628740d30348b1541bc0da2c5504331f8ce1384c9062498e1243e916a463500b03384353ffc3b28954ff746d90813fbc3b20288c660f94e0f45a906d292c90e0348a4a324896133dc65a0059c0e0eca2726e6809a0fa8c2b3138c5a89a9c452f5cd020dccd062e4427b33f8d7509dc9122e441a30ba870902ac3b23188de60fa8026193401770881a26e686820058cf26fc849609d9c3215f83b202a83e2024900909dc01633d84960dc8bd609d40ab0689b9a3189c52005849689f8c4e2728ffe7089c463a88c1a2f78cf26fc8cf670e807624183b210c843602a80ce6e2815a09e877e70c86e2707823a376801a3838c2a3fb427b1b081a26e68c627148016125a27e31389ca3ff9c227118ea23068cf60dc827670c86e209e4cf312583b215b8cf20f88bde2f8a29533dc4960dc83b20ea83ae6fc9c1e15b8cf20f88bde2f8843218a876533cc01e00884362fc84f12f5c4960ec87761df9bf215b876613a8be200883e11d9c56e13b437389f9c3a0ec83de33c83d909dc1a26e68016125a27e70e83727148aaa30d9c220ec8276008803205483e22f78c4e31684367119c4a14c856e3a89bf233d84da4268ff24618f2a38542770688016125a27e70e83727149c220ec827602483e23138c5a7119c4a3a88bd61d9427b7078dda09e8e0e42a8c2b46d91851d9db9a2aa8c3670888ce3ca8e164628ffa433a1e61d94bd73169c4a2f7801612583b21b0843215b8bd509dc016125a27e0ec9b7209d86c22898c5a0f8801e10b856e8a442770688016125a27e70e837271482768778a2509ddb9a7148aaa01d9c1e08e827a42a8ff240d82750dcc01612583b231883e200880926dc852e1429c4a6fc8d0a15b84f109ec23a186401709e9c320059c5231883b20dc87761de9c1e1a7a26d0dcc3b26f4827a70c8c2a6fc904270888ce1b380167148c620e981a26e68ff66dc835a0dc909e15e85767139b8a31e80b610290823fc90de203852e3c79c4a275cd0a34d43736f49c2209e9c321b380167148c620e981a26e683b200881720f883ea6e2844212b869e02d9c4670789d608e8371400d00242d509f0ec84f2342852e712504314c855a155a2613fddbd2708827a70c86ce0059c5231883a60689b9a0ec809205983e20fa844212b869e7119c1e31d823a18690ae3fe90860ff853215684f23459c4d30adc2209e9c326f486ce0059c5231883a60689b9a0ec85421df850a6dc80920f883ea11084ae1a79c467078c7608e83fe0dccc2a186427b09e9c4a0dc8bd71439bf10dcc016714827a3189bd20e981a26e69c220ec857241083e20fa844212b869e7119c1e08e86ca0dc815205c81666e29b7202d806a27590863fe8ff642b801a2f586210dcdb9a707823a31d83a668884f213a8c063478d161dd8796713861a42b8ffa42183fe275855e02a9b8a01482522c3837229381f5410c0920288a2509ec0167148c626f483a60689b9a70883b2688827a6fc850a6dc80920f883ea12b869e7119c1e31d823a1b2878218690ae3fe9086110a24e4279b8a2329041427c01671483b2318850a6dc80920fa869e70787826f483a670886ca0689b9a08e861a42b8ffa42183e212b9c4631d909e3a99c5623b9042899509f0059c523189bd20e981a26e69c220ec850a6dc80920fa869e707823a1b2878218690331d890aa46d90c909ecd0a15c8d36)) (q (ReplayFast.packedGroup 6 0x88a4d830ee8d810fac3b20fa43e70ec83e524fc90a24f4df32a78df1094caa209443df0ec83dd0f8c3b20f843db0ec83d910ec3b610e443f0ed843d13ac3ba13a44370ed843510cc3b610c442f0ed842d2b5ca962b54acb2a58ac92b4ca962b44963243896113ec3ba13e44ef0ee84ed13dc3ba13d44f30ee84f16edc0066ed46530ef8651195c3be195464f0ef864d191c3be191464b0ef8649876c3be876432b0b58329901cb469016397224a3958e2c87e8e2476b0ee8769402c3b640262770eea27590dcb462ee6433071a231253c94e2c5642f2788a1d90ac1be909c33e226837d908e3523ac641f01f8139906ca8227164170af86dd42bce8642b64133bd900d8efcb120c75afb2aa9af9440e3be440512b44a91cd903cb3237ea37a8d78eb5902c1a606c80518decb322e7a379901ca7e2ed640327289c63118c8633763ff2c389d18cdc9e2471ca6e28551233978f9e2c88dfa3ac919e47191228cd63870a5a3858c2c3b28c263fb095831d8fdcefe3be8c158fcca7228563ef2e38f4d8fad1a644051d33ae919a4758ba64748f618f9ce7a8f8ce263b463df3bc8ba62108e6a3d863db3f2a3b18f5c72e8f4ce663ae500f22b900d8f3c18e0144ab32a38ab18f2d16e37363c725189918f0d1a28efd1a645d63b70ec86ad401c6ae8ed86b1006c01a45190058eec34627a8b918edc09a0f8512b45291298eccb4e2ee510f475910d8ebcf023898f458b2cf028b263ab01f81918e9cba6397a3a5896c3ba89663a73528dce3daa3a3713916d2b8cae22b786dd45fca8e2c8826e3808b9a2ad4ac72a58ac5420ca96420517b45f9179225ce8a225a2e5897c8a242261ff7e7849287f62030fc86dd470d1e2429d17e42946ff1bf91c1225cf0e225833e8e587b2880a25d8e7cb322e78a8e0988dfa2ada39b8d78eb18deca8e098a3790a2c29a0a280518e5c2e60cf83858e4c9e22e4638f2e28a218d8cb968d846ff471919d1bec6fa2c486fd8d8cee63978a8e2c88dfa8d8638b3a2a3818e1c2d62d0831d8e0cfce8d2637f2a3a37b37e8ab58ddccae373637306d82318dbca4607b636b2259c318d9c12e88563632ad912244a91c6452919e47691ce3aa8f5e3618f2d8d7e212467635b046810201463572d3a2f9707cee670750bf47590bd356cd5a39f4ff33fc90bd8d4dc4e466513347591322ba4e7f39f8e86305634f478911745f91158d2cef63e2634738d8f458d0cdf61ac633f18382be1b54613399871a184633b2c8a3372e7a3332a38dfa0d48ab58cbca86894632b3f88bb98c9c8a287b63233f28bb98c7cb2a32b8eb98c6cc8a338631787880518c4cefa3d1630f39e8ed18c2cc4e0f7630721ba1ed8c0c33a0dd62ff2d2a2fb2a18bb5430c6d6413d1a64304e77469904d39bce7639b8c158bdcf023d162f3222a2ef3e28b8e0de62eb3c28f0630562e73c388a23e54acf2a58acd2b1c92a2b162e329c89e228662df3108d35053ca962b1414b052801e05362db31fa2d73108ce1359cd5a3598c15386ce1a38a8c158b4cb4a3f48bb98b3c62a1e962cb18a87ad8b1cb5a0c762c321ea2ab0b983798a8cb5a42a50b33e690b18a7c33a0698375439d0e6448625b34284f1713d1d64745c3b39e82e670cc62a1c05c1f2e98e6a2168f616f4c42a1c351972cf9195688d1c647051973f98bb9464cfe642c518f22482e687b50e747191d9428cb4a42850b32d28bb942bcc7e3e150ab0b5831d419d14a41950a33f68bb9422c2ce87b508324a8ac9167c166167a259327c0f242091b64064c9b3278c9a2c550533458d75403ce8a3e24cfb0ed8c9e403415b0019bb6056a2c133dd14a4144bd3023a1e20644bcb3108cdd102cc46337415b0019bb6102815a30f8c3270e9c4a28485266dc440b1029c4e15ea2a9102da22707a2c670c877a14c80066ed83a233d9bd22f29a22707a2c670c86d233e9bf215d9b8a02d840a42191ba42b8bd242a4cf715b858633d9bf1056e2c670c9a2270790e6463a2c670c85326889c1e0019bb60e890b2713857a16185926fc9bd26e2878602d815a13690a2465908a46483f942ccbce8b19c3214c9a2270780066ed83a231e9bd215b85826fc9b8a1e1815a13690a246590b242ad0aa18750e74399c4a001852a6ed5b9b07f8191439db9a8b19c3214c9a2270780066ed83a21de866e14085266fc9b7215d856e6e29bd202d86d2102908242291b6465907243983c68a8a29e11086098b1e2c68aae2aa6fc62c70019bb615ca2c31459c0d8afca02293629b05d8b91879c57234284ed710c3be7105a23879a29a6dc80066ed9a228aa9bf21e787a214aa272712629f232a29d8aec0ce0368a518adc2a20bc8771879c3be001a1e66ed62832c4832160acc4232284a633758270efa281402c58232284a64025823609982218a98298acc38a5dd628309186a28a062af023a2520a84cd739e8b523358ed58a5c1728a562ab00185026ed62a732189c58a8c1fe6e288d28a7c362218629b0018526) (ReplayFast.packedGroup 6 0x88741cf07681ce014667f37d8ac599ec09a2b5667702680a22b2667331f8cda99bcbe235e666b2d98a35999c3be0ee87a64be4b6f2db8a35996cb369958de6876a659998cde6997cc5239066532cd814e9948acd996ce423178ac9995cace0538246994c09e0a7664f3e78ee6992ceb28d48f5d420cb3a42066472fc8cd9990c08e0258ac9887e61e887640b6f782fe799621f90282e398783820df82e2887663f39f8f9198ec1aa06d805198dc11e041805198cc0929714f8f05781e9356cf8a3568f8d98bcb86285662b0cf837d989cafa2c389cd988cc02392661f0cd82da0de644f39a86d5431c336913461320f82c2184833243190660d9661b21b837d985d02645866130cd8b91983cf021eb618b3eda18991bc2e291b660b2c88b2a58662f33f5a2f1981c2be0ae964d980ce6639796f997fc88206f83818bccbba2bd8afa8bc65539548eb997ecb462a289d197dcfaa3ed951997ccba62e89501903ce6690365ef2a281322d189d18e7cfb68e765eb2d18a8a2f065e72a18bbd978c1de0df46130b08611418d0620d9461320f8611977ce0225b65db399a5bd975cf0a3e565d33998e5e66255632be8bb946cd1b214585021499d1146cd1b272e850a7b451b313f851a72d512f08f82ed412cbf63925017757850a8074adb0268abb31883e925eccae45a497332b949125bca8e25b911e44ba21244c9016467830e25e8eb525bca8e2b68aba25c830e412901644c91b225b497325c898644c919a3ad49b70b082be558499f26d899e2c565cf3218c822c545b329485b229365ab311a5a9972c502145a021971cc5a0fa65c33809499908cee69088f61660ce5e399998196fcb2237e8b968e665bb8d4a3dd430ce6a43091dd0acc1360b5a2150a9c2b200982a596dcdfa3ac65b3008813d8c3cb4a8c365af3528f6996acc423d465a73428009418d06229065a33bc884a3d8659f3798e49966c16613c6597030a41d93ccdfe93c65933188e3d25bc96e3ad658f2bc8a4d962c84a93165878ba8f8570ccafa2bd886670c65830cfa2c995fc0920fa657b3978eb1049c1160498051334ccca3348c1595dccfe305657317a88f595bcf0e1eb656b3458c15959c4e21ec60cf11ca0cd358cd623558c15958c9622c5655f2d3831d956cd4e37251bf46f8f2d955caae8d7e35e3aa51373bb913594de3ea2ba89920ada535954d13a46b654f0b09c1e39a8aea477654b311a1f62fd8e41951c2d20506543057819194fc71a3ac653b3c38f9594dc0e20c965332528a4d94bc2d60c962832bda28194ac096317893d949c1ba014652324f8c5628741d70e181cb07281d6014651f32ea3d5946c27240e90cd945c12a0c5646739aa465333ccce30565132788a5d943cb120c9650b0b38325941cd3a3e5650303084bd93fc91637d814d904cfca90464fb2c28a5d93dc8ae0de64f31d28eb18e6e39a2ad512b44a8f2d93bcba60af8e6a44e91e63d7634f28da34e3d764eb2d18bb5939cb9609a8e062ad64e32e18a21937c41e3a38ca1936c08a04f64d73a288ae3e564c33ed8ee6397a4c1934c8a2933cf0e3e250634459061932e3f62e464c73528f65930cd463d764bf285809624f64bb02381913a0ce8218c8df192dcb6e3d764b313787b192bcb362ec64ab3c5a295929cee63978f5d928c7a22e4649f00f829d926cc4687da4972fd8e3d917c2de917649300c813d8f4c7328f4648f27a8a1928ec94628e648b3148d35921c9e62e464832c38a51462c2ea462647f2d28fda2ec647b0bf9c2991dca428d38f6591ccb368c8518328d8dc2404d012460646f0b6805191ace5e919cee63d864630dd833e22d645f18b8251916e35e2ab64572788a4d914c9462904e533538a41391ce522f98e45913c2da0944d133448d79912e2122ac64473bc8f618d8cfca8d864431038709068c41a06861e78798ea98e9c0a231983e98d8ce8a8d261e72b9898d875cef63e161cf1a6849e1c151d718a86f946ecd4a2158f6946dc9f22e451a7020808a2b251a30318b15462c2de014516b3eaa3a5384cc3638451673eaa361454c3ba879514f1d4a1cd452c46a87547670ed87650fec3a60fe46230eb8621187c3ae18746270eb8625186c3ae18644030e984010ffc3a60ff44db0ea84d9247c906247492324189212aeca8e2ae4a3b2e88a392adca8e2ad4aaf2a38aad3d8cba63d843672ea83653d9cba63d94f5f2e98f5d290cba22904a372e88a3528fcba228f43c70e883c52ddd14a2dd513b4529139442d14a442514746e918943dd1ba43d50e346e90e140ed1ba40e507746e90752bad1a62ba514346991a144dd1d644d50ef43b916543fd0ee43f5027451902543ad16a43a50d345a90d140fd16a40f513f46d913d2f6d1522f6513f4538bd92ddd1422dd513744f8b752bad1362ba513b44e8ae990fcc76101c3a61014ac72ce8ac590ec2ce0de4f6b2e98f692d7ce662d750df01d90dd8a5c3ba8a5459f0ee859d891cc6289140ab1a780a988ac3ba))) (q (q (ReplayFast.packedGroup 6 0x22aa3618d2cfca8d268d73aa86ff1bf8f2da34c1660144a5b2ed8af229660a37c285028055f6b82885027da68cfa338dfe37e9939a33d94238099e1783ddee1409e0d80be02e8188782845602f1df877a80b68cb8118ea282868c72438a9a2c5645b2c8a459a30c58615f8f95a2ec636a2e68bf2bb8b060c65d5f7578aaa72668bb0b282519f2defe14aa0dd9a6caee2c1831d8efcaf68ef61370b480dd82cc9529f25e9b23788d2238a0b15f2e1567a68aaa84d528b20697c949ac07e05052674a2928e0144eaf49a92660144bdb32ba69903fd0022f640fb03e800203f4adf3ab8ade3af645b9168ebd44dc33244d512b2c89129a2dc6be1aa8de619568af2ee8af6a2b68b3226a1ed558d5620e068af3bd88b23e251832519181a2ac3822be8bb5205c81e20596f9a29c2e62298381a27ca7aa27a8a32bc8bb5a27c1c635b8a59a26ca7a2ed8af22be8a522e28375a25cbfe0ed83ba3028d7216e57cb205881e5f2689317b81b604182214c5ce8a4c5664f397a64da1acb32a1a675b20aa7599d2c47e9d2671b19aa71946ece6a46e42db0b683758f4cb328f4687f3eba87d2b0cc5e2b06597128a595a23cc7e2f2512f02f912d9c4cd169c46697021a695982cb32982630f3f9a30d93dc2e693d6583224a581939cb269394d7f37a8d7d459cba6459688b0b3a305a21cb362b268832d3a3292b6c6a62b6687f3bc881e3d8687b0b5a55da1dcd462db8f653d8ce5e3d8670b18a83ce0f2a709a1cce8a8da686f1af86aa3798e3da1ace661cc8eb5a19c33ea0468630cf8375440c0ea440685f3f7a85b3898f51a0ee08213fa0e9a0dd1da6888f2d484e8262428c0e2fa9192a0e921238f8e422cda8362b25213a0e9192a09921a9bb890aa128baa47d9212487a8573f5a3b1484c35248468532428912471684f21d85c5a0ee83aa11684b2cd814da0cc912301890e2fe8a7aa0c8a51a11c90a2448a862856843242890e2fe8bea2d18a8a27089c604c8cdda0fc90a3038bea2d08aca0538296390683b2fa8c06a098d35a0dc2969bb61a73c68b91484d216459921144acdfa44a4d93868a0e6364a1a5a0cc1c635d8a4da0bcd76297682b12a83e1a09cfe28eca5e69bb68234938cae49066ef47d838a47b6627989a2159bae6ee9ba681f0f0852a9b7681b1e58b91a05cf023d268133c08b91a03c4ae9ef680b2cf8ac9a01c4ae3b3680305984f59c2c6fa106841e40ba2221eb5103299a3c64408dd127bc1ae27b8a5144acb9644a8ab56f2dbca9c2a8027c984866ee68039c29f059ffc40e22387092b0cac224f67fb227a4cd333ccc633367f734a8dc99cec172345a73996ecb3296ea3d11b6cb3239982be8f4873246690be1b667f324f8a159fbc8f29fac166896886a1da67e700c81919f8cc8a1258c4e0f8801e10d67df12b83e19f6c69a1eb67d767b8d5267467d3059a2599f3c3be0ee87b5452c3a645267cb10480dd965c21296567c708581919b2c0929b267c305984e99efcc4e9eec0920f867b732284319eccc4e12ca7af02183e19eacc8a2f267a70e292c99e8c87623c679f0e2923d9e6cc8a10e679703080ba16f679350f881a531483f20f97f19e3c84e655590735199059e2cc9610c6787033842d9e0c082050677f03084359dec0c210b676718b87018a4e2929d957bb20d882a20797b99ddc84e622677320797899d6c85a21097cd668c0b29d6483f20f99a19dbcc9610d676b02c840507dc0ba07d676702d855e9d6676320d98719d7c30a03b675b31e84019d5d3c650a838a4fe675305c8d819d3d8861f898619d2c4761209c059d1cb522d6814544bc31244b674305c859a13c673f342a2959cec5aa13c673743f90297a2e7367a2868e7c6673719c866e79663e33f7a3e19cccfe62f0821e240672f3978faa3d7672b17c88f19c9cde6193646b3e7a46926cc9b2312808a24f6723090816e014658b3bca5899c7c2e621e83819c6cdda005671732b9281992ce5e992671315e84f19c3e70a7c99ec61189bb99c2e70a112847a6f5670b709844e7eb669b32c9681611ccae6115bcb6f28476117848e6e85bcb9a684821149bc99a6e69a6ea67077c5852675867037c4852675766ff9bf84fe1459ee59bfdf06140a0119becd1696666f79bd9d521459cd19bdc5261469f059bccd323d25ed7020814572fdcbe14085267455cbf7b5850a72f66ef142850273366eb74985267b866e71afa6e309186559b7e6de14285267ba66df74b850273566db07f821a29466d7008803e0a866d300780360a853174c5931a39f66cf9b3a0621429d919b3c50e14b9d1d7bee0061409ef99b2cc5a0f866c71de878281766c329b8bb19afcc620f766bb96a8cdd9adc0920f666b300a81919abdebe7eca63273b66ab2aaa0399a9c57a9a8cd1613b669f048810e014669b11a9eb99a5c4aa0f663838e08af68ca669300f82ad9a3e1e299081919a2cc5a0f766872cd8bb992ac33e1eb87a692a837d9a0c09e0146447397a445076c88a) (ReplayFast.packedGroup 6 0x1d6967d22fc38e22f4f4342ba9aa87d8f4145cc0e213248bf8d591722ca8966246835e0e4a87223588ea32ba50e5538e5e48e8f6a47791e2450917a3aa8dce3718df62988a66349a2fa894953e8818af2278a2322878a1607f81c6063893e22f8c4a83468730e4a50e5538e5e20d923aa1c4ac30278ac1a2ec41a0376873a5ca31d9d8c7261d5952d943cfca979633b2bc8a518cccaf6943623f132a1ce12e481b206a761668c81a20d9715474ce5e47457bb02683d955bc946299901148ecd3a3528d46549953e29e81c62964e833a0a1f23d352331cf87521d5957145ce35645c48270a0a8b90a4c82620d96f9029cb560a480a546fc8365ee51730e4a23a0e3953944dce36a704ebf2278e638c88af68d24e5b11699a12abd56e067958527bc3be0ee87a5277ce363d3491b3afa9f6246a356584499388fa31d246e3563afa9f654d8992573891a20195bd264cebea7da4065808cae54daa2e2c88dfa2e58e663aa919e884a331246c65a3afa9f690196023a5a5e63faa2fa2be8a8654d923248eaa2e0d786c227b9606246a87257a491b32b8b9637e8a662ab8d2a2468b222a38eee44d91be8ce8992a3589de45c8e623968dd244f8486432875d27be2faa8189eda8be3563afa9f68cb9609939d1da8cee2128ce645b32c967d880c2c2214a2018dfc19688c4ebfa7d8ebe0e297298dac08e0a84ebf0e28ebd449ca66251819ea8b4ebf0aea9f63a58baa8bea5e62be8fea4498ebe1cc874a5b9a8725b14ebf901971a32ba2fa2cd972237e8b962a38afa2bd8b329168ebe467a21293996c634aa37ea92a36a5b9637f901971a32b896a2518adea86971d449e4065c68cae8be8b365c88b962a18b320d796fe44d87321d283020c296e65b1a37e27b91265c79106299a3c544dceee37e8b962a3a45a3af8916466919e44d9a222768f2e3498a15a94cc5634d6a4f3b98e5ea356a4b2cc8732399a551a91d67ea6e96c5a90c85e6376a3f2fc8d35a8ec2c20d96a37477a92b4508ea9439e46a439a929a8ccc0a34d6a2f2118d4e4184e532518e51a8aca8224a8a19a89c7b622384f1a88c5f623c69f71fda9f5a87c0ba01465b72c8a5b5947cb2a9476a1b34ea9e5a85c2ba0b095e1a84c0620f168bb0d0a8b9948e5222866a0f048aa0b0a383159d9cb0e0c949ef8be8afa2bd8af22bba5e62a189e2a7989ee3df8f6e2e4a7660d26a072bea87124cc0ce07840a724c91a6990a67602948ab35988a9a4acb96a4a6a030e49529a7fcfea8ec69f70e4838ea7d69fb2998dcda7dd40ea7ce3565524b3b24a8b3a877810a27169ef2ca8cae2518a8e95469eb4448a41a79ca6ea28a455a78ca6e2ed69df2a2a251a76ca6ea75cb4e2ed493724da8491fac7ea5c45013373901229069d34f28a664f369cf178a7f5a72ca4a2c564ff32b8b2a450a4fe2b9a31d56dc7261cf875656d678f216a78d955ccb232b9875619ccb2619494f3a3894d2abcb2a2ab51c338c8e1e305456b4708569879cb229554aaf2ab91268849106467a1e5a71ccae8f469c32cd8acd877c90e87769bf5168dfa51859131d2873264469bb103a8d9a6dccae64c69b33fe901d93fd1428fa8ebe93f898d22ace8a22a8f95941ccae37451cf10384b9442cb8e94149933cba8d64738ae64428991a6bce661c98eb1a6acc4233669a745280b232769a31af8c52a1b699f2c08705370cdc2014518b38c8e1e3594dc3462841a04181ba25680dd2b7cade8f08dc1a66c68e7cb69972fa8c0e39069933268439a63cbfa3038e92a3161a73038c06244a1a5a62cbee2ff8cd9a61cbea2fe8cd9a60e5ce336682f2fe890e3018912a0b639b2c8a399a5fc4aaa3d697b16584bda5dc0ba07869734669c4e3da59231d2873264866bb42ba6b9a5bcbe22fc8cdda5ac09a0f9696735285d23daa3a38e88dc5a58c132132695f397a5ada56c09a97166e79b986ada55c15e07869532f88be63c64433091865110bc42e10c80d6326694f4669c4e46e694b2cc82ba0c3617f05e84f9790e17e0d89e41a51cd0a13d693b1338cd2a4e5e9306d841216f5b9f6e79e91a50cfcea42693f2bd8afa1c1693b13384ba322a1f5a3fcfd6a3f69378d4a31d611ccb2611693309187ada47e91e44a692f17a88f1a4acb228df69273788f19a0dcee6a0d69232f88c0238f691f3bb8ee661c68f7318a7b96e7c3020c29b9d0b7c6fa1c282de19451bf3bb913646f6837a0da46991ecde6a3d5e9391e9e9144dcbaa44d495325489d1949cd0a13b41af06ba525a46c1c608b69173148e3da44c73239991424138b5e1b58df618386b1a43e0221459ef1a42cef63d2690721ca209940e50213369033919e958a3caf68a36503940813da3fc87223e68cba32a08d933c872933653f399a53da3ec0c205068f73188e415decf0e5de87b1988cbe298868f30ec86a99cac8769ca68ef221a381a3ac3ce1af68e73188f4da38ccae32c94515eec82620699614a2d7ba4a297d9a37c01e00881e1a36c88e4756363)) (q (ReplayFast.packedGroup 6 0xaaee31e90194e5aadc3964f44ed322687ad320cf463b38ed2320a3f5044c2d2044a215aace3ea0c2a3c5aabce7e8756aab38aaaa73108ecd33dc84a33d6aa313c886a13d6a9f2848ad5aa3d3d251680ea53966df312893d918cb4e2f0499f2678ce58a4ccfa10e80d62c55f1f8a483c5230e4622305e8f05883751a3c7f6503467300c8022050466f19c868e1a4866e7a346739b786721a59f1d9b7de5619d9e5d97fc0320088139978e6de14b850e72d4deb3778dea1ae653f30983c5923c6caaa3583311283c5271cb56877805204489c50a1c2865175783220a5e10a1d832563828662083965a2428760c958e5a2838a0a1978185bc88a8e0586b713910e3518a3e0d8a53d60ce3565174287a26989e9798286299a40662442873f598b23518a2a3f898ae3b98f9a901a2fa2a1a32e6248afa2c698aa2518a8e201a4ee613985e70c986a0e2978297f887a60c87aa212a16d029c12e2d5892a4208a8202989c60a1a1de062a48d951c31e9518315aa6c23a09c585700d803e07a584b614984e61591666126a970ec83b612e6a9313384be030843daa3cff6415a76a2f38621aa2cc2226180faaa1e7362476a830dea7230c9831e02e80829c86a7f02183e731383e59abdf7e1438502142a6ada9ec17213a5b3f2a88a960ab5b376cf9b0e3a79b35a9dc2ce02e8325a9cc18e08d696b1a9a969a96c0aea95c05a03c670b308914a24790f64214eb7a96aa55139cdfa3ad441b219a70a18a87a61be86aa1ab841e106828a38e8e221398c159c2c8669c26a6f34684f5844ea6e7c7867e8446a6f197866e7cb4a3f4439c4e28f6a6b21e88f9a99cfd69a1495b2938a5625681e1a98cb5a3b4440302d85361006a5f7bd9f261179ebda96c51614a85267556a57a95851e14b9cb9a95df0a1469cd5326cc9a9586a533bd8fca3d155b723295b61c46a4739a86dda8bcd1a13b6a27090829da81ca962a78e4d92dc83296b62030b3a462a7d4ae7399872e8804a3f2908a3e2b9a4b5a26c1c2a2669f70b38381a62cf0e3e16973261891da59c78a3605e5b7a586927964d1f34784f1a52d1de3d8637f8df86b1a2bc32623c80c212884358bacfd623e617f0a5a9c122ae2ea22a60b3045a0b14a2cfcaa2b51bf46f92890b6c3360b65c53347a17d710c6e2165878a7109c5213e65372caa53525bcb2e25b670b0eca7099a3ca969a3654f2e9a54da4aea5228668f31a78de639367ff223a7fe1c2842605068db227a539a35cc62393687733384cda1cc09a0fa65df10584c9964caa22a7864d94fcf6a2b9a87594ccd4664064b33b98f65916c956294644b88385926f463d760b819e61e59132cf8acd573d91256f871a57363a327a817d3a0ce823878c1638c8e8109dca9a09d6023142a0218dfe5921aa6373109a8d98d7c3bea3c50fb380a53d40fd03e43e6317104a13524ec93a2b262cb06794fd8afca0e8af61eb8838cd92c2cb0a03761e743d9159711cdfa3aa5bd32788a6a94c56172278d5948ec4d6800517f3a2887e3e4516b8d588bd44cdc467d2844e7f3511b17ba3712ade35e2ad50632c182d28c545d7175916933dcef24744bab40ba4b2014496b32ca3d5246cd465c748bf22f891a33d911a25a95be88ea5e68cb96029828fca5828cae585917e3808e5e8d7496b446891a33d88be2eaa32e5828a8e2c88b9aa1c9616397a23a9798a868be96022bd8afa32ba37e6f495ce0b0896a37d8f3e3aaa1e6466891644c8a1625189e2581496b22f911a246a32e5828cf62e6a872585a5e62a1a2fa2bd8afa88e960232ba37e6f495ce8818d2625a95a246e8d4a174a3a125ae37e246a20622f8cf6446a32e582a8725858e5e88e96022e6a5e62a1a2fa2bd8afa32b9bd2573885a0b08f022bb923648f832e2ea835225a85ee87a8106047902e89c8b9208b89e206596062998946351906125ad5ce5808cae2c88a8e3a5957e48e8ce6947a55284e919e25aa4496f4cf02397862a6f48df63cfa1e62458a162e289ea279aa268b25bd318a8f0248d923e8818e823499bd2568885ea595bd32239bd18dfd11a22f8cf61f695e987ae2fa2bb8a8608c823606d818e40ba27146bc2622ad511b0e28cf722f891a2ea8cf654d82ba2cca23a9798a868be971a3f2a2522bc8af62be8cae5cb97223978a8e46b96fe44696e687a874a977511b2cc82ba2ea8732216a3d2a9291d246689462dc905a44661eb5b18f02397927a49d8442a91862a5a88706352885e1078f6a3a091de37da92946bce5e2ea83322138ef23d891de4798aea4198946446c3668df971d42be98a4464cf722f90ae83495365b1967e91682ba2cca8725cb8e5e3ae91ae33da23a2a1971a89480ea87a9721a1ce50e24665df09aa5dd42bc8be2468baa54d967e91690ae0ae8b3288e971a03aa5e63f2972e397a31e46691ae7138cf6a52825644d97222a3a55225089465c7a9e688c8d3a0718f6a21796a1834e0d255f874656f60d31d2875a610523b453957e1cc985942bd536) (ReplayFast.packedGroup 6 0x6428e6a8f78b2a32b91de47491421c687323aa98beac795b1265d8363bc91963d8887a220881226598c322095a73d89481265e6863e6a2522988b3691a8b2a3978cae47791d2450a3ea3aa8df6a128916263899625180e2942946e1cc8a6e569583721b88823d894715abd48a52190e6520559f3e787329084f633d8886e21e888256798c21f89699567cf625678882222881220296ba3e88e6a91991de45091925ac8b321cca31e90896a6a7796ad3d8c8822228f629f7990d3d8e67621b88823d8a7de6364f633d88fe69794f63a268ef2567887a2208f6222288821ea887a633990a640a5328ca8fe26d28b1a2d1a4ee25198f53d8c8123978b323d891de450904e9798fe263482be1cc896a8f4aa468c7983632983eea5898f9567e356220959e9f795b1567c8828d5886e56787e2549412f3f78e26a178902aaa8ece8c485f604b90078ed9005ad4c3024396b4f3e7a4218b1c2ce0aba2c5ad2c3560d49ca1ad1ccae8536b438ca8afa8c14e632288e61acfccae4744f433bd8f4124bc9d2272892e877672f98e85bd8f9cfda2d2a3e52dbc9462998d462dba72dacec44a82f69373978756a4d9e2d25ec83225e6b372e28a15accc0220fa6b2f0a58ad1acac8b206fa9f5ac9c2966446b231648601ac7cdf685f6b1b077a425ac5c26245967df3f8a5e599dcf9a979506f99d8ab9326d06e32666e315daa799a0caa298463670b4832504be6e219586be009a7dd044c12e8d981120c582ca9a06973019a971a58c5f6a5844777eb84767e66b13011804e0d28275ac3e5e63e96b0b9a2a6be3d46b073e6a3b1256c95a07b676f161a76dac0cb42053670b26180669c25c5701d9c55923c23a9236aff3fd9185abec0b231d846a101503f43780762aa903d8c6c4a68c65b9b0579b99abdd0fe40a80f5aa1ea8603d6af3163a1d5a0ac086a0a6aef3008e4d985ccbe98580f540fd03e09f6aeb1608931ab9cfc245a667b028a679ab8e4f62e3a4d5a29c1bea296477354a4752b8d04e2b8642337e8e5e9086adf2269089ab6c2ba2ba664306fa21e99091a608864a31e7a4a146bcb9a46b591338b99112f0cfe22ef4acf2d28fe62f0428b0a28acdab5c1220c86a2b02183152cecfd29fe40a7ab58b8a2a09082a8a80a6090aa260628b3a0a26ad72e28a8224b818e2866ad329187a961cd872211884a5e258735dc885e61c6a830b3aa81a5acc62a5a6acf0ef83b61be6973308a971ab2c33e3c388a21ec6ac72f3840581bcaf22c38afe97384b6268c9a23385e3378c9ec211a913178cc3c212091316e2db8a78c5e2f3eb8e5e3da5b8b6e2898678b5bf381b89866fc5f3f2619f3daafc8b20778f962e18b8e2978b0e0e16a3f04da215a84c1ca168a61da66ce021d2a399a57c62a21991d6aaf87a5a33e276342a29a13d66bb38d8fe292ba84a2818f51970c4ce13283ca1048ba9918cfe223e5f1b37f9f191eec3be0ee87b98c2cce612d8315879c0c29e061cb0b383755eccdfe5ec5f1b7c697b537fcdfe6068e066034dff37f8e026045f1b37e97ad796ccb653a5c3b2f7aa3d543e92292254e787294e63e9550ba3399ea6778e0664f550730eaa11418c2ca41854e737ea5c1534c89270e54bb0b28655529c026195547f21b887a195545b3bda6b91a5de5a1a5a9991a4c6927c6467719da11150cc4ae8c2540721ca381248c05e30789862aa89228798cbd4f4d3d27d38c2e7cf53d330f8c32863505b0b3a8613e9e95e54194ba3e994d2ab388725438faa501950aa57950650c93d23e994d252eaace21994a61cc8872543886a51f8812ab1905a4668b5e37da2f5501c80a50154333e994d2ab188fa539945a3e994d252ea88a50ca95e541881221a886621c947e529950e2b9904e477a46aa209509539cfa653494baab1a95e541aaca51faace2198872529950e3ea8d4a46e91e24458fa653494baa229432ab194e69186acf3e994d2ab188f9ab2c86a95c6137043841284d85c632497f9ab1d4063e994d23f8880a5426abf1abaabb33c88f1a57cfa646494d19c8c7328c7633f2bd8bb9320cb4a3f9a85e389aaaa32054bb52e87da50161270b9887690e88f20e0a7221608af61c2505b713a95e42f8fa65348e5e3d8a5a23da8b723b894ba84994a64169432a22886e0cf93d28cf87ad849cfa65348866849505b42f905a0b0aa461578365a57cfa65348fce3f7950ea579505931cee693154f74038b8e93d4fa73e9aaba50c54e72988a7e29b94e653d819e9146abb0e39405aade4863054fa7aaf94a63e995063f08726399aaba3e995063f09406aaf94a6399919a713aac6543a4b6a1f947e52e889aaad6ac7501aac654287ca52e88a2aadd08aaad6ac75018fca8ecaab5ab0ca6e2966abf501918e1f194b925ec5da25e6a832d3aa82a7d4fa7ab094ba3e9918e5294fa7501a2d2543882a428950a3e9a4664789116ab094ba2d283964f482ce2eda8b2aafa861ab0c7ca4289509aafe4060658a6229b947e53994f6352a451)))) (q (q (q (ReplayFast.packedGroup 6 0x4b752233ea8fb649493a68bca7a53bbc1464a1812e00b804e011803a3bb93864888b324b892664d5aa664a7890aa128df62cd92aa397a4c247791422ed8eaa29fa7154b8c12e0518eee4a1938600b8c060138bfa1f8938a35c92e24e682a24e78fe235183527ab52e34e287e204b81463bb92864e192222cc87762428a9a013804600ea886a1293566098df686993a64c8834a351a64a1cc875a4ca92e24e3c87a0b983821be88f2a88858207a538b1f881463bb92864e192221dda2f2151a7a54e1e882a0f93078d58fa5488d24a48893561f892513bbd3064e18eee1f892213bbcaa630392862fa93863c78e3e37e8eee00b804e4c182a22c8814604b87e24e3938a3f592aa3518302992538f37e91667ac8fd64aa538700b8aa601393060a881464a1812e4e393864948262486a842a61938232b8a662a19e9d4e1c02e2a9804e4c182a205192861dd812e3018bfa3f8854635c95a60aee9864e18262495a8220ae53877a99eae32b8d464e1538f4a78fe24e2e436a6192829c58a6686b8a8647d5307051a8824c181461f8a8564aa9166095921295782ce496454785b85454bcc88a90e4eaf80685167bb48eb80385167b841474a18146a10938a05142bb351a1c5051d286051812e23a92f20ae87c61f2929d0aec2ba3f0a9861dd8ba200b804e011803a3bd8fcaac4900e4e392829c592223ab89466ce93930afaa494e3cfca3f08396a08922a1c9a14d4d5c90a00b804ea21a84a38d829d0aec2ba4a552f31f2a3da1f1929d23ac1464a188ea4a582ba8d5921523ac8ea05152df979921d23ac8ea04b51070e5925523ac8ea1f192a923ae87e3978d4647791e2450917a23a87c64a048eb3f0a31e23a8a668dd47870e492210aec396493414748282ba4a181464bc92de4da812e9798f9aa10878632c93564c78b2a299a51e46a91068f180ea1b641478d5812e4a1936a4dd82ba4b7802e3018bfa2fa803a48fa8423378d7232c8d464d5814603a9c5d4bcd2b622fd27a8d5a79d1e1cc062fea8a635eaae10aed20a0ae86db8d5923d0aed20a4a1936a1dd82ba4ad916a3ed8faa4dc9376151cef6ac442bb4a1936a0ae931e1cc82be39987764e38b32482812e2e88c0601188bea619356251854613e81be4e487866c2a551151c12e48292864da8b324e382ba4c7873222f9356251a9860af8ba215192f206f85ee4e485b60fb86da1e1cf9a55846db1cc82be3998b3295486da6b587866c7539320488b24dd8ef23ea91d1151d36a4c78e6604b8c062fe803a14c843e35e854522fd286a1045473538ba2a6193568249fde6cc894629985462baa9e90aed38e48292864da877604b8c060118bfa4e48966a6182baa2992f213e8d7a35384d682442bb4ad82ba0cc92f222f93764e5cfaa45a48bf4ad82f222f8fb68d89371449e8862b6a8490ccc33244953934d59286a1092094e3d20a4a1936a32ba8424d5538b242802e244804629f8192286537b22188f54d7e81e978533f7ef86ca848469384486921a1a1114a1d2864648b4a8be92094c8cef23bb93a54a1d2864c88b4a8be91ed4c8d0a21f293078d592194afe35647d528f489a35647e52870e58b4a8be91f5491c3964a3520f242802e013a886a128e2e0a7412f04b935e48392460e59285483cb4e8be920d465cb422b242770cf827504bd19604b93923c0930649182764a1833e4af5307640919504bd2864c19246465812e4c8918e4afc38a4af412f4c1924604b91960e2a2524af920e21ba62a08388f104bd306491812e4e38732399a39e4e253073c7919604b938e3038beaa2292bea0f938a38f933ea3fa4e64c1533f00b804ea1ea95e0ab53074e598da91a519767691964e5a2f2642519704b938ea2092464cf93220af87323f891964c18e660138c0e195802e2e9928663ca68690d938a0a8937a8d0896d63dcb42acb533f4cf98faa2098f64a158fb491933e4a187e24e48fe20e2aa6a4af58f71f89391465d33e1f4928504bd0a204b44b312caa7d04bd8f64c8919604b8bea3038e4e8c358f704b9306465938a00b8c0e0138bea63d92460aa826a1c590a24e48e4e3819e9563dc12e465802e01398f6a09a2c64af58f704b91963038bea393802e0138fe6a9882ae8ef412f63e920e63d812e676d3921f7933d04bcfdea9a812d642e8264af58f763d9903a2298fb48492bd63dd2864918fe60e288fa21b92bd63cc90a0958262a219389636d3962169321634c6021038609630d9da35398f162fdd7e3a99dc503ec98a03e58378858b568ff4f63318a8f1265c996220a4063d89479569cb468ca4997220888a2658f62522499726588823e88faa62f899642888823ea95a5265cf6221e888251b98368f791de4508e6a265a72246498c1633ca6e2ef49973d8888226593b6a20948562fd192642499760da3de477914239a89963d8888262f919252058bf2c78cae71149972658f623e949973d88882222948a9a18f9a2cda32a465983621e88822048ef226598d2) (ReplayFast.packedGroup 6 0x74452cf755850a80552cb1d3984d078cbde2f88d7500ec03a01181e14b1c17207846930b5870519dc6761a446971a5868219f868679752c31e6a8191b4c4a21b452bf09182a14aedd5e75252b70cfa56d4abe2ca52152ab2619c494a7cf0e5855297019aa89139cb22139528f043a3154a0c8caab9527b3eca4b549cccfe8b751af2c991ad499cc36715525b3e7a4a5495c5a6a595253a0b804d493e8320134d1f05e8d1d492e8520135247a1da939490c2bea444ab72c88ab548fcfbea7352332cca4f148bc3465de522b3e7a835489cb4a9cc50fb2c890f9446c106446521f48ca0d1486c8369e3521310a8709483c07e950520301f81669f151ef0c180f51b4c0c29db448b7cc9f263a69f2d11ddf2611a9ebd117c54a156a035116e10e1b4a11d115c456116a1fe12284866f5445b1159bce7e6848e7eb44571158476116845e70944771159c0611aa0bd115c4561198462704444711d8446a9784561199f0511dd1ee11d846e11f9f9d47bdebe7ae848a7b144471118452ace51072e48b060de4f7b2f8aaed39cc3ba008804605c82e1395c3de0f68be200884f514fea7a13a833a0df453714d9fea14f9df914dc53a14d9e45148c522395853a14d9c91395dd0614f9c792fedcea756855e7204ad37e8a1021579e1d290c5aa9d447870c0875d1b6e32e901a7f1151cfbe20ca4c50aecd6eaaf41472a1a8a904beb0645a404f013814604b838e0e286da482414704b927a05187f64a7414705182ba0138546a0993764e592090aec04e151838e232aae647d41470518c062fe8ebe8c88fca35e82772bda1d5051c14604b933647b804d04bd212013c5463a5814604b802e301804e2fe8786395827649c8ad24d38e724d593420a88a4290d82b9290ce56051827648b927239c8fe22904e7309d814615187863958ad24d3927248b934a39cab164d04e73051827604b85461e18e562b4934e49c922e20192fe2cc890aa128df639c890a0518276a21a84a1a88e5648b8786151804600e87561cc875a4cd931a4e392d539ccd469934ad349c922e8bc8a430e5933509dc786463812e15187863958f7a2be833e39c8e96011803a44182768bc886e986819607a8ad2486a4062ee8f9a48392024958a42490520f4aa9282290cd4629052034878d46290ab164df51fb37ea64d2b4c90aa12920e2b44277441827648251073de8faf2bea2f909dc54639591061e1833e39c82763eb88ca3a58fea242802e303804e2faa6860a891fa38f97c947ed24649242771e18f0e09d4faf3ee8fae4e94f7b1e1a3263de51071d5872648a4f7b1e1833e39c8e561518e96a638b1a2cd8f7a8c1a1ee48f93724c793624dd88125674a43251a4a647891162998a413dec5463a58786a638b362d18b1a0cf8e72395812ea2ca1ee2048f7a3ee91064c9922a4cb8756908510720488ca44187263ee802e013804600ea42249283964994f7b2e892524e6932a4bda5d24e093a62a382be35489462ba91de78b4e571e185463a582ce3958f7a2d391f93dec7868978e571e182ce1518e960518c062fa8b4ea318e564899336493a3224c5934aa0f87263ee934296f82568a08b4e0b3a8c68ec8bb63dea9f60829201493c1464d38bfa1518e960b38b4ea318c0e3a492264cd8bb6298924e4ce897a4baa8a6480511344491de2db524f88e9201489c2ce2d3a8c63a58c0e2fea2f2a20934e3a4934aa0fa87a4d082564594acb05386a62b252171a6869e2b5520f2428aca1a887a615d88f12b4c90a00b804e0a7a9962b451fb463a98d441d37644192a92cecb3a8b94b9f9348b3b2c4a3251e1c78622fd2b649683964a3478722f92c21e192caa2093551e1c90a22f92c2a12a8863038bea1518e963c78e421a881464ab925a2e7812e1e18b3a4b347873018bfa21c8fd61e187a623d857a35e4b3b3ed8e963c7a83e4898b32242a84a37d89123978ee693091da4779a224508f2e3aa8d2632b8a1629f92b922fd25a2ce88be4b24b3b2a9925a05192ae1518e9604b802e301804e2fea8823f894060a8a4364b382bb35c8faa0ae48bf15181464ab812ea3f92ce939a4c11e1cfd6a414547485919215181461e192ae485812e3018bfa2ce8d724b3925a4ad91fa3ec8d463018bea22f8fda49348bf8d5802e013922648392964b047871e192be22f92094afd1924854e732448a9aa044b3b4858c062fe8e723f4a98a2ce8d7947bc38e49c47870e387853dacd463ec8f691e1d2be1e145474b792c6051920215191ee0e591f54b7d2c6485919248252c78bf92154a5c2a20989ead4a1c48a11f9ba93d7cd4639a8f5d488ccb68f15217051934648892c648589122a6a8663018bea493cd36a1152234a592220e2924d488c1464d18b4e48892c60b3918e897a98d488d2960e392124da4eef354885678a4547011803a416aade07a41474a185460518eee3f8a5e64854eef4a185464e887e24a545470518eeeac187763ed8faa488929e15192a9488cfaa3e687764888546)) (q (ReplayFast.packedGroup 6 0x161a8c26b88a5e58c8d4658840af6b180626a484aa2e08b7e2c08aee02ba96a6b9a82a9a5a7b22f78c5a1a69ada3b58f4e6b79ac21ed8ea23ca98ae66c84661f0877a6ab99ea6b280c29df887610e40af69e9ac60189a9202184aa2a58b022bba82a9eca27e3189ada6b39ae63b58aaa3a898aa1199aae9a680ad100cc7610043c714e8e5901bcc7e01b40630189ac50e8c21e2ed43872bb88d502bca9a2a883b603080522e08b7a965813a081817d018c0624c7406f2a78a9a310a575018c67e01b9aae0ed8a9e2a680ae6b88c961b49a12018847a0e188ca4b88cfe3058c1a3108c520f19ada6b9907a3a890d20c287710e1c8de01b9aae02b9ae21b49a1232583b62a78a9a2bf8b022bb92e233f8c163108c523159ada6b98ed66b389ce3a88986670437b33f8d7902bc38601b9aae0e880ae0de900a6b6842a3669ad110ac20e181437b02b83a20de8d3a0e1806e6ab8b7a2bf9a6e29786166b68c8a9df9a1211e8429185cafe2de8d3a2979a6e02b83a20de838611f842b237a3d502bc3a20e1867e01b9aae11084a21299a126b6806294f907e36690266b4842a69b80ae9d7442b08386010e8c3a20de835e34e838619f806e6ab8b822df8b022c18aee23b9aca3e587b20d89a6e4029ada11f842a12885f66848326aba830a0579a420d593a910ac35e2c08b069e198721b0870260e884e60843a310a9ae90decd3a01b9aae2de8afe0e88a5e4029ada26f806e6ab8afe2de8d3a0e88a5e4029ada11f8a4e083837a0e18b7e2c08b062bb86161289a121868f9623b8326237830a4f1461b01b9aae0e18afe2de8a5e293900a6b6847e18584a2083861a23794dd186da122e08b7e2de8b062bb88ee0c991060c29569185c20e2e08b7e2c0a78618188ee8b08f965e243a30de83861868c32684847a28b8c32684847a0de861a2f18d3a0e1806e6ab8b7e2c08f9623b83a26b6a7b6935976e353977d0e8cc32684847a018837a0e1867e0e88c2694f9072237861530cc37a1868bc634e838601b9aae2df8b029dfa77a3229ada11f8a2e3e5a4d623b88de5dd4bc734e838601b9aae2df8b022bb9aea3e18bc69df8c8a6b68eda11f8ea662c4bc734e8b7e2c08f860e19a1211e8a2f6298d4e60e461b01b9aae1299ada18689bf3659ae9186c06e6ab84a66b6844219f84a2684806294f9072309837a34e83860e88b822df8b7a2c08b062bb8326237830a18588ee3e5910655a461731c8d3a2df8a9e2a88b026308f9618698e24bb979634f913e22baaca631865618598d5186cd3a2c08b7e3e58a9e2a88d42353935a5f8913e22baaca65a865666486171859ac10dec37a34e838601b9aae2de8afe2c18aee1868a5e293820e18188de1289a120c9830a35295a1186c37a3528d460e188de638442b3e684272bb8bb90dec37a6b28aee23b8bb90decd3a0e18b822df8b0620487b20de8426212842a351979d10ac06e6ab8b7a2bf8a5e293820eaba815e186442735297910e1c06e6ab8b822df8b7a2bf8b022c18586a30858215f8a5e69b9aca0e187b210983625f48c325f6442701b9aae15f85826b29a6e0d8806e6ab8a9e2e08b7e15f87b22a89aca1de9ac2195842a1098bc617a8b0616083862bf8b7a1618a5e6b88b02a3089be5df980a11f92e21f78f5a6b68bca6018fde6ba49bf2f185f217a8b0601b9aae1608b8215f838669b85866b88b022dfa8c228b9ad230c978a11f847a1499ada6849a4226f926930cc06e6ab85863519ae12f1c06e6ab857e6b288ce2e08b7e2c185820e19a6e2bf8b7a1618a5e6b88b02a3083625f88d465fc48d70868bb51e1c97e187ca0e6b440f3261898a6b38a0a6b4407b261989101ccb7a288406f19f844a2a5861e41f902601c8c3e30c8c3a3099ace6b79ae66b68a1226c9a42684806e02c80f203b89660c18ac269e4073187907e40988d66b3807a1499a421e186ca6b083be01c92fe2f14073112861e2359ace01e9a6e7c79ae201c87861b0931a4c7c5166af531b2c18aee2ee88c316388ee3df88c11e1c526690861e41e90d21128a962a888de1e1875e69e82f28da478723787854c5c0826cf4bc71128bc668448d7235861941dcb7a2a5a5212f1c0b29d748d741f90261128a960258a0a6b488d66b689b29b79a12259806202c830a03d48d72848daa6b7461f2bb861e60c807a01b9ace6908a0a2ed407301c861f30f8c326b39ade284861b1499a4101cc61a42390d242190762c08b060fb870a1879aca1b3844a2a58aa260c805601c9a7a235875e0bc82a1186cb022c183ee1c2861e6b286ce1128a96186905641c931690f84066b68bc660c807a0189ace26c9a114c5c44a2a5800202c983294f9a1230f9ada26c9acd198c0b615583f9187c65a198a5926b0461b6b286ce2c08b060fb870a1128b822df8a9e2a8867e1ec86566b0877a186861e004aac54bfc07e2a68aa2057aa1d4bdcea66ba52eb4b89aa21439a914b8c52a1409add4b7caee2e452d792390194b3d2ce14b850e) (ReplayFast.packedGroup 6 0x6cb427f6a19b422aa9b2909cdb423a89b1108ecb7a2a58dd62698a1d03fc3ba2a78a9a3428c5a30540f3434908d02bcf9a3a99b3501eccfe01bcc523cf8d35018db1a2aa9b05005cea21b294a9000c0626a480ae00086a66b9869a6b08dda6b1842a196807a6af83b209c844200580fe2849ace30d87de01b92fe9ec849a69b9ada6ab84023a890864518e0901bc23a09c80161f680626a480ae0009ac61a99ae610a9a1201b9ada1858ea203c973901bc0626a4842a03f807a6af83b201b9ae2368861d08ec27200587de0189a9202b80021a99ae610a80fe2849ace30d89061a69ac237683ae19683b22a78a9a2c08aee3a58ed63338e0a127806e33b91866ab9ae231e913d03fc07a1869abd005c0fe0189a9202b80021a99ae61a69ac23769ac62df8b821ed865a01e9abe0ec8b022c1823a9ec849e8739a126ab86ca005995e4008f4e423806e0f19ae108ec44201e9abe0189a9202b80026b188da1a99ae61a69ac2376842a024865a2a58aa26b68c1e3a88e0a3b790da8ad40ff0189a9202b80026b186a66b98b022bb880a03f9ada3b58ea20189a9202b80022df8b821a687b65c340ff0189a9202b80021a99ae610a8f2a6b78a126b38c362418c5a9b28f1e1a69ac237683ae6b1865a0ec849e01b9aae6b88d360058c7a33b80fd000c07a6af82aa08e80020189a9202b87de69e8b822df8b062bb9ac612c9ada9ec9a120c8830609f853a57a44b310a807a6af80021479ade2848afe2bb8ca612c860628389c1181c272110807a6af80626a483b210a92fe69b849a6ab840242190f61479ade2849ace1e1842a01e9abe00080626a480ae1479ade2849ace08e87de69e8b822df998e499853b1ed869e6b944b33299ac669e8b062bb9a120c886160c180f258042730189a9210a807a6afa6ca186423b01e9abe186842a0189a929b2800202b807a6af8b022c19ac623684b21a79ac208ea7b21269ada6ab87061b299763898f3e4bd997108eda7a0189a9202b84b21a79ac208e8b7e2e087b6000842a01e9abe6b188da2849ace01da6ca110865a2c18aee68483220c195ea58487da3898f3e09c960e6ba90363a9a48e6b6849e6ab44b301e9abe6b188da10a8a962849ace0189a929b2800269e8b062bb9ae612c8aaa30d960a1b48321000da7a0189a9210a809202b807a6af83b22a68a962a88b022c18aee6b180021a79ae614e84b21819ace2aa8c36188a6ca1b4832258ba3e258a8ea26b685d2127806e56aa72e3e946d3110842a02b865a01e9abe0189a920ec92fe9ec849a69b9ada6ab8ea2100aafe385462369e80626a480ae000869e6b9853a12c86066b38aaa2df8a963d3a69a58b460710a807a6af8a122829ade36c9ad114edae66b1830209fc42a3ca9ade2849ace2aa835201d80ae196827e41190fe437400369e800212cc3026b1400314e844212c9a7a6b0823a6b188ca02b865a1819aae1b2875e43290ce3fd905640e8622aa68bce0008405181c53a12c842a0189a922c18aee126849e68483221859ada03c953914ec0ae0189a921ac8c629ee842912cc35269e442b01e9abe1469a410aac8da6b140af0189a922a58aa22c18aee02b842a2a58aa202182ad02bcaa22a78b7e2e080ae1ed864e1ec88660aa9a4201e9abe6b188da69e86820d696c50aac07a6af80626a4a6326b784b20189a92024807a6af9ac62368a962a89a120f982aa69e83061a095bd0f9cb062bb832502bca9e2a8865202b83e66b19a426b080626a48b022c1865e1c1853a684808612683d90f9c0626a48b022c180921c1860612783e502bc0ae690807a6af80626a4a632186c51e6b7460701e9abe0189a9298c86066b746172bf8aee2738a0a27444b312c860736b9ad902bca9e2a886526b080626a480ae68480860f6849a6ab9ac61b2865e4c59a7a0d696bd02bca9e2a886526b080ae14ec0e20189a922c18aee6b1853a69e83220d6830654a453b2a58aa22c18aee10ac09a0c982a902bc65e6b1407b02b9a120189a922e08b7e2c18aee01e8ada3189a7a10a83e2a3da6be0079a421a7835a6b087b66b183220c1952254c846212487c21de9aae6b695366b2a7e221da79910ac0ae68480626a4807a2b69a7a017844212584ae6ab9ac66b680b231d842a6b3898647b901a3fd84061b086ca02a9ac110ac0b20189a922b69a7a0178a96375a3a6259865a1a791ee4b59ac101ec0ae0189a922a58afe2c08aee6b9842a01e844212584ae6ab9ac66b68ed63078ea214e8dd62748a062829ade14b9a4114edada31d9a1202c80626a48afe2bb9ace27380662618cbe45591623fd902610180f61c586ca652869a6b0407b0189a920269ae66848afe2c08aee89f83e26b39ac63139ada3b589ce3a8849201e442b6b180ae6849a7a01780626a48a962c18aee0c1832210a844212584ae6ab9ada02c8c763078ea22489ace3758966985442b02b9a120c180626a48b7e2de8a962bf8b0289f9ace2aa958a11884926ab9ada9f8900a))) (q (q (ReplayFast.packedGroup 6 0x29fa4f6ab883822e08b8e292900e2eb8b154dcd2324dc45d732c85d5046c11aa8253872e18b8a1eb523348c93833e6ab0d4dfc99655852334c1938248c93864df91924e6980d4dfd2324e1a8fe4df938a4e6e3062be93994e2d982901955e60597f660497c29c8919a4509c4e444925aa8698014dfd2324e1918e4e7937d48cd3824c1a4064649386a3f938a550975a5d5975e5cd8b3232b8e5e4e8925a477914248ca3d23aa96d25bb8df6a5753a334e8d46a7997454e2e4064649386a3f93a20e2962e57696324e29c1d4e8d3860e2962e20195c24e7dc324e6e2fa3e953874e093865c2880a66b487b21e88f14dfd37e5eb538f06f81454e2d1de450880a58b9a0267da5d29c8997d4e1c7da1f7975a4e0e7de3e9537f597880660453773f989014dcc7e21f199e14dad18e5f94a5f297804d4d8c9e235ba4faa36535b35492594d5c18a8f353470e297e52dacb6a4d15223351986a8f2412b04aa509264ca661d68992488503740d98ad4d3d34e14a852e734534f76f85267d5534b1149bcd326c6f21bd8c994d1cb668d35343217819e91d533b8d38b6693b52232cb80ea48853375da932f607838a58f532b4c999fe353990d4c9cd4a641471721b88f10c6cb4e0c646d31819325185c7ee185460718186d1097c25e1c595354c9d92a65087e25b147374b2921e1ce873656352cb48795c64b2993d4bdd2f6145a7014bddf121469cdd23ac8ea14092f54c8c502802531f2bc8af6328531b3c087b54c5dd4a142a0094bfc4fe1469d39121d2fe7cc9f161219bc14bfd2fe70b846e70652ff11ea0cd4bdc8ea13f9f014bce90e97284fe7c552ef2438912293804d4b8d2e24bb84fe1479ee94bbdf0a1439ed14b8c51614aa0a14b5d2d6750851e75d52d714b851a830492718d892537cc1661daaa6e3d24deb3c0863a3878dea37c52cf059aaa14ade526a8b8f4949ae706145851a738526700a804a0a8a35d405d01614684fe74d51ef4b384fe147851a74b51872a58b9145fcd4a819516700d801e0ab516307282e1455cb4219a506f41b82fe0c09be541bdb920c29e6d19ec4eaa9e81760dd466b8e9906d199c66679ba04e19ea025199c66a79e866680c466b1a2866a79a514713b84ea2f8ab3141bd06e05350fb093a271437c03e0098191436c0229a4507f318a57d41cc0860f650572f7a49509dc2762ee50470c782caa2d503b0a5831540dccae625500b3e99166519500321fa2e93f1e94e43e4f8f9a182ad30acbf630a4f073e88faa62b4edf4ec94160e293e5396c63a37c4e172cf814d11cc47211e84867c1447382f84727c94e0b2ed8bbe2d28fe937fcb4e9424d43278a3f12d8cb629924d3f3bd8fc63d24cdf9a783150c6c2ce0c641eb0b3a862a1989eaa9d81e9327c2a64af86ad31ec4f234784ee0d18b911c7cc3a890871d31ce04e8148e9a810471f1d3871e5774c3f22892b530ecc3a55fa2425634c3b30e985a1cc988130ec722890985d30dcc3620c88365e64c3763f882e5ff4c330838bb5309c05aa694c1b07f8f8d2f3cb3e24f463f18f8df12f1c38a5a54a9b31384ae337405f02c914a262805e3274a739638bb528bcf063c28d6698f49cf393866d222c88a50749bf9228d363168675269c69610c8675235e5420078f8d222c38a4ee461b29c8a4d184c41e1c242df0b786121f8861909be6860a9425f09b825e5824847008a49d1e1e356535461b18482de1868f0e1e1880664a47871e18f0e0b7a2f2a1597a60e295b91e1c61220182df1e18fd68ec82de54a86123c387d654c478718696c61e186110b7e2d2184861a3c18ef63c3888a5b096c65b58fd68bc964a2698e8a21f88d61d682de59c840e5a588469a18e465b48dfa86248d7186888a5b18fd61848ef6a9988d65b549a7222861a5b18fd65b586123bd96be1ccaa66235d6d237e8e463eda155222c2f23bd8f0e22282a639188d65c386a65c249233f5a5e5235c7d6184488ba99861218687873c387d65bf471709a97211a9c74a09a8e027a546131c58ef6184861a8ba9729184cef61c58f0e5c4861a5ca86a63dc887e221888a5bd96b6599a2d25d886120678bbe5038a7a5d347172e387161e192f21a9861a3bd8f0e23647871c5a3b21c58ef61868786a158fd267a812e53647873bda8565fb471726987863f5917e24888d61a98ef68b4aa660a98e4626f874a1c5998526fc25e0e28dfe7a549a724888d61868ef60e297ed248c6a61868ef63c3a2f2236c7d266748d71a98ef63c387d257e47873bd8f6e1e1a3b22ef8a864f647871868ef63c38786667a2f21fac38a5f547871f486a51c0c38a50e46a71868ef665086a68bc97b51a9cef65b686a63bd861aa1599411a9c38a572461b18686a63bd8f0e1b4d92e1f196d91a9cf0e1868605188c392551461f0e495468d59409186c7ee3c38ef6185c7be1fa46071fe87ca5b0453b29b89e292fa42d12cc89a075442b168aa79100c59aa9e43c72a78a963cf8e3d0aae9a23cf86bd09cc272) (ReplayFast.packedGroup 5 0x9704babaa59245242c9ee2ea46db2a186d9044c90a044562f3eaa93558ac732903561b0389e31585ce967c655f30eeaa11577c26aa6655db32c9035571e1de27455c38e9912556ec8b228b55ab42da849569e46e12c55a318d90c524ec29a24e4d5b3519c6d28bca2e356559f22c85ee990558f3f6a685562cd4ea7e47bb615a1f90a2cb3e38b828912cc33e22687ba12c556f888aab5557c0a22725487294804d116c45a7ec53a32f58d350c6c826416833e06ca7ce0c6539b013a6390c6c2ce8a7a89a013a35a014828e0c6459716584b9040c2d204083254e0cda2749537329b89e28ae84362558c96915536b29ba4554d1ca62914530735195854a2c8a68aa518b3bda6f23d28f4634b918aaab500f0a3aad53a1caa63c78e06a404e1329ba42d35ec8b20aea61e01391610aec8b20ae81de2c4838135bcaf62bea2ed359c9f62e44d1300d82ca95846b70a886b51fecbf61fe4cf735b804e359498f2e0837525ec21e28947fb3008d791f1ca862ec43972bba3910e3ce5e49e40e74c187fa039897a0e5962a3f08726399838e557898e56a87c658c91ba4e891dd1f1ccf61f195f1263d62a0e3955e1c9928a58c898e57ca42a3e94cf70cf8fca228a34a8828af62c08e869b08d1125ec0e61fe8396576962a0e3955e90496323e9a23aa26a8a6586962256a8a6625e498fa1f91de4508e5e3f093990e5c396039d38248c898e58287fa3e999de65b82be3c780e52a4cfca2ef40e70e297e688ea89a66fa5e66738fca03999e5263d232677960a1fe898e3ea99e69049345263ccf648c936a58240e73978ba62cc8cae299894644491428fa8aea8c78eaa8f1898e2a4874a0398e1133dd232677960a2cc87fa665838a3e997e6a26a8a688e99ce63999be32b8a6690499e6444aab233d47fb40393721fe962d507cfea97953a3450939b8c7a40658653730e5900f48c99de5828b32403996e1cc99e24dc93a26798fea3b9941e63988564748cae4e6541f48c996e3e9838a5f9941e90a9995507e5ba32ba5ea66f53a348c99de40393724e84faf3eba3254e9e7fa2bd8bb14e8d23265b960a0e28fa65f9a89a673938e6398d4e4e7a40666f539f2e88e661cc8cae299a31e251919a4e4910e99a538f22c938d403d2324dc900d4dac38a4da539b90d99bd4dcd3723f08fbe68053736778fb6678500f4dc87f640353734dc92323e9936a45a99dd4dcd2324dc95f20e599954e2ccae55b500f0e5962d292c8ae0b98e8a)) (q (ReplayFast.packedGroup 2 0xc6cf020c656172a18e09373ca66941492f27aa521049ccd229f812624b4b6f3518dce45b910e7138b6d483c5da49e8d4a15a473758597b1185c8ca1cd460718586051c7c8ca1c74f132c8ab4d09dcfca09d4e5b3c48e5907ec1fa48343c731483c55a5c69e91e565f48c9721491ea96) (ReplayFast.packedGroup 1 0x25ace660af88221b5492f397a5ae8d489691b7c0429ac43f7008892d0b1c3f60b186dd5bbc1e214e4b6f2998b6d5b4d1424444b6f32b8b6d))))) (ReplayFast.packedGroup 0 0x2adccae2ad46133a38611))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14315832778760),(2,33885115557),(5,2290679960272577521191),(6,7298155903778819076),(14,13423693340815),(19,105667),(23,1894364944109677065),(24,8599512928251925),(27,34558302954),(28,31730796684),(30,34558303981),(41,7508109950531217),(42,32931145381),(43,8600958062096953),(52,8670227165945479),(57,33341614109),(60,160551),(62,9295900658642953),(63,16317441463973),(64,29031211655),(68,7085618310226570),(70,24333591173),(73,1144974856106569301042314),(74,14866131530385),(75,13214712918559),(81,25543123598),(82,13766483845257),(83,32805857988),(86,14317174956040),(104,16930540704391),(107,3735817411837107844),(114,3500961729889246852),(115,3735817413582200452),(117,917894696594268122326148),(118,4600510672747176580),(120,34154072750),(122,1196754758810522449949328),(123,14179607584911),(124,17073763356869),(125,7259959083209865),(126,37558921),(142,8319551822711436),(148,12252775786643),(151,7472301440264725),(155,34407002261),(156,8601235780072044),(157,66976494),(158,17486887373998),(159,4403831274281687125),(161,33330098216),(162,4493092856030368902),(164,8949346196012572),(169,28501422229),(170,4638442456232577172),(172,27025822361),(174,34279874207),(177,5588619561984089607),(182,41756302),(183,66975412),(184,6838846670838916),(197,40183944),(198,8914521015792273),(202,33468265096),(204,2784589848002070),(217,10066995192540174),(220,17211740497050),(222,16455824940206),(225,28366414477),(227,26267917517359),(229,33611423386),(232,29037503113),(241,17694255864531),(246,24203315844),(247,30648914085),(248,30645766788),(249,55390856),(250,30648912516),(253,14596498856075),(254,10347922430381574),(255,10351222040580135),(256,25009409679),(257,10351222039006726),(258,17075374771368),(262,1968079840619871425186),(265,131283),(266,25684432527),(267,7614279934628007),(268,16655125145237),(269,15828877659782),(270,15829951401606),(271,15829952974470),(273,15966584522793),(277,15966584508457),(278,4258095333309968439),(279,6696727920795175),(284,8174890991505929),(285,4185192337487710217),(289,9019315930071081),(290,4620286970179121188),(300,2309344394049402512516),(310,10492234943714826),(313,6777820216998013496),(314,25010198154),(315,31455796395),(316,31452649098),(317,31455794826),(318,16105367754378),(328,4293277228008235567),(333,4295741783590068783),(334,16248453832392),(335,13081710778015),(337,26267918565935),(346,6903389177123722254),(357,3446954613702740104),(359,32122949261),(364,7332601490144943),(373,4476741065661993),(385,33871718465),(388,15899748553366),(389,8738116372300345),(390,16383071587473),(391,17058553413148),(392,8736185761676828),(393,10774259677816338),(399,8813030826404499),(401,12806297577106),(402,16655125670067),(403,16654588274322),(404,16655125145234),(405,16655125669522),(408,10348541979414031),(409,8597241712372266),(410,29046958245),(411,16791486146613),(412,13766481745545),(413,32795871285),(414,12805221465750),(419,33860649500),(420,16929599868057),(421,32792193077),(425,8595173534886425),(429,2254328210102042043524),(436,17343126792244),(438,16248451179140),(439,42803341),(446,25549431974),(447,6795940444041697372),(448,8877338803583513),(452,4474338760936452153),(453,25953132703),(455,8738253811253817),(461,4548368741397228062),(473,16105368540839),(474,31858448013),(481,17068240203840),(489,25550480554),(490,34154060974),(494,7261060746520208),(497,67219601),(506,4546183591933524505),(510,32677665966),(517,8949346196026908),(518,4582213068229726239),(521,25146241683),(527,2346201817042747686455),(529,24199113355),(542,25952084127),(546,6344065092184093),(549,17548613338271),(554,2356327461936969899682),(559,26222869534),(560,4638122631760260238),(565,14179603914381),(566,4546396622312991261),(570,14317318129744),(578,2309344500429298928772),(582,7261191864614940),(583,22278551144964),(584,66945681),(585,17205419666067),(587,1182883712692788157993),(588,6133578140294794),(589,64080597),(590,29046958725),(591,15696547383940),(595,8142461598002838),(596,8177645701632135),(598,2198916658883004014218),(600,15833181032070),(602,2861427364484499398169),(603,293118359199224309131521044),(604,7049263282704948),(606,8317004625025161),(611,28361698446),(612,2310108437757055513),(613,25954172462),(614,8671395410446998),(615,4476242225764061334),(616,8213794830241929),(617,8601641914812469),(619,22989052548),(620,31328406153),(621,8736602387934743),(623,17349179171893),(625,984109663875323186975876),(626,15970888681608),(627,1192272524470409933957173),(629,33885112491),(631,17419644021429),(635,49903267),(651,4620673727438872226),(653,11759150178276422),(654,11757088458445326),(655,7444458926201937422),(656,32126883471),(658,34280402591),(662,31998451342),(663,16382399448718),(668,31998451402),(676,66976464),(678,17073763345061),(683,1903155066357981917199),(684,11969020535539732),(685,1182775522676794757652),(686,32930613892),(688,32935873173),(689,64072393),(690,14872046824101),(691,65380545),(692,2199420146695682416687),(693,32805062804),(694,64309909),(695,1182775451897886187576),(696,14818745019035174),(697,10915477798539807),(698,7588219999861902358),(706,8701967509033095),(718,34288006815),(727,13238136269205017),(728,1182883714623385940024),(730,1182883608654325521990),(731,4512343262007856),(733,7732475925962986522),(743,34426680991),(746,2264093879967028693128),(752,66429121),(753,6345151156338201),(754,17074301029544),(755,8776605868591748),(756,17208094040205),(757,31871313050),(758,13766475698716),(766,2198338929291841003020),(774,7260167389125254),(777,1894048284760873481),(778,34155126446),(780,29037503119),(781,4582706074240451135),(782,4474338759325807144),(783,34274632863),(796,4620286970984427562),(798,17211331271851),(800,8918783377107618),(806,3898512979292679847),(807,8599577370372740),(819,4494115958587740834),(820,4367733621030212258),(821,17143951617705),(823,3500750622851933322),(825,33347178664),(826,8739490763428382),(828,23801450149),(829,8988677133917858),(830,26757124263),(836,2273100447006618366611),(839,53304491),(847,34291970796),(848,31729748113),(854,4620069262046567944),(856,4602202692574348450),(857,17208109773965),(859,17626468547743),(862,17546997218948),(863,8988741414250158),(864,16448965138058),(866,9023998812868724),(868,4295746327951757392),(880,979322498721404693058692),(883,6633810580689687088),(885,28506688165),(890,8918370117568660),(892,17626191976077),(895,41759368),(898,34157469888),(899,204577),(900,61972108),(901,33484286660),(902,4494221511301360290),(913,17350658468020),(916,11757088458169870),(917,12806026776741),(918,16937804199605),(920,34291938975),(923,8777913827689634),(924,25546276491),(925,215833),(927,8989020060222626),(928,2338024973926263515810),(929,2290644072760118110740),(939,8385998045109290),(941,31721605260),(943,34291938991),(947,34425137384),(948,8808967501069978),(951,11566118412328),(955,2198590285407066021390),(961,8883526779076136),(964,4477021452532792),(976,9024756743525064),(983,13449243308629559),(984,17350247147173),(985,13449243308645438),(986,13449173369913918),(990,17350253193396),(995,17616384369796),(1001,55648340),(1003,34274623121),(1009,2310319750948612655),(1019,26488164517),(1020,193335),(1021,199463),(1022,201485),(1023,12806297577125),(1024,66945719),(1025,16798201504936),(1026,2346561470732047765524),(1027,7612285319457925),(1028,1182576869236331274254),(1029,16791219279988),(1033,207625),(1035,6838640511356036),(1036,5534646872772732968),(1037,4548367915143975464),(1038,28635902600),(1039,4121320164962325),(1040,16455287541928),(1041,3897666902537876116),(1042,8742591614003380),(1043,215863),(1044,17486885510315),(1045,17350658477780),(1046,25140474510),(1048,4510436548685929092),(1049,219935),(1051,11702210941977),(1052,24203315849),(1053,14527779379332),(1055,32930613901),(1056,55939732),(1058,25550470809),(1062,33750622348),(1063,33885641444),(1064,129785),(1065,217903),(1066,29039080084),(1067,17069318162056),(1068,127617),(1069,17211733936794),(1071,211767),(1072,6903987312525075478),(1073,23932512403),(1076,204601),(1078,28501420683),(1079,38609037),(1080,201533),(1081,4477021452532756),(1082,204607),(1083,208745),(1085,201541),(1086,8812407770916493),(1087,208709),(1088,605460910586403282244121),(1089,17207031053978),(1090,17556534015599),(1091,211791),(1092,28879257640521),(1093,217935),(1094,14317183640199),(1096,4477021452529693),(1097,55937189),(1098,2310249455769659924),(1099,12528190827145),(1100,2143575159334322085929),(1101,34013014676),(1102,7732335187937758230),(1103,7011619336587609122),(1104,215929),(1105,12806027564709),(1106,20217631100425),(1107,6767926818665001),(1108,16312200422059),(1109,28635646617),(1111,16177315796634),(1112,3501490389229839492),(1113,28501420679),(1114,13213634720287),(1116,15966585310217),(1118,217969),(1119,4294123575326563882),(1120,1182577011623223661641),(1121,33610372250),(1122,4620675445423431330),(1123,49114783),(1124,127681),(1125,28639834772),(1128,8670227165942407),(1129,29046936197),(1131,23380213643801),(1132,23666968716),(1133,17211733942938),(1134,26268053302831),(1135,8949636802314815),(1136,4566279105339288226),(1137,31729751236),(1139,6450858252650632),(1140,1182883750150548782136),(1141,13081847360166),(1147,31721608332),(1150,2292234987059063352),(1152,28096404105),(1155,2291984841710523406),(1156,8671255282409110),(1157,14663602759333),(1158,6768205724679711),(1159,6767791535354425),(1160,2310318582052708383),(1161,33470882441),(1162,2292234987869616190),(1163,17551702193803),(1164,55673428),(1166,6204139732230191),(1167,25305573531713),(1168,3886305449745495649817),(1169,310046869296559693386205176968),(1170,121027),(1171,66684561),(1172,34142510222),(1173,16449637537418),(1174,26267918594670),(1177,28501690008),(1178,17615851427968),(1180,33885641449),(1182,26267916730927),(1184,19493323295),(1185,3176313734648058376),(1186,24607800986),(1187,6978554304994439),(1189,7224816578569),(1191,4620673727438085794),(1194,2180467588098120782405),(1195,4546888381588585999),(1197,17626191977643),(1198,2254039801739206746124),(1199,14592593963652),(1200,14458252261035),(1201,6133853018201734),(1202,4474338621886853684),(1203,16106311734925),(1205,31721592888),(1207,33611420826),(1208,31721608356),(1210,31730783396),(1211,62496963),(1212,17615853013120),(1213,16791217707124),(1215,17615039823921),(1217,3716887529899446296),(1221,6908254411065392),(1222,17411173078170),(1223,16386434642598),(1224,6908254392180773),(1225,8880641365833839),(1226,8954175513229423),(1227,4584534561286322205),(1229,8954169065012348),(1230,158763969405764287012009438745),(1231,4294123298166959667),(1232,1182883747329690066463),(1233,11765957433004558),(1234,2995182450250107400),(1235,16248978085992),(1237,6836920374336134),(1238,13449174320455215),(1239,31720032396),(1240,17551298748046),(1242,62496454),(1244,27828768935),(1245,65372848),(1246,17626462249135),(1247,17618131819566),(1248,3752985868865131532),(1249,27296102066),(1250,2310107888001245198),(1251,34271477393),(1252,1182775028582410907161),(1253,13213634458143),(1254,3717134510257938052),(1255,2310107888001248793),(1256,17349177615514),(1257,17626466186927),(1268,8317831813843536),(1281,34291942075),(1287,17488635068561),(1292,31320007333),(1302,9024756743525032),(1311,8527906587098770),(1313,14320815146638),(1321,16655125669509),(1326,8527424342798999),(1332,17136296487583),(1337,8883532698034293),(1341,34426678943),(1345,10281883818543625),(1346,4548368743013608000),(1347,17350658480852),(1367,8177094996856965),(1368,34409627278),(1371,2236207381070050313370),(1378,6633809408564682799),(1379,66450133),(1383,1206199545396419499736721),(1384,12874877315219),(1385,1182384329753501452801156),(1386,8812892440077466),(1389,8738255421866553),(1390,4620673727434933407),(1392,55928997),(1393,1097585026463819270525060),(1395,3465180459479367737),(1398,4548367915143983721),(1399,2310108439505037849),(1404,6837817086647940),(1413,34157461649),(1414,4186670233060135433),(1418,2256064280956516889),(1419,2292093488684366873),(1431,28476211228),(1445,17350658451109),(1451,1201809850104995412204564),(1460,25924320140873),(1467,4584082532642689198),(1504,14250881662618),(1518,24203315861),(1534,4475677003494018184),(1545,32932193941),(1546,17074301002407),(1549,15970888659592),(1553,7049266503930420),(1554,1201809851444486590189588),(1557,14179604701327),(1561,3609435556244918330),(1562,14539958832373279),(1583,4403685648710821900),(1584,4582918419585228352),(1587,131279),(1588,13218747862672),(1597,16796192172697),(1604,33476143764),(1608,4546044366290186777),(1640,8949621073919516),(1672,213885),(1684,2272847610726866517004),(1726,4402949244878872597),(1743,28367202948),(1762,2143576213353649967630),(1766,23794096772),(1767,16237696440345),(1773,14311925762056),(1778,8174891275718697),(1780,62496457),(1788,1921998196476869644842),(1799,13449243309403679),(1806,66181863),(1808,25682597543),(1811,211839),(1812,27295046827),(1839,12254926936114),(1923,8315216172996622),(1936,4403689086428172319),(1942,8739487532241449),(1954,12254117392437),(1955,10946566757003),(1956,4293631343514165895),(1958,49897537),(1973,7048439730082438),(1982,6697148184820784),(1991,1025597568283200200196),(1999,1921997983236976035849),(2010,8601227446249580),(2056,9019316733239309),(2059,8316592448919611),(2075,16042291978889),(2092,7084107420474503),(2121,3501596493847543449),(2125,1172994991099257888775303),(2139,34291942047),(2143,32805055129),(2162,21381067406),(2166,16654588274325),(2168,33609554571),(2169,7048441743351945),(2170,8741766846062222),(2171,25550470806),(2172,8918308121838754),(2173,17075374771400),(2174,25543124622),(2176,4582425151189889678),(2177,34021169339),(2178,17626474052795),(2179,54366862),(2180,213845),(2182,13833189533832),(2183,6838846670840452),(2184,8847113526539938),(2185,2125489689979423114394),(2186,33734350474),(2187,16454879108267),(2188,54365326),(2189,33073499286),(2190,103057),(2191,1163393298678892761524872),(2193,17075369240229),(2194,17074569464008),(2195,10351220562611727),(2196,109264),(2197,12389946041485),(2198,31855302282),(2199,34274623129),(2200,12393570708109),(2201,6768205466986536),(2202,1921456566119264700936),(2203,8178677569393288),(2204,17211733914765),(2205,53310635),(2206,22183746186),(2207,51728549),(2209,31729981579),(2210,199467),(2211,29175148198),(2212,4439649310553493671),(2213,31453435535),(2214,17208107947659),(2215,21380014731),(2216,33468265108),(2217,4205497314038876296),(2219,14314091390093),(2220,3464686354609224217),(2223,16387099430029),(2224,25952075418),(2227,13081847360170),(2228,130809),(2229,16317849112744),(2230,16455825723560),(2231,33885115625),(2232,27834524300),(2234,66945726),(2236,66945695),(2237,34426185915),(2238,110737),(2239,127633),(2240,21380013195),(2241,25953123990),(2242,8741762806133396),(2244,34426185971),(2246,16042292241063),(2247,13238136269738552),(2248,66976472),(2250,66433217),(2251,109201),(2252,64828040),(2253,61972164),(2254,14940098106510),(2255,131319),(2257,17626208774837),(2258,34291969214),(2259,605636479971939107771462),(2261,78481),(2262,3500503712831706249),(2263,47531668),(2264,34291936943),(2265,29031207047),(2266,14588969297037),(2267,8423450695245967),(2268,12875151531655),(2270,11971292707437081),(2271,4548370807282558100),(2272,34291942078),(2273,28636441241),(2274,34291942071),(2275,31726843532),(2276,33609588378),(2277,25146769038),(2278,1182775522676794748948),(2280,11703017871499),(2281,51734693),(2282,19364385929),(2283,17626208499381),(2284,131225),(2285,32796664995),(2286,33609578123),(2288,193393),(2289,5912387943879447048),(2292,13238136266059289),(2294,66976409),(2295,26268053304887),(2297,34022452917),(2298,215881),(2299,34021169307),(2301,8918925657080994),(2302,29031214101),(2304,2291817406919859064968),(2305,201),(2306,3176525669672703001),(2308,34291936927),(2309,5588619561984085017),(2310,7613663612576392),(2311,5921439235773062),(2313,25144671886),(2314,25144671889),(2316,27835063953),(2317,131273),(2318,25543128217),(2319,10351428197436934),(2320,8668436842238614),(2321,13449243308358715),(2322,27835851439),(2323,5588936221332890646),(2324,11759150178275854),(2325,31998451398),(2326,15902170780814),(2327,12599998097555),(2328,66421438),(2330,26267918594622),(2331,6836922120737924),(2332,66976469),(2335,66450128),(2336,14321487261326),(2337,33616143514),(2338,33887214314),(2340,7047339142091396),(2342,8883537141147848),(2344,14458251208363),(2346,13081846047391),(2347,67218128),(2348,13449243309431870),(2350,20036262538),(2352,26267918594639),(2354,2337664473476528424090),(2355,17626476151483),(2358,7050432593597062),(2359,8389854532038313),(2360,33750616204),(2362,106697),(2365,34273574554),(2367,3886938240677518021176),(2368,2143431396337335214212),(2371,66976401),(2372,31998184590),(2373,22722979985),(2374,5640338248188568580),(2376,7473407698475140),(2377,31858449579),(2378,16864778488461),(2379,29039080072),(2381,521695736133447875720623723078),(2382,17556546616507),(2384,19364911748),(2385,3898158517912150148),(2386,8883537141141684),(2387,1182883853432964804127),(2389,7050091137651264),(2390,6633809683578380335),(2391,40184980),(2393,8812267649719962),(2394,4367909340356105890),(2396,17618139963049),(2398,6777926182836940856),(2399,30648912525),(2400,17411174394527),(2401,2365785584796439774370),(2402,26268053304879),(2406,31452649101),(2407,8742591207139507),(2408,13449243307570735),(2409,33885083301),(2410,34426180325),(2411,13449243307572271),(2412,7047339142091398),(2413,6777926045398510136),(2415,2310249386641485844),(2417,31856872068),(2419,16042699105430),(2421,17556546639550),(2422,2310249382204698132),(2423,8178672192017032),(2425,131217),(2426,67211921),(2427,15969948357265),(2428,34145378399),(2429,17488607773305),(2430,15969948344968),(2431,11565311006345),(2432,17479206497820),(2433,12528158519831),(2434,14595412521561),(2435,17411578094746),(2436,17208107941523),(2439,49888915),(2440,17075375286452),(2441,15969947824776),(2442,25550470798),(2443,33750622404),(2444,31856872077),(2445,3500750621911618697),(2446,3500961728144154244),(2449,17074032593096),(2451,2292234987870138424),(2452,16796187963538),(2453,8599858832303768),(2454,4548368810390939288),(2455,8883537143519924),(2456,8883537142180019),(2457,13080902530100),(2459,16454885153966),(2460,8742179559805102),(2461,74369),(2462,32805046917),(2463,55939701),(2464,33607466643),(2465,131285),(2466,31856873637),(2467,17208916123789),(2469,24205675145),(2472,32126885035),(2473,32126886571),(2474,3536811502715556885),(2475,12392366370854),(2477,24203315853),(2478,34013020853),(2479,32930615461),(2480,67219663),(2481,8175853869495859),(2482,31853726349),(2483,16243342514238),(2484,28494080647),(2485,28494080651),(2486,7297072978272909),(2487,16040144767620),(2488,25010984591),(2489,8601641915345572),(2490,14316511238224),(2491,26212376607),(2493,15966583986280),(2494,32123737741),(2495,15966585571432),(2498,7224818159113),(2499,8174203805159465),(2500,32124524170),(2502,10774465837557287),(2503,25952075406),(2505,16860746704530),(2506,25952083601),(2509,166665),(2510,62740111),(2511,31856088719),(2512,31451860623),(2513,8775843361131652),(2514,12112909062693),(2515,4546396628218564637),(2517,13215385854016),(2518,6768202503454263),(2520,6414017338044956),(2521,29043274376),(2522,10351222039006729),(2524,2345768479916733255710),(2525,2346201177255962234911),(2528,7048439326118534),(2529,12530342776463),(2530,16448428265639),(2532,4582212391654687295),(2533,8385998717784711),(2536,25952084143),(2538,17074300997799),(2539,30645766793),(2540,61164169),(2542,30645766797),(2543,31316855437),(2544,25010198157),(2546,8317004495751216),(2547,33603536538),(2548,31855302285),(2549,2347211329382389678127),(2550,4510297532946265237),(2551,66421393),(2553,19364384388),(2554,16312470165133),(2555,16312466232973),(2556,4259434681573412996),(2557,12956661827805232),(2558,17626476148399),(2559,1163550204336611122025092),(2560,31455794829),(2561,9024343200060069),(2562,33476151444),(2563,31319214733),(2565,34426181819),(2570,30648126089),(2574,8317829131065424),(2578,64072388),(2579,4294230028402379918),(2581,66945689),(2582,17626208524469),(2583,17419509793461),(2584,25140472974),(2585,17414266386079),(2586,13237654558633497),(2587,4548369845209876628),(2588,30648912533),(2590,48050836),(2591,26267917517371),(2592,66421401),(2593,55937172),(2594,25953123993),(2595,17074570515112),(2596,12048629307527),(2597,8951012270366371),(2598,54345361),(2599,34279874193),(2600,106695),(2601,24607800977),(2602,27967176334),(2603,2125273482218558010006),(2604,25144671894),(2605,6556824489765010),(2606,3573301278731210887),(2607,28360124552),(2610,4403832713893959722),(2611,17211733931179),(2612,3500820990654745732),(2613,8883330574543013),(2614,17556546614959),(2615,11978433175173),(2616,13766481736297),(2617,17419644029605),(2618,16798335718036),(2619,34291942063),(2621,32927468173),(2622,7048441742037636),(2623,66945723),(2626,34426714860),(2629,8883537143519956),(2630,7332597994431116),(2631,615014228366796951662120980),(2632,17350658479828),(2633,8954181571695802),(2634,8882779743949964),(2635,25953918633),(2636,8809174861949587),(2639,29173310630),(2640,34291964097),(2641,31858448010),(2642,14786249448026686),(2644,17488635873978),(2645,6132957785692806),(2646,31856872085),(2647,16793505459893),(2651,33347719848),(2652,43514104329),(2653,6132957785691273),(2654,4186072787429708452),(2655,16860071664265),(2656,4475784486135107734),(2658,17626476174523),(2660,3898511325723962502),(2663,14524418182294),(2664,4548370463685167252),(2666,17074301029576),(2667,6777925769841639991),(2668,137993),(2669,3609647487111168052),(2670,12875151531689),(2671,4547099075503516200),(2672,64072340),(2673,13238136257932825),(2674,4439965969907002511),(2676,7261744984531480),(2677,106649),(2678,106137),(2680,110799),(2681,122063),(2683,605581066835980888338454),(2684,17336802228248),(2685,25543127694),(2687,17488635068569),(2688,6343641074253340),(2689,17350251357876),(2691,24337789573),(2693,8878989144768023),(2697,12390349482628),(2698,22186109061),(2699,33737497771),(2700,33885112483),(2701,6904026559683809368),(2702,10066998415078414),(2703,27022144150),(2704,1848139302702573190687),(2707,605636534121103834003544),(2708,66976500),(2709,9293627405898246),(2710,9293627406424585),(2715,33737496202),(2716,14317311561861),(2718,25010198159),(2720,13357122403993),(2721,923636670851837070340),(2723,3826100923738925065),(2724,4187445390393037476),(2727,16799417837709),(2728,16106311734922),(2729,17625670343397),(2734,13288405290661),(2736,62496398),(2738,34274628767),(2739,49901219),(2740,17486880005263),(2742,3885168639929294011929),(2743,25144671897),(2744,34288004767),(2748,4620675452405375663),(2749,5857215542374697988),(2750,20217633197577),(2752,32805062809),(2753,78465),(2754,17626190401701),(2757,4477021452515865),(2758,27832180383),(2760,16449771217039),(2761,33476143769),(2762,17546996429457),(2765,31730010267),(2767,1182883750148397366328),(2768,34007774879),(2769,9023159384969784),(2770,15962819579933),(2772,2292234983696790041)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29921,get4 s29921 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29921 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f893f24fa941250098163bb54232f9864d3e7d46e21794211bfce5e3b98f9e37e86fe96d50c30b0885a4309c1d494c85e21696990a7c0820a7403b00e9251611d8466138cb6652459b27b8f0e1668926242459b01381c61665867285a7d22864cbb32e9865166cbea1665e2b0b4a0b284d5e1f0a38316776c08602086bd171c86a17c86b2a3a86be18e86360f2890a98e8106104924617185b631fa56975fce2674d5d5f21a88f16b0c28e6b05d5746394a1737dcde0c54ac33758ac21ab5d370efa3b5530c7da5305d2f2209161656d95a65790e66585d13a389e59737c31e2d581420098086a2d498f361a0ed10be786263842d71ec3520d59cad71bc3be2fb83b23048e3e1ab5c572a5a3914cfcd4a215933e8465c531fca74d509c8a25095c4b1fc880a1f6999d6b3dd823a89dd96b0c3ca1af59a31c2a6e5509cb3a6b3aac9213d4262134913058891163fc44263f57a727a97a5638c092638520f20c920d56dc7326b0514f1d3914d1c4d5b61c459031fc99a10bac2eaa2e4b6f3ea8b6d0a4c7f20a444a3128990107aeade07a504742a9045344caa23444c2711a8c25017c46a01741cb077804e0724f173c5a56524bc85624b5c475f38b915fcd66a1fc97f170ccd2a1748dc567cd9f21fc976970bd70e46396616f5de868378aaa841582f17485de60b5bcf37d8dfa85f92316f0e9b664f504b2f790496d2cfc24e75b3b428940935bc8b235b8bb9636c7f29d54fbf3ef98d93b3cee63bc97112a9caa61fc82623b359d70e296555fbcfb65da469339e86915d3d7621fc99e958ed74e1fc99d546fd7ee1fc9665469d1a658d8fa258e4fbf3ec8fbe546483f46f883d469cfb63ea963d2d8c74a3518faa2d84e032cd91a6380813d6cdc58a1804e0302f80c688d4b632cc8e5e5778e022d85b330e496616c7e4060525b1b8bf8fe96c2c55e5355b0752c87f24fd5aeb50a87f24f856575f787f2595592353287f24ff471b64887196b4d6de6b4954d5d4e2325d4471b572871a57855cf4d58a251c4d5ce1c4514f0bc914e1ca99716b9c38a5f14e873a197611c0d3da1c0940d6b8d3d65e294096b7dd7281085067c95553554960d630cbe299157575d598c16b6d7769dd98616b5cd2a6e7521b086860120fd21a20f99795efd4de213c84e50a521b48697bd6b4c2a61a94e875b686a6552426b5b59762551826a3a15acf9cea6292cacb2aacf5acb2e8a9ed458e61e4585ac72a1aa715efe75a5ef46238d586216b0ce669055abf2d3a52d6abcd4654f5a931fc883620a964d69ec7f250045e71fc85e64f9542720d942561acd4661a916e9fd5a6f2fc8bf63c65a431fc93ed5aacb6e5aa5a131fc93a9680e33aa78484f21394b167fc7f250459f70e29725679d14e30e59e320d9645597c0e6597455f1fc9409154c5521579bc5354d6b25d98d525d258eb9f598e9677d4ea03a93d5661c65a1dc58ab342856e62a99ae34d548703c875d324cc4231fa1ea0de40430109985274cc9227449134378349243c90e244948566bcd0a66ba525676c03296c59cf219887613b59af3c08c79665c38a56459870128349660c6de87c597f314aaa562acbde2f898aa10d596f007a7e52c2cb122c241f324a81f1643c16689e590b51d87f24fa4a47086859229188d5468c0be468590702caa553b3c25e56f4cf73138ecd303e976131459b303891233d8599640c21201fa8f9343cd0e35d464b9b9864963fd21e185874258358fb3e1a98aa8b58f39a18e49639cf1aa49a95237b86b295f58e39ef83da0f88e2a3b34a6b29a8cd926ac9aa93658db5378fa253658c716aa36d62ac03213c579b5e684cd378cde21e697cd629d36a2bca6c1034c0920288a21032c1e603280d1538cb022df8f85457caf22bd8ca29614a5f51593ce03a94e124ccb4a3b640cb03281e5166c90e2974403100a742166833e457459b1668931624c3ba888aa6d61cccfe3108c7e12d860a49ca06e17fa8ee2948d71617c57a9be41570168156a96a9b2061585b316a82960ec6ce90f58335f7aa42672556306f88b2558491b246972d205d832205971620a96e160cd6fe5cb88425b958234fa85da4fe580f6038d4635296a952dd16a551544b52d80ea512581f50a947606794cd605d40206793e9604d66232b965550bd42e32b9435603d6ba3539751602c87623e58073429c528a684f9600d72637e965d509c81e50957ff4f893fa0e493a95fdd41235293e95f5d7d68f797c55f9e84a5f6ca0689454bba1e94ba95757d32f98c0234d57cf3468f195f2ce72a5157c3666916a5f357b367a916a5fb555345a95515ebd9966668dfa667429f0a7aa26a4c57a7279a276aa893855e7c07e92481915e6c07e94057930e297a91cdc38a1cd578b0e294355dfc38a5fa577b41c83da0268315484ce8e484576f8948a86523575f8d5960d5d5cd4a35198e14cecd464e74b2f2998b2e39a8d4625193395c8e40664c4b6b3978d465c889462da57233978ba632b9112251a535) (ReplayFast.packedGroup 6 0x112991a023991e649c52e7ca9eca1189bbd112c52a6499c2a1129bd9649c47a1139fb1646c02e64b991a1189f2a4b9850e6499ed9646c02e7b2852e143991a6499eb564bc02e6ef852e143991a6e999270eea8d1647d91a14a9b7a11e9d75646db5672c8462730535700b93554acc5024ac59176459f56140a08d645c52a1439ee563cc46672c445311f845273b58ab1109cd275c9a5a140844a72d98aa73f58cf8689fd2119a13d60cc52e76c4e8b3a2852a14b9ccd573ca220868a1525ec21225e55b756d851614aa0f556ddf561479f05529c4422f68cb65ce536f13f9ba54c2e0c24c2a0f54c4e0f614b9d514c3c02e573530b1199fa14c0c80a79a52fb2c38afa90652f31e288f14bbc8021f997294b9c52a14b9cc14b4d35e9c48eb5492d24a4b8521f87ea3969c9461748786166204b5b2d68ed54acc47a6fd52936bb9afa69f4ad7a02a65e2b5436b98a91060daa1ed30dcc3660c5263125a7b947fc8ee47f524f7bb852674c51ff47f9237140850a7384f8f3e39ce214b9f6d3e3c52a3e351ff23b917f74e85267bc4f8f1499dd53a2df4e1499db5393c2fe7274e430c0830a6d4466f804851a74a45b71fc929104bce8a0ed83be22b82e61c3411b04685b64c083ba0ef927604b92b220187d24db93320cf931904bc11a16d927619b93660e2812e48d466f04685b649d930242888064db45b70469eba16d87f247c45b78cb83b2012802a0ef82ae16d866d2b3d2de2ed49cf0ee83b246c45b73048bee39390a2392411b30483b2012802a2fb83be04685b62b3a6863e389cd2b3c5b60468c120ec8bee0ef8fe6390867521ccc0a0ee83b22fb8d364b845b721c811a0ec83be16d88ee19d8c122fb90a263c45b70ee83b246c85b64b848730ee83be1e9811a21c87fe49b48731f3811916dca0e2f0411b0ee83b647f811a99988728e08ace17ca89607185b52b3d31230283ba2ff92e635d84d6212917d21cc11a9998c0a0ee8bee0ef930e34d8d2a80b411b47f8c0a0ee83b22fb811a4c38d364b8935e23b821a3688fb62b39309046c11a4c488724be87da498411b4938fe23d591fe30283ba0ec83b62ff92f217c85f64b98d764b4811a3529f721129ff9493cfaa4289309492c8ee368520b2f7a66d47de68a0f6809247b4c0728382312facf02a8b490f1499ee522fd91a64799262da991516ac80a1f68fe264b411b7cc8502814404f9b9900652983e1011c01e0b3a88aa83828e0469cdd00bcbea00b8c0634d924900ecea2841402f0138a6e56d924e633803a482890e4bb85aa164802e22f95b649391f69bb402f00b80463f881924bf51f756d924ea2091f5633dd620138fe26335d63013a89a47d55b70138a6e2a4520b3e698ce01351f747d87f248252ff4bfa02275852432838bb145cc9e62f58a150c3d24256da3d209583ee32991720c35ec72d2a9e1569c4de569561b173961a3644da33689f6e1439ef1368c50214aa0a504bc12e48147bf89987be1fc8da1666d99a1fc970d7aed3021fc92614b6d6825a1968a2db9691497d2da1fc925d59ec7fe1f387e65bf5643062a28536cd7761fc96411efd67e1ef9679368c7d2618498f263a0e683d8d8e83e498f2638daa366a101263c98e83a4d933648da236ca1b5586cd9e36fa1b144cd61a44ca26a6ed572f5a8972e2179651107c41ea4f5def1439de5723dc8e71d852e77b5c8f14a85267235c9713f9c962aa9d217acc51a1429e662aaa00972ddcb6746847e74a456b1748d4a135a58a21285697abc57617f5ea7142a0057a7d06e1439b9d7a2cdfa38196d579eceb69f092e179ac8021f796c1797ceb626b92e1795e27e2b25997313a249108c42212e54c79b5a8b54e6c1c64e654bf0cbaa392b8d9960e28ae1494e602439a5be1cc96f9139cb221399251331c19e78e461b278861919fccc6977465f7a2867e1a0865e795546f51b954550fd4c63ea94bd3e7cf9e50f5e5b8c4a6e567eccb667e4f13ad48f1178cdfaa84e846a7085e2f1af86ae32786ea1b986e2020a23d6b4d6e25c38732652495337e9229045c116254488b1a5888a4fb59a76b4976552bc10e8d9541b1a593ed3e7d9a650688563e7543f52b943e2149489719c6be09186ad707c75a1ca94a92b8cae25785acb298a4e966ad192545e5f666a95152b8d63656c963e24bc72e0fc91ba215892e2b891dd5fbd7a224b97c5494d646593892e59a44e72c897ee139925265796f624b96b5657cb2232c995d139d76a139872e5be59ab3e89511669c85a3e759632bca765657ce5e37eaa3691a55ff9018ce5448e7de1f5976132ee23a32e91226578e660af962a66d99a63ea9aca707a89a66a512357f912257e595f658ab166575c1f098a5da1fa4cbb1108cb95fbd7ee5d88fa25d957ef3ea97ed652d70e5c48f125c54f273c99c65613ca522958956414546f3ea954d47ecb2247e50c359890c25bc47370988b9a39787368e64ae73ea91b9139d7665ae966a5be8ae642f919a9808cb21394eef)) (q (ReplayFast.packedGroup 6 0x2ddc02e98d41af00b81ad2dcc02eaa040a700b80a52b9c02e4914ae300b91c128cc02e91b49c700b95f126dc02e418497700b929d254c02e320494300ba125242c02e24241db00b81d9106c02e106487b00b89c521cc02e3a0485f00b8ba9215c02e333484b00ba4c91fac02e40b474300ba21d0b8c02e0b8473700b8cd11c6c02e358471700ba3f518bc02e386462700ba35916cc02e39f456700ba221139c02e88943ef00ba1f10d9c02e305405300b80510c3d23645f426bab69111006e7de00641e30d59dc1006e40600685f2078826a17da32e48ca3560c382620d99c3a4648bca20283ed10dddda6168c9ea6843ef1ea932a0e79ea2852a6d20c29ed67174367901801a17c81e21ea826a17d91923398a86202932a0e7a1b614a850e0d9439f06690350d9df5a824a27e0cbcd1e619430f901801a07885ce8d5830e589963e5878b6e46496350c3c80a09a41e39018a7a2f0801a17ca32e078426b0c3a23a09a801a17d85f2173a32e232a2fa464a5e69f78afa33994a63e688ee07887aa0d9832e349950e3528dc685ea14a870916e215885e2128686713839e41a90e2203925a70b96f10d9d6a65aa96b10cbcd4a85ea1b6217884a34a97128c19665078e9e6078909e14e430f88e826a00685f617c85ce8cb92328d5952259b8b26352a2fa464a5e69f78af62be968a4b688ee5a38dfa99387324dc870a59d42c71d686fd09ae40600685f65a4974232da35655380ea8be91922a18af25d98ce61d6a13a7098a660819751096d672200968d066ccb267e401b8cb9232006819a20282c62408fe24dda35609698b66629a061cb932e1c587da32e425b0b189023f8937623ca356096826a564838a5e187161f6986d0b1c8f22408fe28d583ed09ac8f22408fe28d5826a220886a0d9426b2c885de2408fe23e693768d58ae25fb8716a26832e1ea93261d6a0c5066c01a23c88122408fe23e693768cb92328d5819a0b1826a552968e5d8976a2c98cb21d691d23b3886e21a886613942c7a48950e0b1830e31883e29ee8022aa891ed0c3da7e3ad42c79b58adaaa892e109ae3568cb92324dd89023f888f2204801a0668f9a0b1826a095a6d2439968a1778d2a0c3809a0f88bde3168c4e4c284369ca84390c3e32e8d58c9e0209ac509ac6b218382690b1d54e5a497661778dfa1d6a0c909ac81209a9522657954509ac81234a82665a287de5c3886e21990c21ca96f1066c2a639199a63a18b967a28d2a48a968a5b595461d08269006c8f220489023f88f9a4dda32e48ca35600682a6391830e6698e862e59e8a34a819a48a970e44896d5066c8128cb92328d5886e21a886606682c6549430f3e687fe20285aa572994e654886e219871a1cd401b23c89023f8a356006830e0fbc87a219880a0d9c32e1f687e90cbc7da57e430f00689023f8937623ca3560c3880a681998a58f87324cd8716a26899622099b64ca85d21359af90c3e32e48c801a2e688f220489023f88f9a4dd8a8e8d5880a0968b220c389960cb836621a838a5e843672c89ae639d838a47797d50cbc9963978ba6204a35657895b2559886a0cbaa1657ea4463bc91de4798b762ba9066276894252f8a325898a7a16c430f8cb92328d588f24dd89023e68fe2006880a0968b223978ba62048a8e1f6a5ae47791e6419830e57895fa21b9566a8594be2ba8196067894288c96250c3c812397a5ae47787da2c882620e28e76656886e5f1425b58d87da0e299b221b9819006c8f220489023f88f9a4dda32e48ca3560fb801a096830e552954634a82650c3c9962048b2698182c65d896b65bd886a0c38ecea5242c72048d2a09996b221a87de6b442672e58951096c5328d5a32e48c88f24dd89023e68fe20fb801a20485d2352825a1c5a89a15987aa80684d66b49531096c8f220489023f88f9a4dda32e48ca356066954a5d896f62c9a6062b9830e477419b35285d22e9a32e48c8a8e8d58b963b98d2a3d991da47891e6688917a3cba7f670c8dfa32996f226d954639a8b2644e894225da5ee5ce401b196881255392a65da92a25d996fa2c98b9634a925237ea6021cc82be09682662d7830e46687de41791ca42f97163cb86d621b886a2dc8eea189966a5ae836642e82c606680190fbc9023f888f221983ee5da87de5c543ef23ca72a8cb92322408fe2204a3560fb95265ad8f125ac43ef23c88669caa32e48c89023f888121748d4a15983ee48e9949159e5269f0a6a2840852e75643ef35285d223c88668cb92322408fe2204a3560fba01a13595325c4ab525c343ef00b88f22408fe29caa32e21ca35630a81e21ea8e3e78b83ca0fb82561ac862e4278dc206291ed0fbc8f220489023e68fe22198ece3528f6647890a68cb92320fb9712439970d0fbcd4a17488f220484d61599e660fb869aa4fa2f96bee0c69a8a00139dc2be0c3d04e39d91421cc830d6bbc69a1e95a7f1afa9a2a4892ce4b8403b83d803a8304bef2fbaa3164bdba67ad84627b6591b) (ReplayFast.packedGroup 6 0x2f08bb61858b463399846348a68a6b74d5f384a9e62788d5ea4a55e3342aaa1508c3da0f7802650855bb56e850e1409f3956edede14aa06156cc1668ea55a701f808e0c555a38968022971559f9499e79566d91e112992547dd1f646c546b4c096d92f1e81637c8eb52ced46a2cea3565664b3b51a874262e801a8bc8bc65e347431fc93ee1fc8742592a356a8047431fc959e1fc95a254a87425af9a422cea5e68bfa23a3e695a52cec7f234e8d465b782762ce8605569d6d64e796c9568c7f28d593ed1d0c8ca46387c21d0559f5b3a89a6904c130b68b7518bcc1218b4ae30388ae1564d56642e42c72e582c500bc3ba00b49a719689a555bc82e5cb459b22785994bbc4427444b2b3ea8b29491c46660e510f1ff92ed394de5619a492f3ea892d225ca6639446ff2e586fd04bc12e2254def37b92450edc3b644352674998119559dd360464f178d78119190c88e27b85661eb8f161908365547c3be37983652b9c9262b954fb3e89869100c1721004b6b3ea8b69049cb4604950fb2a890f9520c7163d2543753e94360679481453e5ce89b50e72d382ce42288124394c3b66e87f25cc471f679871e4538c39542c00213f850e6bd54bf0399709453d14e58351db476a27552dc7f220287fe650545f67087f25ce53735cf87f267153371439b854cbc0de01453271a6a9594c3e1e289e530b1a586760a98246994475339182a61fc80e654287513fbcfee9ada68a28952cb71b81194aee80289d8be29fc52a725f898a6fb85026ec52a37eca1469c2a1314a7dc2a1439be5496de6e9aaa04d494d2527b6852a8115253140850e7ca52471e897cd3c9c88e8b34e5b3969a961479aa1396c51614a9af52a9caa63c99c712a9cf223ca9c691d4c6167a586962a996c518bc62e396474f1d4874e551523b2bca9e120bc7f220b99e25ae523752d951d20bc8ca20b88325fc50e78fe90e5479c7f29d851db18a9385462d18a83a446b9c391da112846a1249ebd476c44a9c39bae1199ba1185c6164b251d7475851e14a9ba9475dc161459bbd462c52a7c0516363697fd446d40e50294120998fa5443c15e0338051431c7ea1ed4dcb38986bd2d6d67a1d087da1f096c51cfce7a2d6473b1fc873e1ce9545185c65a63f861536bc98625f9c2111bc46e704448f11c848e1209ef529acc7e29a8d71364c5c21b885bd354caa2014448f1238471350c5b2a364d23810a1461449d712e1cd220d94b638e98a2128ed132510499b45a97a91d0d6c21fc992908ec23a26641a7078938e078a50e97981e23df8a3a06986a618f81b20ec8e6e1d0a61e02891ee083930d28ec1e23df814522ddc4a45846a734584f1078c1e2979463f316909d107e2e29b28d410baca262868c5a2798d35078c01a3e69b1a0ba801e008809a02480a2021a2e28cba23a4288a868d58dae6b18b8646282263498f3e17389da06581be1ea85fa0f284ae10787f21ff9bc25d581e1107c63e1a98a6610746a75d0973654e96ca2d8973918fd7465d2953e1a996cd107ca3a443916e3728dce35442eb6c6a23a36482e90dbca320dd42eb8cb83b22a18bb68d587422bb8af22bea29e36b8c5a3cf8f360f8841e4b7918aa19836e041911a0ba88b5107cc5a0f8a5c62bea29e2bd83b21d08b8a0dd81b206f8052347863e0fb90c64af931a10788b5431d5a291788b536bca862ed8afa0ec8a26285a62e3d38b8a41f8ada1a7837643181b24d54d938cb8dd5263c98e5868dae36451d389f83e298ba8e5472c2da08b8232a1880be4d5516345896fe1f79729470c282945518b9a0917f0ec80524d5917d2e1cb86024917f0288a19458c7f6457c7c25c443970e5a9e144ee8ce1725123219a2cd430cb822e381622f4a3aa0c5482b20aa44d250d96e06487ea05987b1011c9420118e19403c2ce403831e52b8282072a30201450bb3058ed542ac00213f85026a550a7084a3a92b2caca19a506b1479dbd419d5f61f79635060c52615f851a6a581823ad91b22408f3666b9d5ea3350634189d3e13f9d15418c51a1429ffd40bd02e14684fe6d7505f700850a6e0502f40b9b6140de436339502f1429bdd3d9d9de5174e7f3d98e7e83d4f6713f851e8234f2f3cb851a1479da27748aaa7294f133c490153cbdbd614b92b93c4deb272592b93bac03a143a01e8008ea28044ae378c84621249fcd267cada318a7ae0c5457f0ec8fe28ca91922f0ab0a23e89022bb8af22bd8afa2678eea220886a163857e3288f123d48f4a3bf8ae13c4eb0a0ec8c5a0f8871600880263d1834a2f58ae13bae7de17f4ecf1bea28e1a690a93a0e176143a05d39fc50e8044e77219a2ceaae91d539bc18e1d04647093879ea2d864500bc02e56941cf00b81cd386c02e74b48ab00b88a9171c02e1714dc300b9161358c02e6604cdf00b915d334c02e6244ccf00b956d32ec02e56e412700b8125320c02e56744b300b84b10a2c02e0a24c2b00b9189305c02e39b4bab00b8cdd075c02e0754a2f00b8a2d))) (q (q (ReplayFast.packedGroup 6 0x4e1990e288465319486c217a85f250880aa1a68b867878b4e484e4069514b8719485ea17c8fe60a187324ec465317a843a17c88ee55c863317a85f251183d65de83da0f780262f986524638edd0f5c43a23b85ea0ec85f23b386320f58dc23b743d70ec85ea17c83d63b7a71e8b082e61649eae2e28b8e4848b8555cc6fa51150735de907255c9ad661456237d2852a868561ba9b8b914cbcb062bf8aa24cb52e72bc8afa0374dd384f852a7c8446b374857615e85ea1738fe23f58fe611a92e62eba406a7885ea1738fe23f58fe6579d5d2575c80a4b655d362598a262b8b6e62d52e7296a40633992e614a8d2a0e79f494b9cce6556a1a111acfe63f8843a17a846a57f98ce14a8d2a901819a7d2446b10e85ea3748fe657f846a15e92e6480934d4b9cca611a95d248092e5574c46611f9eca3619ecd374d5823f58bae3f98fe217a85ce901a9e23398dd1160de0e14a8581561d252112900664b84621439ec9560d582143852a7b8558382085027d350076e9850e6ef458377b9e0d10ec582161856e17a85ce3f88fd63f9a406a798ce610e8dd35569915128dc5a78fa1460d8830a4eb443b17c85ea1608fe23f58fe6128a4061cba27e4498586a79856e173843a339955a555443b17a85f24988dd265b8bde10e472f0c5872e5de899e2f7869a401556b76d850a82044a315b85ea17ca406128a8fa021935d515c192058a1e24accf364e851f7316809a0f84583160a40647da88270e51f717a85f21cbcb4e47d83e68cc9abe8a44583160858615b85ea17c88ee1738fd63f88fe670ea7aa901a9e647d955a33e94564ac8e521cb99de6fd9bba142a6ca6dd4e532cda2523948a0e24354570a1946655a830a7178d46515556b5618b6e560555b0e7880a52992d9555d55674a852e8235557143850a76f4dd317a857e89f856e17ca8f6024a7ba9ad8be22f98e763c690de06492328daa1e2000850e09f4cfb810850a1409d729b29f251cbcd263e68e961d6872e33ea71e3f8a406a7997d2a45a9d2374916e71395d255a95562db9559574de4257495d658f8dfa58c55d72dba4c253b55d35898dfa5884cfb33e95e694495d62dba406574490f243850a586566f7b6852674656671429d79592c01a3f58901303e09e1409f65100c172347836a1008c0d58dda5e1499aa157eca96348546b51aa7c257e561f71f850271d561b1409cd157ed9163a98da157ccd1e4b08d21572db7a1189d013a6ce9a7719d723a79dc93a6dace3a698bd4e5d39614b850aa32550774684fe750549313f9d5151acf8e4d38ea64b9d2e675d85267ca53974e59d1a1439d754e5d3961439dbe3a99dd54e5dd2a3a99d393fbdd1a1409cc1348cd1ea8ba29a13a44a706085f65f4a65e5f9a406129949252594e632b9dc61499f5d129cd2212987539018e55129c182348875217d84a612b84b6110a4069528fee41ecd2a5264fef3fb83564fb4fef2329b7a7359d767409dd20c2950641e90d21d787721b38e9e76488ee3e34e5770ea9a9348d1921d442c71d096c5060c2c639581811d4c7423fb418357f8181185d0a257c8ce5060c2c606090721d490a257e95f2611814a0878bc21859f261499d711d4c2c606090721d4935e4d38d2218285fa087857a3a292b73668daa489df661499dcd348c18241c935e0b18d223f9922623e8ebf15c85fd1d4c2c606090725f4a406395984699797e61d492323af944147dc14a030a1e6a1e84393afd7d299798aa14983567d79e8a5b6492324880191d4c60a8d58751395cb4a464a2fa18242c7060907246c8eb634287420b2a6f60b1937634842c70b198410b2e2de42895fd0b1ccb65c841830b182ca0608e563ad8d0a8b7a4069bd98462d293768be87425234e57570a5a68e9a6be5ee8f2e1d0847b48c9939060c2c6060a68a9afa20639541830b2874211e8ebe0d581825b14ebf6d59cc272e830a1778ebd11ec5161499b62750847a0c28ebf610a88255c42cb0b290a20b1874247d92b615d85723afa62a918860a64f97aa4e599454adc5fa17fa8fe00651f747d85fa3f892b547dc5729188b590b2c2ca47d95ca586946aa3f801a4fb561b202838a5ed949a8bc8019572d5ca2029529510d852202967147dc2c618285fa15d8a8608942cb57e87420b28fef52d96c50b2c2c68d585fe15c88fa3f982ca348e40661142cb0b1a35617f856e2d383260b482ca5de8316348991a5104d238d585fe15c88fa3f9a2ea15b831609595fa5de8b4e3429c3a2f2a48a9c38bb6281814e61242c747d82c63fb9abe0c5977a4d795fa5f49c3a9018a86876a3b21829cbe3f98bca23b98469b187a6348983d57ee8828d5860957ce23a2d1a32a182490f2439d293fbc2c647da4062a1860a4648ce66118fee9a297ba7a7ab4a54a4fef90191f60b18a8618291926118ce65108d234d798aa149850a7b942c7894a9d63488fee2ef8bb64d78b4a34987523f5801a52794423e993ba52682c652547531d087525b14d23a7590a2) (ReplayFast.packedGroup 6 0x4249d22434902628180fa118400f0c282ca125844223b80f60b2849611088ee3f8800d03dc8ca7419d9602c92461b38542423a70a4349da61d7865a8e9400f0028cee5f4830a11a9cf21df854e0039cf62818d9a73e400f261a97201990f243fa28a40a84da00380f511ac30a232854a452a70a4239092434902603e84622819d861b3875e1db865a1a086863a5a95a9979ca9118c8ca7679d8a8e986ce196875d114c93e60d82a110ec2420a84433847830a70d441b2f9a8710c7c69a10c42cb01185fe096cfd600640bf0118d1e0ec88ee3f88fd6248a40696985fe643813a0348a2212a8e120f3893e1ea95fa106903a02f804623b870220281ee3bb413b34795a22d840c72cf959102fe1ee39c8a31011c04629885f223b80be04e80c63f894fe299a40653b413b07797820e08b8a92040c73c780be0118a6210e85ea17c88ee3e68fd63f9a25234a92324b28b7203182864f993b2ac5946502fcfe20118a6217c80be34aa40653b8bb62998af253f936a164a23102fc0be3f98fd63f88046298843a17a85f223b8f9a031825a04ea9d64f6425b3f98fe217c8f9a23b85ea10e80462988fd603195125468e5e8948fa62c88cb21738eba46a917a3718d3a351a9e653f40c78948fa6031825a1bf880a504425b2ed8b462d38ce667792ee0529c25031c0c62ed8b4e8a39c1e4f540c78948fa62e58cb22c88dfa1d6aa4ea7593dd02fc046298a2523f98fd63f885ea17c82865189466505900aa6f8fa634a8b9648a82561bf885a0c09446a1e93b1011c31e03180be011843a17a85f223b85ce3f88fd63f98bae0f5a406a78814a28182ca969825a3b7955a9c342cb052a9e20b2955a6fd850a6dd42cb0b299de32c890e33e8e5247d8746118830a5439fc67989fe2ad2903d0c7c0be17a85f20c79b1e056431f17a8046031843a17c85ce3f88fd63f983d69018ae235782cb4f9880a574425b15da62a5f240c790185f217a843a01180be9b28a0e65ba41e031808e09691324f98fe689482aa3f887fe510425b17a8ce68b58fde70e40c717c80462808a0e9509a0201185f2950843a23b89ae172807a0648a0e02f85ea65ba41e9b282ca2118696901a2da28e40bf011843a17a85f223b80be03195a626b81929508a0e17289ea284807aac0825a0b290da0c5867261c8b562708b0e0c742cb01e86de1af82ca2c18b022a78b7e25099a10b2ccfe5158bd22f78f6e35c425b27aa20e294867265840c717a804602f843a17c85ce096857a15d8d0a1148fe23f58fe62d382ca9018d36922aac224d95e6342a48a70e97d29c398aa19c80c614984f69e09a9e45991a28dc8e91114e40617a8fe23f98b4e0e7a9e2114880a52944533f88fe617a839e3f585ce575425b01188ee0968fe22fb8b71096c5ea01180be096890e17a83d73f88fe670e8bc9096c5ea01180be10e85ce0968fe23f58fe62d38286a78a40632b95da33a989a53e988d096c25a149850a59b84667ad425b3fb845263c40cb53b880a4ff40c71af869606040bf61691f60c5404710e85ea23b846a0eca27e0f580be2678ece0119e1e0f88bde2f88be603180ca02f846a09683d603185ea2679e1e0f88c4e0ec804610e88ee3b3857e17c857a15d84a218c852e19484663619d05194cd8675e463314b9d7273f9d8e7719c8a1b38f2a0d897c5128c4a218ca1768519fda78f83561b3836259346330d58652119a11e18c9e25194dfba77e86330d893e1128ddbe75d846674040cb10e85f223b8fd63f98b4e3a48bb62888a6e2de89ea35c80ca17240c711a85ea0f580be2679e1e0f88be22f7a27e10e88ee17c990e064a542031413b1d6951102fc5ea11a857e89f83b217c80be34a813a1c084a23869eae026808617c9e9e4f644a323b87028e3837d04ec5ea89f843a17c88ee024a7ba64381929508bde2f880c717289ea3f591c635c40bf17c85ea10e846a09683d615f83b223b85ce02f813a024a80e9508dc263380c63f58fe62eba406a78955902fc5ea17ca5fe02f413b04e83564ea9b9e1a686fa4fc872a116413b5729d75031c4a285d40bf11a825a0f585ea89f843a17c88ee021a7ae9ec814a04e80be02e80c62f78be22f98c6263389ba3f58fe64498a7648ca6d235c827e1728b1613d8e763a443d717a97ba9ada6be5de857e89f8fe644981821ff92322008e85096c5ea11a857e0f597ba41c87fe09643d719485ea15fa27e0ec843a17c88ee4848fd63f991262e18ede386802202180920f586fa1aca4aaa4884f67a7a6ce565884255d43d70ec85ea17c92123b78e1a024808600888ee987a27e449923210e857e1948fd62e1869e0f58632496865630084f67a7a6ce56588432109579496e426ac685927ab925a7a796664c195952e1c69a1be8b86511521317a899e78785f210e88ee3b39446194857e2d38b861a692112e1c45a34a9461194c5ea2e1977a19485ea15fa27e17c88ee3e6899e63d86b209592323f58fe60a194225188d2aa47542389f87a6)) (q (ReplayFast.packedGroup 6 0x348806a48988ee3f88fd62eb80b698a870238480a902dd35e0ee85fe2dc94ae4b18e12723807634a922602ac80a60340774ab943901ac0463f58e121ea405f02d8461016c00e011935e3478a1d003c0be0b284aa003805e4a788ee02f82ca003805a12a8496017806a31d844223280766fe9bea14b86ce6d780aa03b83fe42390d21d787627a78ea22b69bfd03bc0be0b284aa23b800e017849601a80766fe9bea14b9b5e02485566e6933502ac65a1a1907e6ff407701684aa125844201a8c76232850e1429c366de86ce150877e02483fe42390ea21883626e69b8d01adbda1439bc5017c8ee02f82ca003805a12584aa12b85f61108046017850e142806a01d9fba740830a02a92967f240ab0c288ca8e98a0a1969fd203e902243487721d78ea21b19fee1a79fa501dc50a14380b202a80ee15080769c2865a1a19da241fa19903bc43201ea15d02ac0b28e9865a01d843202a80fa9b38a0a85a40ab31d88ca40690223fd90d210187721b086ca3a8a11602aa18101dc8ca01d406b142850e7eca11e75d85421df914a4a890928e98a0a409a13e03e94726bb9e9d017c00e02f88ee0b2805a125805e8119f7e14b9d1a01a8daa80f406b80d8a0a80ea70a11785568128a46780405f00380be23b82ca01684420c2806a02c805e9b3a06236aa05a282a05601ec986a5c8066abd406b00380be0c288ee0b2805a12584427e3852e73992967e08a0a36a9f85017c8ca31d80b21b3a76a118908619686821a190f68e9a97279c8ada81d405b12584aa12b84422328e82004805a7e2a042555809201a805e1559b9a782406b196868641fa095016c8ca14395568519fda150805e196868641fa1b9004dc5a1439bf5003c2ca12a84ae17d80be316800e0049bf6689850a03d9b75004c01200382ca12b85f611080be01188ee01a850a01680b2232a05e81083560c286ce03b901a4088ff638390d2198839a1d79e0a0d7865aa37a5c501ac00e31682ca12b85f602f806a00080f674a406b004800e0b284ae11088ee232806aa56a6327289d72763868201dc542017406b0038c5a0b284ae17d88ee0f2806a7639b22515406b0b283ca19680120038c5a12b85f611088ca150805e75c9b0e515405f02c830a1b3875e03c83f9004c00e31682ca12584ae17d80be7e29ab614280f673f400f31682ca12584aa17d80be00380126839bc614280f66d64013017800e31682ca12a85f611080be23b80760009bea00480f66d740131b388ca0d5807a19680122b6869a6ff9be23a8877a40ca719004c6ce41b9b92118875e01a8012946407ba56831641b9b921a0952901dc50a017800e0b284aa11088ee01d8c76232a3a6284865a6da86ce15083fe42390d21d787623908ea20554077017800e31682ca12a85f611083c201188ee01d807a6ed897e6db9a1e03d407b31d88ca2839b6a1b3877e15083fe42390d243a88620d783626d3a8de971865a32b876101dcc76017800e0b284aa11088ee01e8a0e6da86ce15083fe421909643d90ee6db8c222478cbe01d8ea26d481572b69b7d01ec05e0038c5a0b2849612a84ae17d804623b89ca01e9b6a68680f501ec6ce15098ca8a38bb5017c00e31682ca12a85f602f9be6685850a03d9b65003c2ca11080be23b800e01e805e1428356055a03a261a9729cd9905055e03602c8c762328a068e9a03e196898aa958c26406901e1178ff6438a04a101863e20e8f1e203405f01e800e0b284aa12b85f602f804623b805e0038c5a0b285f602f800274680f70249455017c0f6759877e150a70a75a8a068e99d6e01794726bb9c9d03dca0e28489ca03d81532628dae84a40f70248c5a51e85426c0945501ec00e31682ca12585f602fa6ae7df9ab20f2850a5159ced003c2ca12585f611080be01180f600383c60c2929601688ca0d5850a7e08a068e989fa7e1865a03e898a40790220558ffa38390d277d81860e68772054835e3a8895a01e9f910f1c2ca110830a03d800e4a5805a02f88ee2328c7602c80ee40690223fd90d249184061b283c68e999863a58ea2142a06a80a8f3e5a543c7142a05503dc30a0b2844223b88ca2838a1298c865a03d80b2118846a1dc8e963a883c511ad0ce43590f6409a97203ea159118c6ce52192450f1ca120b2844223b83c601e929685843c728388ee0f1a172366a1850f1c09231682ca17d83c503de6321968a120248a0e0c28c5a0b2849617d844223280f611a87723a58ea211883c70f1945511ad0ce43590f6409a97203e9fc1118dff63669fd503dca0e28080920118cfe18f8fce1ea8d762559b9a294400f0c282ca125844202f804623b88ca0038cfe18f807a3f38d7631b80f674286863a8877243390d643d9026a5c80fa73d8a0673e40f70c288ca03d9d9a74786863a8877243290d63fd902689380fa721aad276240f702c88ca1b39246421908e43d90d2a5c875e1db865a3a8a3a676a400f0c282ca125844202f88ee0039d1e74c9ce6156914a9c2908e) (ReplayFast.packedGroup 6 0x12584ae2bf8b0203fa6a6328427f2c08b06a56869a47d84961c184ae2b68b822df8afe9f687b69cf80fe328a5a62308f4505fc17e4cb42732a5a4063758b7a28882720ec8092143800233c816609fa82a4cb81fe643427f0598cf202483b22f8a296429932d01cca969018dd601c427309c8a969018dd62a79b120ab827e3188f621a78e4a41f9a862df8f4a1a08fde0e682c50abca962a8809a1a682ad09ccb7a2a5a4063758a2209c80920ec8b822df8aa22bf8b061ed85aa33c81662f88052a0a9b9a037427317c800217d8ada1438b022bba80e3b58b7e3d385f20008a966bf82726d0878266c87f63c897ae0039b4517dc5f2000a80e2a5a40637585f6a2f850e6ca9b126a19afe6cb9a2a26183061e095ed17de97e1aca69517cc0920ec8cf2059a8029b88be2a0a932d16acb822df87b61eb857296645570f49a5e1479a450f4c51a14b9af50e6da5e0d69a850d3cb822df8a9e2a887b21ed889219343030c08001005cb022c187066999a4e6929a3e0059a590c0c50a13f9a4502bd23258287f255040630f983d202480a202683ca15585aa0189a8a68b9a660bf834e0e693a9018ca9648c80ae0188aaa0c0868a695834e54a40af2c08aee68d9a82682830a146929201185f612b9a8e3b280ae4f545ab2a58a9e2c08aeea818e4a3f78eda12b8901155c3ca02680920f985566859a4e6a0834e0bf82c61f99535156c4ae3b645570f2809a0f985560c0830a682455715388de1ff9535153c74256f454b2bb9241150d1fe24385421638d960f0454324381ee1418ea650d853f587850a14f45073fb850a59b44631409a390ebc5067b7852611843ab142866d0e9c3a60ea83ae7de453f1499de5141c50a11841af06b9ea5136c51a142a001128c4a274c44a75249d29128c4fe756448b13f9d323679d2911ac1ae75144637478502731445f691851668e443715e905110cce9a149848a10c9f763a99f5d10ccea23a79f61101c5267c0440301199cea5eaa910ffc51673243fb46ca67a028809a0f5cf1248c43c709382421ac43c3493850a1409cd90e6c5f6592436b6ab954d0b8dbba1409bf50b2c2e20b282fe4db9ba90b8c516140a4090b2de5213f9e4d0acc2b241b84fe79f830a6e542b341b82fe0c084fe701427b1b8843e21a8655031cbf22f780c5091c51e3ba41af14684fe74741871249285032c25a01191b203281223cf8a129228d0242a8bd23f9a88654340f336f8d9a03c8ead055d3a23cda271048c0ca011825a3f88fe670e80ce9bf80f7901a9a9033c0ce01191b2283a9d6329a4065e640f31409f0d033c04646c8a0ea758a12a128fe60f5a6fe65b90de033a36a90786be2729845033c65a19da2621a540cb4b880470968045016c09e06b4047016800e0118fe23f58fe603380ca1ff86de43788d603c812203d805e2d38b368daa9a203e40f723580f61604123059a59a26ba4ba2f88096a21a86e03ec80a52640f7202807503cc00e23b82e298aa71e023a8b616a40cf033a406036ca6ea79a2525bb40cf70e827aa7940cb23b8046003805a3f88fd63f980ca901979e0338096023a886036940e34a9b9e4ea40db0aa950e4c293ed033c0ca901979e603996e43787aa17f819226b816205a940e34a8c0e5f49c3a0178a0e2848e562bb8b364b79172131950e0a88f1a10fa95e50640cb1ea85fe5698b4e52b8c1aa7d805e032aace0ac82d66afa87a184a8ae12d86fa091805205995ba16099160d89811032cc1aa7d8eed017ca0e2ed405b003804623b85fe0168fe23f58fe69018bee70e80ca2d38b72a78837a07b80f23bb805a3f880da342a48a01185fe0328b4e52b9c3a3e688ee0038fd63f9a406a78837a03c843e2fb8b7207b8bb629882f239584421ff80f6033805e0d59a59017c8ca017880a4ca405f6ae9b1669c805e6c940f71ab8b3a527933e22f40db0328b4e0168fe270ea406a7897d23f98fd623b804600385fe0de80f23a48d1252b8bee395843e131812201489622dc81ee243a3a20368b820d187fe16a8b1644b904503ccbee2d394ae2dca9e207b8e5670e82d66afa87aa2b81221be870a0918b0201480ce243a3a20d180da03bc80a53040db07b980e60498167249df21419e11033cd0a37b8c79032c05a9018fe23f98e5600388ee03380ca0368d0a922a95e4c284a5036c90e1e99122998930a25c9495032c046003805a3f88fe69018e56949890e0328cae502880a54440d73528d4e54040cf0168fe270e97d23f98fd63a4a406395804617f800e23b80ce1318e02676950e89684364c280d604f802619387a616a93ed035c03619387a64c09499033dc3a5f48e922fb843e03680d60078036033a2360a882e254386be22240b7a6084c502acf9694eaa2d01adf3a1499d91016c05a2eb8fd63f8800e01a804623b80b623b8046003935e02f8fe2901870234a80a902fcd1e14f8e7288a836902acfe6003935e01185fe23b963634880aa8a58d1a630840102ac046003805a4d79636)))) (q (q (q (ReplayFast.packedGroup 6 0x422aade416a9d620494760658a6217591ba51391e2a8f9116532a9e222594cd077c7624fe83963e9876e3f694d615a86fa077476f3c0a3b23d1807237d876e42894d51d8c56a53793fa0e58fa65368806523876253594d21e093fa0e58fa615a94de53687621f494d51d8d0e6ac5807115ac3963e993fa8b494d615a94da0728dfa89780728dea2124678b9e3e68b5e755456b8b494d63f2a3b21de43970e587d653743970e5880246394b10e5c05e3d593fa528880e52ca3de0e591de15a91421d8884285f8071203cf56203856a211ab26a7f48479a187d23fa48430178f5637d8e2e5358fea2d7a3b201c480f4fe87fe52348033d593fa0e587628e180711f5d4261f547630bc87611f5d3fa52c81caa948e360e547d32d280721be94da5378ee6a78a40653394ca2cb94a246391611e0ca8e52893fa1be94da201948e5378ee64818b4ea78a406a7594ce5328a623518f5e2518b1e47791e2953a3ea445942a9148dfe06580e2880a3c64038cb651347631be876242881de535477b3e980723f2aa5237d876e528a412458476f46ba212467a86a32ba436648456b38d85691d8d4da1f893f9072c1ca4fe456b56394d6a7093fa01797e688194b20e5829607743971f4948d077d3fa01c916215a94de07783966c1456b3f2aa52904a68690d8df65288fa65328e660988b9a2ad41df45880723bca4065328762533a9e229b89e22bc8a5206581de15a94751d8ce5e2e98b32299894635191128d391422d982fb8c782fa2ba4397398833e4638f0253794a29018396532933a53341f33b081f11d7cfcaa424747021955d03ac0ea53c472b303850e14a9eed1c7c84e9e497bd1c3cf4a1c2cf02a9b4707401852a1409bf903ad46603a80711c0c71e14146ff14a9cd91bec05e53746c739e89311b0c09289e9b9a7a3468b0ee84e235046877b0852a7f4468398385724c646773a6850a31c466f854852e7604667202967d01ac06a14b852a731466389d9c45194c092474464f89f8a2516adaa66a68f5a6aa44936a6870e20f446711984926e84543150852e1439d19150e0461429d75135d15a43da971117c26e2ef921a35b8bbe09b8a868ec91610b0cda60b0426f8cf826d0f9caf61f1426f979826e8ba439b2a9839e004426f8b4845e2f8839a0f9888621f826e36892522f9a4ce135946a3a7a4363d08c467da89a69b99079135c26e22183e61178be20e6a2f28b48bbe29b81ee50d858109bc90221f88860f9845e2f8839a933a2d2150a85617f8c4e31893960f384aa3ff949609b9e9e19995ae13595f5150e3b21178c62a9489029a1887e2f9a4ce150454b78f850e7824543003a2d289e90de195a1e212c82dd0e6e4ce0e6937a13b43e71178c5a314893634ca3b2933a2f28b483e64378a0215289128da8b92a6882dd0f9c45e3108c5a3148be69338432269a2d240083e5117c45e00a804a0468f16150a3b216a8bee9ae82a116ac3b20ee86de4d745438d5a32e499445f933a2f28b4845ea94a9428d2a882a3ba52690da7de3d089022f08a6e2838542a0a8ada16a807217dce423939b6516ac50a41b807114edc8213f9c7d117c45e24044b39b5a37d117c4b2117853a16a9262a038cde2ee453b17d853918cc6328748ea286f46333a98e9e86e453b8b4a4361179996003a3b20e684b28bc8f8a221a686979853a1fe8e3e6b8930e4e545f73e0a2e916ae4363e1a4e29a18dd5117c39a12c845e4d744b334d909e3c28f85117c39a8bca2d28ba88869798bbe29b8a0e07b8da216094363ed80750f9e6e6525439b933a6a63e4888663e43337a790650b0cd9630341cb1fc81c90abd44a4f0427f117851a1499a9509ccd1633f92e1072db061f894d905fc7de4fd409b1f588065bf407301c93da20293a901cc07202693de50193c2a3b93b685b93ae8e293be0b08fce3bd91ea1f393baa948f4a3148e1e34b85b290d8f864f2871a0cc93cd026d3aa1fc93c63f8809a42893d5026ce5e02693c23c0805e2ef8bba90d8f462c693ca37d8cae29b8eaa5b493cd03fc8fa02bc04623c409b1f693a901cda124f1405f0178f5601c90a23ef40730178fb23ea94d5017cf5666a8faa6ce8faa428805e1ff9495017c05e018dd7e254405f3d58faaac193d61f6943ead09789003ca960039232901806201784aa084867289e405f2bb8bb60f980622a58aa2086a36a0188092017800e0f98a9602b89ae7a7406301c805f2bb805e2c08b0601891f6125a95a1a68706026985a0ec8b7e2bb827e03f800205f8c326cdab220ab8f960e64063018800e2a583863e9406301885f61824063018985aa2f8aee0f2a2fa1809162125985a0ec8b7e2a88b0612c81ca09c40636168c5a9a280620fa427303f817d003caee00385aa2e08272616a8be2df8b7a2c185f645883766cd910517dcaee8be400f0038bb917cc0b201e45ab09c809a6168a962a883e60a8439b2e08aa22c18602075883d0abcafe2c08b062bb850a694417f2e08b7a05f40ff) (ReplayFast.packedGroup 6 0x334033011800a47b92e254287d200c907e318869e2b68fe609b825a3f8a27a04f8162a48905687884e66394183057a54206c8051050de7613f9e8500cc032011800a47b92e204fe252282912504dc80a1f788bd032c80a4fa886a05f4033011803223c881248c800a47b92e2024950a3f9826e0968fe208ea27a65b90de950a4068cd816a8788a162988bae04d849e313874a630a98229a8cda16f8bf63c6886e21987920bb86b209580ca17496ad032c04600291ee4b88092950813e032413700280464b891ee096a40689e8fe23f988f204d886e265831e174a6d65e78eea0cc4137011800a47b825a4b8823a89e816a2858bae298a3369018fe209b8fe623c881204d8e7e50b911a0e280ca01c413734a824654440cb446880a544951a53b8b6a53f403348c804600291ee4b880925428f9a15fa7be00c82563f9825a89e996e901a6d60508bd21cb84563b882863ba851e44a946100cc04600291ee4b880920f6a27e9ef8e7e1ac88f29ee8be62f88bde3f9826e096a33689e996e437a5429018d720b6867209e83d633a9e9e0c5845616f8aad002c29604d803201188f20328d0a578a6d63f88fe6543800a26f86ba06040cb3f880ca01191b231683020a5923204d8fe608e950e3c493a20fe84390bcc53a1429dfd0a5c29634282f234da48a24d42f301180320a597a62a58f36461a8ce1e588f10a5c0ca011829646c42df803850a75342978948a0644941370a580ca011813645591b20e982dd0a5c136032803201182f246c827e34297a63f98fe29018e4639597d24bda6f60a58b8e05d8c7a578a92e48c9846381839d0a5c26e0a58b910e9c17610042f3971a95aa8a42df032813600c804646c827e5e98b920b78f365f48297198879a23c41373f8841a032804600c842a0a5950e1aba5a604d87520ea413700c80ca011841a10a828e0a5950e1aba5a631683e218f90160028cee04d8282329848a0bca6264c5902e26184690bcca061144137110865a0bc8046232a7b204d849a0ea8dd60e98c1e11a8cae32a848a1298dda418448b1468489129d316241913e4328772136950511ae35653aa3566f394ed10ad7d210680328df91962d08a062ed43ab0ea84a5106c0464dd431f56990c2950a1c9093e80a3858e2e89541db1ae8119032ca0e2ed8aee09681da03280923169455076c0469fb413f1438d2a01d9dfd033c0ce01188f2219813e1a6841a0c7413f01188f21ba86e6219a87a48c80ce08e8fe6891826e00c80463cb80929f0950a901a3360768bae01c813e7a7423b9018dd5076c7aa3e9898e9ec81da3cb823a37541db9f081237a7807100cc12209380ce00c80920ef8162014804665b81da0d2878e23c41db07681e1048c03203381224c9aa9e2848c5a011923210a815600084fe4a4442b98ca6ca4c983be1daa7d21e885c664343d70f584fe7889e1a2aa9de10f5de067858aaa77740af27e8a06461a40694840333f880ce048804610a869a0f5a27e02b803211a800a5f4a5a6340830242d824e1e3865500cc0ae03383d689f842a1a6804600297d270ea5a6340830242d824e1e3947e195834a1b8803209694ba901a4da5fe42db220947e61582d911ad9123358dd506bc1ae11a43d7033842a485869a04883d510ac0ce048a5c699ea95a8e983d7011a5a60f541232b68de61a78f3ea35a3a62b540cf01180ce048806f46c8eb6342806d100d5e223c4123011812223ca7ea032412301188f201192e20598e5a03392ce1e29c4210a9256346a7c2609a84e191a485033c64a011826e3f880cea758a0e46c827e37b91b61e7a8cd033c1223f8825a3f9864a011930a9018e5606080ce9bf41833f98fe29018e5601188f270ea7ea342840206041231af864a01188f25f9a6d65788121192c0464b892f201192e23ad959ea008c029e8864913ec4fa360a5d508bc23607d822d144c38a55f44d76fb85126db447f30884d504fd1a204f44679c3847e119491f3dda9c9244cf7e9e29fb523edc269d29bad23bc00e4c348d745a9655230e7725dc48bf225826f3f5826d225c01a4fd474b0248c4e0fa473b1ce97261d29535224c7f217696b5222e9d62ed8bbe4588b4a3e6955100bc33e226892600b87b121fd4b644382c5218c18612341d728c81d5135c98631d84d632f485b41f91ed1a3c7f21a345b33148f3e28b85b2abc44932c18491213c9c60b646b742c8801012d0a2200402b0ef802a01286b5211c3c2365890d200c80221087f267ba676017484320088423ec9765210c8025c9480f90da33629ba4ae94a48033f08f9a20048072838bbd200e5e615a47d717885691f4c3b20ee92e11e0dd967638d86764477b58e8a664dc476f462851e1459f4d101c406753476332d99c11bee20a3e28cfe16c456b0778569175c1de458456b45894de15a90a2a7594d62988b4ea78a4065338b6a532456b4fe839720294d9077d3fa07787da52c41df75593fa0e58fa615a86fa1d8876e3f694d653781de2d382ce)) (q (ReplayFast.packedGroup 6 0x504805e2d3840203e9822642838e478911645ea9e290183daa7594026488196298958a2daa1caa7d905a8808ca65028b82326a2a21a498261cf438f1fc85460e39b3a5034403ab787f25048b4ea78a406a7594026488a622da940a42883df05f940d0f6cb4ea78a406a7594024d19921012cada09a91b2342827e2738c523cf8f3a66b926aa338976137804aaa888fd0f5c4060abc5161469ccd09ac26a3ce8ada0ab83a692e43d342a8bd10e9c16605890aa89c42af09a8f3a3cf8ada0e9a7d20ee818a28382ae2a8824289c42af02382ae4e6862608c43a742aa272090a3b20abe2568d1a36909acada00ca48a28390aa2848d0245c8bd2090a3568ab424f2a790aa0ee8d0a0d9419b07f82124b9409b1b4860602640eb8ec826e006819a90d80ea65b93e620287da51882ae018a6ba8bda816ad083a6aa3a60a38792422a38d622bc824e8afa23235aa955093ce5e2e980725148a5e505894609a419b0b0826e90d80ea006819a15fa816a178df20e98faa368419b09ba43603a80e20f4996e437819a093880a34a8fa233994a686f43d309ba43603a8b4a0e98ce63ea8cb286f8d2a066c26e90d80ea2ee8b4a06683a63398faa86f852a1439f62643a099093cbb2282a43609b801a638824e8da86be1aa8e2a0f48eda1b1827a2c48b02a6443d34108ce22fc8c8a561844a0598dee13d92ce16a879e35943a78eca4363d9439f3118cd254787ad0c8c2d246883210ccd63614a852e68e431f0c7a0a614b9d390c7c50a1439dd50b6c9e6573427b11982790a9c48e23e427b9c3827a4d29bad09ec48211d426771aa19e86f9ff218c847d095ca32a18409b02688da5ca424b14a9f5103ec56a1fc97f500ccc52275401b4648032002826e03e8bc290d8a6e0a585ce00696ce5b596de2db96c9006c0fa09282c2002a686a2082a600c826e006825671e424b00282da3d440fb002a68648c803209b801a09e80fa5b696de34a826620480fd00cc00a8ec8032002a68609282a64c2a59e19740331ff87ce002a686092826e046a8720fa83de95f802200980860a5923200c88962ea80fe17a88660c7906e14285f50c7d46e54b95265518fc655342ef211830d0b6c00a9a1824a0468e463928bf652042c300288050a5c00a240413b00f8d1e348a22a0d08b9100cc24a0f783ea008a57e00c82961c3813a578a5710a5c24a0f783ea008a8d63de8e46377aaa22d2855a23d403309283de0fa802295fa3a648c829617aa25a00c84f10a5c8f65788f2d092c00a09b82960928c623168f52313a3a65708be22f7801a8cd8d725398d890a5c24a3188cf5092c24a314800a8ec930a0928c523108d320028bbe283919210c827b653880a5b5424b0028249095c05e527424b0928255096c57203f424b96a91922ee8aee09242572f7825631a825a2828bbd095cbde095825b3e3934e4d78eb609b84363658da648942579a18be22f7826e203919235c8e46a05a80236882c2645424b002a4368ec826e33980fe240803a12d924a49487060c291a5082c7425db41f71ea83c25d587f260340ef132841613383ce1598ae5034d56a14b850e74940cf709898284b40cb199988502edf3e6ed403327980d1005d2c2586400b00c80ca09695b201188f200280463ad80ca005a7ae2f8825a00caaa2901867100ecbe2aa8817605e95f24b08b92221a951005c25a00c80ee643804623c803200585a621a80ca03ba7b200292d6095931202e8136032a7b200280463f98fe200e951102ec04603280ee9ec800a23c803200585a621aa27622188822b685563f98fe2378898e2e481760d2aaa200d824a0a5a55e26a4017011803200282ee005a6fa155804623c80321e687963478b91005c03201188f203280ee00580862ae8ada0bb879621b869e347800a1f480ce05c80baa5d81f6014820a0948b0e29340cf03280ee9ec800a033827a095c51e0b640cf01188f203280ee12680160218aba2b682ee21980321a7800a09592d6033831e74f9cea72686ca0d496990c7c52e7e8a0ae0d586ca5a642ef00c8d1e00280469f084eaa8b85568a642db1469dce3679dbd033c0ce148852e2fe40cf14d8ad1005c03203280ee126804623c801613aaa7a45181760b6a1ca09b95fa23180ce57c82d6a6742db00c84ee300aa2e13a804623c800a0b68f4e3f9826e57e88c603384b10b6c03213a8176a8b8d1e19e8b062e4401701188f200c878a00280ca03b8256126a7b20118fe609695f20f4801500ecea200e8d8684240ef01180320028eb60328166096a3a9032c25a03b800a01180ca3ad82da13388f212e886a2198c8a65b843d0b6c0ee00280460328eb600ca7c216588f10a5cfe2a21a9210a1d38689d40ef3f9803200280460328eb647588f24b3825aa5b95b62188286901a8e1032c25a00c990e011800a00c80ca0a588f1032cfe201188f221a853203b80ca503429715595f109ec032095c25a64342473df87a906cc51e1439e6504fc4fe6fe40cf0968876) (ReplayFast.packedGroup 6 0x180a84a02d8dfe0d3850603d83c207787f215787560da40f71618a6a13140b777695661af900e327402b0bd8f3e046810e00a9dda1ab828e2ed402b04380b60bd80023cf802a2e28336286809e37f97e60a8402b0bd8f3600080b646c8602068a6ea0918fca3cf811a8e4802a10088a60f08d9a243a6e62fd80f500acfca0bd8f3e02d82460468f3642da84a00091b218081a21828d2e0eba43a00a81d20b9861221c41d320587f207741a30cf889a1ec410f0bd8f3e1af811902dc2f63cf811a43783aa1af40033f282f63cd8f3e046800218091b242a83d20e990de89c86ba180834a18a878e1f58f9e7be40030bd8f360008a0e2808ace0bd80023cd8f3e0468b8207640033f282f63cd8f3e34c8d2e04691b2091860a00083be8ee81a20d091622d39ac255986ae014863a10482d2043812602d41a304682f63cd82463f280020efa3ba46c860a0748f3e34c8d2e46da7ce1ec931a9ba858a18d863a0498cce15a91b2182811a14186be079895e4a3a9d21c8875652a400346c800209181d23f282f63cd8f3e34b811a63495661af86ae7198872068802227a8b9205b85ca1b9828e253838e15a428f2d38b364af41a33a391b218281a216286e6079895e03784b693741e7014828e45841a317281a2079400300081d23f287aa46c858e0eb811a0a4871e0eb42933c9856a1fc9a920a49669000cfca07482f634b8d723238c962fd87aa3cd90de0c48b062e090aa000860a163a4421ec865614084910c4c11a0bd8f363cf81db2f486bd074cfca0bd8d2e29ba9e6074860235d91b2112996ea5541d30bd8f363cf8d3234b811a35a8312437923a88cab2207490aa0f4a392076836637a83490c4ca6e27891b2ac89a010bdd2e20e584563f682f60d6875e4b8935e90183121d785690d6c2f61d7845615a8f9a4b8935e084a3561c195520c292510bdc4563e692e24d787f20bd835a086a35688e958248d83925958a66596435b0bd875e901838d0bdc75e4b8935e90182f60c4c18e07f821a8cba2fa0518afa10083760d6a6deacd42f7901875e1fc84564b885ce4ba935e04686021178df638d8f328788bd242983161c1855e0c487560bf82f65048fa697c93fe397896d117cf4e8fba2063be928a9b94457046a90a368a85a20044532d48cc289b444b278a459106dada20688c10efc83e22e83ad046c41a0ef811a00690a28d587fe1ce92523cf930910fe44a2d189d235c43bf006811a0ef87e615a434f46c8a0e4b84247000850a118411b1068f9a00683be428843e1d0994664f8b5a3c0844a046834e2e289e21ec99360918d460f0434f8d584525ea834ea1944530b1838a153411b046818e07f818a0958999112c01a10f82c62d687428d5854e46c92e242a8a02a19979110fc3be006874215a441b106842b0068b59106c01a0ef8f023d290a220088060c343bf09b83be4b891b22838a910efc3be046875e3f290a2a948d2e11785b2180a3561c48505105cfca1f143bf943a36218041db0ef81d9101c4065c9875a54d44071fc874d100c58e1ea43e7659997265a8b6e65e43db4b687f262298766208b6e61e424716382450eae252a75a3690e5c75e036e40629b89e2a79a9e203685928ce438f1fc91621579a7a2d3a9d629899fe2da93fd0c4d53a54f8b6e553423f08f82a226d831242b435b2a199161ca8d9a560426716d9365019c44217a84ae125835a19b8266019852e71aa19e86f85f27fc406776b9dd67729b827438c2e261806602caa85099c26614b830a6e0426771a82660c18ada7aa435b0bc905e81ea0527e58302a5c80b211f90f201e8ff61ccaaf90caddae142a0790c0e09a1429dc90bcc00e31699ae27542d70b582f22609c0213f9c190bce0e213fa0790b5e0f213fa089075c00a3fa41c307081be99c8fd21ea41130eca51640e81121a68ac102ac0aa2d387f217540ab02aa50e22d40ab02aa5e605f40ab02aaaca05fa2d21fc8f9a3f2830102ac1d60b58af62bba6fa57c80a90b5c1d60b5a2d205f87f290a82f23e6830320297b10bcc17e0f9a7f90b5c3ba3c38fca3d1875e31489769f441d7173817e3c389ce0758fca3d1875e97a8c5225d82d610999ad0b5cfca8b485ce4bf8f4236e83a9075c5ce05f851a13f81d60b591b218f8a864e084a10b5c1d605fa5a634285ce8b78a869bd8dbe0f541d752d880a173817e1fc8eb617785d203298ee0f2a892166417f05f87f20e5417f05f8f0e2d3a25e3f28f462ec875e314820a2838fca3d1875e180804a3148bb21fc89ce0758a9e0c094e2631871a6079a6a0d69a31075cfca1d7a6c2075420b22789ee25d41d71fc860260781ee66b82f2174990905fd426458412f04baaca30f833e228a2d23c38a96996922e2e48926347893a07540838b487f250480fa6ba87f2428940e3b988362d3805ea78a406a7594026488a62351894692c9342478990a4458a362d980824fca54e2c78fa6ac987ee08240831fc82d60caa2a239e80829ff817d03ec7f2))) (q (q (ReplayFast.packedGroup 6 0x1940eb00287f201d80ca59580ea54e810e89780f504deae22e0891d043ce963c781d68ec40eb1fc97361d580ea5d08d4647e40eb1fc80ea5ba918e03dc7ca5c040eb002875637e8b221fc8fba39982bea6b87ca466970242f8c3e18386d620896a690a9921032c00a8cb992101dc00a30e404b00280761fc944e00280ca0128f562e980761fca3562a1957e91f86b66208e5e2cc80ea5dda32ea26a23a61f987a61d8a8e251911245082f903ac00a01d87f28d58511032c00a0128f5658540b33f28bb1012e40600280761fc988a00280761fc944e002804a8b48ce601d87f2620a55661d925ea278a8661e8a6602c8f9a3ed93a66218c2a1ef40b300280761fca1ae3f280c9012c00a01d87f2513800a01d87f28d5957e8b498829558ce60129c523eba2b1012c00a1fcaa521d7982e17e804a0d49e8101dc00a497967e01d80ea03d968a02c96923f2945a90d87e61788bda1d0a0fe30a85f903fcf0243140b3002967e02c95228d585e62d38f5603da406a7883d902cc0f65a280ea02c93e503dd0a201d40eb002967e03a968a8b48fb25a440eb0028fc259f40b302ca23a5a040b3002967e1d58e5e8c7914244480b25a140db176a55902ce89a0e48db101dd68e00287f659f406f01f80863ad404f3ada8024b84047002916100fc00a21f403b01b926900cda361499a75006c3560d49a3631e400b248800a006804600ca8823d2a8163bf803a2fa870e2f18df21d9853217a857697f959a4df8edd00ec032011804100cc01a0118032368826e2ee8b4a545403300c80fe10995f100cc25a0a5401b01182c2006a3b200f803a0138d0a00c89d613c86be24da6d5013dc3a09ba436011804e33f82ee464a9a9013dc3a8b78d760bb403b01182c200f803a70e826e90da3b217aa2d6013830e24382ee36d8cfe35c8a6e9ba404f90d9c3a8b5814a342803210d856e0138432629827a62c8f666278f06356403b23f827e46c803a275403f8ec801a0b080469ae8d2e010807623f827e67395e257c803e13794c501dc04601080fe8ca915221a8aee57c406377a852a78d404f65f8d35011c076018804689f857e006912602c8c5a46483e25f4950e0fe85fe002980a03f886a01340b34648076018800a0c7826e011857e545407701180fe3af8295018d90e002a3b200280469ee8c629ef98e29b2857e03aa4360528399011c29600683ce01880fe01182c212584ae003809209b80f600283b2643a54289e81620368bba23b84022bc8af62be8ca21b0856601d40470a5826e018919254580fe0a58062002a68611084ae12a849609b823a00380f657c801a0f2a43602c840204383ce4e8a3b210e8045043c5420c795563a9810d018c01a0f380fe12584ae09b800a0eca32a2f0806229b84024c741232e48f3a4e8411b2c38b12328410f3698d96718a19611f9fe902ce6c229b89e22cda52101dc26e4e8813669b8d0e62980764ca854a7928da6791407b215867e305862d019cf0e1be404712584420118066134850a417832a0c09d0e7609cae02c830601e40f717a8295037c0de04f9c15037c50e1479bdd035c1b2050409f027850e13fa0c102dc166429409f800851e81140631c580623878f45018c7160fb8f49016cea282a40430168042002811aa2089229aea4360b090de5e7a36a048405b010826e4d78042002830e46c811aa2089220188bc229b80fe10085060f082ee40d982a17a84b601680d6265405b07b853e50d80723ea830a1549489010c11a0008e26010a3ae8f99e59010cfda000402b2a88336055401f81f85027d2400300082f62848a02283802a3cd8f3e046a84a2ed92de01083aa0aa400300782f600a8f363cf80020468246243a40601680b600880262a1aa5207da2e2a26a392027834a1ae878e0eb956e20b8c362228cae5df40b70bd80b65f682f600a8f3ea1240b7016a4060bd802a0008d3224fa2e2037405b000a35646c800217b87020468f2646c800217ba406007890e0bd802a3cf8a86a94a8a69ba8cea36683c216383ae106990232c8761007c2f600a8f3e000811a03d801e31fa88ea6a85ee0de8c9271995661af89e2252a6da016a2e1007c0f60bd802a3cf8002046801ea6a8bca6f485ee55980b6037cfca07d401f00795fd02dca8260a8d32063818a08481fe02d932e055401f3218bfe2fd82f603d982a00a8f363cf800234b811a1cd84b671986be0378a120079355037c0f60008c8618685ee94381f5007c01e07f819a037814e08f40f70bd802a3cd8f3e000811a46c90aa0d383a689c9566010935602d8ce6a6a8b7610840b73cf818e5598f360108a122b180b68da82a9010c24201040b721e8282010d0fa1ae402b97980030bd8d32046800200a80b646c830e091860203d88023bd820a30a804246d40f70008bbd02dc00220182f500ac0022ef800290d82f634c834e28386020c3880232e8f42099890e3f08cae4d440030bd8d3234b811a3cf8fca000802a0d38a0e2818bae29b860a) (ReplayFast.packedGroup 6 0x3980021fc96b235380021fc966203d80da065ca6604f40db00080e628a80da065a8aa06987aa237a141069c00a00080aa2288b46666a3221f2974d036c1a606c800a00080e61fc96b21768a2a21087aa5d9a0ee78e8a3e07f916e76e852e036413f901807503dc0021fc8a86502400300280f600280e604f81de63a81c205394d65c9826607a97ea88e8bb61ea80762bb8a6607883560009dba57c8e6d07ac00a5c981e7002835e0e28889077ca9207041d397a8075070c00a07081d25fa81db06c8135074c00a67d960d070c00a1e1413f04f800aa2694d506ce40602a40e700281b2535800a06c975e00281b25c980e64e3977d06cc55e1fc80e606c966288e809906cc7f218740eb9018099039c1a607087f203a800a039999a07087f25d98ef20698802074814e0e49662a29a23a06c96f1074c1c21fc81cf069a89a6cc41c300281a620080e6666972667ba35658381c2053a89a04f41c30028ef20e297eaa29a23a65c81b32cb8075069c00a6c2414f002974a1fc99d1051c00a507413f00297ea5c9838a2228a7a53541370028e09043c44601240e7002810e03987f204d97ea0e2856a2a1888904dc00a1fca42a077410f039800a05f87f290a97ea0e2975d03dca8653540e70029726039966203d810d04ac7e61d0410f002855e5c940f700286225c940eb8d59545039e42a15740ab002807603da2d202680aa5ca972632b8fb603996a203a9536043971e2998d4e077939e5b9aae28cb8a4a99c87fa482980238fa1a9043c00a026a89a07740e7002809a02a927622c8b72002809a02a82ba5c788b203d972a8b497263ed807654d81dea2981be5b983820df939e2c4910902ac00a0268136002a2d203d809a04f99ea01d8cae02a80e65848b4e0b3810e65d8146a26ab2a04a963a63b804a339842e20e8d4e0fc9fde2449fe5051c00a02681dd039c00a02680e62bea2fa07740e7002a2d203d809a04f99ea01d8cae02a8776053a89a8cba29e979a2fa2a1963a1de80e62bd8ba22518a8e4e4997622ba8a6ab8814613e81c281f877e859414f00280f602694d904fc7e202a41373e6813d03ac00a026a356077409b03a8fc202a87ca002809a03a87f203d80765bd82e622b940ea26a8a6ab8838258e889234e81964e2410f22b82e604d409b1fc80f6053809a03a940e002807632b975a2a3a89a58e8ba22519392a7c409b00280f602a8776026800a03a872605387f203d80762cda252298a4fe45d8cae4a6810e22496b6562a9e258e410f9a1a2d203d810d053c7ca02a413f97981dd03dcfca979800a0778fca8b480ea3d0a3b29048fc201d91e6ad140ab02a8e6204f40ab04f80f61fc80aa3eb940d052c75625a413f0029b0603d80ea01d80aa1fc97121fca89a904a3da09d97065b8953234e9b4903dc00a02a81de3eba50e66740ab00280aa03d9b0504dcb4e8eca43a04da9f503dc00a02a807630f860e89780ca1fc80ea3ee918e47993f201c8e660afa9c646691aa42f917a1b5882264282ba50085e234a8dcd032c00a07740ab3eb800a01da2d2a26999a03296fe66489463ed8cae299a35603d99560b988ae53daae293d838234e8b82065891e02a901103dc00a8b4999a39980ca32b8fb6a2699925bf933257a939e58a8992353965e61898d62cd8c81032c00aa2687f25c1a2d26668fba032aae25b880f6353938e5a740f74e7a35654c40cb002a89a1fc9706299a2d26668cae49b8fba34ea356979a32e2a181a654c8f7e52fa8aa1d58e6e37e8a420328add03ae2d21fc940a00280ea3eb999903ac7ca1fca2d25d88fca9799409032cd264d74077002992200280f603287f25d080768b4945d01dc00a0328fc223580760d780ca1fc973ea2680e901dc0ca3f080f61fc9742a948fca1d79562a26a41237d8bba2efa3b234996a601d96ea4798b1a29880da399a3c23ac40f703287f203d87c25c040f700280f603287f20b187e603240f700280ca1fc813e54e80f60e4965503dc00a03d90a251780ca3ec87f204f953a46396ea0af872239a833e49f8f024ffa42aa2696a601d927a24b91de478804a450904e45e8b5e20a8df61838f4e4c68d26134a7d2036920e298819689482260fd8c1104fc00a03287f204faade5a9918e5ba833e872882649f80f63d590a22d3831aa75945eab4872624b8d4a012aa0e0739b1607a413f00280f603296563ec90a2517916a64840f703287f603287f25cf40cb002992204f800a5c699d600299222a180ca671971a3828fae1f8998d032c00a64880f614c971a0538f9a3f28fda672945e3978b320e297dea26807603299be2e682625779932078804206c89162ac911e71391ba052996506cca860cb414f002a5e6648414b002935a39799c6968a58266341432d28bb503dc00a532800a637a35603d413f8d5960100bd1363c0829a00b40f700280f65f7971a04fa42a1f6998d04fc00a532410f0028b363fa893a35e40f700296020e29719019c89e3f2875ea948c52)) (q (ReplayFast.packedGroup 6 0x3ac25a03e954a0e480ea0c340b314685267bf408f0d98566077402702391b202c81fa00282ca080827206f802603c85ba22782760cb40f316b9e9a0da40b32fc802609c85c222791b24b88a0e23aa2d24b880f29bfa9aa2d180b20cb4027002827230291b200981867a49355061c34e09c818623a80f29bf41872fc8be2043e40633840274b88c0a00d80262a8810e1fa8bd5057c2460b1826211e410f2a8810e4b88d02341815e98481ed057d2e246c8bf23028c020fb800a09c85c20808135023c08e4b88d020908aa20dc408f00291b202392e2284826aa12a3560a8410f04382729e591b207e85be10385c246c807e057a7461bd86f24b882722fc8be20938b1626891b24b8a6fe28380f223a415f0128bf24b880022f28cb29bf410f2fc810e473815e0618409057c27246c81ce1ab9c661af8d920238c0a057939a92e41cf473810e09c8bf22f891b210a8642223834216e87a617083b61bb808e1a58742338a21a0b28245061c10e0128c022fc8be230288aa3b0835e121410f133804a0a9818611c846e6ee406f12f810d013ceb601391d64b881668ea806e56da4068bf8076029ccae000406f3ad804e47592e2059a3aa029a2fe3ad92e201391d648081668ea876e07e806e1f480028cda406894a5e601d92ba3e68a6647280e30b3828d029e32e26c404f3ad804e02580e22829e5e08d92e23ad81ea167898d013c04e3ada84a029a35607386bd029c04e4b88eb6059a4ba1af404f0e2838e3888e3a038835a013832e39687d2a218abe0e5807602992fa2a0914e33343972608a861db438f4b88eb6059a4baa21438b0d6a406013832e39692e23ad8076261898256d876e27da4a24b88eb6059a49a3b08ec61aa87c692e404f03892e23ad81661c289de01380760e2835a26195b60e38e1e38998c22178ce50e3d2e23ad816604b438b94a8f4d013ceb6013809688e9e5d013c04e03892e23ad81661c28f4e38c8e1e3898a7e4b88eb6059870a3d3835a39687d2acd8cce2d18389013ceb64b8804e059870a3898f4d013c04e000a40601d98c232b95b50e2c76e475898201d89ca332a4010d6e7ca147a7ca1459f450cfc9ca01d96220be852a02e42fb4aaa18d0bdc2f6262897e6ec852a70f42f70bd852a3639f590bddc5a260a1910bbc98a25f9c3e1439bed092c24a86c41f7234836207d42e70c3880a0824283099880a0a042bf272808201d42b7835898683942af08680090a7c1fe002426f12b8ce62a68a8a2d1a2a508dcc4a088c9fe1b641cb17b84f1068d80e1fc82f9065cb7e2e392b100ac02a0608c0505fc236052ca86002412f1c28f4d049c22200240fb8d58009032c1960a5409b894823901cd0a20008f9a88e82ce01d8d2e0108a868be83f62bc8afaa5184f2a2ca4320ca828e29982ae2db40672618075017ca9656a402f0679e35002c00a00b80ca011402f2d3800a0d6826e8c8817e072400b00287c20bd400b1fc88e6237800a00b918e3e993f201782e601994128b48c3e8978e62000860e01c940e399814a3fca5b5019c05e0b9800a00b8fa62a387f246393f223788e62e98f5639a91ba03e91de01c91420af8b262baa40601da31e25180027b19401017c00a00b8fa62a387f246393f2234aadea2cab1a01c82b65008b262e894265048e6a3da91de2baa4062518075002c8e223987f20bb80462d3868e8c88bb65048a620029222a789401002c046002800200eccae04f402f1fc802e0f7802e0bd87f256380023f0a47250480fa2078ef2a1f80724778b321d591422caa57a99f807500bc02e3c0868d00bc7f247c809a0199412017aade226833e2cd8ed2068a68e1a3802e995921e19a857600e4067ab78b36019812d026c33e2cd87f247c8a960e28f0e026a2d289788a230f8b92715a3ba2b1892a4208a7e1ee8d7e27986a20a78126900438b04f80fa01c82e61fc941220c97f658b8002563940e15191e245e838a29881350e2c7f2563923e503438390d8075054c15284e428f0a387f25964083034955625f898a1359c3d002c00a020437f00283e503ec00a03e4377002840505fc00a05f436b00288890d7c00a1ad41cb00281c90d6c00a15a435300288010b1c00a0b1434b00299f10cdc00a48d432f00288b50cac00a5fc431b00289190c4c00a58e430f00291bd0c0c00a55442fb00297550bdc00a6c142ef0029ae90b9c00a64242d300297c1097c00a09742cf00291690b0c00a49d42bb00286090aac00a17e429b00286010a5c00a5c7429300296050a3c00a5f84283002961109fc00a57a427b00296e509bc00a4fe42670029535096c00a5ca424700295bd08fc00a5a8420b002965107dc00a5e541ef00288b904ecaa204e41eb6f284c201241df18e90c5073c08e32741c31f48a12273405b3a6850a19d805a0c041b34c7a26d069cb522f3414f1c19582262991503dca9608e40e78b48fb600040db2728075000c0e6036814e00087f20739545039c0daa76814d036c0021fc861e) (ReplayFast.packedGroup 6 0xa389da2998d464604023007800e27381be049808635e81e1007c00e3ad90a2943835201c9269006c9ca0198075004c01e27280766fc850202e400f006804201a80120068022011805e018805a0249b9a0ec805601d800e0848cb632b82fa01280028e98dd6022849603a96420a2406b004801a00880460178062015807602b850e0038cb632b8d86012800282185ee34f87a9003c0120068022011805e018800e0ec805a015807689e88ee05a816298b8c66375808a32b884a0318001018e07e143a1a1017c2ae016c046008801a555805601d875e42880a60d4831d015c01a88e82ba01584ae010405729fa23a0a682ba008801a00480d256080f21d186de064800e12a849631989fe87881622128efe3bd843e06c4033034a80e560402300ca23a00c8a7e006804200882ba0f284ae125829a00c985a003805a2d1811690d81ce34b8b8e2d1a26e21c89ca27e8f3e0f18fca571843e05b83460ce81ee0384033002a5e6017801a010802212580466168d2e34c81ce3cd8f3e00c80560038a1289c83c64d5819a0408aca9b440333cf8f360068042008805e0f28496011985a34b8d3207386b22a1803206290fa0748051017c04600680426168d2e34c81ce9b280572a18031011c01a01084ae185403301d8012072806632b80a202280ce00040230068042616842a003801298ca3a650c802201d806627ca866a5683162a18045008c01a01094329718a7e1d1401b002801a2a1a47d006c01a17b801215b804a0088a860008cb2185812202d9131008ca86008801a17ba6ca616805d008c01a008803264385ee086865100cc00a008801a17b804a89f8a86004a47e0008cb200ca7b209b403360ca1a1008c01a15b80120088e8a00285ee087959a0124023059870a3d28f4e008801202b817a00690a60aea4ba26b8056025803215b90a229f84c6059a4ba15d98c28c284f6909804500cc44215d857215b85ce018824a1a18a164f4833eacd89e689d82863118ec20e7868a3798dd2332a886392865a4769f1e7cd86ce233837d008c166429801a15b801217b821a012861644c401b05e80ae004829a006821a9f4802209282760684023006a59a2f8a7d20a68d1e02486d9006c06a0bc8bea01a80be347a25a05d92de008a526342a73e0a6817a02b8c7a4618b06a1880320c9a6d60068dca1fc80024a0828e5918d4e69885266a9401b2faa6d63728002006820a0b3812b943835100cdb3e04aa8be00c825e05740bf347a25a05d92de0e8829901ac2aa0a6801201a821e12a8e8901acbea3d3801205e829a01a8ada0aa84ae065a5162fa8f4a3e695f202f81e614b9b9e0d590a20cd41e71e085f623490a20c0406b0658e8a08395f272380be01a81f60d888d2158820a48983561bf4197003833105ec57a0a6a6a63c0a71205e81764b780ae10587a902bc0ae0a68a7a02b81962fa8d1e077a73a29c41df347984e2948a563558afe31e419702b829a065821a278a8a29b6419702b829a0aa801206584ae29ea6e9065c0ae0a68a7a02b829a0aa80129ba84aa065894a97e4197072819601d406707280661429bf1072ddb2142a07d069c69e2ae40a73f680a5065ccae91f8001048df4a1499db102bca6e02b40e30738d321c5884a1fa913902bc9e202b804200285ee89f841d033c1a642e4013004800902bc57a15d8a55020d2a60b889827d0850281c405f15d8225004daca298805e59080ae004812e9c480820618076084818e0bd8c5e0884083298805e590801204b9aca0228c6228982daacda57ea00a59a1a78681004c0ae298805e59081ce6b2807601080e212a808207f818e04882eeacd80ce004836e237830a0da41232988099020c04201d8082426808a3d340e3010a27e194897a0af40af298805e5909aca02b804212ba80e19340af04b870a3d28ec233998c2072405f6b28a6201780ae91f8ce617b84ae01099ae896802241d40af34c9aca017a31a073818a08481fe063a80e4cb804266b85ee185405f0178d32065a5e5022cdd638da3a5017c05e3cfa5e5017cf4602280ae3e69aca01d8a6291faa520008cae01781de0fd80e2048800e8e441df0e1a271038daca01d8a660008cae29883f604881e20384123010a25a17b856e9c3804902bc212616a50e01ce32e01c408b34c9aca2988b8a02b8212286808a894893d02bdaca01d80ae048804289685ee15b804a32da70d048c0ae2e28d32298812298c92620f1917e074c19a8be41232e28a620268a1902bcb82298816e8788225016c04212b89ca27e8a12319874600381ce02b884a0488ef606584520d4805903fc63603f41cf0ec83ba01041874ad934d051d312146906903cc2ba12a84ae272405ba01805a00040677679b7276c89ca01940eb4b98b0a3b540ab002a2fe002814690180aa0c380ea1fc800a2a181e503ac25a03e954a0e4830e00280ea5ada42a45740eb09680fa552800a0e4830ea26831214c80ea0d2889203ca2fe00040f33a58b6e07581d1))))) (q (q (ReplayFast.packedGroup 6 0x1c00e02a87f600180b202e819e0c2812e02989e26588a51004c012617a7d20bd833d007c00e02a87f601f813209580ae0498d2a284809a053a22a077812e032802d005c01a008800e02a8d2a04f80ce042802600581c2284811600fa0f683aa27e3198cae262806a00080de03d8289005c01a0338026008801e00540279f486a6263402317885d2049401f00380aa34a813e006807e00f87f604981321748022007804a9b28cb683d401f033810a03d83ce01487ea2a886361ed806298b401b050800200e801e03e801a010804a00380aa1fd813200f807e0398026075889e3c3892603b80f60408909010c00232c85de04ea0bd006c01e03c800e02a87f6010829e16480be03f8576058811e0328019010c00e016800203c804a32c802607580aa34a85ce03e807e1fd936204b80a62cc910204f402700380aa0078bb20e0a1ae2bc87f6299808204b401f0078c4200980f201c810d009c01e3108086007802600f807e2fc8d0a010809202880b5010c3b201b8c420f8849e16f80ea0308d5200d402731080860258025007c01e03c804e01580ce042801e03c87d20108c4e9ec83ea127807e01ea62eacd809e0568009027c00e02a87f601f87d2037809e1ed86361a6805203580ea4b98b0a0c88306029407b00380aa9ec87f6015810a007849e31383ea01080ce03c89fe34a807aa0e80da03f80c9036c01e9ec80f2002407b00380aa34a87f6036812a01f80f21f484e292892c201e845a0008732029882601480ea78a405700780f21f4909a2898eb647ba7b28e980a2015807e051815b03a85a22498051055c15e289401f00380aa007a7be0568156013829e617807e1fd858256ea4260d880ad056c01e9ef804a056804f013803d056c00e02a829e0418a5a1fd8d2a032815a00c9f4e113856e1a1401f00380aa14c8a2689f8c4a3ad935e34a857615e922601f87f6296801d047cc5689f809604741632878a2627aa27e4b481863a2402b0f5802a25fa6f5057c05e3ad415716385a64b841530498d4e04b411338b8111051d1ee05c8055017c14a026401f017801d032c05e032413b017837504cc05e0b0412f017829504ac05e09e4127017823d048cc56021411f0f0890e366a6e9039c0aa039835d011c00e0f5a5a601140dba6e807d020c0fe88c40130048082036411b3168095045d2e228491b1044cc5e01a400b08c8009042c18e00241070848009040c11e00240ff071800903dc10600240f317b800903ac1b600240e306e8009033c18a00240c306a800902fc20600240bb05480d902dc00e0ba40b36e280d902bc00e0b940a70038281025c00e275408f003909d022c00e8b740870038d3500fc00e00f407f003832d01dc00e2fb40730039c3901bc00e49c406b259893d019c2921fc953d018c00e4e8405f003880a02a405b0d7a2d20008fb600380a9015c22a00240470b7851a13f9d25010cb7a03d8a15003c00e00240371fa8bd60234017272807600580360ad9c0d00dc97e2629c09005c9ca005807500ac0b20ff9d49005e0e60059c11007c23e1a28319005c982836400f2a18042005800e00a804e007818e06287d208c865200d818201180de01581120c5a62e2b68f4d015c00e005801e428a50e0ea835203582fe0154047010800e08c80161f4801e06380364e6802a01386520f38d1e1b64037005800e00a804e00786520108232063818a47080361c2812e04e8f4a389884e1688f9a00089267a682ce0b487da082403700d8042005800e00a801e06387d2037809e0c288de09987da03f827d010c016003802a013801e063818a1f482169ec86522dd813212680760108bbe0298e7d010caa2003804e19483ce1f4870a04b813a27781a63878ada02292baacd89263338252169811900ac01e0628016011870a04b80420858029010c00e005801e063818a011812e2ae8e5a1f480424d5870a3d28a8608c83b606d81ea3478c7a3b08a162fc81f29884047005800e4b8885a8818429010caa200d801e063818a00380161f4870a0108d661fa8429010c01e005818a04b870a00ac00e005801e0638aba88e80763d290a289480a6412a1f656d401700781ce00a818a010a9461c28016011818a0738b764d5810a030800e01b90a23394017062a946280807e9b2a6320418b7624987ea2a88015010c01e34c818a00a81ce010a6ca98c8b769798aa23cf83c6055402b00781ce00a81661c2a25aa51800e283818e08c939a011caa20d0a27100ac01e88e8a1201d800e0118a0e0b5a23a01d80424288046007818e283800e34c8a123cd802a0169326a758002015805e178875682ea0b62609c05017c0020b3820a1f682d21ed83420ea405b9b2a5160ac80570cd87f20c040474288129008c8ea9bf897e4c89efd007c01e003802288e90a201d800232b81469ec817d008c022007800e88ea50e8cb8a86078823a0fda2e208b4023349801e003802288e90a29438076000835232b82ce0caa32e2a1823aa468a1a) (ReplayFast.packedGroup 4 0x6800a054812e29980720de9dba1428526821811a7d4400b00387f602a4003004813e001801a289800a003803e02a8d2a1fd815204b8a66868a1b23a280d232ba22e48280a2000806a04480c5002c012002813e001801612b800e3a280aa29987f604b4017002801a0aa401300189e22868e12315808ea79400b003813600381da002800600380aa04f801a01f803e1fd80ae049815600481ae8b3885204a4013342811a022812200a400b001801a002800e2ec80e62bb95f24bf400b3df8f72001801a0558012278a4562868afe002805e46c401303e813e0018046299812e0a38392019400b4b09805001c016001800e02a810a006800a34a80226bca0ea01f803e1fd8c4201b807601ca7d2004a0ee00d80e2054401300380aa34a802283a806e296815283b400b00380aa042800a01f87f604c80ca04d8bb62ef89e2a7980e23db87ea4b7400b00380aa005800600287f6004a25226c4017001800e02a80ce042801a0a7807e1fd813209580ae00580ca2789a01005c1260058a5a04b815233140171a9806e00c40130328a5a01ba335001c00e02a80ce042801a04f80160a781060aa807e00f87f6049813209580ae00780120f380060328a5a023a335)) (ReplayFast.packedGroup 0 0x14a000801204f8006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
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
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1925:=zu 36 1 [37,44,4] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  intro h8 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u112 (R u109 (R u102 (zu 45 1 [44,47,37] (by decide)) 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29921 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 3 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨Z959,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u78 78),Z959,Z959⟩,⟨(R u30 (R u22 Z1537 22) 30),(zp true [14,38,41] [] 0 0 (by decide)),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z172,(zb 35 2 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z172⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp true [22,38,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z383,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),Z383,Z383⟩,⟨(R (R Z1251 u86 86) u120 120),(zp true [11,31,35] [] 0 0 (by decide)),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u102 Z1979 102),(zp true [41,59,61] [] 0 0 (by decide)),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2962,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z577 16),(zp true [25,31] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1409 u92 92),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 9 4 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨Z989,(R (zp true [7,19,25] [] 0 0 (by decide)) u8 8),Z989,Z989⟩,⟨Z1585,(zp true [19,25,31] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.2.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z190,(zb 44 4 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z1159,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1784,(zp true [25,31,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u56 Z2791 56),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1293,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨Z2021,(zp false [5,20] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2994,(zp false [6,51,57] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1427,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨bk107.2.1.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3205 u110 110),(zp false [17,33,51] [] 0 0 (by decide)),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1005,(R (zp true [7,22,59] [] 0 0 (by decide)) u8 8),Z1005,Z1005⟩,⟨Z1606,(zp true [19,31,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z247,(zb 55 4 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z247⟩,⟨Z1180,(zp true [11,19,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1850,(zp true [26,41,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2838 u120 120),(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z488,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z488,Z488⟩,⟨(R u30 Z1319 30),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u102 Z2088 102),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [35,61] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u30 Z1471 30),(zp true [14,19,59] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,5,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3252,(zp false [18,20,33] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 2 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z1038,(R (zp true [7,28,61] [] 0 0 (by decide)) u8 8),Z1038,Z1038⟩,⟨Z1623,(zp true [22,26,28] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨Z2662,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩⟩,⟨⟨Z335,(zb 61 1 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z335⟩,⟨Z1198,(zp true [11,25,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1884,(zp true [31,35,59] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2861 56),(zp false [5,51,54] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨Z2201,(zp false [20,24] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3089,(zp false [17,18,39] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z883,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),Z883,Z883⟩,⟨(R u30 (R u22 Z1521 22) 30),(zp true [14,26,41] [] 0 0 (by decide)),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [3,17,63] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R u56 Z3282 56),(zp false [18,33,39] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 10 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z968,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u78 78),Z968,Z968⟩,⟨Z1572,(zp true [14,41,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z176,(zb 38 2 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z176⟩,⟨(R u22 Z1105 22),(R (zp true [7,59,61] [] 0 0 (by decide)) u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,26,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z391,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),Z391,Z391⟩,⟨Z1255,(zp true [11,31,61] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u102 Z1988 102),(zp false [3,20] [40] 1 0 (by decide)),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2971,(zp false [6,20,54] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z593,(zp true [25,62] [16] 1 0 (by decide)),Z593,Z593⟩,⟨Z1414,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1414,Z1414⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 11 4 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z993,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z993,Z993⟩,⟨Z1589,(zp true [19,25,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z194,(zb 48 3 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z194⟩,⟨Z1164,(zp true [11,14,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk107.1.1.2.2.1.1,(zp true [25,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2807,(zp false [5,23,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z455,(zp true [11,61] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1305,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨(R Z2044 u111 111),(zp false [5,30] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2998,(zp false [9,17,23] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(zp true [31,35] [16] 1 0 (by decide)),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨Z1431,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1431,Z1431⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R (R Z3210 u94 94) u110 110),(zp false [17,39,54] [] 0 0 (by decide)),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 18 4 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1009,(R (zp true [7,25,35] [] 0 0 (by decide)) u8 8),Z1009,Z1009⟩,⟨Z1610,(zp true [19,35,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 57 5 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R (R Z294 u78 78) u86 86)⟩,⟨Z1184,(zp true [11,19,61] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1862,(zp true [28,31,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2844 56),(zp false [5,30,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z500,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z500,Z500⟩,⟨(R u30 Z1325 30),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3047,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u16 Z783 16),(zp true [38,61] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1505,(zp true [14,22,28] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [3,9,20] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R Z3262 u111 111),(zp false [18,20,57] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 27 3 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1042,(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),Z1042,Z1042⟩,⟨(R u30 (R u16 Z1628 16) 30),(zp true [22,26,61] [] 0 0 (by decide)),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨Z2670,(zp false [5,17,51] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z342,(zb 62 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z342⟩,⟨(R u56 (R u22 Z1205 22) 56),(zp true [11,26,35] [] 0 0 (by decide)),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z1888,(zp true [31,38,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2866 56),(zp false [5,53,57] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,25] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1371,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨Z2205,(zp false [20,39] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R Z3101 u92 92),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z925,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),Z925,Z925⟩,⟨(R u30 Z1525 30),(zp true [14,28,38] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u112 Z3296 112),(zp false [18,39,53] [] 0 0 (by decide)),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 3 3 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z972,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z972,Z972⟩,⟨Z1577,(zp true [19,22,25] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z181,(zb 41 1 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z181⟩,⟨(R u22 Z1111 22),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1755,(zp true [25,26,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2731,(zp false [5,20,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1278,(zp true [11,38,41] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R (R u102 Z1994 102) u110 110),(zp false [3,39] [40] 1 0 (by decide)),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2982,(zp false [6,23,57] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R Z615 u92 92),(zp true [26,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1419,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk43.2.1.2.2.1.1,(zp false [30,51] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u30 Z3171 30),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 3 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z997,(R (zp true [7,19,61] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨Z1593,(zp true [19,28,31] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 51 4 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1168,(zp true [11,14,59] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1833,(zp true [26,28,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2830,(zp false [5,23,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z472,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1309,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2049,(zp false [5,54] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk43.2.2.2.1.2.2,(zp false [9,18,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1435,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1435,Z1435⟩,⟨bk45.2.1.1.1.1,(zp false [3,5,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3234,(zp false [17,51,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 2 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1021,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨Z1614,(zp true [19,38,61] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2626,(zp false [5,9,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),(zb 59 2 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R Z321 u8 8)⟩,⟨Z1188,(zp true [11,22,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1873,(zp true [28,31,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2850 56),(zp false [5,33,53] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,62] [16] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1343,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3067,(zp false [9,51,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [59,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1510,(zp true [14,22,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u56 Z3266 56),(zp false [18,23,53] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z141,(zb 29 1 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),Z141⟩,⟨Z1083,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z1083,Z1083⟩,⟨(R u30 (R u16 Z1639 16) 30),(zp true [22,31,38] [] 0 0 (by decide)),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R Z2677 u120 120),(zp false [5,17,63] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z347,(zb 62 3 (by decide)),Z347,Z347⟩,⟨(R u56 (R u22 Z1216 22) 56),(zp true [11,26,61] [] 0 0 (by decide)),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp true [31,41,61] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,9,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [19,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1397,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3105,(zp false [17,20,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u30 Z1529 30),(zp true [14,31,38] [] 0 0 (by decide)),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,20,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u112 Z3306 112),(zp false [18,51,57] [] 0 0 (by decide)),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 6 2 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z984,(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),Z984,Z984⟩,⟨Z1581,(zp true [19,22,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z186,(zb 42 0 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z186⟩,⟨Z1148,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1772,(zp true [25,31,35] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u102 Z2777 102),(zp false [5,20,54] [] 0 0 (by decide)),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [11,31] [16] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1284,(zp true [11,41,62] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2009,(zp false [5,6] [40] 1 0 (by decide)),Z2009,Z2009⟩,⟨Z2990,(zp false [6,39,51] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,31] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1423,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk43.2.2.1.1.1,(zp false [51,54] [40] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3185,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1001,(R (zp true [7,22,28] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨Z1602,(zp true [19,28,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 55 1 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1176,(zp true [11,19,25] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1841,(zp true [26,31,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2834 u120 120),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z480,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z480,Z480⟩,⟨(R u30 Z1313 30),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u102 Z2079 102),(zp false [6,54] [40] 1 0 (by decide)),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,20,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z767,(zp true [31,61] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1439,(zp true [14,19,28] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3241,(zp false [17,54,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 2 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z1031,(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),Z1031,Z1031⟩,⟨Z1618,(zp true [19,59,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u56 Z2646 56),(zp false [5,17,18] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z331,(zb 59 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z331⟩,⟨Z1194,(zp true [11,22,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1879,(zp true [28,59,61] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2856 56),(zp false [5,39,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [14,31] [16] 1 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2177,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2177,Z2177⟩,⟨Z3075,(zp false [9,57,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1516 u94 94),(zp true [14,25,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp false [3,17,33] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨(R u56 Z3273 56),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 33 0 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨(R Z1091 u86 86),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [22,31,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,18,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z351,(R (R (zp true [7,13] [16] 1 0 (by decide)) u8 8) u78 78),Z351,Z351⟩,⟨Z1235,(zp true [11,28,41] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u102 Z1972 102),(zp true [31,61,62] [] 0 0 (by decide)),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2942,(zp false [6,17,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z565,(zp true [22,31] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1403,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,39] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,20,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z941,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u78 78),Z941,Z941⟩,⟨(R u30 (R u22 Z1533 22) 30),(zp true [14,31,62] [] 0 0 (by decide)),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3318,(zp false [18,53,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 0 4 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z960,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u78 78),Z960,Z960⟩,⟨(R u30 Z1538 30),(zp true [14,38,61] [] 0 0 (by decide)),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z173,(zb 35 3 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z173⟩,⟨(R u22 Z1101 22),(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,38,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z385,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),Z385,Z385⟩,⟨(R Z1252 u120 120),(zp true [11,31,38] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u102 Z1981 102),(zp true [59,61,62] [] 0 0 (by decide)),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2965,(zp false [6,20,33] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z579,(zp true [25,38] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R Z1410 u92 92),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.1.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 9 5 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z990,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z990,Z990⟩,⟨Z1586,(zp true [19,25,35] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z191,(m.conC 4 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z191⟩,⟨Z1160,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨bk43.1.1.2.1.2.2,(zp true [25,31,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2795 56),(zp false [5,23,30] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1301,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2032,(zp false [5,23] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2995,(zp false [6,53,54] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1428,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [53,63] [40] 1 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨(R (R Z3207 u94 94) u110 110),(zp false [17,33,53] [] 0 0 (by decide)),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 1 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1006,(R (zp true [7,22,61] [] 0 0 (by decide)) u8 8),Z1006,Z1006⟩,⟨Z1607,(zp true [19,31,61] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(zb 57 0 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),(R (R Z269 u8 8) u38 38)⟩,⟨Z1181,(zp true [11,19,38] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1853,(zp true [26,59,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2841 56),(zp false [5,30,33] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z489,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z489,Z489⟩,⟨(R u30 Z1320 30),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u112 (R u102 Z2090 102) 112),(zp false [9,53] [40] 1 0 (by decide)),(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z776 u111 111),(zp true [35,62] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1477,(zp true [14,19,61] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3258 u111 111),(zp false [18,20,39] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 4 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨(R Z1039 u92 92),(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1624,(zp true [22,26,31] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2663,(zp false [5,17,30] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z336,(m.conC 7 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z336⟩,⟨Z1199,(zp true [11,25,59] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1885,(zp true [31,35,61] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2862 56),(zp false [5,51,57] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1361,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨(R Z2202 u110 110),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3092,(zp false [17,18,51] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z907,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),Z907,Z907⟩,⟨(R u30 Z1522 30),(zp true [14,26,61] [] 0 0 (by decide)),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3291,(zp false [18,33,51] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 11 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z969,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z969,Z969⟩,⟨Z1573,(zp true [14,41,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(zp false [3,23,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,(zb 38 3 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z177⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1731,(zp true [25,26,35] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z392,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),Z392,Z392⟩,⟨Z1267,(zp true [11,31,62] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R (R u102 Z1990 102) u110 110),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2972,(zp false [6,20,57] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [26,28] [16] 1 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1416,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨bk109.2.2.1.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 11 5 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),Z35⟩,⟨Z994,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨Z1590,(zp true [19,25,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 0 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.1.2⟩,⟨Z1165,(zp true [11,14,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2827,(zp false [5,23,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z459,(zp true [11,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1306,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨(R Z2046 u111 111),(zp false [5,33] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2999,(zp false [9,17,24] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(zp true [31,35] [32] 0 1 (by decide)),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1432,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3211,(zp false [17,51,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 5 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1016,(R (zp true [7,25,59] [] 0 0 (by decide)) u8 8),Z1016,Z1016⟩,⟨Z1611,(zp true [19,35,61] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z300,(m.conC 2 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z300⟩,⟨Z1185,(zp true [11,19,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1863,(zp true [28,31,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2845 56),(zp false [5,30,54] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z501,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z501,Z501⟩,⟨(R u30 Z1326 30),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3052,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z789 16),(zp true [38,62] [32] 0 1 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1506,(zp true [14,22,31] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,9,23] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3263 u111 111),(zp false [18,20,63] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 27 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1044 22),(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u16 Z1631 16),(zp true [22,28,31] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2674,(zp false [5,17,53] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z343,(m.conC 6 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z343⟩,⟨(R u56 Z1208 56),(zp true [11,26,38] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1889,(zp true [31,38,61] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2893,(zp false [5,53,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [19,28] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1383,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨(R Z2206 u110 110),(zp false [20,51] [40] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3102 u92 92),(zp false [17,20,24] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z929,(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),Z929,Z929⟩,⟨(R u30 Z1526 30),(zp true [14,28,61] [] 0 0 (by decide)),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨(R u112 Z3300 112),(zp false [18,39,57] [] 0 0 (by decide)),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 3 4 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z979,(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),Z979,Z979⟩,⟨Z1578,(zp true [19,22,26] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z183,(zb 41 3 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z183⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R Z1756 u38 38),(zp true [25,26,62] [] 0 0 (by decide)),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2734,(zp false [5,20,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z401 u80 80),(zp true [11,14] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1279,(zp true [11,38,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R (R u102 Z1995 102) u110 110),(zp false [3,51] [40] 1 0 (by decide)),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2985,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1420,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk43.2.1.2.1.1,(zp false [30,54] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u30 Z3173 30),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 4 (by decide)),(zp false [20,30,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z998,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z998,Z998⟩,⟨Z1599,(zp true [19,28,35] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.1.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 51 5 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1170,(zp true [11,14,61] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z1837,(zp true [26,31,35] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2831,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z474,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z474,Z474⟩,⟨Z1310,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨(R u56 Z2055 56),(zp false [5,57] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(zp true [31,59] [16] 1 0 (by decide)),Z750,Z750⟩,⟨Z1436,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1436,Z1436⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3235,(zp false [17,53,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z87,(zb 22 3 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),Z87⟩,⟨Z1022,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1022,Z1022⟩,⟨Z1615,(zp true [19,38,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2628,(zp false [5,9,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z328,(m.conC 8 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z328⟩,⟨Z1189,(zp true [11,22,38] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1875,(zp true [28,35,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2851 56),(zp false [5,33,54] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,62] [32] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨Z2155,(zp false [17,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z3070,(zp false [9,51,63] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [61,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1513 u94 94),(zp true [14,25,28] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3268,(zp false [18,24,53] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z156,(zb 30 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z156⟩,⟨Z1088,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z1088,Z1088⟩,⟨(R u30 (R u16 Z1641 16) 30),(zp true [22,31,41] [] 0 0 (by decide)),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨(R Z2679 u120 120),(zp false [5,18,20] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z348,(zb 62 4 (by decide)),Z348,Z348⟩,⟨(R u56 Z1219 56),(zp true [11,26,62] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp true [31,41,62] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,25] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1398,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1398,Z1398⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z933,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u8 8) u78 78),Z933,Z933⟩,⟨(R u30 (R u22 Z1530 22) 30),(zp true [14,31,41] [] 0 0 (by decide)),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u112 Z3309 112),(zp false [18,51,63] [] 0 0 (by decide)),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 0 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z985,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z985,Z985⟩,⟨Z1582,(zp true [19,22,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,30,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z187,(zb 42 2 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z187⟩,⟨Z1154,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨(R u102 Z1774 102),(zp true [25,31,38] [] 0 0 (by decide)),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [5,20,57] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [11,31] [16] 1 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1286,(zp true [11,59,61] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2017,(zp false [5,9] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2991,(zp false [6,39,53] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1424,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1424,Z1424⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [51,57] [40] 1 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3186,(zp false [17,30,39] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 1 (by decide)),(zp false [20,33,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1002,(R (zp true [7,22,31] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨Z1603,(zp true [19,31,35] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 55 2 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1177,(zp true [11,19,26] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1843,(zp true [26,31,61] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨(R Z2835 u120 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z483,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z483,Z483⟩,⟨(R u30 Z1314 30),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u112 Z2080 112),(zp false [9,17] [40] 1 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [31,62] [32] 0 1 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1466,(zp true [14,19,31] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(zp false [3,5,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(zp false [17,57,63] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 3 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.1.2⟩,⟨Z1034,(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),Z1034,Z1034⟩,⟨Z1620,(zp true [19,61,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R u56 Z2647 56),(zp false [5,17,20] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z332,(m.conC 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z332⟩,⟨Z1195,(zp true [11,25,26] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1880,(zp true [28,61,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2857 56),(zp false [5,39,53] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z512,(zp true [14,31] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R Z1357 u92 92),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,(zp false [18,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z3076,(zp false [17,18,20] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,22] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1517 u94 94),(zp true [14,25,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp false [3,17,39] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3275 56),(zp false [18,30,51] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z165,(zb 33 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z165⟩,⟨(R Z1093 u86 86),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R Z1673 u92 92) u94 94),(zp true [22,35,59] [] 0 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,18,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z352,(R (R (zp true [7,13] [32] 0 1 (by decide)) u8 8) u78 78),Z352,Z352⟩,⟨Z1244,(zp true [11,28,59] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R u102 Z1973 102),(zp true [35,41,61] [] 0 0 (by decide)),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2946,(zp false [6,18,20] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),(zp true [22,61] [32] 0 1 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1404,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk107.2.1.1.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z953,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u78 78),Z953,Z953⟩,⟨(R u30 (R u22 Z1534 22) 30),(zp true [14,35,41] [] 0 0 (by decide)),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3319,(zp false [18,54,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(m.conC 4 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk1.1.1.1.1.1⟩,⟨Z962,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u78 78),Z962,Z962⟩,⟨(R u30 (R u22 Z1539 22) 30),(zp true [14,38,62] [] 0 0 (by decide)),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z174,(zb 35 4 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),Z174⟩,⟨(R u30 (R u22 Z1103 22) 30),(R (zp true [7,41,61] [] 0 0 (by decide)) u8 8),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.1.1.1,(zp false [5,18,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z386,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),Z386,Z386⟩,⟨(R (R Z1253 u86 86) u120 120),(zp true [11,31,41] [] 0 0 (by decide)),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u102 Z1982 102),(zp false [3,9] [40] 1 0 (by decide)),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2968,(zp false [6,20,51] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R u16 Z582 16),(zp true [25,59] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1411 u92 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 11 0 (by decide)),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z991,(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),Z991,Z991⟩,⟨Z1587,(zp true [19,25,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z192,(m.conC 10 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z192⟩,⟨Z1161,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨bk107.1.1.2.1.2.2,(zp true [25,35,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2796 56),(zp false [5,23,33] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1302,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z2041,(zp false [5,24] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2996,(zp false [6,54,63] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R Z665 u78 78),(zp true [28,61] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1429,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1429,Z1429⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [54,63] [40] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨(R (R Z3208 u94 94) u110 110),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 2 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1007,(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨Z1608,(zp true [19,31,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.1.2.1.1,(zp false [5,6,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u102 Z277 102),(zb 57 1 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),(R u102 Z277 102)⟩,⟨Z1182,(zp true [11,19,41] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1856,(zp true [26,61,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2842 56),(zp false [5,30,39] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z495,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z495,Z495⟩,⟨Z1323,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1323,Z1323⟩,⟨(R u112 Z2093 112),(zp false [9,57] [40] 1 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z778 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1503,(zp true [14,19,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.1.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3260 u111 111),(zp false [18,20,51] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 27 0 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.1⟩,⟨(R Z1040 u92 92),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1625,(zp true [22,26,35] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2664,(zp false [5,17,33] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z340,(zb 61 2 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z340⟩,⟨Z1200,(zp true [11,25,61] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1886,(zp true [31,35,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2864 56),(zp false [5,51,63] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1362,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨(R Z2203 u110 110),(zp false [20,30] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3099,(zp false [17,18,53] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z923,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z923,Z923⟩,⟨(R u30 Z1523 30),(zp true [14,26,62] [] 0 0 (by decide)),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u112 Z3293 112),(zp false [18,33,53] [] 0 0 (by decide)),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 3 0 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z970,(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1575,(zp true [14,59,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2522,(zp false [3,23,63] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z178,(zb 38 4 (by decide)),(zp false [24,30,54] [] 0 0 (by decide)),Z178⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (zp true [7,61,62] [] 0 0 (by decide)) u8 8),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1745,(zp true [25,26,38] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z395,(R (zp true [7,61] [32] 0 1 (by decide)) u8 8),Z395,Z395⟩,⟨Z1275,(zp true [11,35,41] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R (R u102 Z1991 102) u110 110),(zp false [3,30] [40] 1 0 (by decide)),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2976,(zp false [6,23,33] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R Z613 u80 80),(zp true [26,28] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1417,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨Z2242,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2242,Z2242⟩,⟨Z3153,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 0 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z995,(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨Z1591,(zp true [19,26,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1166,(zp true [11,14,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,28,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2828,(zp false [5,23,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z463,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z463,Z463⟩,⟨Z1307,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨(R Z2047 u111 111),(zp false [5,51] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u30 Z688 30),(zp true [31,38] [32] 0 0 (by decide)),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1433,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1433,Z1433⟩,⟨bk107.2.2.1.1.1,(zp false [3,5,18] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3220,(zp false [17,51,54] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 0 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1018,(R (zp true [7,25,61] [] 0 0 (by decide)) u8 8),Z1018,Z1018⟩,⟨Z1612,(zp true [19,35,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z314,(zb 59 0 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z314⟩,⟨Z1186,(zp true [11,22,25] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1866,(zp true [28,31,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u56 Z2846 56),(zp false [5,30,57] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z505,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1341,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3063,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1507,(zp true [14,22,35] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3264,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 27 5 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1068,(R (zp true [7,31,61] [] 0 0 (by decide)) u8 8),Z1068,Z1068⟩,⟨(R u30 Z1636 30),(zp true [22,28,61] [] 0 0 (by decide)),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2675 u120 120),(zp false [5,17,54] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z344,(zb 62 1 (by decide)),Z344,Z344⟩,⟨(R u56 Z1210 56),(zp true [11,26,41] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1890,(zp true [31,38,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk49.2.2.2.1.1,(zp false [5,57,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [19,31] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1384,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨bk43.1.2.2.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3103 u92 92),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z930 u86 86),(R (zp true [7,11,61] [] 0 0 (by decide)) u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u30 (R u22 Z1527 22) 30),(zp true [14,28,62] [] 0 0 (by decide)),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u49 Z2505 49),(zp false [3,18,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u112 Z3302 112),(zp false [18,51,53] [] 0 0 (by decide)),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 3 5 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z980,(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),Z980,Z980⟩,⟨Z1579,(zp true [19,22,28] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z184,(zb 41 4 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z184⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u102 Z1768 102),(zp true [25,28,31] [] 0 0 (by decide)),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [5,20,51] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z402,(zp true [11,26] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1281,(zp true [11,41,59] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z1996,(zp false [3,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2987,(zp false [6,30,54] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [26,61] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1421,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk43.2.1.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u30 Z3176 30),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 15 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z999,(R (zp true [7,22,25] [] 0 0 (by decide)) u8 8),Z999,Z999⟩,⟨Z1600,(zp true [19,28,59] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨Z2574,(zp false [3,53,63] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 3 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1172,(zp true [11,14,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1838,(zp true [26,31,38] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2832,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z475,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨Z1311,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R u102 Z2076 102),(zp false [6,9] [40] 1 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z761,(zp true [31,59] [32] 0 1 (by decide)),Z761,Z761⟩,⟨Z1437,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1437,Z1437⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3236,(zp false [17,53,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,(zb 24 0 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),Z88⟩,⟨Z1027,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨Z1616,(zp true [19,41,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u56 Z2634 56),(zp false [5,9,57] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z329,(zb 59 3 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z329⟩,⟨Z1190,(zp true [11,22,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1876,(zp true [28,38,61] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2852 56),(zp false [5,33,57] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z509,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z509,Z509⟩,⟨(R (R Z1354 u92 92) u94 94),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2175,(zp false [17,63] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z3073,(zp false [9,53,63] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1514 u94 94),(zp true [14,25,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u56 Z3269 56),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z161,(zb 30 3 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z161⟩,⟨(R Z1089 u86 86),(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u16 Z1642 16),(zp true [22,31,59] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2680 u120 120),(zp false [5,18,23] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z349,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z349,Z349⟩,⟨Z1232,(zp true [11,28,31] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u109 (R u102 Z1925 102) 109),(zp true [31,59,61] [] 0 0 (by decide)),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,17,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,28] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1399,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨(R u43 Z2225 43),(zp false [20,63] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R Z934 u86 86),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u30 Z1531 30),(zp true [14,31,59] [] 0 0 (by decide)),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R Z3312 u120 120),(zp false [18,53,54] [] 0 0 (by decide)),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 9 1 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z986,(R (zp true [7,14,61] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨Z1583,(zp true [19,22,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z188,(zb 42 4 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z188⟩,⟨Z1155,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R u102 Z1775 102),(zp true [25,31,41] [] 0 0 (by decide)),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2787,(zp false [5,20,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,31] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1287,(zp true [11,59,62] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2018,(zp false [5,17] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2992,(zp false [6,39,54] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,35] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1425,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1425,Z1425⟩,⟨bk107.2.1.2.1.2.1,(zp false [51,63] [40] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3189,(zp false [17,30,53] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 3 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1003,(R (zp true [7,22,35] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨Z1604,(zp true [19,31,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 55 3 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1178,(zp true [11,19,28] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1847,(zp true [26,31,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2836 u120 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z484,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z484,Z484⟩,⟨Z1317,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨(R u112 Z2084 112),(zp false [9,20] [40] 1 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 Z1467 30),(zp true [14,19,35] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3244,(zp false [18,20,24] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 4 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨(R Z1036 u92 92),(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1621,(zp true [22,25,31] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨Z2648,(zp false [5,17,23] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z333,(m.conC 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z333⟩,⟨Z1196,(zp true [11,25,28] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1881,(zp true [31,35,38] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u56 Z2858 56),(zp false [5,39,54] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1358 u94 94),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2179,(zp false [18,54] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z3077,(zp false [17,18,23] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,25] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1518,(zp true [14,26,28] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp false [3,17,51] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3277,(zp false [18,30,53] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 33 3 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1094,(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),Z1094,Z1094⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [22,35,61] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.2.2.1.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z380,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),Z380,Z380⟩,⟨(R (R Z1249 u86 86) u120 120),(zp true [11,28,61] [] 0 0 (by decide)),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u102 Z1975 102),(zp true [35,59,61] [] 0 0 (by decide)),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2958,(zp false [6,18,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z571 16),(zp true [25,28] [16] 1 0 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1407 u92 92),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z957,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u8 8) u78 78),Z957,Z957⟩,⟨(R u30 Z1535 30),(zp true [14,35,59] [] 0 0 (by decide)),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3320,(zp false [18,54,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 5 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z967,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u8 8) u78 78),Z967,Z967⟩,⟨(R u30 Z1542 30),(zp true [14,41,59] [] 0 0 (by decide)),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z175,(zb 38 0 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z175⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.2.1.1,(zp false [5,18,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z389,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),Z389,Z389⟩,⟨Z1254,(zp true [11,31,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u102 Z1985 102),(zp false [3,18] [40] 1 0 (by decide)),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2970,(zp false [6,20,53] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z589,(zp true [25,61] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1412,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 11 2 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z992,(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨Z1588,(zp true [19,25,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z193,(zb 48 0 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z193⟩,⟨Z1163,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨bk107.1.1.2.2.1.2,(zp true [25,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2797 56),(zp false [5,23,39] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1304,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨(R Z2043 u111 111),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2997,(zp false [9,17,20] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z682 16),(zp true [28,62] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1430,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1430,Z1430⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [3,5,6] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨(R (R Z3209 u94 94) u110 110),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 3 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1008,(R (zp true [7,25,31] [] 0 0 (by decide)) u8 8),Z1008,Z1008⟩,⟨Z1609,(zp true [19,35,38] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u102 Z286 102),(zb 57 3 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u102 Z286 102)⟩,⟨Z1183,(zp true [11,19,59] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1858,(zp true [28,31,35] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2843 56),(zp false [5,30,51] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z499,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z499,Z499⟩,⟨(R u30 Z1324 30),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,63] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z780 16),(zp true [38,59] [32] 0 1 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1504,(zp true [14,22,25] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk109.2.1.2.1.1,(zp false [3,6,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3261 u111 111),(zp false [18,20,53] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 27 1 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.2⟩,⟨(R Z1041 u92 92),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u30 Z1626 30),(zp true [22,26,59] [] 0 0 (by decide)),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2669,(zp false [5,17,39] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z341,(zb 61 4 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z341⟩,⟨Z1201,(zp true [11,26,31] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1887,(zp true [31,38,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2865 56),(zp false [5,53,54] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1365,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨(R Z2204 u110 110),(zp false [20,33] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3100 u92 92),(zp false [17,18,54] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z924,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z924,Z924⟩,⟨(R u30 (R u22 Z1524 22) 30),(zp true [14,28,31] [] 0 0 (by decide)),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3294,(zp false [18,39,51] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z971,(R (zp true [7,14,25] [] 0 0 (by decide)) u8 8),Z971,Z971⟩,⟨Z1576,(zp true [14,61,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z179,(zb 41 0 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z179⟩,⟨(R u30 (R u22 Z1110 22) 30),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R Z1754 u38 38),(zp true [25,26,59] [] 0 0 (by decide)),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z398,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),Z398,Z398⟩,⟨Z1276,(zp true [11,35,61] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R (R u102 Z1993 102) u110 110),(zp false [3,33] [40] 1 0 (by decide)),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2979,(zp false [6,23,53] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [26,31] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1418,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨bk43.2.1.2.1.2.1,(zp false [30,51] [40] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3158,(zp false [17,24,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 2 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z996,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z996,Z996⟩,⟨Z1592,(zp true [19,26,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.2.1.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 3 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1167,(zp true [11,14,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk107.1.2.1.1.1,(zp true [26,28,61] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2829,(zp false [5,23,57] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z471,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z471,Z471⟩,⟨(R u30 Z1308 30),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2048 u111 111),(zp false [5,53] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z724,(zp true [31,38] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1434,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1434,Z1434⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3232,(zp false [17,51,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 1 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1019,(R (zp true [7,25,62] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨Z1613,(zp true [19,38,59] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z320,(zb 59 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z320⟩,⟨Z1187,(zp true [11,22,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1869,(zp true [28,31,61] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2847 56),(zp false [5,33,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1342,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3065,(zp false [9,39,51] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(zp true [41,62] [32] 0 1 (by decide)),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1509,(zp true [14,22,38] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.2.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3265,(zp false [18,23,51] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z139,(zb 29 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z139⟩,⟨Z1082,(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),Z1082,Z1082⟩,⟨(R u30 (R u16 Z1637 16) 30),(zp true [22,31,35] [] 0 0 (by decide)),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R Z2676 u120 120),(zp false [5,17,57] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z346,(zb 62 2 (by decide)),Z346,Z346⟩,⟨(R u56 (R u22 Z1214 22) 56),(zp true [11,26,59] [] 0 0 (by decide)),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨bk45.1.2.1.1.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,9,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [19,31] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1385,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk43.2.1.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3104 u92 92),(zp false [17,20,30] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z931 u86 86),(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u30 (R u22 Z1528 22) 30),(zp true [14,31,35] [] 0 0 (by decide)),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨bk113.1.1.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3303,(zp false [18,51,54] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 5 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z983,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z983,Z983⟩,⟨Z1580,(zp true [19,22,31] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z185,(zb 41 5 (by decide)),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z185⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u102 Z1770 102),(zp true [25,28,61] [] 0 0 (by decide)),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u102 Z2768 102),(zp false [5,20,53] [] 0 0 (by decide)),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z403 u80 80),(zp true [11,28] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1283,(zp true [11,41,61] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2006,(zp false [3,57] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2988,(zp false [6,33,39] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1422,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk43.2.1.1.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3179,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 15 3 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1000,(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),Z1000,Z1000⟩,⟨Z1601,(zp true [19,28,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2575,(zp false [3,54,63] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 55 0 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1175,(zp true [11,19,22] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1840,(zp true [26,31,41] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2833,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z478,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z478,Z478⟩,⟨(R u30 Z1312 30),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u112 (R u102 Z2077 102) 112),(zp false [6,20] [40] 1 0 (by decide)),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z764,(zp true [31,61] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1438,(zp true [14,19,22] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3239,(zp false [17,53,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 1 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1028,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1028,Z1028⟩,⟨Z1617,(zp true [19,59,61] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u56 Z2645 56),(zp false [5,9,63] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z330,(zb 59 4 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),Z330⟩,⟨Z1191,(zp true [11,22,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1877,(zp true [28,41,61] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2853 56),(zp false [5,33,63] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [14,28] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2176,(zp false [18,20] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z3074,(zp false [9,54,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1515 u94 94),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 Z2478 112),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3271,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(m.conC 5 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨(R Z1090 u86 86),(R (zp true [7,35,61] [] 0 0 (by decide)) u8 8),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1660,(zp true [22,31,61] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2681,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z350,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),Z350,Z350⟩,⟨Z1233,(zp true [11,28,35] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨bk109.1.1.2.2.2.1,(zp true [31,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z559,(zp true [22,31] [32] 0 0 (by decide)),Z559,Z559⟩,⟨Z1400,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z936,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u8 8) u78 78),Z936,Z936⟩,⟨(R u30 Z1532 30),(zp true [14,31,61] [] 0 0 (by decide)),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3317,(zp false [18,53,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 9 3 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z988,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z988,Z988⟩,⟨Z1584,(zp true [19,25,28] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z189,(zb 44 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z189⟩,⟨Z1158,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1781,(zp true [25,31,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u56 Z2790 56),(zp false [5,23,24] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1290,(zp true [11,61,62] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2020,(zp false [5,18] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2993,(zp false [6,51,53] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,38] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1426,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1426,Z1426⟩,⟨bk107.2.1.2.2.1.1,(zp false [51,63] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3195,(zp false [17,33,39] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 4 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1004,(R (zp true [7,22,41] [] 0 0 (by decide)) u8 8),Z1004,Z1004⟩,⟨Z1605,(zp true [19,31,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z244,(m.conC 9 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),Z244⟩,⟨Z1179,(zp true [11,19,31] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1849,(zp true [26,41,61] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2837 u120 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z485,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),Z485,Z485⟩,⟨(R u30 Z1318 30),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u112 (R u102 Z2086 102) 112),(zp false [9,23] [40] 1 0 (by decide)),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1468 30),(zp true [14,19,38] [] 0 0 (by decide)),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk109.1.2.2.1.1,(zp false [3,5,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3246,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 0 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨(R Z1037 u92 92),(R (zp true [7,28,59] [] 0 0 (by decide)) u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1622,(zp true [22,25,61] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2652,(zp false [5,17,24] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z334,(zb 61 0 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z334⟩,⟨Z1197,(zp true [11,25,31] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1882,(zp true [31,35,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2859 56),(zp false [5,51,53] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2197,(zp false [20,23] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z3078,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3078,Z3078⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u30 Z1520 30),(zp true [14,26,31] [] 0 0 (by decide)),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp false [3,17,53] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3279 56),(zp false [18,30,54] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 33 5 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (zp true [7,38,61] [] 0 0 (by decide)) u8 8),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [22,35,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.2.1.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z382,(R (zp true [7,25] [16] 1 0 (by decide)) u8 8),Z382,Z382⟩,⟨(R (R Z1250 u86 86) u120 120),(zp true [11,28,62] [] 0 0 (by decide)),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u102 Z1976 102),(zp true [38,61,62] [] 0 0 (by decide)),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2959,(zp false [6,20,23] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z576 16),(zp true [25,28] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1408 u92 92),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [17,23,33] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z958,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u78 78),Z958,Z958⟩,⟨(R u30 (R u22 Z1536 22) 30),(zp true [14,35,62] [] 0 0 (by decide)),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨bk113.1.1.2.1.1,(zp false [3,20,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3322,(zp false [20,23,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
