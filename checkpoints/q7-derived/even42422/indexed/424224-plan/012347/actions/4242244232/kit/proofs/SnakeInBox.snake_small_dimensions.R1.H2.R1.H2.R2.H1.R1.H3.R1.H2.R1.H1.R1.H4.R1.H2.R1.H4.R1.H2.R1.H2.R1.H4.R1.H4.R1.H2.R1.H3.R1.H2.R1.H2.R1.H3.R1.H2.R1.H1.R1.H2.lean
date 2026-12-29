import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27442 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207141) (lf 3589) (lf 3589)) (node (lf 10069198377856014) (lf 7893826718952472) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 21723960603676) (lf 6202638236395528) (lf 21723960603676) (lf 21723960603676)) (lf 25475669)) (node (node (lf 9290325648739332) (lf 221519) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 119433) (lf 58769436) (lf 119433) (lf 119433)) (node (lf 101959) (lf 8386818906552334) (lf 101959) (lf 101959)) (lf 64346853)) (node (node (lf 27829018247) (lf 13426107645976) (lf 27829018247) (lf 27829018247)) (node (lf 32124526251) (lf 6556824327711796) (lf 32124526251) (lf 32124526251)) (node (lf 7754883078391948) (lf 8386822127777830) (lf 7754883078391948) (lf 7754883078391948)) (lf 32139746991)) (node (node (lf 28635902613) (lf 58769475) (lf 28635902613) (lf 28635902613)) (node (lf 10844766129644564) (lf 14181208202298) (lf 10844766129644564) (lf 10844766129644564)) (lf 8600134121530564) (lf 33618516156))) (node (node (node (lf 75399) (lf 197939) (lf 75399) (lf 75399)) (node (lf 30241272465) (lf 7895888303269912) (lf 30241272465) (lf 30241272465)) (node (lf 8740695583) (lf 8385993467518984) (lf 8740695583) (lf 8740695583)) (lf 115423)) (node (node (lf 3938827) (lf 213345) (lf 3938827) (lf 3938827)) (node (lf 46487205) (lf 6556821374921758) (lf 46487205) (lf 46487205)) (node (lf 14112033289) (lf 8174888844025876) (lf 14112033289) (lf 14112033289)) (lf 61197991)) (node (node (lf 10876099081) (lf 51199006) (lf 10876099081) (lf 10876099081)) (node (lf 40818991662) (lf 27427641396) (lf 40818991662) (lf 40818991662)) (node (lf 32132404879) (lf 8386823469955120) (lf 32132404879) (lf 32132404879)) (lf 125557)) (node (node (lf 14429703) (lf 10464719286288) (lf 14429703) (lf 14429703)) (node (lf 10915272581735446) (lf 14182013508672) (lf 10915272581735446) (lf 10915272581735446)) (lf 111303) (lf 31769153))) (node (node (node (lf 37032581) (lf 219451) (lf 37032581) (lf 37032581)) (node (lf 84517) (lf 21237873692) (lf 84517) (lf 84517)) (node (lf 98881) (lf 6624851241478156) (lf 98881) (lf 98881)) (lf 58983)) (node (node (lf 10342373899) (lf 200045) (lf 10342373899) (lf 10342373899)) (node (lf 62225061) (lf 27421874206) (lf 62225061) (lf 62225061)) (node (lf 8177645701662856) (lf 12942925920304) (lf 8177645701662856) (lf 8177645701662856)) (lf 28628523)) (node (node (lf 23798817421) (lf 47744566) (lf 23798817421) (lf 23798817421)) (node (lf 15449483827) (lf 25012237366) (lf 15449483827) (lf 15449483827)) (node (lf 13040390673) (lf 8317830725410876) (lf 13040390673) (lf 13040390673)) (lf 31780407)) (node (node (lf 19253271209992) (lf 12526303603728) (lf 19253271209992) (lf 19253271209992)) (node (lf 98969) (lf 30118297676) (lf 98969) (lf 98969)) (lf 31765065) (lf 203021))) (node (node (node (lf 18632199) (lf 206149) (lf 18632199) (lf 18632199)) (node (lf 5299825684776764422) (lf 48788508) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 13576213061) (lf 8597924872222732) (lf 13576213061) (lf 13576213061)) (lf 124611)) (node (node (lf 6312697351) (lf 221561) (lf 6312697351) (lf 6312697351)) (node (lf 14911036967) (lf 24473267246) (lf 14911036967) (lf 14911036967)) (node (lf 5984586550283113540) (lf 6909078220601380) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 25028547102796)) (node (node (lf 76309) (lf 50415168) (lf 76309) (lf 76309)) (node (lf 8527149196461202) (lf 30112530486) (lf 8527149196461202) (lf 8527149196461202)) (lf 58963) (lf 32298555)) (node (node (lf 41760395) (lf 10878086297624) (lf 41760395) (lf 41760395)) (node (lf 33738290867) (lf 17484844953696) (lf 33738290867) (lf 33738290867)) (lf 42523) (lf 211229)))) (node (node (node (node (lf 9735) (lf 202023) (lf 9735) (lf 9735)) (node (lf 7821947101064334) (lf 7190414149841944) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50690747) (lf 6625950216243208) (lf 50690747) (lf 50690747)) (lf 24422941)) (node (node (lf 9293625259201028) (lf 217429) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 10488934797427722) (lf 66649116) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 60658375) (lf 12940775290900) (lf 60658375) (lf 60658375)) (lf 64342693)) (node (node (lf 7259957204161670) (lf 20432569880) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23533014671) (lf 8949361647578164) (lf 23533014671) (lf 23533014671)) (node (lf 8318658068973708) (lf 12942094923818) (lf 8318658068973708) (lf 8318658068973708)) (lf 34288279215)) (node (node (lf 14592728181394) (lf 17484863044704) (lf 14592728181394) (lf 14592728181394)) (node (lf 47539861) (lf 14593525065786) (lf 47539861) (lf 47539861)) (lf 8600133718083732) (lf 32811104444))) (node (node (node (lf 99979) (lf 212277) (lf 99979) (lf 99979)) (node (lf 15414813339792) (lf 30104666136) (lf 15414813339792) (lf 15414813339792)) (node (lf 17062723103) (lf 7331286930716680) (lf 17062723103) (lf 17062723103)) (lf 115297)) (node (node (lf 19682827) (lf 220075) (lf 19682827) (lf 19682827)) (node (lf 49632933) (lf 12528182651934) (lf 49632933) (lf 49632933)) (node (lf 5912387943877872648) (lf 12251947361300) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 64868007)) (node (node (lf 9575653213215756) (lf 15419380908078) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 40818991632) (lf 8951010915032116) (lf 40818991632) (lf 40818991632)) (node (lf 8389164252632206) (lf 8597929972496434) (lf 8389164252632206) (lf 8389164252632206)) (lf 16271059509)) (node (node (lf 41758355) (lf 10877036149776) (lf 41758355) (lf 41758355)) (node (lf 48064167) (lf 50393152) (lf 48064167) (lf 48064167)) (lf 126663) (lf 201607))) (node (node (node (lf 43326085) (lf 203069) (lf 43326085) (lf 43326085)) (node (lf 10280715586651140) (lf 24190674972) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 17070641) (lf 12940773193740) (lf 17070641) (lf 17070641)) (lf 118501)) (node (node (lf 9434636550935556) (lf 201071) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16243075667108) (lf 28495620126) (lf 16243075667108) (lf 16243075667108)) (node (lf 54368971) (lf 15968193531964) (lf 54368971) (lf 54368971)) (lf 62773995)) (node (node (lf 7330463521249416) (lf 13219146793018) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5516420955310679586) (lf 25817546806) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253883081) (lf 8389848737566780) (lf 30253883081) (lf 30253883081)) (lf 64874167)) (node (node (lf 42283669) (lf 8949631693648912) (lf 42283669) (lf 42283669)) (node (lf 8471737899) (lf 28508203086) (lf 8471737899) (lf 8471737899)) (lf 56994505) (lf 211217))) (node (node (node (lf 43848327) (lf 211273) (lf 43848327) (lf 43848327)) (node (lf 8104935922943110) (lf 14182002491420) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 11428727301) (lf 11289069373454) (lf 11428727301) (lf 11428727301)) (lf 27576901)) (node (node (lf 10615537167) (lf 210303) (lf 10615537167) (lf 10615537167)) (node (lf 8468059687) (lf 7050091930091566) (lf 8468059687) (lf 8468059687)) (node (lf 5984586550283110412) (lf 8386821859342372) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 121579)) (node (node (lf 7121154581) (lf 52528712) (lf 7121154581) (lf 7121154581)) (node (lf 8201201189) (lf 34139077686) (lf 8201201189) (lf 8201201189)) (lf 108179) (lf 128699)) (node (node (lf 12803069781130) (lf 39860248) (lf 12803069781130) (lf 12803069781130)) (node (lf 17205151229098) (lf 14527762571272) (lf 17205151229098) (lf 17205151229098)) (lf 6237280849675981850) (lf 218397)))) (node (node (node (node (lf 34323) (lf 199979) (lf 34323) (lf 34323)) (node (lf 15277104901262) (lf 8949632767390744) (lf 15277104901262) (lf 15277104901262)) (node (lf 50690741) (lf 6204150064894984) (lf 50690741) (lf 50690741)) (lf 115421)) (node (node (lf 38081157) (lf 214359) (lf 38081157) (lf 38081157)) (node (lf 5372024291182003210) (lf 23395327006) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8106588688450694) (lf 6274108103346196) (lf 8106588688450694) (lf 8106588688450694)) (lf 27577927)) (node (node (lf 74257) (lf 17480959458328) (lf 74257) (lf 74257)) (node (lf 12118160657550) (lf 8949636525487156) (lf 12118160657550) (lf 12118160657550)) (node (lf 6020685853485732934) (lf 8386822664648746) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 17486886575278)) (node (node (lf 77335) (lf 99960) (lf 77335) (lf 77335)) (node (lf 49638037) (lf 8952248670928954) (lf 49638037) (lf 49638037)) (lf 45591) (lf 17557085609182))) (node (node (node (lf 68101) (lf 210231) (lf 68101) (lf 68101)) (node (lf 18979) (lf 17475181277208) (lf 18979) (lf 18979)) (node (lf 8471207455) (lf 14311925775368) (lf 8471207455) (lf 8471207455)) (lf 15491736383648)) (node (node (lf 53287563) (lf 207203) (lf 53287563) (lf 53287563)) (node (lf 62225067) (lf 25005945886) (lf 62225067) (lf 62225067)) (node (lf 31329718981) (lf 8175713477752852) (lf 31329718981) (lf 31329718981)) (lf 24755145329764)) (node (node (lf 21647138445) (lf 15419382480948) (lf 21647138445) (lf 21647138445)) (node (lf 50684591) (lf 15417353486388) (lf 50684591) (lf 50684591)) (node (lf 13040393805) (lf 15968178830396) (lf 13040393805) (lf 13040393805)) (lf 64349909)) (node (node (lf 48049799) (lf 8948807059921936) (lf 48049799) (lf 48049799)) (node (lf 50687669) (lf 27701320776) (lf 50687669) (lf 50687669)) (lf 111193) (lf 208131))) (node (node (node (lf 51726981) (lf 213313) (lf 51726981) (lf 51726981)) (node (lf 117413) (lf 14592978742300) (lf 117413) (lf 117413)) (node (lf 25953394848) (lf 6626775386841100) (lf 25953394848) (lf 25953394848)) (lf 117411)) (node (node (lf 38083205) (lf 218023) (lf 38083205) (lf 38083205)) (node (lf 16243075664012) (lf 15414400696350) (lf 16243075664012) (lf 16243075664012)) (node (lf 54367883) (lf 31985818686) (lf 54367883) (lf 54367883)) (lf 65920747)) (node (node (lf 13380115) (lf 48842298) (lf 13380115) (lf 13380115)) (node (lf 32662973107) (lf 14043232376886) (lf 32662973107) (lf 32662973107)) (lf 28105347729) (lf 17487962426550)) (node (node (lf 7610840062175368) (lf 27418204176) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8471209515) (lf 17482429034574) (lf 8471209515) (lf 8471209515)) (lf 56988313) (lf 220433))) (node (node (node (lf 43855495) (lf 211277) (lf 43855495) (lf 43855495)) (node (lf 85641) (lf 17481623703580) (lf 85641) (lf 85641)) (node (lf 28642218693) (lf 6626775655276558) (lf 28642218693) (lf 28642218693)) (lf 28625445)) (node (node (lf 27821153927) (lf 221567) (lf 27821153927) (lf 27821153927)) (node (lf 14914706987) (lf 8950872670771246) (lf 14914706987) (lf 14914706987)) (node (lf 31863445133) (lf 6274935152992294) (lf 31863445133) (lf 31863445133)) (lf 122479)) (node (node (lf 11416119813) (lf 17482178690124) (lf 11416119813) (lf 11416119813)) (node (lf 15717393957) (lf 8950049647657018) (lf 15717393957) (lf 15717393957)) (lf 6128983214411523140) (lf 65922747)) (node (node (lf 9998691925767188) (lf 10878109891608) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17205014647962) (lf 22858999338) (lf 17205014647962) (lf 17205014647962)) (lf 113307) (lf 215327)))) (node (node (node (node (lf 75397) (lf 198961) (lf 75397) (lf 75397)) (node (lf 25946308241) (lf 27420301336) (lf 25946308241) (lf 25946308241)) (node (lf 8740697647) (lf 8385581150655496) (lf 8740697647) (lf 8740697647)) (lf 49759)) (node (node (lf 52765321) (lf 215387) (lf 52765321) (lf 52765321)) (node (lf 49108619) (lf 6767790170073118) (lf 49108619) (lf 49108619)) (node (lf 9816541705) (lf 6626089265810452) (lf 9816541705) (lf 9816541705)) (lf 27037223)) (node (node (lf 6581132809) (lf 83484) (lf 6581132809) (lf 6581132809)) (node (lf 16378768215182) (lf 8950048842350644) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132931275) (lf 6909079831214128) (lf 32132931275) (lf 32132931275)) (lf 64349875)) (node (node (lf 14430743) (lf 66684542) (lf 14430743) (lf 14430743)) (node (lf 93751) (lf 26893914176) (lf 93751) (lf 93751)) (lf 60951) (lf 17557085609182))) (node (node (node (lf 9705989) (lf 220471) (lf 9705989) (lf 9705989)) (node (lf 84643) (lf 14039999593500) (lf 84643) (lf 84643)) (node (lf 17062194735) (lf 8317823746088968) (lf 17062194735) (lf 17062194735)) (lf 54885)) (node (node (lf 44906123) (lf 202089) (lf 44906123) (lf 44906123)) (node (lf 49635981) (lf 7472302250819614) (lf 49635981) (lf 49635981)) (node (lf 7614145052117128) (lf 8177087867297812) (lf 7614145052117128) (lf 7614145052117128)) (lf 61197001)) (node (node (lf 28093784719) (lf 17480966798388) (lf 28093784719) (lf 28093784719)) (node (lf 50684561) (lf 7049680686969910) (lf 50684561) (lf 50684561)) (node (lf 13040393745) (lf 8176268602279996) (lf 13040393745) (lf 13040393745)) (lf 64334517)) (node (node (lf 9857674860046344) (lf 12388864649232) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 93849) (lf 34143796296) (lf 93849) (lf 93849)) (lf 23374361) (lf 198921))) (node (node (node (lf 10228231) (lf 222127) (lf 10228231) (lf 10228231)) (node (lf 10347922430116870) (lf 17479207775260) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 102083) (lf 7331287467587596) (lf 102083) (lf 102083)) (lf 118435)) (node (node (lf 14038137640068) (lf 211321) (lf 14038137640068) (lf 14038137640068)) (node (lf 6589011471) (lf 17475986583582) (lf 6589011471) (lf 6589011471)) (node (lf 14651005509) (lf 12116655890468) (lf 14651005509) (lf 14651005509)) (lf 61707947)) (node (node (lf 47000211) (lf 17480968371258) (lf 47000211) (lf 47000211)) (node (lf 32664022707) (lf 7895892329801782) (lf 32664022707) (lf 32664022707)) (lf 15421268400272) (lf 128635)) (node (node (lf 7616011) (lf 30102568976) (lf 7616011) (lf 7616011)) (node (lf 5660817894048289818) (lf 34146942036) (lf 5660817894048289818) (lf 5660817894048289818)) (lf 63069) (lf 213273))) (node (node (node (lf 3359904263) (lf 210255) (lf 3359904263) (lf 3359904263)) (node (lf 84617) (lf 15421642156060) (lf 84617) (lf 84617)) (node (lf 7473132551373956) (lf 6909075267811342) (lf 7473132551373956) (lf 7473132551373956)) (lf 62247653)) (node (node (lf 23529856651) (lf 37783056) (lf 23529856651) (lf 23529856651)) (node (lf 14910508559) (lf 30110433326) (lf 14910508559) (lf 14910508559)) (node (lf 31867640517) (lf 6909078489036838) (lf 31867640517) (lf 31867640517)) (lf 12886153764588590)) (node (node (lf 4974933053048890372) (lf 55674452) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15719492117) (lf 27429214266) (lf 15719492117) (lf 15719492117)) (lf 32940337861) (lf 64346845)) (node (node (lf 81439) (lf 11977621527576) (lf 81439) (lf 81439)) (node (lf 8202775069) (lf 7327988395808776) (lf 8202775069) (lf 8202775069)) (lf 104091) (lf 198949))))) (node (node (node (node (node (lf 5637) (lf 208165) (lf 5637) (lf 5637)) (node (lf 5155429569463331854) (lf 24467500056) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 21723557160988) (lf 7328538151626760) (lf 21723557160988) (lf 21723557160988)) (lf 25475661)) (node (node (lf 9293624183622660) (lf 211285) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 15966584522888) (lf 30096277532) (lf 15966584522888) (lf 15966584522888)) (node (lf 20746823) (lf 16236883770382) (lf 20746823) (lf 20746823)) (lf 62245573)) (node (node (lf 27829026447) (lf 15419375140888) (lf 27829026447) (lf 27829026447)) (node (lf 23802498703) (lf 7893830477048884) (lf 23802498703) (lf 23802498703)) (node (lf 8317833031813260) (lf 6274935689863210) (lf 8317833031813260) (lf 8317833031813260)) (lf 34288291535)) (node (node (lf 28635900549) (lf 58820192) (lf 28635900549) (lf 28635900549)) (node (lf 10844766129637396) (lf 8951011720338490) (lf 10844766129637396) (lf 10844766129637396)) (lf 7755433910044820) (lf 33618507964))) (node (node (node (lf 99975) (lf 199987) (lf 99975) (lf 99975)) (node (lf 30249665177) (lf 28494047256) (lf 30249665177) (lf 30249665177)) (node (lf 17062723127) (lf 7330599735944200) (lf 17062723127) (lf 17062723127)) (lf 114383)) (node (node (lf 11278859) (lf 215393) (lf 11278859) (lf 11278859)) (node (lf 49636011) (lf 7049402587835422) (lf 49636011) (lf 49636011)) (node (lf 14114132489) (lf 8385995078131732) (lf 14114132489) (lf 14114132489)) (lf 64872167)) (node (node (lf 10884489741) (lf 12530341407790) (lf 10884489741) (lf 10884489741)) (node (lf 40815057936) (lf 14042963941428) (lf 40815057936) (lf 40815057936)) (node (lf 32132402831) (lf 8597929704060976) (lf 32132402831) (lf 32132402831)) (lf 16271074901)) (node (node (lf 40185491) (lf 8947295231422480) (lf 40185491) (lf 40185491)) (node (lf 10915271640894486) (lf 8951012525644864) (lf 10915271640894486) (lf 10915271640894486)) (lf 126681) (lf 197891))) (node (node (node (lf 39129733) (lf 220475) (lf 39129733) (lf 39129733)) (node (lf 20073076245508) (lf 17475986537500) (lf 20073076245508) (lf 20073076245508)) (node (lf 8740698673) (lf 10189289302028) (lf 8740698673) (lf 8740698673)) (lf 58987)) (node (node (lf 3896777221) (lf 203117) (lf 3896777221) (lf 3896777221)) (node (lf 62212749) (lf 14040011151390) (lf 62212749) (lf 62212749)) (node (lf 104011) (lf 25274907708) (lf 104011) (lf 104011)) (lf 29152843)) (node (node (lf 28093784717) (lf 51211318) (lf 28093784717) (lf 28093784717)) (node (lf 7932765715) (lf 12806281786422) (lf 7932765715) (lf 7932765715)) (node (lf 28105874121) (lf 8388199470112828) (lf 28105874121) (lf 28105874121)) (lf 33353319)) (node (node (lf 20574972553) (lf 8949356815739920) (lf 20574972553) (lf 20574972553)) (node (lf 25817606296) (lf 53538892) (lf 25817606296) (lf 25817606296)) (lf 23368217) (lf 208141))) (node (node (node (lf 4722237929827078151) (lf 209221) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 48062119) (lf 24995984412) (lf 48062119) (lf 48062119)) (node (lf 10353936901) (lf 8599299261767692) (lf 10353936901) (lf 10353936901)) (lf 8530729332999330)) (node (node (lf 6316368399) (lf 199555) (lf 6316368399) (lf 6316368399)) (node (lf 8468585999) (lf 12530330135598) (lf 8468585999) (lf 8468585999)) (node (lf 5984022775292528652) (lf 7331290688813092) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 25028547102796)) (node (node (lf 3898878483) (lf 50366016) (lf 3898878483) (lf 3898878483)) (node (lf 8527424074368146) (lf 15417621921846) (lf 8527424074368146) (lf 8527424074368146)) (lf 109267) (lf 130811)) (node (node (lf 49102491) (lf 12389920552984) (lf 49102491) (lf 49102491)) (node (lf 25145726619) (lf 66649208) (lf 25145726619) (lf 25145726619)) (lf 63051) (lf 212253)))) (node (node (node (node (lf 34311) (lf 204071) (lf 34311) (lf 34311)) (node (lf 15277240431766) (lf 7894101596861464) (lf 15277240431766) (lf 15277240431766)) (node (lf 49641141) (lf 7329637663262728) (lf 49641141) (lf 49641141)) (lf 24418845)) (node (node (lf 38081159) (lf 218453) (lf 38081159) (lf 38081159)) (node (lf 10492234943714850) (lf 34124394524) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 52792967) (lf 21513665556) (lf 52792967) (lf 52792967)) (lf 60132005)) (node (node (lf 7259959083474570) (lf 21917397016) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999911) (lf 6768205439726644) (lf 32123999911) (lf 32123999911)) (node (lf 106063) (lf 7331291494119466) (lf 106063) (lf 106063)) (lf 17486886587598)) (node (node (lf 7471476828873860) (lf 61475) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 64318131) (lf 8951424037201978) (lf 64318131) (lf 64318131)) (lf 48729) (lf 130687))) (node (node (node (lf 83603) (lf 214325) (lf 83603) (lf 83603)) (node (lf 15418974878872) (lf 8952244107526168) (lf 15418974878872) (lf 15418974878872)) (node (lf 8471211567) (lf 8175711867140104) (lf 8471211567) (lf 8471211567)) (lf 12391577405141072)) (node (node (lf 37558923) (lf 221537) (lf 37558923) (lf 37558923)) (node (lf 44911245) (lf 8949358694788126) (lf 44911245) (lf 44911245)) (node (lf 31325523653) (lf 8597238751192084) (lf 31325523653) (lf 31325523653)) (lf 60657319)) (node (node (lf 9575653213215752) (lf 51207214) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 90799) (lf 28501387316) (lf 90799) (lf 90799)) (node (lf 8389164117101710) (lf 14317562919986) (lf 8389164117101710) (lf 8389164117101710)) (lf 15729994293)) (node (node (lf 48049811) (lf 6345163505949712) (lf 48049811) (lf 48049811)) (node (lf 48064151) (lf 34141699136) (lf 48064151) (lf 48064151)) (lf 102039) (lf 201987))) (node (node (node (lf 51714693) (lf 197951) (lf 51714693) (lf 51714693)) (node (lf 10280715586651140) (lf 17478939338780) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 21998972991536) (lf 14315162738700) (lf 21998972991536) (lf 21998972991536)) (lf 120549)) (node (node (lf 9434638161548292) (lf 203119) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 16241463478412) (lf 14589766969374) (lf 16241463478412) (lf 16241463478412)) (node (lf 61709003) (lf 16243071440956) (lf 61709003) (lf 61709003)) (lf 65919723)) (node (node (lf 7330465535302796) (lf 13426116558906) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 5516420680164066322) (lf 26891292726) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105872017) (lf 8390123615475772) (lf 28105872017) (lf 28105872017)) (lf 66973415)) (node (node (lf 56963733) (lf 25807585296) (lf 56963733) (lf 56963733)) (node (lf 8202774059) (lf 30118821966) (lf 8202774059) (lf 8202774059)) (lf 56994457) (lf 213265))) (node (node (node (lf 39657095) (lf 213321) (lf 39657095) (lf 39657095)) (node (lf 85669) (lf 50364444) (lf 85669) (lf 85669)) (node (lf 5840188786643076100) (lf 6626088460504078) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 27576869)) (node (node (lf 4866635141830415366) (lf 211867) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6319525391) (lf 25815449646) (lf 6319525391) (lf 6319525391)) (node (lf 28105348805) (lf 8597928093448228) (lf 28105348805) (lf 28105348805)) (lf 62245581)) (node (node (lf 11416121877) (lf 15420594372684) (lf 11416121877) (lf 11416121877)) (node (lf 8201201173) (lf 17479207809078) (lf 8201201173) (lf 8201201173)) (lf 109141) (lf 66975475)) (node (node (lf 8194894349) (lf 20432566296) (lf 8194894349) (lf 8194894349)) (node (lf 17205151229082) (lf 14311929716744) (lf 17205151229082) (lf 17205151229082)) (lf 113363) (lf 220445)))) (node (node (node (node (lf 4650039322884967428) (lf 203051) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 21650813585) (lf 25809682456) (lf 21650813585) (lf 21650813585)) (node (lf 99005) (lf 6626362533106696) (lf 99005) (lf 99005)) (lf 58043085)) (node (node (lf 52761221) (lf 221527) (lf 52761221) (lf 52761221)) (node (lf 49110699) (lf 11978426833950) (lf 49110699) (lf 49110699)) (node (lf 102985) (lf 6625951826855956) (lf 102985) (lf 102985)) (lf 27577895)) (node (node (lf 2285640201) (lf 23396637724) (lf 2285640201) (lf 2285640201)) (node (lf 16378903745702) (lf 7050092735397940) (lf 16378903745702) (lf 16378903745702)) (node (lf 6020121941324106766) (lf 6626917657633840) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17486885526702)) (node (node (lf 6565395) (lf 66649123) (lf 6565395) (lf 6565395)) (node (lf 64322229) (lf 48820282) (lf 64322229) (lf 64322229)) (lf 42567) (lf 34291182814))) (node (node (node (lf 3412485) (lf 213303) (lf 3412485) (lf 3412485)) (node (lf 20003) (lf 12528165338140) (lf 20003) (lf 20003)) (node (lf 17062196783) (lf 16373517941768) (lf 17062196783) (lf 17062196783)) (lf 15491736379552)) (node (node (lf 40705675) (lf 209251) (lf 40705675) (lf 40705675)) (node (lf 62215821) (lf 12803060560926) (lf 62215821) (lf 62215821)) (node (lf 31325522569) (lf 8386819711858708) (lf 31325522569) (lf 31325522569)) (lf 24753131276360)) (node (node (lf 28089589389) (lf 47269428) (lf 28089589389) (lf 28089589389)) (node (lf 46489233) (lf 47247412) (lf 46489233) (lf 46489233)) (node (lf 10892384785) (lf 16243057785916) (lf 10892384785) (lf 10892384785)) (lf 64349877)) (node (node (lf 6414433838244998) (lf 6415944567515152) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 93877) (lf 28506630216) (lf 93877) (lf 93877)) (lf 25473621) (lf 209815))) (node (node (node (lf 6907426824589445) (lf 215361) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 85543) (lf 15417615608860) (lf 85543) (lf 85543)) (node (lf 35395) (lf 6626912825795596) (lf 35395) (lf 35395)) (lf 120551)) (node (node (lf 27552717445) (lf 199029) (lf 27552717445) (lf 27552717445)) (node (lf 89647) (lf 8952244912832542) (lf 89647) (lf 89647)) (node (lf 8247326714725514) (lf 6626091413294116) (lf 8247326714725514) (lf 8247326714725514)) (lf 62772939)) (node (node (lf 13383187) (lf 51213370) (lf 13383187) (lf 13383187)) (node (lf 25146254995) (lf 8950873744513078) (lf 25146254995) (lf 25146254995)) (lf 30253882001) (lf 31780457)) (node (node (lf 79387) (lf 14038132103184) (lf 79387) (lf 79387)) (node (lf 5658706694147429402) (lf 30120394836) (lf 5658706694147429402) (lf 5658706694147429402)) (lf 48733) (lf 202005))) (node (node (node (lf 52252295) (lf 212301) (lf 52252295) (lf 52252295)) (node (lf 119463) (lf 53516316) (lf 119463) (lf 119463)) (node (lf 27567426181) (lf 12113703100430) (lf 27567426181) (lf 27567426181)) (lf 30722629)) (node (node (lf 23529857679) (lf 15419373043728) (lf 23529857679) (lf 23529857679)) (node (lf 14910510607) (lf 7895891256059950) (lf 14910510607) (lf 14910510607)) (node (lf 31864494789) (lf 6626778876502054) (lf 31864494789) (lf 31864494789)) (lf 17074804303)) (node (node (lf 11422415381) (lf 54101582) (lf 11422415381) (lf 11422415381)) (node (lf 15717393941) (lf 26892341306) (lf 15717393941) (lf 15717393941)) (lf 6128138514200037396) (lf 65918651)) (node (node (lf 9998691925767180) (lf 8947708622027800) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 96829) (lf 14525088692272) (lf 96829) (lf 96829)) (lf 128735) (lf 217375)))) (node (node (node (node (lf 83589) (lf 201009) (lf 83589) (lf 83589)) (node (lf 30241275537) (lf 14039205845016) (lf 30241275537) (lf 30241275537)) (node (lf 8740697631) (lf 6626774849970184) (lf 8740697631) (lf 8740697631)) (lf 48719)) (node (node (lf 52769417) (lf 218459) (lf 52769417) (lf 52769417)) (node (lf 61699755) (lf 24200636446) (lf 61699755) (lf 61699755)) (node (lf 14112034313) (lf 11427313634324) (lf 14112034313) (lf 14112034313)) (lf 62771943)) (node (node (lf 10876100105) (lf 99868) (lf 10876100105) (lf 10876100105)) (node (lf 90673) (lf 26890768436) (lf 90673) (lf 90673)) (node (lf 28105873039) (lf 7331292299425840) (lf 28105873039) (lf 28105873039)) (lf 64874163)) (node (node (lf 14429715) (lf 34134097016) (lf 14429715) (lf 14429715)) (node (lf 8470160935) (lf 13769696645184) (lf 8470160935) (lf 8470160935)) (lf 6165082517612825622) (lf 33354337))) (node (node (node (lf 18094597) (lf 210235) (lf 18094597) (lf 18094597)) (node (lf 85667) (lf 14589757504540) (lf 85667) (lf 85667)) (node (lf 17062194719) (lf 8388192490790920) (lf 17062194719) (lf 17062194719)) (lf 58981)) (node (node (lf 53302923) (lf 207209) (lf 53302923) (lf 53302923)) (node (lf 62225073) (lf 25811255326) (lf 62225073) (lf 62225073)) (node (lf 8177095005538440) (lf 12941315307556) (lf 8177095005538440) (lf 8177095005538440)) (lf 31333140680)) (node (node (lf 28097979023) (lf 15419383005238) (lf 28097979023) (lf 28097979023)) (node (lf 50684561) (lf 7190418176373814) (lf 50684561) (lf 50684561)) (node (lf 13040392777) (lf 8317006091683900) (lf 13040392777) (lf 13040392777)) (lf 16868812368052)) (node (node (lf 19253271211028) (lf 8949219376785424) (lf 19253271211028) (lf 19253271211028)) (node (lf 98997) (lf 17481623728200) (lf 98997) (lf 98997)) (lf 25473609) (lf 201993))) (node (node (node (lf 10231303) (lf 198981) (lf 10231303) (lf 10231303)) (node (lf 10351222040579618) (lf 13219120837660) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 104131) (lf 8175712404011020) (lf 104131) (lf 104131)) (lf 124651)) (node (node (lf 73231) (lf 213369) (lf 73231) (lf 73231)) (node (lf 14911036971) (lf 24204830766) (lf 14911036971) (lf 14911036971)) (node (lf 10891856397) (lf 6626916047021092) (lf 10891856397) (lf 10891856397)) (lf 8812479994762410)) (node (node (lf 40709779) (lf 13769707917376) (lf 40709779) (lf 40709779)) (node (lf 32664020627) (lf 28501911606) (lf 32664020627) (lf 32664020627)) (lf 15421268398224) (lf 33355371)) (node (node (lf 15481371) (lf 37810192) (lf 15481371) (lf 15481371)) (node (lf 5660817756472759322) (lf 17483234340948) (lf 5660817756472759322) (lf 5660817756472759322)) (lf 47643) (lf 214297))) (node (node (node (lf 9802355207) (lf 213327) (lf 9802355207) (lf 9802355207)) (node (lf 119461) (lf 55617564) (lf 119461) (lf 119461)) (node (lf 8036082504795268) (lf 7331287736023054) (lf 8036082504795268) (lf 8036082504795268)) (lf 64344805)) (node (node (lf 27824823947) (lf 51191824) (lf 27824823947) (lf 27824823947)) (node (lf 14914706959) (lf 45674542) (lf 14914706959) (lf 14914706959)) (node (lf 29715958413) (lf 7331290957248550) (lf 29715958413) (lf 29715958413)) (lf 12885122300288046)) (node (node (lf 28628560531) (lf 17483252431956) (lf 28628560531) (lf 28628560531)) (node (lf 15717386773) (lf 14043769247802) (lf 15717386773) (lf 15717386773)) (lf 29181184661) (lf 64346813)) (node (node (lf 10069194215795726) (lf 24199063576) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740170269) (lf 6624438387743752) (lf 8740170269) (lf 8740170269)) (lf 128667) (lf 199973))))) (node (node (node (node (node (lf 9733) (lf 197927) (lf 9733) (lf 9733)) (node (lf 21650814607) (lf 12527377345560) (lf 21650814607) (lf 21650814607)) (node (lf 21723960600604) (lf 12940772145160) (lf 21723960600604) (lf 21723960600604)) (lf 25475613)) (node (node (lf 9293625257364484) (lf 212309) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 87595) (lf 17484844941340) (lf 87595) (lf 87595)) (node (lf 5876288089845695494) (lf 12116141563924) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 62245541)) (node (node (lf 6132957785691270) (lf 42807320) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32124526247) (lf 24474840116) (lf 32124526247) (lf 32124526247)) (node (lf 8318658068976780) (lf 6626779413372970) (lf 8318658068976780) (lf 8318658068976780)) (lf 34288291503)) (node (node (lf 12389946041476) (lf 30107562080) (lf 12389946041476) (lf 12389946041476)) (node (lf 49638067) (lf 7895892866672698) (lf 49638067) (lf 49638067)) (lf 8600134121530516) (lf 33616410812))) (node (node (node (lf 75403) (lf 202035) (lf 75403) (lf 75403)) (node (lf 30249665169) (lf 14588961663000) (lf 30249665169) (lf 30249665169)) (node (lf 8740691487) (lf 12937531521032) (lf 8740691487) (lf 8740691487)) (lf 130783)) (node (node (lf 19667467) (lf 217441) (lf 19667467) (lf 19667467)) (node (lf 46487181) (lf 7893827524258846) (lf 46487181) (lf 46487181)) (node (lf 5912387943877872708) (lf 8597101312237588) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 62770887)) (node (node (lf 10884489737) (lf 12805219316782) (lf 10884489737) (lf 10884489737)) (node (lf 20899323730960) (lf 27696077876) (lf 20899323730960) (lf 20899323730960)) (node (lf 8389164252632262) (lf 12943168665650) (lf 8389164252632262) (lf 8389164252632262)) (lf 15733664309)) (node (node (lf 41759383) (lf 37763088) (lf 41759383) (lf 41759383)) (node (lf 10915272581729302) (lf 28504533056) (lf 10915272581729302) (lf 10915272581729302)) (lf 111255) (lf 199555))) (node (node (node (lf 51712645) (lf 198973) (lf 51712645) (lf 51712645)) (node (lf 20079522630178) (lf 45636636) (lf 20079522630178) (lf 20079522630178)) (node (lf 17071677) (lf 7328538688497676) (lf 17071677) (lf 17071677)) (lf 58947)) (node (node (lf 10342375949) (lf 209261) (lf 10342375949) (lf 10342375949)) (node (lf 62225037) (lf 8950870523287582) (lf 62225037) (lf 62225037)) (node (lf 20748875) (lf 13494292351036) (lf 20748875) (lf 20748875)) (lf 29152811)) (node (node (lf 28093784713) (lf 24470417462) (lf 28093784713) (lf 28093784713)) (node (lf 7933290003) (lf 8949636793922614) (lf 7933290003) (lf 7933290003)) (node (lf 30253883085) (lf 8599305704218684) (lf 30253883085) (lf 30253883085)) (lf 33353271)) (node (node (lf 40185493) (lf 25002275856) (lf 40185493) (lf 40185493)) (node (lf 95803) (lf 34144844876) (lf 95803) (lf 95803)) (lf 31765017) (lf 197903))) (node (node (node (lf 37556871) (lf 201031) (lf 37556871) (lf 37556871)) (node (lf 60645031) (lf 17479744648220) (lf 60645031) (lf 60645031)) (node (lf 11427678725) (lf 12940773718030) (lf 11427678725) (lf 11427678725)) (lf 28627557)) (node (node (lf 10611335695) (lf 201607) (lf 10611335695) (lf 10611335695)) (node (lf 14914708015) (lf 25010140206) (lf 14914708015) (lf 14914708015)) (node (lf 5984585725245949964) (lf 8175715625236516) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 48883877964)) (node (node (lf 7121152531) (lf 51216448) (lf 7121152531) (lf 7121152531)) (node (lf 8527424342803602) (lf 8952248134058038) (lf 8527424342803602) (lf 8527424342803602)) (lf 108227) (lf 128755)) (node (node (lf 49100435) (lf 12527360030744) (lf 49100435) (lf 49100435)) (node (lf 33737762475) (lf 28361953288) (lf 33737762475) (lf 33737762475)) (lf 38427) (lf 215325)))) (node (node (node (node (lf 9739) (lf 208167) (lf 9739) (lf 9739)) (node (lf 15277240431758) (lf 25004373016) (lf 15277240431758) (lf 15277240431758)) (node (lf 49641141) (lf 6626087655197704) (lf 49641141) (lf 49641141)) (lf 59095765)) (node (node (lf 52761223) (lf 221525) (lf 52761223) (lf 52761223)) (node (lf 10492233332311050) (lf 6415534129699870) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 60661447) (lf 13490531108884) (lf 60661447) (lf 60661447)) (lf 118375)) (node (node (lf 7259959083474566) (lf 20432586264) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32123999887) (lf 25011713076) (lf 32123999887) (lf 32123999887)) (node (lf 10892381711) (lf 8175716430542890) (lf 10892381711) (lf 10892381711)) (lf 17486886587566)) (node (node (lf 14592727393412) (lf 83576) (lf 14592727393412) (lf 14592727393412)) (node (lf 32930883237) (lf 30113579066) (lf 32930883237) (lf 32930883237)) (lf 45639) (lf 33349183))) (node (node (node (lf 99987) (lf 219445) (lf 99987) (lf 99987)) (node (lf 15418974878864) (lf 39907352) (lf 15418974878864) (lf 15418974878864)) (node (lf 8471211551) (lf 8316449356544008) (lf 8471211551) (lf 8471211551)) (lf 15491736383696)) (node (node (lf 40704651) (lf 197987) (lf 40704651) (lf 40704651)) (node (lf 62215845) (lf 7190414955148318) (lf 62215845) (lf 62215845)) (node (lf 31327621829) (lf 12939142133780) (lf 31327621829) (lf 31327621829)) (lf 119401)) (node (node (lf 9575653213214728) (lf 23396675630) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 50684591) (lf 14592719759412) (lf 50684591) (lf 50684591)) (node (lf 107089) (lf 13494268230716) (lf 107089) (lf 107089)) (lf 13096848487663668)) (node (node (lf 41758343) (lf 23391656976) (lf 41758343) (lf 41758343)) (node (lf 64843443) (lf 27432884296) (lf 64843443) (lf 64843443)) (lf 126615) (lf 203659))) (node (node (node (lf 43330181) (lf 209815) (lf 43330181) (lf 43330181)) (node (lf 92837) (lf 13768341875740) (lf 92837) (lf 92837)) (node (lf 50690721) (lf 6626088192068620) (lf 50690721) (lf 50690721)) (lf 124645)) (node (node (lf 38083211) (lf 205711) (lf 38083211) (lf 38083211)) (node (lf 16243075667084) (lf 8951420279105566) (lf 16243075667084) (lf 16243075667084)) (node (lf 53843595) (lf 16380510395452) (lf 53843595) (lf 53843595)) (lf 62248651)) (node (node (lf 7330465535301768) (lf 15419384053818) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 5516420955041973266) (lf 13768354467894) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 30253883025) (lf 8601229849581628) (lf 30253883025) (lf 30253883025)) (lf 66973367)) (node (node (lf 42283657) (lf 13213498376208) (lf 42283657) (lf 42283657)) (node (lf 8202769947) (lf 54063182) (lf 8202769947) (lf 8202769947)) (lf 59093705) (lf 215313))) (node (node (node (lf 43851399) (lf 214345) (lf 43851399) (lf 43851399)) (node (lf 90791) (lf 17480549957660) (lf 90791) (lf 90791)) (node (lf 5840189336398889988) (lf 6626363338413070) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 30726757)) (node (node (lf 21378702987) (lf 217471) (lf 21378702987) (lf 21378702987)) (node (lf 14910510631) (lf 27426068526) (lf 14910510631) (lf 14910510631)) (node (lf 31863445189) (lf 6274522836128806) (lf 31863445189) (lf 31863445189)) (lf 121573)) (node (node (lf 11422413333) (lf 53560908) (lf 11422413333) (lf 11422413333)) (node (lf 15719492147) (lf 7050093540704314) (lf 15719492147) (lf 15719492147)) (lf 15727897109) (lf 66975467)) (node (node (lf 9996488740972556) (lf 17475181230104) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17205151224986) (lf 15352396292104) (lf 17205151224986) (lf 17205151224986)) (lf 113355) (lf 210207)))) (node (node (node (node (lf 69253) (lf 204075) (lf 69253) (lf 69253)) (node (lf 25946308249) (lf 26883428376) (lf 25946308249) (lf 25946308249)) (node (lf 96949) (lf 11700580930568) (lf 96949) (lf 96949)) (lf 113365)) (node (node (lf 40182409) (lf 210267) (lf 40182409) (lf 40182409)) (node (lf 45962891) (lf 6415946446563358) (lf 45962891) (lf 45962891)) (node (lf 10890808901) (lf 11289874679828) (lf 10890808901) (lf 10890808901)) (lf 29150791)) (node (node (lf 6581132813) (lf 30107549724) (lf 6581132813) (lf 6581132813)) (node (lf 16378903745678) (lf 7190830224801844) (lf 16378903745678) (lf 16378903745678)) (node (lf 6020685853485732878) (lf 12255705457712) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 124531)) (node (node (lf 8139287) (lf 66668158) (lf 8139287) (lf 8139287)) (node (lf 64318117) (lf 34140126266) (lf 64318117) (lf 64318117)) (lf 60999) (lf 34291178718))) (node (node (node (lf 9703941) (lf 214327) (lf 9703941) (lf 9703941)) (node (lf 22051) (lf 13215362726940) (lf 22051) (lf 22051)) (node (lf 17062196767) (lf 7331836686534664) (lf 17062196767) (lf 17062196767)) (lf 15491735330976)) (node (node (lf 44899979) (lf 199017) (lf 44899979) (lf 44899979)) (node (lf 49636005) (lf 8949633572697118) (lf 49636005) (lf 49636005)) (node (lf 31327621769) (lf 8597925945964564) (lf 31327621769) (lf 31327621769)) (lf 12674634408839240)) (node (node (lf 21647138441) (lf 51210292) (lf 21647138441) (lf 21647138441)) (node (lf 98993) (lf 34138553396) (lf 98993) (lf 98993)) (node (lf 13040393801) (lf 16380497263676) (lf 13040393801) (lf 13040393801)) (lf 64342741)) (node (node (lf 78361) (lf 6556682056919056) (lf 78361) (lf 78361)) (node (lf 48065177) (lf 30117249096) (lf 48065177) (lf 48065177)) (lf 23374409) (lf 222127))) (node (node (node (lf 69127) (lf 219457) (lf 69127) (lf 69127)) (node (lf 7394315783) (lf 47737884) (lf 7394315783) (lf 7394315783)) (node (lf 36419) (lf 12938068391948) (lf 36419) (lf 36419)) (lf 124647)) (node (node (lf 53813901) (lf 205173) (lf 53813901) (lf 53813901)) (node (lf 6589011495) (lf 41480222) (lf 6589011495) (lf 6589011495)) (node (lf 105037) (lf 6626366291203108) (lf 105037) (lf 105037)) (lf 62772907)) (node (node (lf 39660179) (lf 25007288378) (lf 39660179) (lf 39660179)) (node (lf 32664021683) (lf 27696602166) (lf 32664021683) (lf 32664021683)) (lf 30253879953) (lf 31779433)) (node (node (lf 8141339) (lf 27686640656) (lf 8141339) (lf 8141339)) (node (lf 5660817894048293930) (lf 8952252160589908) (lf 5660817894048293930) (lf 5660817894048293930)) (lf 47699) (lf 205077))) (node (node (node (lf 6977933276680327) (lf 216397) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 61165193) (lf 17482160576540) (lf 61165193) (lf 61165193)) (node (lf 30791799493) (lf 12251142054926) (lf 30791799493) (lf 30791799493)) (lf 30722597)) (node (node (lf 27824824975) (lf 37766672) (lf 27824824975) (lf 27824824975)) (node (lf 8468057615) (lf 28499814446) (lf 8468057615) (lf 8468057615)) (node (lf 28105345677) (lf 12254363280422) (lf 28105345677) (lf 28105345677)) (lf 17074802255)) (node (node (lf 4973805503337735172) (lf 15421668114516) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8201194005) (lf 13768891338810) (lf 8201194005) (lf 8201194005)) (lf 6128983214411523092) (lf 65923821)) (node (node (lf 5119330265992800268) (lf 7893276963134488) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8740173365) (lf 15349722413104) (lf 8740173365) (lf 8740173365)) (lf 128723) (lf 218399)))) (node (node (node (node (lf 99973) (lf 203057) (lf 99973) (lf 99973)) (node (lf 30249665183) (lf 8950869717981208) (lf 30249665183) (lf 30249665183)) (node (lf 17062723131) (lf 12112897794056) (lf 17062723131) (lf 17062723131)) (lf 65119)) (node (node (lf 7047339141565572) (lf 207763) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31590276779) (lf 12390743697438) (lf 31590276779) (lf 31590276779)) (node (lf 14114132549) (lf 6626776460582932) (lf 14114132549) (lf 14114132549)) (lf 64869095)) (node (node (lf 10884489743) (lf 34142485532) (lf 10884489743) (lf 10884489743)) (node (lf 8737021457) (lf 13768086032436) (lf 8737021457) (lf 8737021457)) (node (lf 32132931271) (lf 8175717235849264) (lf 32132931271) (lf 32132931271)) (lf 65922739)) (node (node (lf 8138247) (lf 7047339124469776) (lf 8138247) (lf 8138247)) (node (lf 10911423350197270) (lf 27430787136) (lf 10911423350197270) (lf 10911423350197270)) (lf 111315) (lf 33354305))) (node (node (node (lf 9710085) (lf 212283) (lf 9710085) (lf 9710085)) (node (lf 87715) (lf 15414394371100) (lf 87715) (lf 87715)) (node (lf 17062190623) (lf 8599298724896776) (lf 17062190623) (lf 17062190623)) (lf 51779)) (node (node (lf 72205) (lf 209257) (lf 72205) (lf 72205)) (node (lf 62218893) (lf 13215377424414) (lf 62218893) (lf 62218893)) (node (lf 8177644761352328) (lf 12941583743014) (lf 8177644761352328) (lf 8177644761352328)) (lf 120427)) (node (node (lf 21647137417) (lf 47737891) (lf 21647137417) (lf 21647137417)) (node (lf 91699) (lf 7260786921075766) (lf 91699) (lf 91699)) (node (lf 10891858449) (lf 8387374836385852) (lf 10891858449) (lf 10891858449)) (lf 126583)) (node (node (lf 9857674860046344) (lf 6556819495873552) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50686617) (lf 27702369356) (lf 50686617) (lf 50686617)) (lf 31769177) (lf 206089))) (node (node (node (lf 18619911) (lf 200005) (lf 18619911) (lf 18619911)) (node (lf 10351220965000198) (lf 14593515615260) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 100933) (lf 8316449893414924) (lf 100933) (lf 100933)) (lf 120515)) (node (node (lf 6312697355) (lf 214393) (lf 6312697355) (lf 6312697355)) (node (lf 8468586023) (lf 12392891181102) (lf 8468586023) (lf 8468586023)) (node (lf 14651005453) (lf 8597240898675748) (lf 14651005453) (lf 14651005453)) (lf 121453)) (node (node (lf 47001235) (lf 15419385626688) (lf 47001235) (lf 47001235)) (node (lf 6556824359486610) (lf 14592988194870) (lf 6556824359486610) (lf 6556824359486610)) (lf 15421267873936) (lf 33355323)) (node (node (lf 15482395) (lf 34129116176) (lf 15482395) (lf 15482395)) (node (lf 25416263339) (lf 58781792) (lf 25416263339) (lf 25416263339)) (lf 42571) (lf 217369))) (node (node (node (lf 3359904261) (lf 215375) (lf 3359904261) (lf 3359904261)) (node (lf 90761) (lf 28485658652) (lf 90761) (lf 90761)) (node (lf 8036632260609156) (lf 8175712672446478) (lf 8036632260609156) (lf 8036632260609156)) (lf 61196997)) (node (node (lf 23529856647) (lf 17480957361168) (lf 23529856647) (lf 23529856647)) (node (lf 23802500775) (lf 34136980526) (lf 23802500775) (lf 23802500775)) (node (lf 31863442061) (lf 8175715893671974) (lf 31863442061) (lf 31863442061)) (lf 34288293583)) (node (node (lf 28635900563) (lf 58769443) (lf 28635900563) (lf 28635900563)) (node (lf 10840916898629652) (lf 8950874281383994) (lf 10840916898629652) (lf 10840916898629652)) (lf 29718055573) (lf 62241469)) (node (node (lf 10069198377858070) (lf 12389938391064) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 11122667829094428) (lf 7328125834763272) (lf 11122667829094428) (lf 11122667829094428)) (lf 8811378329097370) (lf 202021))))) (node (node (node (node (node (lf 5639) (lf 200999) (lf 5639) (lf 5639)) (node (lf 21650812559) (lf 8949357889481752) (lf 21650812559) (lf 21650812559)) (node (lf 50690747) (lf 14315161690120) (lf 50690747) (lf 50690747)) (lf 24422989)) (node (node (lf 9293625259201030) (lf 214357) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 7931188747) (lf 61468) (lf 7931188747) (lf 7931188747)) (node (lf 54366919) (lf 12253580518420) (lf 54366919) (lf 54366919)) (lf 64342725)) (node (node (lf 7258857692533894) (lf 51195928) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32124526223) (lf 12531135441972) (lf 32124526223) (lf 32124526223)) (node (lf 8318657665534092) (lf 12254900151338) (lf 8318657665534092) (lf 8318657665534092)) (lf 32138698415)) (node (node (lf 14588969297028) (lf 30115950688) (lf 14588969297028) (lf 14588969297028)) (node (lf 47539877) (lf 28502960186) (lf 47539877) (lf 47539877)) (lf 8599858840176788) (lf 17212680288444))) (node (node (node (lf 83595) (lf 205107) (lf 83595) (lf 83595)) (node (lf 13215790084240) (lf 8951419473799192) (lf 13215790084240) (lf 13215790084240)) (node (lf 17062723119) (lf 6909074462504968) (lf 17062723119) (lf 17062723119)) (lf 114335)) (node (node (lf 11279883) (lf 218465) (lf 11279883) (lf 11279883)) (node (lf 62218923) (lf 24469072926) (lf 62218923) (lf 62218923)) (node (lf 5911824443228325896) (lf 6626913899537428) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 62770855)) (node (node (lf 9575649051678728) (lf 15416559452206) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 20899323730960) (lf 14180402895924) (lf 20899323730960) (lf 20899323730960)) (node (lf 7825252091006094) (lf 8175717504284722) (lf 7825252091006094) (lf 7825252091006094)) (lf 16271067733)) (node (node (lf 48050839) (lf 21244165136) (lf 48050839) (lf 48050839)) (node (lf 5588619561848556566) (lf 30115151936) (lf 5588619561848556566) (lf 5588619561848556566)) (lf 126675) (lf 199939))) (node (node (node (lf 39131781) (lf 199997) (lf 39131781) (lf 39131781)) (node (lf 20079518696452) (lf 47212572) (lf 20079518696452) (lf 20079518696452)) (node (lf 17071665) (lf 8595176093132812) (lf 17071665) (lf 17071665)) (lf 6381115388755739682)) (node (node (lf 9431338016052228) (lf 197999) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 12942928595084) (lf 27690310686) (lf 12942928595084) (lf 12942928595084)) (node (lf 20747787) (lf 14318926078012) (lf 20747787) (lf 20747787)) (lf 28087851)) (node (node (lf 6203464102779016) (lf 26220228662) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 5514450355327091730) (lf 7050093003833398) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105874065) (lf 8319479992864828) (lf 28105874065) (lf 28105874065)) (lf 66973427)) (node (node (lf 42283671) (lf 12801181512720) (lf 42283671) (lf 42283671)) (node (lf 8471737907) (lf 17482160599116) (lf 8471737907) (lf 8471737907)) (lf 59093717) (lf 200975))) (node (node (node (lf 39654023) (lf 206151) (lf 39654023) (lf 39654023)) (node (lf 48057991) (lf 13769684058140) (lf 48057991) (lf 48057991)) (node (lf 13578312261) (lf 6625951021549582) (lf 13578312261) (lf 13578312261)) (lf 30724709)) (node (node (lf 10615529999) (lf 213919) (lf 10615529999) (lf 10615529999)) (node (lf 14911036943) (lf 12805208044590) (lf 14911036943) (lf 14911036943)) (node (lf 5984586550283113484) (lf 8316453114640420) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 62248653)) (node (node (lf 11416119827) (lf 26222850112) (lf 11416119827) (lf 11416119827)) (node (lf 92725) (lf 47771702) (lf 92725) (lf 92725)) (lf 124627) (lf 128747)) (node (node (lf 49100427) (lf 15413589063704) (lf 49100427) (lf 49100427)) (node (lf 12944407090330) (lf 14311926571016) (lf 12944407090330) (lf 12944407090330)) (lf 63003) (lf 217373)))) (node (node (node (node (lf 34315) (lf 197931) (lf 34315) (lf 34315)) (node (lf 15277240429710) (lf 12802255254552) (lf 15277240429710) (lf 15277240429710)) (node (lf 96955) (lf 7329775102217224) (lf 96955) (lf 96955)) (lf 59095757)) (node (node (lf 20573393541) (lf 210263) (lf 20573393541) (lf 20573393541)) (node (lf 10492234942923786) (lf 6556271619103774) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 54365831) (lf 15964432289812) (lf 54365831) (lf 54365831)) (lf 29151847)) (node (node (lf 7259959083209862) (lf 26212364312) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32123997839) (lf 12806013350964) (lf 32123997839) (lf 32123997839)) (node (lf 14919441935) (lf 8316453919946794) (lf 14919441935) (lf 14919441935)) (lf 16455422287022)) (node (node (lf 14592728181380) (lf 61507) (lf 14592728181380) (lf 14592728181380)) (node (lf 49638053) (lf 15418158792762) (lf 49638053) (lf 49638053)) (lf 61017) (lf 6885977045520137278))) (node (node (node (lf 6836920372497540) (lf 220469) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15418974875792) (lf 34131213336) (lf 15418974875792) (lf 15418974875792)) (node (lf 17062196791) (lf 8386818101245960) (lf 17062196791) (lf 17062196791)) (lf 7931769028452512)) (node (node (lf 44898955) (lf 200035) (lf 44898955) (lf 44898955)) (node (lf 49632909) (lf 7894102402167838) (lf 49632909) (lf 49632909)) (node (lf 28104297097) (lf 7331288541329428) (lf 28104297097) (lf 28104297097)) (lf 16267921993)) (node (node (lf 19499129481) (lf 26218131502) (lf 19499129481) (lf 19499129481)) (node (lf 46489233) (lf 30112006196) (lf 46489233) (lf 46489233)) (node (lf 10892384841) (lf 14318905097276) (lf 10892384841) (lf 10892384841)) (lf 13096641922902068)) (node (node (lf 48053911) (lf 11976547785744) (lf 48053911) (lf 48053911)) (node (lf 16929599868054) (lf 14045648296008) (lf 16929599868054) (lf 16929599868054)) (lf 8670640303869078) (lf 206083))) (node (node (node (lf 51718789) (lf 211265) (lf 51718789) (lf 51718789)) (node (lf 84613) (lf 14043220831260) (lf 84613) (lf 84613)) (node (lf 50684577) (lf 6626363069977612) (lf 50684577) (lf 50684577)) (lf 117443)) (node (node (lf 27552717451) (lf 209263) (lf 27552717451) (lf 27552717451)) (node (lf 16243074091148) (lf 30106239006) (lf 16243074091148) (lf 16243074091148)) (node (lf 61710027) (lf 16792827258940) (lf 61710027) (lf 61710027)) (lf 62248619)) (node (node (lf 75283) (lf 48788515) (lf 75283) (lf 75283)) (node (lf 25146780339) (lf 27428165686) (lf 25146780339) (lf 25146780339)) (lf 30253882057) (lf 64868023)) (node (node (lf 56967833) (lf 26881331216) (lf 56967833) (lf 56967833)) (node (lf 16524801579) (lf 34145369166) (lf 16524801579) (lf 16524801579)) (lf 59093657) (lf 216337))) (node (node (node (lf 52240007) (lf 216393) (lf 52240007) (lf 52240007)) (node (lf 61170343) (lf 52465692) (lf 61170343) (lf 61170343)) (node (lf 5840189336935760900) (lf 11701386236942) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 28625477)) (node (node (lf 21378702983) (lf 219519) (lf 21378702983) (lf 21378702983)) (node (lf 8468059663) (lf 14042158635054) (lf 8468059663) (lf 8468059663)) (node (lf 27567950477) (lf 6626366559638566) (lf 27567950477) (lf 27567950477)) (lf 121549)) (node (node (lf 7121152517) (lf 53577292) (lf 7121152517) (lf 7121152517)) (node (lf 7126927893) (lf 25818595386) (lf 7126927893) (lf 7126927893)) (lf 15725791765) (lf 66975419)) (node (node (lf 9998687764228108) (lf 21246262296) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8809037429298330) (lf 28361959444) (lf 8809037429298330) (lf 8809037429298330)) (lf 128733) (lf 213279)))) (node (node (node (node (lf 71301) (lf 208171) (lf 71301) (lf 71301)) (node (lf 30241275545) (lf 13764327936024) (lf 30241275545) (lf 30241275545)) (node (lf 8740697655) (lf 7330049980126216) (lf 8740697655) (lf 8740697655)) (lf 113357)) (node (node (lf 27017945737) (lf 212315) (lf 27017945737) (lf 27017945737)) (node (lf 61693611) (lf 6556683935967262) (lf 61693611) (lf 61693611)) (node (lf 14112034373) (lf 8596276678510612) (lf 14112034373) (lf 14112034373)) (lf 29150759)) (node (node (lf 10876100109) (lf 30115938332) (lf 10876100109) (lf 10876100109)) (node (lf 16378903743630) (lf 25817022516) (lf 16378903743630) (lf 16378903743630)) (node (lf 6020685853485730830) (lf 12942900230192) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 30729779)) (node (node (lf 6565383) (lf 66649155) (lf 6565383) (lf 6565383)) (node (lf 8597930391455892) (lf 17479744679994) (lf 8597930391455892) (lf 8597930391455892)) (lf 36375) (lf 34290130142))) (node (node (node (lf 18092549) (lf 219447) (lf 18092549) (lf 18092549)) (node (lf 26147) (lf 13765120637980) (lf 26147) (lf 26147)) (node (lf 8470158879) (lf 8177086256685064) (lf 8470158879) (lf 8470158879)) (lf 52837)) (node (node (lf 53288587) (lf 201065) (lf 53288587) (lf 53288587)) (node (lf 46484109) (lf 7190827272011806) (lf 46484109) (lf 46484109)) (node (lf 8177645701663940) (lf 16787446987796) (lf 8177645701663940) (lf 8177645701663940)) (lf 61198025)) (node (node (lf 23798817423) (lf 26219704372) (lf 23798817423) (lf 23798817423)) (node (lf 90769) (lf 17478939373620) (lf 90769) (lf 90769)) (node (lf 10892382737) (lf 7331843665856572) (lf 10892382737) (lf 10892382737)) (lf 64342709)) (node (node (lf 19244814706696) (lf 24196966416) (lf 19244814706696) (lf 19244814706696)) (node (lf 98999) (lf 52490312) (lf 98999) (lf 98999)) (lf 31765077) (lf 216327))) (node (node (node (lf 3936775) (lf 220481) (lf 3936775) (lf 3936775)) (node (lf 13838868007) (lf 24459111452) (lf 13838868007) (lf 13838868007)) (node (lf 101059) (lf 6909074999375884) (lf 101059) (lf 101059)) (lf 118467)) (node (node (lf 53811845) (lf 203659) (lf 53811845) (lf 53811845)) (node (lf 8468586027) (lf 34132786206) (lf 8468586027) (lf 8468586027)) (node (lf 10354461197) (lf 6626778608066596) (lf 10354461197) (lf 10354461197)) (lf 65918635)) (node (node (lf 40708755) (lf 26221277242) (lf 40708755) (lf 40708755)) (node (lf 25146779283) (lf 8951011183467574) (lf 25146779283) (lf 25146779283)) (lf 14390073069712) (lf 13237654830239832)) (node (node (lf 7616019) (lf 28491950096) (lf 7616019) (lf 7616019)) (node (lf 5660817894048293914) (lf 55636052) (lf 5660817894048293914) (lf 5660817894048293914)) (lf 47691) (lf 211225))) (node (node (node (lf 70153) (lf 218445) (lf 70153) (lf 70153)) (node (lf 90789) (lf 54041628) (lf 90789) (lf 90789)) (node (lf 28641168005) (lf 12938336827406) (lf 28641168005) (lf 28641168005)) (lf 26511909)) (node (node (lf 27829019279) (lf 42803216) (lf 27829019279) (lf 27829019279)) (node (lf 14914706983) (lf 8951422426589230) (lf 14914706983) (lf 14914706983)) (node (lf 31864494733) (lf 12941558052902) (lf 31864494733) (lf 31864494733)) (lf 17074789935)) (node (node (lf 4974933052512019460) (lf 55658068) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15719492133) (lf 8950599403475002) (lf 15719492133) (lf 15719492133)) (lf 6128982939130169364) (lf 65919677)) (node (node (lf 9998691925764108) (lf 23393754136) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8740173341) (lf 6624300948789256) (lf 8740173341) (lf 8740173341)) (lf 128715) (lf 220447)))) (node (node (node (node (lf 71303) (lf 208177) (lf 71303) (lf 71303)) (node (lf 25946305169) (lf 27688737816) (lf 25946305169) (lf 25946305169)) (node (lf 8740695599) (lf 7330462296989704) (lf 8740695599) (lf 8740695599)) (lf 48671)) (node (node (lf 71179) (lf 211297) (lf 71179) (lf 71179)) (node (lf 8245948290253962) (lf 8949221255833630) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 10890807817) (lf 7330463907602452) (lf 10890807817) (lf 10890807817)) (lf 61198023)) (node (node (lf 6581131785) (lf 42810398) (lf 6581131785) (lf 6581131785)) (node (lf 20899323730960) (lf 8950598598168628) (lf 20899323730960) (lf 20899323730960)) (node (lf 32132931215) (lf 8316454725253168) (lf 32132931215) (lf 32132931215)) (lf 8813030826419378)) (node (node (lf 14433815) (lf 20438855696) (lf 14433815) (lf 14433815)) (node (lf 10915272581735462) (lf 27699223616) (lf 10915272581735462) (lf 10915272581735462)) (lf 114393) (lf 33342017))) (node (node (node (lf 18106885) (lf 215355) (lf 18106885) (lf 18106885)) (node (lf 91811) (lf 41434140) (lf 91811) (lf 91811)) (node (lf 5733016363415923758) (lf 6624438924614668) (lf 5733016363415923758) (lf 5733016363415923758)) (lf 54887)) (node (node (lf 3896777227) (lf 199021) (lf 3896777227) (lf 3896777227)) (node (lf 49629837) (lf 13765133242398) (lf 49629837) (lf 49629837)) (node (lf 8177645701663880) (lf 12942120613930) (lf 8177645701663880) (lf 8177645701663880)) (lf 29153899)) (node (node (lf 28089588361) (lf 47793718) (lf 28089588361) (lf 28089588361)) (node (lf 7933291059) (lf 7894105623393334) (lf 7933291059) (lf 7933291059)) (node (lf 13040392721) (lf 8177093236006972) (lf 13040392721) (lf 13040392721)) (lf 33354359)) (node (node (lf 19253271211016) (lf 24465402896) (lf 19253271211016) (lf 19253271211016)) (node (lf 92825) (lf 28507678796) (lf 92825) (lf 92825)) (lf 25473561) (lf 199949))) (node (node (node (lf 10235399) (lf 202053) (lf 10235399) (lf 10235399)) (node (lf 10351222038742022) (lf 15418152481820) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 11428729413) (lf 8386818638116876) (lf 11428729413) (lf 11428729413)) (lf 120483)) (node (node (lf 10607664651) (lf 215971) (lf 10607664651) (lf 10607664651)) (node (lf 6589009423) (lf 6556823522405422) (lf 6589009423) (lf 6589009423)) (node (lf 14649952781) (lf 12941289617444) (lf 14649952781) (lf 14649952781)) (lf 48883881060)) (node (node (lf 47003283) (lf 50364451) (lf 47003283) (lf 47003283)) (node (lf 8527424343074466) (lf 8951423500331062) (lf 8527424343074466) (lf 8527424343074466)) (lf 43603) (lf 32302651)) (node (node (lf 41760403) (lf 17474107535376) (lf 41760403) (lf 41760403)) (node (lf 25416263323) (lf 34150087776) (lf 25416263323) (lf 25416263323)) (lf 63059) (lf 220441))) (node (node (node (lf 9804456457) (lf 216399) (lf 9804456457) (lf 9804456457)) (node (lf 119473) (lf 17483234322460) (lf 119473) (lf 119473)) (node (lf 8036632797480068) (lf 8316450161850382) (lf 8036632797480068) (lf 8036632797480068)) (lf 61196965)) (node (node (lf 27824823943) (lf 11979106311192) (lf 27824823943) (lf 27824823943)) (node (lf 23802500751) (lf 17478134067246) (lf 23802500751) (lf 23802500751)) (node (lf 8318658068976836) (lf 8316453383075878) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288293551)) (node (node (lf 28628560517) (lf 58803808) (lf 28628560517) (lf 28628560517)) (node (lf 10844766129644580) (lf 27697650746) (lf 10844766129644580) (lf 10844766129644580)) (lf 32939281045) (lf 33618516188)) (node (node (lf 10069198377858062) (lf 6556820569615384) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 21723960603700) (lf 11015016163336) (lf 21723960603700) (lf 21723960603700)) (lf 113245) (lf 204069))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154855a614936a61c5bdf0a4822a4db536b13b983e35f9bb613d986e33284ee6f3983d4d5ce3261e4c7731d98461c3936a4d58c76611870e1a08526586536b31d98461c384d66079bde4da9c19708d852707c8861ff536b5fe868213b983e15585265fc829208a9369706c5564225bdf1c384d6607868213b983e186986216e95b54d5c4ee60f84d6607868261d85c256d508b5fc868213b983e5fe829208a85be4d54c77135981e4229c1a13d986e135981e34984661a086926e7868e31d8c8638b9806004987a02684be402855a1558f4a61c97f245f9bdd706c4d660784f661b8d264108f4a45f916a156855661c97f23328d662498dca26a89be6e598691fec2ea1fe9c170da9c132208785703d08a12d5c0b36b8bf9701d1ae4615c036f1864d6ffcad62b7986a6fec8ae6fdc9fa23f5bf3226980d27ccb922c249db27c89da2fe4fbf47190413dacf6a3ef4f1339789aa6fc4f033c08bde3c45bf32b58ade23f98696fbc0de2d75be322b88fd6f3cdbe1909bbe4604803360846a05189be2005bbf47290356dcc5a613b983e11c85c216f98765fe816a38948036dc85191a0c8021a084ee6f3982e13584f66d4986e6f6985215f85825fc98720518d823329bbe1465bdb1e498616f4d82e13b84d613d981e6d4986e34984b66e985196f3c49e20086821568552155987261497f26f398461b59bd21b6867e601987a13584f66f6981e61b8d2612d8cca406918b3728f673d991896f3c8021a087ea1e286ce13b983e11c9be20ac98061bc987a38c84d613d86be607986e1cc9bcd6f8c8021a087ea1e286ce13b983e11c86ba1cc84d613d981e61b9bcf6188d2616e9be219050b74719009200c4666f346836f48802611868215490b56e2c9aa6e25beb4028f4a45f8dbd42dc4ee60f84f661b9852135981e34990b612d900a3d290321909bb7221986142dc4d6607908b1cd98611a0c4f661b84d66078d266f48802611982e6ec9bae1a090223d4900e12e801642298723329165422c4d660784f661b8d266f4982e6eb90223d4900e12e8016000901e3d28802611849e13b983e160858661497f21b586da601987a422986a3779b39422d0b61b38cd242288de2b5980e0e4831d422d08a40c9bb61fd818a18f5be73bd98716f8d03a12d8f5b3d69011459dbba360902e3238f664595bdf3709bdb26a89be6ce98696f4dbd26185bd70e4980d6f4c4ee60f85ba6f3c4d66075bbb3608515200c80260186ce13b983e6ee982e1359bb26d487326eb901e3d2903219088826f0d80e0e48785365cd963668bf96ecd82e13b9bb16eec80260182b202686ce11c9bc26ee86b96f0c55261482b202684ee60f847214c98622219bc2330805e02a84d613d981e61b85ba34984ba6f2c6426f1d00a47190316f0c2b202686ce11c9aa26eec7720c2480313b983e6ee982e154855661497f20f584d6607986216e888619090363d4908e2005bbb14284ee13584f66d4986e6ee98723608cca1459bbf4078f4a45f9ad96eec4ee60f858216198525fc9baa4078f4a40c88921905bb722488016ecc4d613d981e6d4986e34984b64038f524089baf6ea85165fc8d8216198716eac1461445ba74039ba347290216e7c2a21a35b9b0f581461fe85126e390896e5c8ae0288d1623d5b9322b80a234588f96e3d1c64074a1340391ca4114a072848bda281431701089160c58ba225f5b8b45f8dc56e1d1ae42f5b8338c86c56dfd1866ded1ae3fe5b77338807a1255b73370901e471917d6dbcc1a2e38c5d6dac46a02d85d612e5b673e49b634758fd96d7ccfa35d58673418efd086cb363f891be4484217085803e086584356a93b607297991c6ce321c68e7560ed81661486ea60158334dc93fa03f963960ac0b234984b9608d82260a983a178984160ac5b616b9865608d82260c85ca60a5b5b05a8d9e14f5b5746890dd6d4d81e60f85aa60b5b4f3108b9a2aa8c5d6d2c63a4fb5b473108ac62e38b5d6d0cc422a2899229349631859b3d255c9622558b5d6cfcdaa3874ee73b98ee233149830f0805d25dc9822d089756cec8ae2bf8d0e23f5b373338eaa35a4da33698da22fe5b3347391096cbcc122b99b2b0f79b274439b2346f8fc96c7cc0a0f78c566c6cfc647391416c5c7f62255b1326289c56c3cb9a3108a926bf8bda3165b0b34d8e196c1cc4624389922a18a4d6c0ced2149881e1f65aff2439afb3108a922935af73b78f296bccc422a78c1e3165aef3b48f0d6bad83660685ba6124e2736a853d388ce263298e216b9c37e6b8cfda4758fad477cfea45491dd6b7c3b61fc87ad1f4cdb22fe47cf1f48bf61f35adb3608dbd6b5cd1e3628df56b4c3520ef84216b3c61e1345acb33d8d75373cdce3758cc56b1cc3e0ea9aad6b0cdd23768cc56afc3c61055abb20b9ab719f87416acc3320b683796abc8420584ba704a83a12c5cabe2c58ba62ba5aab29f93b5058c33e0fe415b05681622fe5aa711a85e21e485156a8c2b21b05a9f118848d) (ReplayFast.packedGroup 6 0x5f680be4718ff216298521c2879e1238062000800601f807a01c986a60197f222b82b20c2831a0e5838a0e48afa1b18c9a38e8e360568b5e017891603788f62778bfa1ef841e0f446c70ac847e00598161189aa21b187321e287ba12c982e4039ba2144479f005981633a987a00598163389be5162c01660584621f9858a61e87161e79872338848a123983a018807e0ac8f4a61a479f11f8e323d48716005981611897d25f68d021e68486123983a33b8cd66a8986a61b875a22b809e2bf895623e479b3408016605806201f807a01c986a60197f222b8afe6fd458b1188cea1bb848902fd81e60f867a11f80166058462402901e45c858a1b387121c28716601985261e807a1218ffa46b91866e6880a60b9c0e1e787921e69c1e0059816118807a1218ffe46691aa33a97d65f39c221468c7e3218d8e12d84ba3968e5e02f8e822b687422f49066473912d708c0166058cea118800e05184ba5fc8c823498e5e61b8ade33c986a0259bfd707c0166058cea160480b0059816118807a1218ffa46b918633a880a36a8d9e707480b0059816118983e614807a1218ffa46b9092708880a1685c230059816118983e01e84863ff919a46a8ffa46b91863fd91ca40d8cea057853e1599872707861a61897fa22180b618f84ba0888c7e3208dc639789aa2b781b20259869707d87261d9bb735f8dbd063c14208a818d6e6c016605846260f980601e84863fe91ae4249b9945cd096407900a11f801660584621cc917212c8d1a31f8d2e618800e02d98765fe851a60b8daa186816a14f878a1ee9852221887e3c58e19162d81e60f847e16286ba1b08e3261e80166058cea1e28462703982e1ee986261488861bb9bb61225c0f407900a145851231f800e12e5b9b1e29c1e6184f131e2801660584626ee982e1ee9c22618458b407983e11f8016605846200c805a0a782be0ac980601e9b9a70386be3268e2a38e8e3261e8cea1bd84923fe8ffe46b919a4618faa46a858a70c98521588f1170dcad62b7986a23f89aa3705c3300598161bd8cea70c8f1361c8f123715c3300598161bd807a5f497da15997f20f582f22b58ade70bd86a27688fd162c016605807a11886f633a84923ff919a46a901e60b851a05197f216285926ff8e5d162c016605807a11886f633a84923fe91ae461858a1605c0f1e28016605980601e8462145982e1ee9862614983a22184866f4cff647290361905b9b00598160ac980601e901e402981e60f846231c8c7e12d84ba00380b65fe9b9a1e29bae60b87ba618985260e88861249bb73fe91ae42487fd6ebc4621445b9b0ac98060ae82be012983e11f86be38e8e3638c987a6e69bae61c5b9b35e8d826e69bb314f982d6ebc01660586f6005981601e846231c84923fe91ae42497da202982e14498621e4882e216885e6149bae2268f26105953d6ebcf2658c480b159986215897f261483d622188096e6cd8235f982e186987545cc01660584621cc875212d981d200c146005981601c84623fc88021468c726a748033fc8016605807211888021214f531c587560ae86c1200c80260790223d4900e3fc8016605807245c98616d4cce26a751731b38016605846245c987a6a78c6e12d87321cd984611f8e326a886be20798394dacb922d75173005981633a9a9d3d2cafe0c6480320084e661b48033fc8016605879701c86833359a9d160dada61c457f0279b39005c4d60054553146801e323449f46b91710f3c3ce0f2805d005c49e61484ee60f9bb6154982e60784ee6d484f661b8d26005936a3d29032190983d127c55260b981e13b9b5213d986e34980164da8f4a45f916a160857e61c97f233288023598dc261a892626a9b95005c55260b8d8261c858216198525fc986212787961c3981e13d986e349801615484ee6d4982e11a868260f84721e488866eb9bb26e690221cc98063d482b26a8900e33084ba02a805d1e5d81e13d986e349855213b9b5260b846a61187964088f524039c0d1e5c55213b9b52154982e11a9bae6f48796051985215f97f14dac46a402901e12e800e1464f7f4728f7d005d81e4da855213b9b5204f80166119bd24088f52403981e60b846a7035bd3154982e11a9bae146879636098521609871459d0263d69b69005d1660059852126804a15484ee6d4981e60b846a11c9bd212d9b6a1cc97fa1ae86c20598ee21f65bd3154982e11a900e3d4902270b51674da981d005c13e012855213b9b5260b846a1609872360851a4088f5240380161cc9bd1005c58261c849a15484ee6d4981e60b84721ae86c21e28e2a38c987a336936a11a84ba005916570bdbda6eb5c2b3b487dd709cd8a61d5b7332d8e194dacd2613d986d3d1cf46009508b172864131dc3ca1f5455313b983e11c84d613d981e61b84663498c761e29b724da8daa154855661497f2422853e18698625fe888602d822a70084b9422c55612684d6607852a05a9089706cf4e009536b61d84d66078c761e29b72)) (q (ReplayFast.packedGroup 6 0x39c01660582b2601807a00786a60af829e01680321e280be11897d25f6818e614983a03998720bb855261e8d023b4880642491ae3fe8fa612582f233b8ad670b4553005981601e846233a84963fe8ffe46b919a4248faa1fe42ef0f5828315e97f1039c2b2005818e60e98526018032012801e1e280be60584623389b763fe91ae461909220183d660397f20a0854a06c982e26a80e5063c01660582b2601807a007878a02f84621e787ba60b986204f818e1bd987a3bd98726ee82eb40991ae3fe848d063c01660584621258ff2471901e6ee857661c413f17480df136981d007c0be11f80166058462007813e1af86ba3268cc238a8e3200c82b261e980633a807a1bd84963fe8ffe46b919a46191aa0379852151857660b98723978d8270d40df02f82ea02f8016605801e11f813e1af8e3261e86ba0ac98061bd846233a807a1258ffe4668faa0a780de1e183d60da97f206382ed04fc0be00598161188752618981e04f857215185765fc982e61c85d236081462009b8e146413f1d4981e618873200780be11f80166059852154987a6e0804a0ac980660e807a04f858b13f986d04fc01660584623358d26125813e4718ff1154d86200780be154985200598161bb8e4222296161e4982e160c54e3c0455302f82eb227980d04fc0166058462402901e12d838a16985ee60b8e2661d40df007847e005981611886be1ae8e320a782b261e980633a807a1bd84963ff919a3ea82ea0da8785007c016605871661e8cea1c4980601e870a61486ce02f847e11884963fc91c6402901e037801e04f86ca1cc8752618981e0e2854a60b439702d84c10e2c5d21e485161448c7e00384c104fc016605846233a86ce01e84963fe91ae461804a00c980e0a0854a06c982e15e813d063c54a60b8ade61a8016605846233a807a1258ffa46b91860638d06160418f2b7986a2b5805a00c80166058cea23f9bfe04fc9aa61c80e73608dc5007d7f21c498061c298520f580de0059816118871661e8cea1b3807a1258ffe4668faa3fe91ae3e08ff6472916e3fc91c645680be11f84fe136876661b981e1b28d2600c805a0a782f22b58ade61a80e63258d7a23f88fa26a89260658d6a0078e4632340e72b7986a2b58d260f58016605846233a807a1258ffa46b8f823fd91ca45b8ff2471900a04f819626a88f22499b35037c71661e86ce1c4980602f80de13f80e504fc016605846204f800e05184ba60b85a614f40e73aa986d038c91601740df38a8016605846233a807a1258ffe46691aa39640bf60f847e005981611880be1d480de1e2838a169880a60b80e20398f5261484e61c2879e1f0986e0638cc238a86b638c987a0e58ff2471901e4569bae154814e61d861e5fe4397005981611897d25f6848a12386f6018807e01c9806017986a5fc815a2be8319063c01660585a611f84626a8858a601987601e861e12397fa3fc814e471901e14440e7005981632a8d4e350987661b8cd616240e31e297d25f6802a01080e603880da0e597fa38d8e321aa8b5e0639879202d83e02f80de0e285a61ee97d50e2c78a1d4847e00598160e2839613484e6353986e61d8cd6162982e1ee985261885ca202458b11f8016605846216d8d8a145902646b8ffa122848e1b3807a6a898050e5c78a1d4847e005981601080da1b097fa1b3870a614858a3fc8ff63fe91c647291ae4079036424839660b85b21b1c14e6eb439761885c62218f1218f987208a85665fc438b1e2875211f97d25f68caa1ad8e3638c86aa134987a00a80e603880da2d797fa063982e1ee985261885c6202418f005981633a846216c814e144902646b8ffa12286f660183960c240df02f875260f847e005981611880de06386c62b6853e60b8ca632a8e32134987a01080da33a86ba5fe86ce1c2814e12298523fc91c64078389329c47e1d480de6a94adb11f8ca632d84d201086c91b1d83e02f8752037847e6e697ce01080da1ae97fa1c298521628ff2471901e1b18ada60b5b9b60f80be1d480de11f8caa6a9c6be1c297d7614880a61846c705386c55f3d83e02f8752037847e005981611897da139986e3358ada60b8f52614870a1af86ba38a8e320af82ba0ac987a601807a1bd84863fc8ff647191ca407915a40d855261d861e61884225fe814e6eb864245cc83620b9529154cd8a34785513d4c75211f858a3fc91c640786c605397fa6b398766188f4b3629aa52b6d83e02f875203786126188ada20298512b6d83e5fe847e00598161c286be1ae8e320ac987a601855e1bd9bde5fc480b16288866f4418f1d480de11f8016605803e012813e1ae86ca1c4870a32a980661484d201e858a3fc8ffa47191ae4078f821b1982e184815e5fe97f20f5818d1b1c016605838b6f69bad037c47e16980de00f804a1348caa1b240df169847e03784d201080da1b297fa32d85b26ec40df1698ca6353853e61d85b660b40bf60f981e02f85ba61840bf607847e005981611897d2) (ReplayFast.packedGroup 6 0x798461e8982e1e3839715898510e2cffa46b918636f42bf618801e61187a260b878e1579851065d86200798461e8982e1e3985216980166058462607873606597fa186987634b84b640291c63fc82be15797f10afc016605801e611846201c831612386e23389be661e41970059816607801e61198621cd878e61487a260b85a611880b612c900a40391c64728ff23d383161a1855e5fc8072050848e31e8025037d862169801e61180166058462037987a1b88cea38b81961e8982e17f85fa18097fa607987602d873634b84c2402900e47191ca3fc90460e58695065c01e61180de61e8e2e005981633a86e216984620af982e0e2981e18181965fe814e148902646b8ffa412869a0e5c00a125438b0af982e0079846037987a38b801660586e261885a611887361a4904e466901640a83965fe860e61d8d8a34b83890e5c14e02d851e14842bf0079846037987a38b801660586e261885a611885fe17e86025fe981e61d873602d8d2e1a48a1213040df00598160e580de338987215383960379862169801e6118016605982e0f597fa181981e0af873640991ae12142bf618801e61187a200598160e580de338987216982bd121cc6e118901212d43d70f5801660583960378cd661b81b613786310f5c3960378c6e61885a6007984600598161188602182860e60b981e5fe87a21cd80b605384c26e985210e5d862169801e6118016605846231f819660787360e59876180860e0f5982e5fe98721e880b6130900e47290220afc2be121439700798466188d7e61c83961e384850e5c5a6005981611881966078c7e00798466188736362982e17f97fa02d84c240391ca4118d7e61c8c861a486d2121419717e860a709982d037d862007984606583961cd80dd0e5d862169801e611801660584620e59876180860a183982e60797fa1e880b6053852240991ae40484b10e5cd2e347981e137986d065c19661c83d60e598750f5d862169801e61180166058462180860a183982e60797fa122873602d90263d684c10e5c19661c9862169801e611801660584620f591ca408848a60b85fe17e97fa60780b61cd8396130448b11887a26ee43d761885a646483d5121cef661443d73c68df10e5d0123c691ae4658df1065c79a3bd9852007984600598161b498621e385a611884963fc91c6402901e145819660b981e17f87360e597f90e2c4c200385210c6c4623fe9012123800212c431700598161188486122806201f807a01c8ce233a986a60197f261c987a27e9b390bcdbbe3fd42eb3538e1905cc1722fe419716985fa0af982d063cd8a179814e146414708280d62d7413f05385d614640e734b8df102fcc1a2c2401f05180e61d4981e618801e1cc80be04f819660b801660e9806614878a0638ffa46b909215297f20f58805063c016605980601e818d065c016605980601e985211882ea4718ff2063c18e162413f0519852039875260798621cc80be00598161188196153857a60b97f2174813e0ba42ef30a8f050bad00a40783890afc01660584623d2851261d814e18397f90a0cd7e3714197005981611f801e039869e1d586ae1d4981e05198720ba8ff2471900a0a097f201c84621cc985240798620e2982e400913a4308ce21d697d25f685320bb85ea5fe81962b582be61a88ae0278af66fb805d065c0166058462039873205198520ba8ff2471901e1d4981e618900a0e2982e007853211f80be1a786ae0a097f23fe91ae3e082f206589aa26f986a22b809e23f88f20178cfa0c54197005981601c8462065800e12f8d2616242ef005981611880e61cc814661498720ba8ff2471901e1d4981e618900a0e2982e00787ca1a786ae0a097f201c900244e90c23fe91ae3e0918633882ee0bc831a61a89be065800e371851f31f84c10c6c09e0c642ef005981601c98723388ad60af986a2bf8afa3c342eb0059816039801e1ab869e0ba80720a097f10bac0166d498150afc8a626f88dd0a0c08e6f58309051c0e61d4801e1e280be1ee982e15d987205185725fc41470059816118986260785d26ee901e04fd1c620040e70a09872005981603986aa61e8cea007878a118813e5fc80720af98521ee982e36081460ba851d0afc016605813e5fc807203986aa61e8cea007878a11f84620af84963fe8ffe46b919a42491aa20183d60bc98062b587126a88e2a397413f0a09872005981603986aa61e8cea007878a02f846215c854a614982e0af82ee1258ff2471901e6ee813e61842ef0a0987202f854a60b8d8203986aa61e857261482be005981633a801e1e28462001851e40991ae3fe84890a0c01660580e61aa987a33a801e1e280be11886a60bb87be1f1985260b98620af813e1ad84963fc91c6407851205182811adc01660580720a046ab11f871638c86c11a9ced2007455344e90c10bcc3d6601980e1c483920c442ef00780be15d854e1f642bf11f801660586ce1bb93561b0429f42d8ff1063c0161a09815))) (q (q (ReplayFast.packedGroup 6 0x2f28a25121cb7e30c837e32084856c8c9922824a130ca8a1123acac639a88e9147ce961475ae33b180196afcc462438b5d0f0cc4e0f05aa70cc858942fcdc270190bd437d0de4688fba0db510b44291ce3ec836d43bd15243b587718189493fecffa3ab41db07681de01758730d28d6961bc7ca0db4497310842e125586330f832a0fe584730482d61fe583f0b0836d436cece3b28cc53fad1be4364ae72af82d61fe9b262b946af3fa86ae22551ab46a88953f5d0b23f5583b30482d60db87c61fe581f1f98f05603cfca31e836d5feceba2178b09221cc4e2438a9622157db36e8f090c0cb960c0401b31380195f5cabe2b957d306283e55f3c32a585c2d230493573948589476cc12474c2d616251ab14490a1466cd923cc51971f983e1464c906254514f1d48f91405cc1640545233048521447c2e614851170b983e1443c6e61b683e13d7c02644e8f5d0c0ce720c050ff0ca8375058cc3e21d8161007cc4a00750f330f886e05850c31448f9542bd1524454fa342c8fa1425cc7a3e6475347590f10e0ced220687510dbc3822c8836d424cc223dccc4210b8f71423cbce2ec83e141ecc7a42950732af8b6e0b98e523048ae9202cac6202506b0628a6609443972b183952c0cc2e3bf48eb23a8b0127ccac630a8e7227c50630e983e1413c1e61174e472dc8e450c0cac630a8301412c7c60dd4fb70dc8c160628fb66c883dd411ce423c150430c182fa017502b313835e0f18421408c3b61fc82d20f8501f30a8f0d405c18a0f750132648bf9402c2e63048e52148464b31386493ffcc423dc4ffb6cc91b53fbcc4a3b180193f6d0663f1d1ce41e4fab2af88be2b84fa747590613dccb9e3184f5337f8f313d3c9063d2d1d64478b353ccce8e3a58cc53c9d0b242b4f134768ef746890fd397c0fe0df42ef39c82ed391c2d60dd4e2b31084dd371ce826ad4d7b20488a12c2c67e6b743030c08b092bec8122be4d6b3139abd2ddcb762a08c5502fcac602f4d4342c8fed33acbf63c14ccf3f88742329d1be41a4c870dd8c834518c7b46f8fb531ccc222beced23c14af71b691d641887412b7cc4a1058bf63c94adb0cc885a28447131c48fd9284cb7e30c83ba1ef83f923fceda3b58cc5179c5e669048f33128ede3cc488707a8a4d21fcac62c2480b2388b01201cac62c04803454914d1ffc32a2dc83751fec3b61fb83e11f2c3e21f1c5123ec47c30ea832a12f83f91efdae20dd47bb0ca86311e8cec61e7cc223c1479b37f8e0a331479303f894d1e3c2d6148cabe148475b3128ec63c947531a787d51c4d1d644f470b313835e10543c30f081da104458b2dc8abe16246c742c90711add14e1abd15242a46a747591d11a4c2260f7464b0d79abd18ccc3e20d83ba0fe460744291ce43545fb46f910d162caea0dd857344291ce3ec45633128f25148caea44391be3f283e1147cd363c845174548fe9144d1ce3f144df3088c61130c3aa6b184bf0f884b33f691d63f044970d29abd123cc426db448b241894d121cb7e31543d701f848d0e5cc262388b050c5cb8a0df42bf2689afd065c10640291c63dc40df3558d522d7402336a8e19007cede006ce9a3c940133338eaa358400b06580de60f9862169801e611801660584620af801260783d661b8cd60c58ff23fd91c6472901e410915a40d800a1a680220069bae60b861661d8d1e323864235f88860e59871002c2be037983e00598160c58ffa46b91863fd91ca40d8ff2471918e410901e004981e0659862169801e61184623218c82145982e185987637c86422119b9e60182be004981e002822206580de60f85a60059816118851660b86125fe822a5fc808e05781b215989aa61c8ce237043d70af8012139981d0afc2be60784e6007984600598161b4985206580de60f9862169846261b8cd60c6903a40c91ae4718ffa407848e00180726eb97f2157982d0c6c88e19042bf0079846618873600598161b498521b8987a037983e169888e6f98ce20c6864246b9039002c0de60f98622238009004c016605801e61198621cd819616984620c58ff2471900a41084b2004868d002c196037983e61885a600798460059816118800a5fe82be607861e184987660b8d8a1459022472903619242bf1cd863e40e91ae1218319002c0de60f9862169801e61180166058462002981e1cd80b618f9bc612c400b0f5819661885a60079846005981600286ce1b798060af9032471901e42586c660b861661d8f1a21f87326f0400b06580de60f9862169801e6118016605800a61d861660b814e6eb902247290360af400b1188f1a192903a40c91ae4718ffa412918e1228496002869a3218c8237c43d706583d66fc98520af9036472908e1ff448b31b8c7237c43d7007984600598161b49bf261442bf037983e1698649065d86200798461e8982e065861661d861203782be60f801660597f25fe822a0f5987235f8ce2169848a1929036472918236f448b61880de223983d0f5d862) (ReplayFast.packedGroup 6 0x22f97d5769ce7e3a0940d768ce7e3a096c9767ce526a95d9b0ca9551765c5261f65d9342b9059763c85e3715d8b0cc867e2178e8a761d7fa3f68741760c6426e8dba240d5d7f4fe91a25835d7b0b4837574bc5120f9431f0ca9d2e72043130c780320c45d770ed986d75cdb6273d5d2f4678fe16accec62049d2e2be46930ca83aa2dc82d63049ab22ba91064469b623f586920fd5d6f4338fc175ace426e05d67062817e758c8d6757d0c60095d5b33c8f01755cbda3165d533408e3239d5d4f3e98fad752c8b62fe5d4724b8ead750cc021c55d3f3908af974ecb5a1085d3721b81c61005d3321883fd35cc32a0b683761628fae2ed9b6205843830f1838135bcd6e35c8cc574bcf0a340875a4668f2974acd0239d5d273408d923315d234779c81728c1ca7288a29747cbca2735d1b072824d745c1ca0fd5c830ee9c81744d0c64015d0f3818dfa3315d0b21f88063bf82fe741cd0623d5d033a08ead73fcb5a15850471f9904573ec8be0b9918161dc2e661d5cf70ea816173cc3aa0fe5cef2488b5d73acae26f789d1739cc0e6c49bde2b85ce33f09b621d49caf72b83f5737c90e2925cdb0ea83e1735c61a6cf5cd326290cd07ec90647341f310881f207e805d42cc0da42c4c832418c81733ca0e3c35ccb3b4881a3c350631f99061731ceb2730cdba3bf4e3f1ac8e3d72fcd166f85cbb29f871572cdcb22ba5cb75f59cb36cc91421c55caf2cb8a2572aca6247357db5f689cd729c85a0ee8c55728cbca0fd5c9f7128fb1726cc2271b5c9714483dd724c0fe0db5c8f3b48f092c4cb1203f88ba2538b2e1215c8b2d48a55712c18a7125c872fb8f0d321cc861c55c8321a986171fc09623d5c7b0ca81ca0dc9c7731e9c2171ccb5a1055ab36ac8ae971bcb9a3185c6b22e82c22c15c1b2e18e422c488ba706894d283cbee2835c673a68f21718c9ce717d0ea3f35c5b0328139320c1ca3205c570108309714cede1585c4f3bd8fe523ec9fe02588f9712cc1614490e60f79c472f289c5710d10a41c46a33a486a238f5c3f04988ee25c5c3b35f8cca3599c373709c3344e916d70bc3c61085c270218139012c04a0c25c233f890fa3205c1f3d18ff1706cb2e0df4a433688a422695c0f2438a4d266c99a2805c070cc837d6ffc9062895bf746381390d5c3620d55bf30ca83aa0fd4eef3bb8bf96fbdb620fd5be72cc83713c4cf122885bdf43a911161dcc0e22f98765f55bdb2e38e296f5c3520175bd32fc8a556f0c9325f55bbf34388f56eec9922925bb33088c656ebda9e0bc86516eacbca2894607181894d6e7cda23875b9b6de9a9d6e0cdba3c051bb3b18f2944acc160b591b93d7cf5e44a5b773a685616cbcc226c7cb9a3165acf33e88f56acc5720dc51d73068b8e31651cf2628a21472cc0a1d551c7201887e0c188f546fc09e23d51bb22f97d64468f6a39151af3078c59468c332391519f31e8e45463c0860228b050d5c35601749c32708a221d490e1320cc36320511f304911d1f0cc3e1f0478f304878d460cabe6cb517b30c9b1d458cb726ac4b7730c8b750f5ccee0f5515f3329bb504fc46604f446b11a9ba9454c4626dd43ff30f83fd42cc4766b3469711b86951a6c46e1a6468f11b868d12ec46612e44b711984b5146c46a14648d722988d5236c8a623648df22988dd2bbcabe2bb4a2730d8a252bacabe2ba4ae32af8ae1101cc3e10143f730f83f5100cc3e1004f1f30e8f1d28bcc3628b4a2330d8a2128acc3628a44931188491421d0b2421505f42c905d448d1524484fd34548fd13d5d1ae3d54f7746b8f75449d1ca449515b4729c1942ed1ca42e4ff74728ff544ed1ca46040c746880c543ad1a243a4f9f4688f9d3dbd1be3db513746f91b9415d1be41550cb47390c9439d1ce43950534739051433d1d643350774759075426d09a46751334269179431d09a431490b44e89093ded13a3de4c8f4718c8d3d1d1c63d1512f471918d3e2d1c63e24c8f4568c8d44ad16232351274578c8d2f4d1322f4512344d8bd1433d12a2f450cb44b8bd12cdd1262cd4f6f4488b35242d0ce2424f634328909031cf6e03140273d880253d5cf560094c570cf83fb30f83f91d5cb7e1c5cc3231542bb1c58e320ae87561b0480b2e48c262025aaf30f9aad23acc2a23a451f312851d137cc4a137418f11a818d6d6c47a6d6471b34487196dbc47e6e0496335389616bdcc4a6bd4e2711e8e2523ec8ae23e4e3f2b38e3d134c4761344c673108c65318cc423184c5f3108c5d316cc423164b132b18b112c1cac62c14b0f2b18b0d269c8b626948f722b88f5293cc462934c6b3108c69248c8b2248453f11e853d294cc462944a4b3118a49295cc462954f233128f213cacc4a3ca581700598151b2c47e1b246c311f86c11aec47e1ae46bf11f86bd6a8c47e6a8441f313841d104cc4e10444173138415106cc4e1064f2f3128f2d6bccb9a6bc5ad33139ad10d1c3460e8442331384216cecc021625b372448b5d320c3f6)) (q (ReplayFast.packedGroup 6 0xb58fae3ec83aa6d885120fd83de072822e062822a59396462a2993d232c44a10e8b2a3088f4e23294fa52b93d654594825f08b723a288760dd8d726568af63eb48cb416907e4218ed22328c123918fb214490225a18e4a5cb48cb5ae97b6565971221d88c9421d07e3c18f0a3908d0239d8e3242096ba5ed959621d995a23299525c486d21f3855a64a5083304858941fc332766505b512940a4f893423049dce0ea946273d88763f788ca144941e0f78ed20628f0a37794353d3c75a3b18e8e3c19d2a3c24b2b2ca94fa0b693d52cac2d20b994491aec35a6f5414b2ca950e1db87761e08b2a05286ba4168f4e7268b720b58c122ba911a3da9aa65a69c924e04f4f1db87761e08b2a052905a2dc82d61ae8c122ba911a3da90fe4418abe31a907e56a8ade5b3833230d97c65db8e8a3d3507f6ec8a9a5e6505b2ca97ad1aecb2a1ae97ad3f6c1e610646bb1db87761e0953e2ca86ba05246c730796211aec2d63048e423088e2a71b8afa2d18b4a1d686ba5b5969a5a1960e0ed87f261b991603f886621a9382571954655446bb39096663088e2a2d1875a2d28afa0b586c65cb867e645972e21695b210583be1ae46c738a8b4a3088afa71b82d63048e4a1b1885e10596ea0e98bf63f68f063f291951b1c33271b8b722af88ca5ba86c644a96f51b1dc6e5ba8e8a0cc8c662a286c65c04fdb3a28c3a0cc8b722af8c7a17e8f6e6f09161232ce8a2324e4b3a2833246d833655988cb19f9d850cdc2d62dc83aa1ef414b51293d6502814a71c93d64fe944a0b98c12485921e3088e2a6ac8b4a2d8946235a8aea4f89d72441414b4fe940a507867e1fc83b60b98c122af92124868fda3928e563088e2a71b8b462d8942e1d6946230e8e8a5fe8eba217908641f908244891e24468ca63f48f1e5f5873e1d083ea34b8d8623283360d0814a3d74fdb507867e1fc82e6304870241690ae2ba8b6238a4b2b1e0876e5848b2a5ff8fda51182e63949072446905e50687f21c0867e5014fdb1e08b2a3f68e2a2d28d6a4f74fdb2ca878251197fe58490724419b621e08b2a1db8fda5019cf65175c73390990b3088af961dcd6a2d28e295ffcb2a5bbc7824f44fdb3b785622d18e292cacb2a53d876e5848b2a39482da3f695122b796ed5f0c3320ca94655bbcb8a52a947e3a0833230f837a5379c6e2ff85893f6cc2239f8c3a2e29c6e52a94de0cc83793a9ce8239f94b12cacea62ca96121db8ade5ad97b20cc8e2a2d28d6a3f6970d551c1e61074adf59c8c622d18b4a2b74ea72ca95922e296120b490fe3eb9b622ca876e38a8b461d696b673d97b12cad6120b48b8a1db90724468f6a2ca90fe468954d2cad6121db96ee24990724468f6a39482d22e28c223198c622d18b4a2b78d6a2ca8ea60cc96060de8c3a30d93ba2a6979d3a9d0724468fd63da91063048e522af95464df96d25a08aa62a68c3a0ed8eba5a79cd25aa4b2b296892641c911a3f58f6a3948b8a2ca8e8239f8ea6551938661d8aa65a756ef58482d21db8c2241c911a417910641d8e5271b8c622d18b4a2b78d6a5a597c25bb867e1fc87015f0d7fa5b956732f88bde71c8561551cc120b486920db902203f967235a95453f6dd8e3f697f9594cfea58fceaa2524c6b2e68aaa31a56131dd948e308961254f87821dd876e5f0960a4fd8c1238a8b463089c6e31987760cc82d61d6963e468858a3ec961a3aa85120ed991e0f784fe140990a08f97fd58fc2d63048b6e2af963e59a96523aa8ae9594c3323a09cea441563f0cc8e822968b6e2af9c7a5f591064449b5673a963e4dd894a2a689065945ceb30e8f4a58d936e2418a9a5925c7b58d936e22f8aa65904ffb2db8ffa2ba57c32be8e4258293f6474cc120cc91d1588caa631956131dd9655581cb8a03f9c051aec6ba643540f0cf940d41bc9a62fe4517145906d569d53a4fe9dce60c9ae6729559b2fd8561555cc0e22f9ce954fc7821dd8311503c85a371535726296a91efc33e1ef8c55470c90671e4f830878a9a0824aef7648701284db7a3e0493724d8aee28496c52bbcaee46dc85e21d956524dc93646d8f36217887655751b724d91b65668c02470953e76793e5470c85a0cf94225888e525f0493724d96be503955658496ca300832a4d551b746d972124dc93647042ab0aa8365284d6865b5955221a8a11566d6be5c5959a2b6944d552d6b2394960546dc85a569493721a954924ccb7a771437b2af8932441911a6cc8f4a3da91b60de89363ab57c36ce9721552d54a3cd9555470d67e3cd968946cc32a1ef98612c5c0fe1214aef5f09dca5cb46c730e89062cd86c61d0867e5c949332af8b162bb89320de8fae3da8f4a4709d4524cc9322508f4a46c8ead71ec0fe71e5dcf0cf83324f85dcb56c8ada5185dc72db8b8a5105dc334f8d3a2d75bdf30389ce6f78ae9284d6865548a125025db376c9665756ccf67565dbf04c850576ed45e5b49aa65ec5db70cc9b3976cd65e3cd966976bc3320dd5dab) (ReplayFast.packedGroup 6 0x24cc37a052877676c458b16282d6227c37a1dd948d162c37a1dd876e76d96090dec58a22789323948c022ca82da6a9876e0de94a92cac37a5bb493732d8e7524cc37a53d489f0de950d0efc3be0d48415162c37a052858a541466374488d5162c37a05287824f3837a052953e1e087761db866224c94f239482da3b48812529947a0cc83c616287d62ff889e2be493353c82da24c89362ca83763eb8fa6529950a76394bd2cac332529493739482da1d694a652f8e8e0cc867e1af858a6438bfe2268f4d198c14a0de876e19894a644a94bd198c14a1db87820de866253c489f7548f09198d4a60b6832a394858a24c8bfe35c950a48b922a6ac437b05287821dd876e0de83aa19889322278d7a3568b2a0cf89360b483761ef8fb221d9b3241c97a924dc33e515944230482e624d4d7b2ca833e44a94165859709356c89e198837a05287821dd876e2048f4e2f889320ea8b2a356944241c91066d890f26c093e9356c33e0ea82d20dd87be3ec886e6cc90726c095e52cad4025ac954a0ca82d2420489f1e0876e22794061e086622278f365178782198889e0de912a0ea941a48294464839ab241c8be24419b6243c9b024fb489f0de8c0a1e0814a19889320ea832a0b48c860dd8f363eb8fb26d885126cc83e241c87e622790f25c397b21dd8f4e2f89b0257a489f0de832a1e0814a19889320b483763ec9b3241c876e5ad46630de83aa1e0876e2ca8d5a302866250296ba0ca8b7e32183766ce96863ec8c7a3908afa1449b324518c2e0f797d647289b65a846631e0837a0fc9dce3568c0a2ca83aa22786622df83763ec8ffa1449195198c89e1e0837a0fc9dce3568c0a2ca83aa5128b6624d94623b186623f78ada1449b3250d83e22ba8c2e41146631e09ca643c941e4fc866235e489f1e0889e5164adb2d98c0a3f79b621449b3244f83de5f589b61c549370ea8e8a21d9cf63f78fe21449b323298aea4438741227c14a0de83f21e08452226889e7738d5a3028b2a0ea87761db8b7e1ef8ada0dd887621b8fae3ec8c7a6d8851245183f60f791ca06d817a296829213c85a21638dd2376847a497893614995fd497c75a3d38f322f892ae6c0925d356c14a5ee437b209837a56a933a052837a1e08b2a3568ffa10c97ba0cc8b7e75e8c7a45191ca32197266aa97ae5e1908230b9d3d356c76e54f814a0de87822ca933a5b196ba2d98d5a1fc96863b4866a22884324e093425a8936730b93473778f09356d912227843264e8d5a4e0533b0de93394d0cb663048a7e062871645e91422f290e66cc89ce75a8ae94cec782516521f0619d65486c3323214aef39490720b987f219f8aed42bcd660418f7a45d437b2098379412c6523389b9a40e4c870b48c0a2bdd04a408437b2bd837a1e094450dec14a2bd97a61db87761e0814a0de8af60b4893230290ae3d38c2e321521728f8ab1321d6b65df833229f8c8542bcaf642b8ff9484c15e46dc08206c50af4eb843256450872628a29356cc0a356836e092823e1c59b1a0fb4d5b3028fb231e851245183ee09191c92bdc37a2bd8d5a3fec66a2284d5b1dd8e5230482e641c911a3da876e22791a20db908203b8b323fe8d5a3d3875a3b18be23a58e8e3ca90863bc8e763258d121418592168861605784d214f80421b087d5421cf024a1927e6b04af70de878205287763948c120b98af641c9b324508f4e1d68b462d48e7a3a58e8e3fe90863c0920a4839ac1421cd5a30b893239d8d0e5149d424f794322968a7610c8a7e25b93392bdd3de59c8f4d0dec782052876e0de8af639482e630496c23cd9db92bdd6b23cd96bd0dec7820528379232cf36517437b24c837a0cc9d7a3ec9b3241c97b23cd97a50ded45e3cd9451052d53e1e087761db814a227889a10e88ca2bd837a421954e4f78b8a0cc9d7a3ec9b3241c9591421d08623290ae50191632e2832a0b483763ec9b3241c96b542bc8ca42b912a0ea844a4589cf63f79b3241c9445458d44e4d1942230490720b98c223b4911a3c28fd60f78dde062943942bd12a0cf83aa2e29d7a0b487be3ec887621b9b3241c971657b8c222be8ed23c28d0239d8e32448437b2bd876e1dd878254f814a227889a232843a42b91624f0947651994862e297c239482da3a08c3a162837a303946e6bc9471458cc3e45894a24f294b22db8e520b697c239f858a0de8c0e5269af2527516344a91b645893d146dce42394990a52e51632e2833e3a08c3e53d82da35c858a0de8c0e5389af253a512b50385171459ca52bdc7762bd948d448c5261f34af71dd87822bd93f5392cbee3ca4af71db8776052843a3928af659550af1dd814a22690873088f4d416c3ca1b04e4b0cc832a54a4af70b58c121db87761e0953e052889e22688ca2e2843a0dd858a3eb8fb26d8851254d876e1dd878254f814a227889a232844a0ea83f60f78af64d99cf63088f4e4dd4af7089822a6008eaa1409941232c44a10e88ca4fe965a5249d7e54e937241f8c12)))) (q (q (q (ReplayFast.packedGroup 6 0x25c5247300924651c56170d38b5d584c7f20ed83e1583d1ca6c6902157bc7f60b98c1213047ab3068b051e9c7aa2f387a51e3cb721e355e72e784dd341c0963419bf956ecf365d355a74e4885a4e155973cd95a9555d5fa57c8f3657d44671199829552c37a358553f0ee986154ac106542cf7a4005507360851953ed5125408f3654345f717d8f1a57e470f1c387d553cc72a3c151df4778f1d1cfc6121cf54eb02c94a1538c1c6073958d52fcd1e35954bb02d85f252854b302d94a152bcd363118c4a3648e1512ddbca12d54a720a8591528cd2e12e549f3118c4a3884c6f31b8c7e6f3549b40d913a457547b05a8e2551ccb66750544b44c901918fc14e16c944a18f473f3118c4e05a80da087473b1cf8b321ce43870e182a951bc06a6a754576df8dc124acd1e335892a513c0726a7544b6e88519510c0b634985be1919bc612e540331b8c7e37053732418a6a2894fdb10c8fd9493ce321b0510f020825e443521b47f975a29a977947fca6229d976142cca667464f4f2ba9b264054d5b2da9555059c2ae059805d259c0da32047132c68b2e1c587120fe43a30d78432107411f2e5811e0bf83a123dc53e05785a11dec08a33e896623d404f500804e4dc875a22b8cba2098b461de8f4e2c1866a42c477b1de804e4dc803a016805201188261d68b463b191fe0bb8d5947fcec62098f06390804e4dc8fee10f467349d920648b91d24ba443f4bc928648391d248d404f11e847200d804e209944211e882611f87ce11c84764938fee19c88a2163843e1128262188816247f847a11d847e4869a0e67685ba681544319a85921638dde06c53734dc80b950bcd063438f01508dac23c0540f39091d9493c776493540b2d99cb1493d24e500cc2a02e53fb19c88a14f3c42a105511f1fc911d496c18a096524f209875a2d18ec63ca8f4e3c28d92496847a49388ae2c1854e42cc8261d688a20e490b1496c8261d68ec63ca8f0a3648f4e496878242c525b49988263fb867a1f3927e19f93cd47fd1fe49653f32a28c594fac44638a53cf4a892a6493505f394905d49cc2d64d0524f209875a2d18ec63ca8f4e3c29226466524b74b8fdd42ccb463b18c2a42c922730a8e6a619880542cd22601490b1491db1a0f9505f41c82e6446905e1c1522730a8ec63cc8e6a49c8efd419c3ba503885a4194c870cc8b7e321521b48685ae17499e1486da2a16a99e942ccb4642c926e3cc804635651ff4919226492924e47f8b7a48652732d18ffa2018d0649b500b2db900949bc0560168f3142cc03600e8f31419d0663f187a50fbcd4e42c43db0f68bb60fb4ea334e8ea125bc96e1408971356c30a01788ae2c141630588d5a02e87821dd93ea4f3805a00e88ae49b8f3649c875a30a8b460c28b054fac77649953d728a8bae1c553cf058877602e9db24dccc2a1d68ec62d18f2a4dc8d923cc937739a8d0620153733b18c2a2098f09497d8c23aa98b523fcf2a3cb8e9623f5177025910f05581b1348c15e06c490b22a8d22242917635950bb75788d9026c09a0288b05320c4d23a58d4e3c8437f119846e1d1416302e87821dd876e3068b8e418843a11291d629690ba4fe960e524953a41f93720ea81626bc8a92443964659388ba0728b060fd82c246541634dc953a4fe963a60c8b860df95a63eb961e6d8875274d816232095ba59b922a593510f0ea8a5a6bc8a92591964e0628c1626289c60729bee43850bb418843a1dd95361dd90ba1db87761e080ba418844a3068b8e44382c22c188ba58291d6497936e3f88c7a3f790e60cf937658d8b8239793f54cecfe63bd8fe230f93394ddca5a6bc8a92590948e592818a3059b11497c162497510f418844a10e87821dd876e443533b07289063db92af2ee8a25443d60a44395364fd833e2e283763eb9b6242e925f729833e43c83f649781ca4db525f586966a56d964a48ace126bd510f54d910e4fd51973f7818a3059c95443c8762e287be42ec3aa52350832e28375418dbda02e4ffb2018ffa21f4e3b6b08f0938dc6be38e8e36158504721f88060ac8ffb02783093e3cc2a21f4f5303784d13c4c18a29e824d268cb560d68a4e268805d393cbf210843972e4839535eced22fe4d732e4897d356c776597498302380962c143bf37b89062628f123c741db0ef81da0ef841e106835a2604cb73cc8f2d045c122045805d2cac1560844b1723f8a1b1588f523ca49332a08b1524acd660ded13240140bb0de87821dd80ba4fd489f10c88a1052c3c610640bb1dd80ba052837a59740bb0de8776599877602e837a595458b45191c902ec37a1dd876e58287760de858a393889e52383323a08c022af8b7e30c82d646883aa0cd8fae3ec8c7a21b9b623d285126cc91460fd83de5f59d4228680ba050807608b892a26d81d623590ba3e3489f24c889e1dd837a54d489f1dd837a300889e0b591a23ec85122ca889a10c8f4e30b936e4d096412cacec61588b5a59c84164188f4d078c91e0788a4d) (ReplayFast.packedGroup 6 0x1b886ee1b499551b6c6da1bc99d61b999b51bcc6d61bc99b91b6d92264986da64b46e31ba994e1b899691bac6f61ba86de6945e1f38b8695542c06e5428105406d01a40b84ba0038519766d1764438971717cbf61085b1f21487c131ac43631a4aab2aa9b1d60cc4423ff4e5f2e18e5d2f3cc0629f8755266c0ca2ca44471118ffd1c4d10a36c42ff1d49b620ea9d990bdcc1602f96b20b088ba71783d9067ca9a2f3412f074884a0ff871260c40e304b8ba230988e20e58aa20bf89720bd80e20678999244c91225e5e1b3439c7d785cf32784c99e2955e0f251939d3cfd7525ee8f3e5f155bb78295ba5d55e0b3ce8f425ef43eb0fa91194fec8264fe550b54283d56d3c16a14f4efb10d9b4d3bbcefa3bb4e3338c86bd781ccca34989463595d3b08f9809320d0720b9911a3f583d9259ca4274e435b32089660d68421026cb920264f874628f85780c9be77fc1420645dfb02d85be12e5df73a2874977cc2d21f05def1d49b62765514f2628a660738a2a453906977acc2a3b18efd0abc2ae0c25dd70588785317c01e3a6853e36b8f212f3c1ea31784362f68be22938b561044bbf2f38bbe0868405100ca727758b1a44f8401779c06633289be778c9422355dbb0889dba5d3511f0ed911d742c2d646c5ca30b587c12edc3ba20d83fd100c4020ff8b222ed53d71d49b627284b1b3f993d63bd8b1a28b575b02e8785317c4363174db32da9759274cdb22744f4f3048f4d4cecc2a74249a329b93390efca5e0ef43530d489a173ecb6a73e5c8b7228f2d777c99636d5ddb29c9799775ca727745bf7002891e6fd4c8f3238e59774c7526d881ca772c4020ff8b2e6ea5dc718e937d6f0c1c66f05d4b2b29d491acc6b21f55dbb5cc8a824e55db72648a513c3cdde3c35c872818a0a2bf9c8576aca725aa5d9f3438f31404cc464045caf1d49b622f38bc672b49e327b89e22925ca30729ca22cb8a2d74cc3ba74c4a872648a867375cbb3019cb92edcbb61c55d9b2629d970729cad4f5cfe66d88ef644f93d574cc1c674c491b2468b5d764c86e0ea8c55044ceba0445d8f0b58ae9761c036015830975fce727325d7b50b9c7d75ac06a3388491759c51e6c99aca3bf5123207912156fc84256f5d53426901972fcc2e06a8dde72f5cc33909cc1751c33e21084010bfcba20bf8099736c65e736568b2149689750ce7202f5cb71a79cb574fc4de2d1875974dc3aa0b491b138fce6238f5d2f6d8863174ac47e11e87cd407ce724075d1b2418a5e2535ceb023830d738c32a6b983f5736c526163448f2a9848d323cc8e4695b476d183fd095c63a09555bf21295bd72fc9922a38a091f7c5321f7420b036820972dc81644851cf22f91ce07e48ef26081b1026c8ee463898202680a507eca5e07e5cb36d2933d717c98a71789c5726c63a4db59eb2a999e9725d0561c05c7b072898a73883e571ccb6e3949c71718c18a718971571cc3aa0b987f6148560320d88425805c072109681473d1ce7015c4f22f9c0570fc98a6ec5c0f2a49731701cb6e3038ae16cdce9e6cd5bfb2438a965f05bef39b8e663315bd72e69b396f3cdb22695bc72999b116f0c63a0945bbf69b89be62c5bb32998a2502fcb8e02f5b9b2e6890e2a48971038c8b2038479329e87916d1db660945b3b2a48c596c9ccf235d5b1b2628111065c46602c81956b3ce6e39987996acce6a3768f0d1efc32a1ef8c561b58ccd6aac4c61998621473cef64444b2726287524338b264735aa73278cae35d567332b88b232e88b659c5a2b0328209028c0a272f50974258255683c156082572315986215b2cb8e02f9bbe1ea49d305d853d272c9ca2eb89d159fd67e21a885a5b2567f5c8887659f5a07126858d256c95a6b342b30ac87d5245c916046897967aca9a26959e30728a25569d5a621a88764de59db2db8b8a511595b34380966f859530ca9d152cfcb3e2fe5943120859164fcec63c25917311890e4da4863218953d644cb2628946b31ac8e75643ca625cf590b49f928601758c303f9c1924dcc9624d586707183fd5a2c84220d968960cdc4e289582b3a7891a6d1580322c8aca2d743472e582f60d157ff68c9a3626c9a3d5f4da6669689b269757c325f897233e9be1044cabe30390c9043c10e00081115edc83621093795eaca96703577b3b185622868b4648957630d7841d317ca9a3178b422d28a4e2fc84115d6cc0e76a506719f90655c5cc165f4540b0cc9d79300cc0250257132039d954fccb9270f53cf2e29c053d8cc0a73648ab22a8f61118cc1e4fc43870d293cd033c0ce0e143d711883d55c2cb663009cb510ac34a10a47ab2e387a94facb9e4fa4adf10e8add23acb9223a57033b4881a0bb442b10a8d694dacac64da4a432fe816e29049c326289c15afc3c63138ed230b8bf94dcc98a4dc56bb3cd93315accb8e306880559cce1a295565b2fd8f090facfd60fa564f23d8591585ce9a585520322b82c20b48b062e5920158ec8ae22c962304b8ba2)) (q (ReplayFast.packedGroup 6 0x2e48971104c0c650194aa76a91ca4518c7a3fa9142439913e1d496aa39082565a7919e4dc88ba5a58b922c3425739080c6501880a3098f1505bc09e3908b8e30680be095816e275969105bc7e62b18c4e52a927e4a187ee1fd968258283c66bb8ed24548dd22fe816e26981fe410425739096b202f82c222e8c1a2e3809e06d94aa4df82560f68fce4938f9e5aa8206630969256f82522968c59095ce4202f82c252a80c6501937e062969e202969603f980e390937e52a818a5a7880a5a580be0b08b8e02784125a083b60f88bae27582565a449d710e8e29104d37e39096b202f8c1a31383c627542574df80c650180fe06d836e3eb8fba1d48f9e09582065aa82a329b9bfd095d37e5709356095409f390937e0a884125b3809e5a089da0f180be0b096b23068c4e52a937e3b489d660783d9276c0c6501809e5a080be0b08fca31e90820c89c2d275cac63b48bfa52a817a062969e20789d62769c85027d6b202f809e3068b8e52a98c25a487ee3ce96d277a8c5a2799d06296969e2a4818a637c2f65aa58c310e9bd9579dc925a5535729691d51e4c0c6501890224396962e18791493cfce43a8fca3fa80c650194aa467969e20296962e180fe29b8489467cc160629bc5104c2a230884125b34c3330e8c122af83b66118eba75b44130a896b6104969203194062dc94aa0b58c12390937e394960a31c96820ed98461fb983a3ce8fca03b80fe5b485fa5a58ec65f58b9a6bc8efe22e8c5a5a78dba6e68a5a4d59c611a3c0fe60e4413390843a30896ce394960a38a88222d28f062fd84110a8d37e5b082a21a396b6044968252a80c65018c0a2df87164518c7a70b8322391411352a80c650182d63028b7e1c591421448c320ed98460f896921f981110a8d6c20a89e225a44f175a580fe60f9c192f1d69e20296952edcc2a2fe42a35b0937e1a394aa03194063028b7e1c5914631e8fea4508512220845e0a8814a5a042a339094aa03194060ed87ee1fe97160b0969e2028c266309695031c2a20319e2e5b4468f1a38a825a542a35a482a278e45770718575294c8ba0b09c491a3ca7e76a9b065a7457721e83fd044db3252a8aea5f58e42044456b1f387da0f2924d151c2c240542a35b3919e031de320319e2a5b040c703180f710b95e5031de365b080c6790937d031de365b08b9e0318a5a039cc2231640c752a9e3e5a49bc25a087ee553992278d96c22e783aa03180e657091ae5a78c1606283e671e8fc25aa9b6238483fe06d9d5629440e752a83aa6d9818a79240c708894aa78f96926f096821fb954e6489e365b083aa03185a60719d3218e9b663f78fe6061818a1448fc63bd8f9e5a782562a78a8a5a596aa085890603d98ee63999e215d856a1518bc62eb990663498de1eb868e1fe40c752a9e3e5a49bc25a087ee553992278d96c20ea8f164a0927a7138186062817e5a78a9e2a296965aa89060729dd22ed8fc23f78fe63f18ef628b99e23618bc62eb87b21eb87fa14682a2409902e3d5909a03d833a03980c5713d5c252a9e3e5a49bc25a087ee553992278d96c22e783aa71396aa0729dd22ed8fc23f983e60f68ef62eb8c1230582c228996b65a783962419695713cc223b194aa0ea927e4a18e122a28a923cb969e5a596ce2d48e963a38c166b083e63bf8fc23f28e426d885fa71383fe5ad81b64899e15793d1aa0f95bc378d9e4e5b05b676199b666f05e4f49f92862078bbd71ec3aa0628a6671e5e4b3168c1e5a75e476bc969d790c4425795e3f78d9e3b4fa96c178dd6ce3d09e330139691619c84a61942db0b691b178bcf3a5b34da736989a5467cf365b44aa34678fc9239cbf62f89345069cbf22f88aa223981a578acf425b341a70698a01789c3de05e8dde2825e2301396d23cd96cd044c51222e83b60f7817a733804e5a796d226b8111733cc2e3779ccd778c9ea45d5dc728f8e21753ccd27785b6b0f18ede1f6413f42d9b8e6da8c7e04f544b12e944a3585ce30ea81ca7385d2f30988e227f4b570818f222fb8bf62958b561085d1f6f6839202f5c070629d1e45e5a532ac880a2ad4c732068c71675c84220d968566ecd2665acd821b9595711f847a1f8594f3a0833e2168b8207283ba101c9a2101592f57d863a4ed55bf77195c1547d536558867e553551b56f951e5508832546551f20b883e547592320d9c05585cc4a58555bf20d95bd61cc33250282d21fd8fae3ec8f4a1448bc22ea83e12cdcabe6118fd62cd43a307a83a1466cb2274b8fc1445cc1244551671099871454cc2e3779cc90e7c7f630284c10e3c39e0e38b5d413cce25134f471708df53cfc9062e28b363da8e5d322cca66ae4c570f19b012efc7a23088ed23c28d022bdc75a4669af50efcc3e24181d22ef83bd235cdc675394091c4ced22078f091bdc2d22bd46f31ab8c551bbc2da1c446eb105904e10846e7459813d1a5c9b224f88d51a3c6de0a8846e4548ff23ef868e1a5850e3228f451b8d5ba3cf46db1b686ea) (ReplayFast.packedGroup 6 0x5ad81125a78c264518fea4df82c620282565a582c22c442c702780c650194aa5b08c0a2df91ca4509b327638e725ad425702780c650194aa5b08c0a2df91ca4509b3276396b6044969e4518c7a269937d070c1ba044969e02780c650194aa5b08c0a2df91ca4509b3276396b61178256582882a0704257031940652a91ca4518c7a2df8c0a0b4960e5a08f160dd41c35a48c2652a81c21fb96823779d7d070c0c6117809e39c999d06ec1125a780c650194aa5b091ca4518c7a44f9b624df954e0ca83aa74583f65aa81b66c18e5e5a54113031940652a96c24729142144937e04496820ed9e225c587ee5a44113031940652a96c23028b7e47291424df818a43985120449c060f68dba1f99c8e52a80c650196c247291422df8c0a0279b327638c2a5ad4113044809e031940652a96c23028b7e47291426cc9d8e5ad82c20b489f2582411304489aa031940652a96c247291563e8937e4a0927a5a58aba03f8f1209580620ec9e1a020808e61a9816002980623095c20b482c606e81c270784910ecc0c652a96c24df89aa2ae818a0ec42574df94aa06289aa2ae80c650196c247291563e8969603f8f12496825606c83b36259e2211742574df80c6501969603f803e00b813a00297f2570815e16c982d044d37e52a818a26a96c202780c650181125a58aba03f98c661e808204e81ff00f81b1044c09e031940652a8c0a2df91ca4509b3276396b64df8b9230a887e2948805027d4aa03194064df8e42027954e0ca83aa07f825603f96960ec96c230291ca44f91426d885120fd822604483de5ad82c22e48f8d0ecd37e031940609580fe5a580ee07f809e5538e4279194aa0ea80c6501818a0dc96b60b58b72460811222e8fc26e682fe5aa437352a818a30583aa03194060ca96b202f88ba0b09c4a4058fde3f3924e0fd90ea5aa81b627189866bf425707f94aa027954e0ea80c6501832a390937e0ec96b6095969e305818a12196b202f88ba0b09c4a4058fde4358fb23f3924e0fd837243a96aa06d8b8627187925a589866be448752a82565a78c1607f809e55380c6501832a12196c1095d37e027954e07f83b25ad80c6501832a39094aa20296962e185460dc82c202f82565b08fea16245474df809e55381fe0ec96b6390880a52a83aa03194060ca8fae31e9b624519d160fd91ca5aa81b607196c26d08a8a57080be2479c2600243b352a83aa03194060ca8c120b58b720dc8fae3ec8c7a6d885126cc9146745811240597d647296aa05e969e22e96c22648c1e2a28a0107fd4aa027954e0ea80c6501832a390937e07f83b25ad82d62dc83723eb8fb26d885120fd822e04443b34df8e422968bc647596c107fd4aa0ea80c6501832a03f824208d96960fd8fde14481125ad8bc620296c25a7854602f411330482d60f7409f4df80c6501811202780fe5a58a5a07d9b2e5b041f75b3816f3d08f365a4804e5b4409f0448a5a031940605b96b62dc94aa0b58c120278e424df81f65a481fe5b08c2210e8c6507fc04e5b48a5a2a08a7e76a96965a782062649cde30b95c237881fe5a08ed22048f0d07fc0c650194aa0ed9e263ae88663f08fca1a98c7a6f98f1d07dc0c6501816e5ad94aa07d983a5a041f7220811252a80c6501816e5ad82d6027937e0ec96c21178a7e76a969e07d81fe26496be2b497de5f2808664243b339096ce3948c72582411352a80c6501816e5ad8e4204496c20ec88225a4983a30896823b4898f2078f05208ce4210e8c222758b4a5b38e5258288223c18bf610543b305b83b202e96910ecd37e031940603f969603c80ee04496c205b96b62dc94aa0b58c1202781b64a0927a26398465a089da3e48f963e687526cc8c7a5f583b222e8ce62cb83266e6921e5aa9baa0f7498f031940603f969603c80fa03b8b7252a82d6304928249e8fc23f2875231e85fa0ec97d62cb832626349db04496c202781b6276498f22e8ce66e696aa289898a2639d61276d37e031940603f969652a89da0629e45276d37e0948c5656f43b3031940639194a9044c0c6501816e5ad8b7252a82d602781b64df928249e8c5251c970a04491464558ce65a08c7a3e889da5a783b205e8cda117904203f80f24878326391504303194060dc8f170c88d69336d4aa03194065a082d65c288ba390880e73343b3093917a03e80fe03c83ae0ec9d61276d4aa03194064df816e5ad947245085120b5841306283da1f9934105bc09e06d8e4252a80c6501937e05b96c210482062f191ca276914645596923fa8c7a3e895be0958252062969d2f1ca8229f8bc5276c0c65018b7e2b594aa4a0927a472914245191563fa8c7a3e882565a7818a09380fa03f80f22768b0f0b48161276d0e61448c0a7019c4a4058cda23683ae0ec9d5d240d0c6237441303194065b08e4252a937e5aa9daa69491ca4518c7a10482c2240969e269c80a5794903031940652a91ca4558fa245090e644f8752062898a4679bb24dc824e22e89025a580ee))) (q (q (ReplayFast.packedGroup 5 0x3f96962e294aa095969e0628c16044809e0f68fca17e9d8e5ad91d62a48e7263740f34df80c650182c603f969603c80fa06e969252a82565a7818a044809e4a0927a1fd82d232083da5ad8fc23f28fce47587524158c7a43a8a921c190825aa8b2e0c9898a4679bb233b81be42e42c706e969203194064df94aa095969e06282c658287f60ecc2d20dcd80e0f642c706e969203194062e294aa095969e305811202782c60db8fb21449b321fe9d8e5a097025ad42c7031940652a82c20b59d425ad425706e9692044809e52a80c6501937e26a9af25a580fe09596b62e384625aa82c658283720db82c2750437303194065a589064df80fe2e181123ee9b5625388ba39c96b10b1c90603f8b861fd82d20db8fb23ee85124149b560f6870625389520618cd60f59d1223742574df80c650181126bc969603f8b8602794aa30482d6093d10a76341bb04494aa03194064df81ba124824e5aa9af25a580fe418843a738954d093cc1e2a281c3027937e031940652a91d631996b610e869255341bb52a81ba5a083b6044809e03194064df969e06282be5ad81c20958fc23f39b623e7824e63081b655382c62189c825aa95c25b48e123929c89095d4aa30583b6031940640590220b08371070d4aa03194064df809e06e96820ed969e0af96b604483b2044937e031940603f969652a809e06e96820ed969e0af96b6630954e07082550afc2d62dc8f4d06ec2be04480c650181ba553832a12484866b983f5121d37e031940603f8485124c0c65018b86121daf25a543f704494aa4df80c6501809e1a496b63068b8e0ea832a74583f65aa81b60718a8a6c19b426fd95c10afd4aa4df80c6501809e06e954e1a496b60ea832a044969e0af96962e180fe3ed80c650194aa0ecc2c20b4837375096090afc1ba553937e5a794aa031940602786925ad81123068b8e0af82c66ce96a90b1c18a0bf8f9242c42bf06e954e07080c650194aa2c3825703194064df80ee5a794aa02786925ad81120dc818a0ea90163f082fe5aa8a920af9b9a24393f206c8afe62241c34df94aa5a780c650183aa0ca81b60fd8fde14490160b4877658241bb044809e52a80c6501843a35a832206e91da5ad41bb630811302794aa03194064df96c23028b7e47291426cc9d8e5ad81125a781ba070825658282d258396820f182c65a5880a0e5880e0ddce623b49aa21f542c7472914631e9c91095c09e031940652a96c23028b7e47291426cc9d8e) (ReplayFast.packedGroup 3 0x4a1816e21299222ef95c220696ce5de9162582416f52a83aa031940607d96c2308809e2aa969603ccb8646c409f4df80f2296809e47596c22a08a7e76a96965a789923779d2d027d6b65b3809e044c16e5b0409f03194062dc809e52a8c120b58aea4468fd603c8a5a30881125b38c5a5a48f3a2d198465b49c525a041bb3049d8d044cc2203c8a5a07040f35b3937e52a80c650182c603f969603c960a04482c20b589f25ad411303c960a03194062e2937e52a82565a7818a06e9692044809e0fd87ee5a08c225c087125ad8dba3d38bca6f743f703c960a4df80c650182c6)) (q (ReplayFast.packedGroup 2 0x5ad96ce0b4960a7508111027c09e52a81f65b08c2205b96921128aaa38a9bda31986c65a58b625ad8a5a2a6969e30496aa36c88be262890644191121d49b5643a8a267469b1206d80ee05e86760a3416f07d96c20279e2e5b4816e553843674f416f07d96c278b96d2031940652a927e) (ReplayFast.packedGroup 1 0x1c32418a6e28b416f3b286a1044cc2e3778711031c2d65f5409f02782c252a80c650182d6)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(4,48349106790),(5,14315832778760),(6,34291150495),(7,66942647),(8,17486885510315),(9,7316170302288301060),(18,12389946037892),(19,130753),(38,15146926024837),(39,93238),(40,28507736741),(46,108737),(47,32808217236),(49,6128138514196347417),(51,12528190827145),(55,8142874722520726),(56,7508385767961233),(57,59093200),(60,2572723937620500),(61,34284584601),(67,18151611834377),(68,105147),(69,6836920374334601),(71,7505286945907333),(75,458919543002286356446746),(79,52221988367),(81,595841864647956746922434186),(82,25140739726),(86,8811378329066123),(88,98868),(89,3500503850672786564),(91,32812920501),(92,4511425704497862283),(99,40026002959),(101,1894048284620624388),(103,30253334161),(105,14114511200901),(110,11970669802961433),(112,11759150042456590),(118,6836922257056388),(120,14321487258247),(124,1792492405704369972356),(126,22967089928777),(127,14038137638532),(130,6133578140294794),(133,14179607584911),(134,5174290599591316502),(147,1071571583007824553992),(160,25028816324684),(167,151333),(168,11757019067589134),(170,6414433838246534),(171,12390349482628),(172,8809037422996115),(174,64317079),(175,2092666194026312209),(182,1588262008191202329),(186,17486886558887),(187,33610365109),(188,156453),(189,1154336520415557232638476),(191,7442766773364734481),(192,55929497),(196,28501422229),(197,19257700396040),(198,40818729518),(199,4474264337791513),(205,2994939625224729),(209,14658763564680),(212,1922197201079376878724),(213,6838365632402564),(214,4602480243282624154),(219,37587527688),(220,2113058550847496),(221,2263569843448909477013),(222,185125),(223,21318889915926),(224,25146780319),(225,25945781401),(226,39354422372),(227,8670639495398041),(229,28642218644),(231,1749687426298427924),(232,14250883759761),(236,2114708356470792),(239,307625210509685375486410262),(240,11016496292491),(243,6838640511356036),(245,76581413),(246,19524392069132),(250,6146150981033273356),(251,32125832847),(254,19662099985430),(255,19662099985422),(256,1985002157303931406),(257,285722791643170581597659662),(260,5119507912283400209),(261,21516596374),(262,21516596366),(263,21516594318),(264,21381065870),(266,25953123993),(271,14594749313140),(273,30256759449),(280,30255718093),(281,20217631100425),(282,20486200776205),(290,5911824444034418696),(291,15490524463249),(293,30248091289),(295,203625),(300,147229),(301,3593211260197927),(302,20217228447238),(303,10104245042033684),(304,1659615777616837140),(308,15829952974470),(311,34284613792),(324,213789),(325,41757208095),(326,20492643227146),(327,34291176167),(328,2092772301059929108),(335,16105367754378),(340,207685),(344,66974966),(346,4512232742940403882),(348,174873),(349,10071464107324433),(351,32936921749),(352,32798499499),(377,2198555448270330287631),(381,17478130105871),(382,215893),(385,6146011623851591688),(396,19662509981206),(399,3733948075876367),(402,25146769567),(408,10315903189158404),(412,4042697777772292192),(416,39219120644),(419,1533796807160902161),(420,4087232486191633),(421,5840507096467247620),(422,10774259677816338),(425,211839),(426,32931145362),(427,19731230259248),(428,1182855461621332176627866),(429,181057),(430,6836922120737924),(431,16655125670067),(432,16654588274322),(433,30252810385),(434,16655125669522),(438,8597929985124405),(440,66699456),(441,7297966034447),(442,4041992712854515862),(443,2995972839059976),(444,1173121464749014554),(445,1660424949186441750),(450,24603868826),(451,8809037430082202),(452,61978811),(453,24202299093072),(454,32939009701),(462,21311373730854),(463,29975465615),(468,211791),(469,24202299088921),(470,130806),(478,31326309001),(483,4087236378506265),(485,39219120653),(486,4602202692570930850),(487,33618510524),(488,34289599164),(489,11052161512006698),(490,30254925972),(494,19662509981209),(495,558052020760602333688857),(496,1659510221278818836),(497,146201),(498,9893138809500692),(499,25282045098),(500,4511883240118245018),(503,8809037429290123),(510,9998692604721684),(511,19252870132244),(512,220001),(513,16797136956100),(514,32805067465),(543,16797136956052),(545,14252096437905),(551,13288138161809),(554,13799293733342726),(562,17475179954712),(565,572219120138842524627478),(566,11406619797654020),(567,11406619798702596),(569,53835931),(570,60140233),(571,3970782161124006538),(572,34290130107),(573,2180937797416389269156),(574,1116585389422719347036301),(575,17555470255266),(576,14326922682075652),(578,3701241504894470),(580,8178677567555720),(581,15971962423431),(582,4439684908055109270),(584,15833181032070),(586,7641973672461),(588,3419216088935441),(589,32945055924),(597,4439755275991616150),(598,16039743163012),(600,32132126375),(601,1182874106877835327127194),(603,14871377054916),(605,15970888681608),(608,15147331820165),(611,33618507963),(614,7259957204163209),(616,2649236575264828042257),(624,1016519721563463126084),(626,11688643994617868),(628,27295046827),(629,30255710879),(632,8390194910039181),(636,28641159828),(641,16245767637132),(643,8847524772546700),(644,150285),(646,8989225404423842),(648,11759150178276422),(650,11759150178276366),(656,2310156276534588028047),(658,16383207118022),(659,14321487285390),(661,16383071587470),(673,31998188233),(680,19596466991638),(682,30256763537),(694,5173551107811849236),(695,34284602015),(696,11970670340647492),(697,850138489812765391385),(698,11970670340647444),(699,4263158111562269),(701,8988332051232418),(702,32806896315),(704,33618516173),(705,15147331848340),(706,5660817893913029149),(709,8987851014889122),(710,10105486972067342),(713,1951464593711159725300250),(714,7259957204163206),(717,285751209068872729145651734),(719,8811240487490714),(725,8988951872102047),(733,24202299085329),(745,7610840062175377),(749,8811377389573274),(755,24202295128593),(756,7570346339377648666),(768,7984500744212),(780,2290824376312674841),(789,49110687),(790,30256771280),(791,8988394725660298),(792,30256771232),(793,30256767136),(794,30251761297),(795,7504264192558),(796,32808203957),(797,17205151229075),(798,215833),(800,4263158245243404),(801,3416945937627673),(802,7588218003097676310),(803,567765169850665782503458),(809,215863),(813,8988401584932002),(819,10106032023692310),(826,32806893723),(833,31865277069),(840,14041762306692),(848,221983),(854,2093475991198667276),(858,25140739734),(859,8530729728574626),(860,8177439543233672),(862,7826077127374490),(869,8354875116201114),(872,8425243860378778),(873,16451657373322),(881,5588725115503012374),(883,8530935485400226),(904,34154060974),(905,16448965138058),(906,59093152),(908,16861284100275),(909,17548478867635),(910,4512130080474495138),(911,8813030684325559),(913,19252869607958),(915,27287956622),(919,19251257945105),(936,17487962428086),(937,17479206497820),(953,8847113526539938),(955,8353980147661466),(957,217935),(958,15491462938257),(960,64084156),(967,13449173917031486),(968,34291182830),(969,222017),(970,66974958),(971,66972910),(972,8989020060222626),(975,572496398571592980114449),(977,6597182617747481127),(978,7444104811786046486),(980,2051487103508289498246),(981,7154040715702963204),(982,203559),(983,276136600307031751799606276),(984,9999035523676692),(985,208749),(986,221977),(987,7588219999861902358),(988,30256742041),(989,203529),(990,207625),(991,201485),(992,4060605176832922758),(993,36133193804),(994,199439),(999,217873),(1001,211767),(1002,6128983214411520585),(1007,199475),(1009,213819),(1012,219933),(1013,221981),(1014,13286388872337),(1018,215881),(1019,130743),(1021,201509),(1022,4403268670215762066),(1023,30256742553),(1026,4263158245243418),(1028,8811239547181722),(1029,9997656972077073),(1030,14292153034888743),(1031,17211600500917),(1032,9998691797842457),(1034,25146769038),(1041,4403268670215775896),(1042,3839501190569988),(1043,39220169229),(1044,213813),(1045,215861),(1046,8527493062551195),(1047,4263158245247005),(1049,2181857343817667615),(1050,4902701257823887886),(1051,1182753896725525078029450),(1052,23380884744733),(1053,211771),(1054,164633),(1055,12528182637079),(1056,19257700396052),(1057,11759150178277902),(1058,20905635905073),(1059,19532855917076),(1060,59063961),(1061,9892312562015240),(1062,208751),(1067,970295055904879676420),(1069,199463),(1071,22348487510092),(1072,146193),(1073,208709),(1074,7516303143849202714),(1075,7444245549811274778),(1078,17279518606498),(1079,44164196360),(1081,213837),(1082,217933),(1083,219981),(1084,19661164658202),(1087,19253272785428),(1091,27417975433),(1093,9998210895723034),(1095,4087445900257821),(1096,49112239),(1097,7083676930625537058),(1098,8322989976095),(1099,199535),(1100,208745),(1101,215929),(1102,201581),(1107,1984368699292531217),(1110,7081983121665035268),(1111,48884406889),(1113,25140474513),(1116,3284964582119732788),(1117,14045251968653),(1120,1588262417285523468),(1122,54655240268),(1123,15147331818117),(1124,5912387943879447048),(1125,10103210088343569),(1126,19597013317151),(1127,11686650724760081),(1128,19252876425753),(1130,19593791305776),(1131,30255718605),(1132,3100489518952980),(1133,14038137640073),(1134,130798),(1135,15695473642133),(1136,813100675710062962705),(1137,2254617815286635663541),(1139,2183831177381321289),(1140,7982882241049),(1141,59091664),(1143,10106658568592446),(1151,14183081222733),(1152,2032985789145871038997),(1156,14041762306697),(1157,8424486197076111),(1158,14183645102673),(1159,242125811912511557938190854),(1161,33614573781),(1162,34279880367),(1169,1750392832666121228),(1170,10104245042033676),(1175,4403688948722071564),(1179,17556679805075),(1180,3390125655373132305),(1195,11757294752402446),(1230,4512199486209101977),(1232,3390125655373129745),(1233,33612208828),(1241,65641148),(1242,8670639898856598),(1245,16317309628629),(1267,19257708261896),(1269,14538715573272081),(1274,59081369),(1278,50675857),(1280,48883879500),(1282,9857678894709273),(1283,16847687922198),(1288,8601647824074914),(1291,60132028),(1296,7222131957775),(1298,2165429203027643910),(1299,39217809933),(1301,20149464254540),(1307,39217809929),(1308,47270111824),(1310,16448965138063),(1318,40965560937),(1319,62766766),(1320,20218436406790),(1321,16242136143012),(1323,32140284639),(1324,20218436406799),(1326,39489129999),(1327,24753937369160),(1336,14177430938127),(1338,20218436406793),(1340,17209446460069),(1342,66699292),(1345,20493045880330),(1346,2538021404545542),(1350,6556823548625471),(1351,6556824353924638),(1354,10313970974198788),(1359,19662107328025),(1361,12047425023121),(1362,20150940388452),(1365,34150112302),(1381,21239743006),(1382,66972827),(1385,4582214040905596432),(1390,34150121593),(1403,2995145789423133),(1408,3357094056730322975),(1409,9859949053882897),(1411,1750639123142818329),(1412,9998691797842452),(1413,8986886527348377),(1416,7332188635869841),(1422,14320680120977),(1423,3027449892937618721860),(1427,4259644135578885284),(1428,3885223492365112872004),(1430,31733151899),(1436,17482581367950),(1439,4583551327031819807),(1442,8949636777934367),(1452,32808217284),(1454,34142483041),(1455,14458657797791),(1458,7931148401453188),(1467,50608152),(1472,55932597),(1474,6677218756628),(1476,17205822316186),(1477,9997661133616145),(1480,8350814344649869),(1494,28501960856),(1496,24603868814),(1502,17552105889442),(1514,14252096430734),(1517,3357091582829149712),(1520,1996074744839839223940),(1523,4263157299952153),(1524,4258729891902815292),(1525,11969020535539732),(1526,1570135485110602893136908),(1534,11056628142729757),(1535,2180469704667532916784),(1536,16934844335766),(1544,8385998037736968),(1546,8143080477519510),(1548,30256738961),(1550,2995146319999496),(1551,37620036104),(1552,14177456418831),(1553,9998211568384537),(1560,19662099985433),(1561,10067203499766801),(1563,1659437721558722568),(1564,558107829684531526646297),(1565,30248091807),(1603,7261187830225472),(1604,11757294752404494),(1605,16933634019990),(1611,11976547795505),(1615,34287499452),(1616,16243075666981),(1619,2182526809497419281),(1620,10068163423646225),(1621,33603536538),(1622,16864779537037),(1626,7504124464655),(1646,7504527117839),(1653,6556816276487711),(1654,28494066265),(1658,8248633055847050),(1665,12943601259660),(1667,6132957785692806),(1674,6132957785691273),(1703,39217809924),(1705,61182147),(1706,12599196983950),(1707,19662508932634),(1708,17210662824636),(1709,5588619562386745878),(1710,5588619768545176086),(1711,8670227180917398),(1712,16661983364258),(1713,19662508932637),(1714,32944540872),(1715,4602308241120386722),(1716,41756302),(1717,12885122159762475),(1718,48883877931),(1719,5660817893912503325),(1720,66940575),(1722,3392910794972749320),(1724,59087561),(1725,66968763),(1727,15489718391438),(1728,49110682),(1729,27836912270),(1730,17486886589102),(1731,30253355662),(1732,5984022775561750540),(1733,11263474169831453),(1734,7516303142908893722),(1735,1173027864454951612948),(1736,8318658069502604),(1737,31870799048),(1738,12004196973291532),(1740,213845),(1741,4169151857939541654),(1743,16454879108267),(1744,15489719176334),(1745,738988346639628114956),(1746,6132534840930321),(1747,16105367754383),(1748,39220169220),(1749,217929),(1750,16311526184591),(1751,31333126341),(1752,211743),(1753,1443442098927313420),(1754,17548748608671),(1755,16861283575442),(1756,17487424769198),(1757,66974903),(1758,203557),(1759,187173),(1760,64059501),(1761,203589),(1762,26690700235876),(1763,199467),(1764,28506688165),(1765,27432946341),(1767,2208537054542600690842),(1768,156459),(1769,153383),(1771,3522841841770500),(1773,48884406884),(1774,16383207119558),(1775,1921998830070982023740),(1777,5984022706571452940),(1778,39611032110),(1779,14183645927050),(1780,16383070516878),(1781,30256766665),(1782,59091616),(1784,15696548432516),(1786,39622857828),(1787,8636282440346274),(1788,19657938711054),(1790,1996074709655453241476),(1791,11757088458445326),(1792,20280848440336),(1794,4241209726855632538),(1795,7930873924063296),(1796,24474890305),(1797,24474845721),(1800,7568867561991580686),(1802,12944407090330),(1803,25140472974),(1804,187241),(1805,24822388672588),(1806,3912969844463688),(1807,11757019469455886),(1808,2182736537306015752),(1809,5984022775290934796),(1810,7514824228755220497),(1812,66972859),(1813,12389946035844),(1814,7047339143139972),(1815,33730407566),(1816,510865574243483033809937),(1817,34291178679),(1818,15147331783189),(1819,30256763552),(1820,4263158916333085),(1821,5064866169173584910),(1822,1660109527728273937),(1823,15695473642125),(1825,2180686476962283203212),(1827,31733151931),(1829,14820600175682580),(1830,6343091318448687),(1831,5064866031465670673),(1832,1660319603168655897),(1833,38401764895),(1834,11759152459979334),(1835,14539608926469646),(1836,6132545448337944),(1837,25146780335),(1838,24202298038801),(1839,54368913),(1840,33612163693),(1841,32806860397),(1842,16799285474997),(1844,3811453721503374023194),(1845,16454879106703),(1846,6627536026018444),(1847,16383207118025),(1849,1071499419523797518348),(1850,14588969297037),(1851,1163827537165161588665478),(1852,19662099986966),(1853,19670830431773),(1854,1533938093599765516),(1855,66974871),(1856,13237654558650423),(1857,16313948932740),(1858,1588262005237888025),(1859,4602202692574348450),(1860,166693),(1861,10068163423644689),(1863,32808217241),(1864,26336620723737),(1865,4422058708693517474),(1866,49378979),(1867,8318177032639689),(1868,19661701529105),(1869,3100492473055769),(1870,3392345773231579661),(1871,66962080),(1872,30254918292),(1873,19662508932622),(1874,17209723291290),(1875,11406962320478724),(1876,188199),(1877,30255718603),(1878,61196988),(1881,17557082192072),(1882,20080730589705),(1884,28398203977245),(1885,1659439783545677832),(1886,14045668538509),(1888,40147903022),(1889,24201998485),(1890,4472477100292633),(1892,19661164658205),(1893,3085761198471752987665),(1894,1996002546301737705101),(1895,4602379027554337954),(1896,8952248132759136),(1897,8949357888204312),(1899,19253279076884),(1900,34150115380),(1901,16383207119502),(1902,7895069034315793),(1903,8176610605353105),(1904,8213862748890262),(1905,17486880005263),(1906,6026877340761996814),(1907,10878109904407),(1908,14536653850295825),(1909,24474890292),(1910,14172343804433),(1911,8812479994763946),(1912,14388849352333),(1913,11407241090701833),(1914,34289604821),(1915,7442766772962079761),(1916,1659510224232135193),(1917,10915891057019926),(1918,20217229233679),(1919,9434636551461380),(1920,4831698640894171652),(1921,12673878489058825),(1922,34150085185),(1923,7046784136519689),(1924,16386830994574),(1926,16863704746637),(1927,10774465299375634),(1939,849723348854443881484)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27442,get4 s27442 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27442 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x341cb964ce4cbb3a48e3d237c07e2374c9f0e6850512cc4b25c54bff2239089198ccee19883d529eca7a37049fb0258d0627e8d727414b5716c814e5414adf338946d1d8c61a51e467365e9982170999910fcd6a2d688f110ace120d282062d584222d49bd10e1c1d221283fd0c3ca6e470424f3088c660398b9e11340474c88046093804e0c39305093c046016d3564c8404701195c201695e630892ca4fa8afa6f6924a390876210f405b0119d3d014cb463cb40475708386007928648d95c2207824e4c8805a570838652a8d7a0e99aae6d8909e21092e610a88963a0833e3f88ca61d0867a1d2912201683f24b98cba0148cae011821e4958e1e07485c2640442b2108e820cf8d7a0e99aae3f88ca61d0867a3f98f9e308801e3b487e622487f61e88f0a49a8e4237791225c0843e4b7925660c81d241a91f50e1d5e6093c24e4b2430f3d092c9093d3222b795c22048ed2016930630893ea1128f06594920e48d91f639086924bc405b09392a610a83864a59206490932200e8cc20168c9e48b92224ba830e0b58bfe4ae8672192902a0e0845e09b926239d8e5265b888e652467348b920648892ea0b5803a016830e2e2927619c8e820cc9dae3908e523eb92623e9881a5a0883e1d0867a49f4bff4c8842a0e19296481924200e805a488830e48b92ea0b5929a49d83320f18ed220487d619e804e4c48e7e4938bfe22d8aca5af92d62e292e676b91d23eb8fb23908fa6439874221c92523f691e629992394a6d2224ba88b62b296be4b5922e00e8cc20148c9e192838210c926239d91e606c8e52062988d4a5d60e49044472d69c510e1d2420e1842a12593050e1d24210a824e4a68b9e10b84de09392b24c883863ce92950e1c3862f8844510ac42a49052e33a083323d2523b4b9898a0629b82273522330a924d101c40605251fb0f19c522d686e910ad3223d092ca4c88f36093842a01392b110ad3223cd88b62b2842a013923a48896be160924e20492e247e8c2a49c92f535ecc4222d8aca3088d795a4c3aa0ff51df21d8e8a4779cf55a0cc56494560f308924d570c24e4a9438f0e38455551cdee66852d310e9875093c24e4c851db1129bd9093d1da0938adf3cd804e4cc424f47692e64c193ea48392361e288ae00e805a5948c222b7830e4bc93320c7924210e8c6671b8a5a6a992d20b5991a64789420934adf3088c422b7544b2e4937330a88ae00e805a2c1960e20153575ae93054a0c4260d29545476d32251292ca4d5960a48d8aca22c8b9a4a091da483961657051db0fd8f3a49093323a691d94a0c09e3ce93324dc920e0cc92814d5d2f251292ca4c8803a2e488ae30a8b06016880639c830a3ce93321e29356582544b512965b4b2960b4c894ab3d09305512d2ca5829aa61e292d24c8935648d83b61fb8b8200e805a48396524bc830e30482d652a8ae660e944a4b7893e25091f62a99971594c8ae00e805a1ea96b2583ce720c2560b4b295e74c895c33ce933156fc4361b154ab30588be2b9544b03f986d4fccc16718537f2e7844238a448f10d848d4dcc78a4d5cc4a3088ec64248f11121c43212152833e6923528bca6228b527f126872d49ec3aa496c7ca43f524f3b48c4e0f19d49492c8123b488ae00e8cc20168c9e3c1830a1ea8e752b7cade3b18f11160c43216051db313835e60051970ea919673c51cb2fa8be62d74dbf35f8ce236f9b7e51b51832f8965945ecc0a583516320d9729455cc2a201489f0ed8b8622f818a0b59181160c3c63b48d6a20487d61f6858222751533688f31444cec6759416f399816d323c1ba0318ce6323510b0d786ea2fd9b75437c3326ad50d743889cd2f0c3c6290424f0b58c122e090de4648eaa09346073048b8618180c507dc1ca07d49a32688f6e2f09d15397c1ca29b89060ca9c7639750bb3078445425ce824259d4542ccc1606283aa4929aad425c33e2684bbf0738bbd00dc03676196c941ec3aa3d884b20fe496b25a8ab91f4c7d21f850632f78db5410c86a77c4fb76df83d53e8d65243e4f9b2a898453e5c06e7534f9339c9de93e3d9e663885d66824f4f60f87a93cfc3323974f170ea8b7274245830ae8581145c33e14587413c4c05201683d27524f0f39087a1392cc127284db33059c790b6cb720b646ef03f86ed1f1d1a21f198451c9cf0a1c98efd336c3aa46c4c0731c8bcb39091d12f1cc363cf4bbf03f90963974b132e089a11adc8961ad94712c3d1163f085123e99076428873a1e98ad316a8895294cb861bd4a2f3018715289c63a37b914d280c90661c49db3059df1271c72275049a757595f2256cf4257d491f27a8959230ccfa71f48633499449022c08a741482310d84851e4c43619243bb41e88950b6c8360ee82d91a8cb9a2a49d56737467743d8fde772458b33b88da151dd120f544931c28bf600644870799761101c45e116834a70b433721083350fdcc120b588361fb87c10b1c6ba2d7425720d86ae72941f70cf8e8a21d8405) (ReplayFast.packedGroup 6 0x2fd8f29106c882029845e12480a615786ca1068762384888211783ee20a88825c987ee660997e65e85aa26946cb220845e111455f34d841a73586ca1578e1d1b2cdfe34d86ca33c931a2c546cb1068d3673594a5157cd92529441b22080a6117841a1078bf673f411704588f1029d31a02981ea15740a701186ca0298cf21f8cf2e3748f311cbc8166da45e763885e668246cb1b2855e07980a61badaf66d38eda3ca455f029855d1b2c4f6529455f3cb8f2a2d69c5d029d31a0298dfa34d855e6c988862f688b62fb9bee43e455f02981ea1268dfa38494a614a882a23d452b71481172d69c2d029cd36029847611e8cbe38781e618840a734d80a633c8d922c540a712680a503ac3c61f840a734d86ca0298e1e3258d7604c8eda6cf80462b5859606881aa6f885620768b462d4828625c40a70118d362208dfe0798b166b48cfe33e872e185855e14a81161c880a601786ba03a86ea2d495991cbc4e618846cb34d88822b586ca6cf84f616446cb34d8dfe0798b166b48c9a33f8cf647e910a1b2872e73a85a10bfca660bf479b38480461e651ab18e9521440c82e440519b1ce85aa1e9510320f95c9148c3aa30483e2466852143ec82a3c150c34478f273908b033778b0138fcaa646b4aa30ca83aa0b58c122a883e1375d1aa58447271f1809d0eecc362e2960629b89063eb87524ab92e10c5c7ee581882e0ee41cf02e80f70c5974a5eb81ce59c872603d8dd51c9d5ea5eb974a5648dd65d2884a0ea8b9e0398c223b18a5a60c93ae18e98666d99b62062909e5df9b16377872659541cf5eb80ba5d28dd60c5967207380f656441cf59c97ae02e974a0c581ce375cf3a5ec41cf5d297ae3088fee3b1983202793ae3a09ac6210833e3f88ca61d0867a07391225c341cf6b18fde14483aa1fb912a5c596565df882a4d141c307381c12b4daf66b38c711c7c3b61fb83e50c5c0ba43596724bb92f25eb83163ce97b23b1801a1c797ae3b1801a0278e825118332676970e0ed87ee20b8dd657a8ad24eb863a22590a2429851231e971658190c25df4ad357a8ec6006809e5c3882e3088efa10d819e5d984de01486c65e489062d28de25df8c360f081fa38990fa4408ca63db8f261d28ad25f84dd73b1801a4bc92ee28696961e1471f2378dd6286431743594465eb967230880ba56483aa0ca8f3a5ec8ec6493809e3a09aae2108fe238f8c7a32996560c5874a03b84a64a6976644496064eb866e1c7529b4a69c6d1c7c5061c794f1493d7ae3ce9375375cdd639b8785237c3c63b48c22310875a2379af62d18b4e3a584626e74dd70f18ed26558c2249388de4228dd63bf569739b968320a87a1393c2063939afd59cd0d65eb8f425e950d702e9749431c2066c141ff00a81fd0bfc18a305898a0bf90d50efc87a0ef50431fc9041236c02633790c6236560f2fb8bf21f55603321809d57ccbda2fb8f05430daf25d9425b0f690c209655e714b9ddd570d0762c2552f30b8826377993d295ca5601154eb00786e14ddcfee5ec4d6b0ca884a73c470f141871e1c344471118d69259cede237c3c63139c522599af503cc3aa0b480f11b6d37602f454715188dd1b0c6c21b654ab16f9c0249850af02c8d2642b549368885ce636547b22c88b629280453eaceca33148132049c8d303cc0e3ea4ecb30a8eca3988f05433cc3626283b63ae90cd51bcc366c6535716f99dd2edcac62ed43eb0b98c120fa90714cecd926c2409b30a8099463c2062ad506f22f8a765c2402f4758c1a2e38ac6310918e04e8a9e6f5895e00b87a90adc0420ad9ced00bc02e0ab906d014c05238a531332a9b714c1ce8a3f88ca643744b312c9cf543bcc16130441329f94720b9914214484113f4c18a3f490ee71197151fad3061fd87ea531530752487ee58751bf675955220b9565402c3aa40249672d38965290ca4210841f30d781f102fd6b246f80bd282cc2e282419701981952b6c2e62b6495b25695d54bdcf0a30b81b12c5c0463878b163854ed708c85b22d59ba21914cb73b58eda1e68cb54bacb8e3fe52e708c944112fc02a715404b0ed84be74c402f00b80494b5c2d20dcc0fe0dc4b270ed8c162c98fc24084b773028b7545cd172580952d4aed61a20c95b54acdc9a56d52a7098858d4a6caaa1134e3f0b48e3d4a5c84a27648fb2a2899223e9b214a1c5ce191527f35f83890c6c5ba0c6527708a94412b2cace2b29d25498cd2677e525733592533498d65492c5c253a40af02b82320414b3f2ce8b3d48ecd2e52e9d5237d4c933248c96386522f6b087113eacb6a3ea521f0938459362c3d66d49a75146cd8a17694ea6e98519481d3b218e95f1479c94223651c33328d1e4579c32359508b3b78a1941ac24a783466301f866133bcb8a76b430f2e1830d162c07e16240c72dc80c51a5ccde1a544030728401237ccee2374ee30999de106ecb7206e4cbb3b88cb940ad672011417705d9bcd3f6c8a64874e9330a9c8538fcb8a46c4b2730d8b25)) (q (ReplayFast.packedGroup 6 0x3ca856207a8da23a58e1d1f4c8821b887af01281ce1e3cec61c0c82a0bb46f301281ce582931a5de46ef39087011adc84a1f046af30592591a3cee61f48cc519dc8421bc46331ab9861045d45204597bd146c7ce41687d912cc7e6508443f762809d106c42e6f643735dc818a0dc43fb20b889623d909e2ec95c10fdd72a32196690d6c4366f641532c08d05045c09e5979d8a5c640a72938045012c6b6045937e2e780a60548c12220824e296835a2118b4e23e95f656a93b65c981c66d987ee012818a0b99786599846220a821663b435b1ad888202981164df824e296815264b8b4e23e95f656a93b607183aa6d1818a0449785045d45a02982a656a40a70fd86b6029909204597c61068732054992e2c397264c5931e51693b60b5835a1e341171ad909230883f605481122d395f65e1945a4ed8a26045979a1bb9bd65db43f71ad819e10d86c60fd86b602990925f197265e69786516898a30c43f71ad83130f184363108c223b48e2a3198b3a2d28b3e0f099ea365871109bc7ee36c41530fe86b630483f60548b9e42480e62118a5a2d388a65c995aa4ed87ee09b96660b991163f08fca6d89dd217e895a18c426f0fe8b4e5c987ee0fd93b61ad815242495aa211826e5e184b21da809d09bcb4e0fe97263ae87ee0fd93b61ad815242495aa2298b9e0398a5a2118c122a2979a6109dd219d8fc23f1871e20a843e1ec41530fe826e0fe841a1cc8c122b5868e5c993164c7945a0ed87ee3ae883a0b58b726118c323f090761a987b2054878e1b386f60c48b3260e84c63c7851a64d478f30c883a3ae83b61fb98463f090761ec8d8e1e387ae38b8fca17e86a63048b722b98ce630e8e5a32391a63a18fbe3c79e1e34a83262cd468f0fe841a0d783f602986b63048abe5cb94624ef83b61fb98461e38fc23908b5a1a397752d6cc222e68e4e6bc80e65e8978a296898a29d9cc64fc43f71ad8c2260c83fa1ad841a208826f0fd88a609b94590fdc0a65cb94620fd95b10fecb4e1ad8c123088b5a0b987f62f48b9e125983203995aa4ed8a5a0ea88524458fc23f29b6277485fa0fe895b5e68b221188a925f5895a5e14bd351682a631595a92d6cb4e3b486b630896662068c723c28e4236e81165168b9e125983203995aa4ed8a5a23c97860bf818a5e68d5a2a4976d045d6660a9811656a83820274b4f02997c510fc17a142843d2c3c84e20e95cd1e4c7921e14a7730d9cd1263cbe233a495b22f976d23ec84e2149525229c83a2149565211c3aa0ed9565045c7c604546b7029837f22086e10a9c2d61ad411730e8b722af91d20cc91a23a288460458fae3ec8c7a3d288a63398fa61a99b3277d837e0a9874123dc7ee37543af54d936e0ea9b660628112590435b1fd8c1222590a242985126cc8c7a61191160f681ba0318e460db929e0eb8e560cb8359222ced230891d2390898d1ffdb366b042a734c82a51f7d45e56b83f65ca46cb304956254d82e61fe46b73c5888a0ea8c120f88fca31e87fd1a6cc1e23e45232a29bb910fc65668142a738b8b7230e8c122af8c8e3968eb64698f1e3ef8d861a682a62f443635a984625ab435b03f8fd90d5c3620d583ce1f7421b3a28c3a73d833e08640a73fb88f61b280a60d6909256a435b0d6895a23d87f65ee82e61ad8ec656a972610f8f2614846b71ad835a23d87f625682e62d98ec60298c1256a972657b8f6220d911e0278fc23f2851241e8e42719875217e91422cb8b0237897d61c5978672a88ba2968a765e6976e2439621256c8f60d68959299c996387495b22095aa53a86cb57b809d1adc35a1b28ec659895a257b9b765b1435b1ad835a5ee8b6623d8ec610f90c25c946b723d97ba0d688823159c522d383c63b1801a1fd93b6027992e256841220f97861ad8c2e4049dd90d6d7ba3b1801a23d80a64a091660d688820279726256867e0ed87f62c349735848fc23e9907646648f71b2966504bc98a298812d110c4424ed48f320a93651cbc5d665f470f29a976d1b2c77e029443f4ed97265e183b61fb8a7e0629245105ce8e3a59ace508435b105968620f95cd029cfee220878602994590cdce6e6b387e23c240a7029843e0cd907e46f870e39283590cdc43e0298c0655486ca571833635a87e63f79b321e88e4206e46cb0298c064a3928a2b4443f10f86c91c3c7e61fb96863c391d11b2c09e1f1972510fc43e0294573307855f2a29b2110fcede0f199562378d7a2b4435b3e695650d4d14228b43372128e4909bcf1656a40a73fb80a6027945a0cd95a9052c45e12440a76b8841a220826e02941173048e4615c80c5029c01e22087860f18ede22080a647e835a1c3814a157843e09a8115052c0a60f18ede22091fa0d6870e1cb99561b281220529b3e3a59c51052c1ea70b814a0a293220d440a702988173b1801a70440a713f80a5106d72602787c6516441720c882e571426f111845e09b8529029c4f622080a6117841a105455f220845e105cf2e2d68416) (ReplayFast.packedGroup 6 0x1c1472305b97711c3dc126b886b51bcc44e38a46970cc804a3a08b8a5028fae3e99aba5bf86965b946b7012869f3ce945d1a5cc36280468364b975118ccd2e3d145f333491e509dc2764854357304835503acede03a452b01a8681031cc1203144c701b869512cdc720124443025891d10bcf42012437739c83750e1cb8a4b843572dc8ae50c1cd1e70e415b05688ed0beca1e17c9239096c83e096416f3ce8049038daf26f5978a36c979d012c04a03881cd03cc33e3339ac5038c2fa0389bda0d580f210b83025c9816e56a9ac63f78fc65f197fa599416f03882fa0d59bda03c842e0c097263b195aa229966503cc0f20d582fa03891d62968c1a05b852a39c9d425ac82c222e839e5e19c4a3ec83866f5979a13183050e7ce725a0416f03891d612c852903cc0e26f684420389bda0e780f210d93b503cc2fa131835603880f275082c25e190ee56a40f303888820d59dce306929a0be816e46f863203c8c161a7870e130469f4f8957e294953903cd58650d975e03c964518cd41e5bd961e27695650e7c0e24758aa64ed43875168f3e5db42fb0389bda0e782fa10b816e02795aa04497860e190b114ac16e704439f0389bda11082f9096cc16062825a225435705b809d0bec16e0e741f32378355070d1d639c8f9227996b105bc04a07381c20388c1a2e3816e07c88223168f726bc84626b88a5a5e693b614a82fa12cce7275096b227987223c042fb1fa9726516870e12c976e0ed80fe0be452b05b8c5607c44b35f1883a5c941f307080e22e388826f68e3e12c41c305b81c231580e205b81c26b897863068f7220881f213193b60c19799131c7ee5c9430706280e22e38c1a3168a5a0bd8e725f1898a0628c165c9945a599870e0ed883a3ae871e3f088f661b875229d823264441f33068f722e393720d78206393982a6b481f200d92ea6db8e6a3988cc63809e122d484c61d742fb61b836e2eb8fae3ec8c7a1d485124299bfe0f6822a22541f33068b8e39c9d4247183060be8ca24898bf607c41c303881c22209bda12cc772113425b42890aa1448fd271a83d9070c0e2306983205b825a1fb87f60709725096cfee12c97c5070dcb6599416f01281ce1dc80e22e3825a070816d0d5c4de38f844d070c0e238f86f105bc25a07080e22e387724dc8ac63088c4222086321f987ee14a8e72750816e0c187fe5ac93365cb869e0d59cc918cc25a0708772038888218c9d420b087fe56c978e30594621ad95fd1ffce725ac9d420c18c223e4929a74146331dc825a07086323fb95fd18cd45a18c96651bcc0e230888821138c6118cd7864a595a9096c1c26b897c5070c77209681c218c87e61fd8dde0ad966518cc0e22e388fa03895aa51683aa18c8e3e64b41c357d825a07087e637782b604487e9070c0e22e3825a123992e21380e24ed88964279af2118875207043570d59d05096c0e21dc825a2e3937212c87e61fb87f61bc43573b483561ff46f32e38ac6310931a5c996663b48cba39c9d420c1869e40796b20d587fe74144b3038978656a945a3059b1e0b09d421c3425b1bc80e212c9d421dc8b8e088992e57d80e2308825a1fd9665096c25a1c3d45a0b4966512cc4b21bcc0e22e38c224ed843631844b31dc822264b95f60b0835e0388b8e2b18c22310825a1c39b3603887ee1f98b8e4dc8c223b284b276186f11c3c0e23088b8e0b0825a08880e21fb87e60d78b8e4dc8c223168eca2ab982a1c384b339c83824aa84b11c3c7e63b28b8e4dc8c2200d86f348b87e9096c0e25e1945a0628a265e68c5a6f58a5a5db80fe09642b739c8f0100fcb8e2b18c22310801e3b18e9a5859c662fe8d4a0ad892200f83d114ac7f61fa801e59b41c35db979a37b81c1124cc463a78919100d97e16a99790e7c88214a40e322080e21b8438701281ce1fd8302599412f22c88b629540e301281ce12488820e7960a5c9931a0c08ec60ed97ba5998c0a1bc89a620c880256a895a7198152378979a04b838607484025e18b1a4ed80e21c3495b3b1972602788a70cf9ac61588fe239e8c89200c39e5c9888201281ce1248b960c096661bc89a620c97ba30287ee0ed8ec6006809e21182c21f6992e4ed8896793818a42a978620083962dd976d211c67e20c87ee25c83f9054cec67198e9a0d38b964898ac66af9d0e39881511f6c34a1098ba51f4ccb6286439f01281ce1248b962208ede1f487da56a960a53a92260ea8c2a027931a42289a65ee9666302839e0b0887e39881121c487e25e19d0e04b97991f6cede312804a07384922e58ac60f199565829c526bd92261ebcc2a454449322086e212487da22088461eb87ea56a89a65c988325ee8c0a22948471f684921eb87ea2118c0a56a972620d88a75169df2599484701281ce4c3930a5de47db220804a07394ea14ad7021e1449322086e2220852a117804a07384921e3878514ac8821b887d25ee8ec614a9726006945a580966514ac6f201281ce30a8ec63138ac60f1852a))) (q (q (ReplayFast.packedGroup 6 0xc5c03e1fd804a09b8c8206280e25e2426f00d81cd054c03e01287f600d81ce2db8e5241c8c82447911a0628f6a5e280e2504955a5029ae259d40e33088966560403f0128f3a307804a00d803e0738b6e394911e0448f72558403f01286ce00d88820738b6e3949072447911a3f581121e1972a6b886c900dc04a3ce8036306831660c803e03883020549bd66bc961a4db964209b9649054cc1a00d830200f98324db8b8e30680360c0803e316804a0c59832038961a0dc839e49a926659a81522ab439f0128b8e00d830200f8316038961a0dc87ee59090b20274373118963659a964a3b1834f653870d0c5c03e00d8302096d09254d403f0128f3a00f42173fb97b500fc04a00d8c1a00f9832038825a0858ec66bc83161fa93890c5c0e221387f60c58049096c04a00d8c1a00f98320388216096938a44a884d096cb8e3068c5a3b1803660c8ac6096834e5859c6628e8aad0d3c25a1fd80e2012809e0c5d12a42c96f1096c0e22e38462213804a3a0912a6b1833e5bf8b125b9421700d8772012803e038972a03ed12a027403f00f803630680fa07cd8324d341c33dc934d00fcc1a00f9bd600d803e6bc80e22e38c1a106958e560956256b8c1606284de1c78fce43a81f2467403f1fd80e200d83022e38c1a00f846203e9242560956256b923e305818a3b184de444871e0548d063f08fca144809e5478e423e99056428882e1ce86fe22584a61208636327403f0888036220803e1068aae093403f01180362e38ac607080fa56b82163b1961600f9c663528a65070c04603880360c08c1a0708f72085cb8e56b923e3b192262c08e621e68f223a58f3237395e5070c09e08891023dc95ae54795220858e3653898e9038c0fa3b480360c08b8e3068ac601281123ce8c5a31898324898a5a070809e0078cba0d3933259a932a4ee95ae5e287f60ea818a03897166d98aae3f395fa12490ea331853a2678e0236d8dba27281f322e83922c141c3044804a3ce8b8e3068c5a2968ed2489803660c80fa0c08e8207093a24d3936e47b91f64ee8c160ea9ac6210833e1fd86765de84c23f88fe64d682c23298ef621f874a1c48e6216f85c21f8908674393a9070c1120128f3a2e38c1a3168a5a00d983203e830207081f2096926a49983ae5de95b5096c0360c081120128f3a07081f20ea87f619d90b218e92de4b6977a57641f359a978a1fd90b1070c04a0448f3a2e38c1a3168a5a03e80360c09536490958207087f654891aa09641c356b923e5de40fb106803705b804a03e8b8a00d9d420b08882070831607c95ae1ab8cda1fb884a210972a57e9cb6027431700d8b8e0e783161ad93b90c5c0fa00d9d420b081c20e7978a30597025ca87fa3f390ea0ed87ee61b8c1a2e38e7220188ba03f919e1c89bd65e741c32e38e3e00d81c20c5972a1fb8e72202977203e804a2e28c1a2e3880622e9d420b093ba03f836e3ec8fba1449b560f6882a377817a3a4855e296848a5e743175c0803507cc1c21ff40fb00d804a0e7869d00dcc1a22080364a68c1a00d8efa03e81f25949642499936e305818a0c5961a1d787ee0ed977a4ae92b2793431707c869603ec03630688824a68c1a00d8efa01281f20c583722058f3a03e41bf6b8878503ec2d20128b8a1fd89262e38c1a2b5932e4c9978a4ee972a305818a0ed90221bd986e3f08fce2cb83260cb80fa1d490ea3169bd6296979e2629c3e6f189ce06f88d90dcc3160128c1a00d8efa07c96522e38c422598f3a0f182d20128b8a1fd88ea2b1932a5e293ba06283da3f2905631e940a420809e0c89b3632e868e19e86ee411431730680363be804a1fd81f2594933e50c920a305818a0c5869e5069ae25de83b60279cb24409e4d0c5c04a30689661a740370dc848e07c8b8e3068882590963600d953605b966a3b184de316844e2a6964a1bc961a1ee8fe63bd81fa3789c6677540370dc9636123804a07c80365948b8e200875e58684de6b8977a10d809e4ac83164db48030dc81f21a5cc1a01289663ce96690dcc8021fd848e0b4804a07c83723ce86ad0dcc3721238b8e3068c5a2a688321a5884f3fb809d20cc8821bc46af0128b8a56b978a0ea86ad0dcc80212381f22e3804a220844e1378371200cb8e1ad848e01281f200d88020dccf3a0dc48031fd82d20128b8a5948c1a2599ae25de809e3a0940a4408fae3ec8fa614490de0f6938a06296f10dcc7f60b4978a0dc93b9123d3f605b848e01288824f7945e3b186f250687eb44a870f6dd809d1bcc01e1e1448f2e3848e1adc43638a448f07c80365948b8e30686b63b18c5a4898aae02f8e627438f2907cdaf22e38e3e2208b8e1bc848e1c3936e1fa870e123933e2e384626b8848e594888247b809e5de81f21a547eb012848e1c38f3a4ee470f6bc8b8e22082221bc9c126b8870e1d7c16e59a470f704804a1c38b8a6b889aa2e38c1a2b582d21fd8c5a1188a5a3ce87225e780fe241836e3ec8fba4149b5625391921518eaa) (ReplayFast.packedGroup 6 0x37b95d503cc43a228404b006878500dc15200d403f3138a4100dc09e0128f4200f80f200d87c608581ce782878e597421720b803e0cc804a07ccb8a23540f300f804a00d8f4203c8ec6085882a0bb81ce07c882a3c0960a4bf971a3768af5085dc1600f41fb117997900fc42e00f41df207898e6c0403f0128f3a00f412b60d9a3624f9a3100fc03e3fb8129014da1a69885d267e403f014803e03c877e0128036014809e0778ec600d960a59792fe12c81ce2e58c2a4898af61c441df5c6912a597403f00d803e56741c301181ea40a418360d8226638412b00d97bd00fc42e00f8052315812a054cfee03c412b00d80f210a804604a8ec61d6882a4bf84163ca412b00d804a027965e5c692fe5de8aee07340e312e9d5237c405f01181ea107403f10b803e6b880f100fc052038803e1df809e012834a10983c200d8882054812a19b960a269965e4bf8aee0738b9604783461f6805e0b081de211828e30581aa5e0416f4738fa207e415300d971900fc0e203c809e01280362208e8226992064ec971a4c092fa44087ee0ed8ec6225909e42890a63e99076144905244d803e5c5978223c8b025978e4219f83fa3718b0a1bf873a1e982ca0b78b223b08ebe12b850e7408cd63d740f300d837d038c05245980360129e0a58293b24bf9c5220781123a58e8e6da89665e09ac214d8c2a0628f020739bee597804a1fd8c8100fc4aa00f405300d804a3d0945100fc3421d240370128f3a00d805207382a603880360128c2200f98320738c222aa882a517920a483942a3b187a223c8f0a3908e6e399943203c87e1038c0360148c2200f983203840f33789d0e473943d00fc04a3ce803d030cc921a6403f054805200f803605b93ae07082163c580c24db876a4cf40c301483f2220824e2968c223108ec63c4821600d93ae304804a2db8abe0ea8c3e00f938a027936e47c91ea47b87ee3a09ac603c833e09584c23f78fe23f9868a3db82e21449b3244d8ca63bd83e61d28d32030825a4e88182456882a40387a23c28e4239b87e23038ae23ab8de222a89ae4988a29096daf22a2939e24193a9070d3ba05bc16e3fb8052054816e0f683f200d81ce1da87dd05bc0520fc888205b824e29681523088c423b18f120ea8c3e00d804a070882a073809e1e88f0a2af8b6e3048e826b1884203c833e3908e6e3998fde3f8846e1449b3244d8ca63db8aea2b88eae1d280c20b38cd224b8fda6d9871e57292a21e687e1070c0520fc815200f91720278152014803e6b18fde14481c2305818a1c79619070c052012815200f8036073961a5908f166bc93f62e7837105bc0520f681525a2882a05b80520fc8882661877e113416f1fb9729054c1521df816e00f936d05bc15205b801e1da83d905bc1522e780e629680520ea8c3e00d804a05b8c7239081ce0278abe2db8c123a09ac621080f20cf8fde3f8846e1449b3244d8ca63db8aea2b88eae1d280c20b38cd224b8fda0f988926d181ca242416f0548b9e0398a5a01483f200f804a0eb809e56d8e8221080f219e9121054c88201483f211380360738ed20a98e2a2d1856251740e3073803e0a993f5014c16e30880e260c81c20148036073803e54d81524f741c301481c200d81ce00f956254d93de0078c7207ccbca02741c356b805330880e23be819e07081f23b1801a10d86c60148de23198a5a00d81ce3048c22012809e1f1942a50f943224188be4739cc227041f33088efa00d81ce56f978a517977222f8355070c0e210d9d3e5ca8312038cc2203881f20c581c207c80e20c583361da82590cdc0e207c8ec63088c420c590923c4839e096923e20a83350e7c03603881f20e787ee0ed81ce30483164248ec654691aa0969e4e06288f2560425b07c80e20c5803e096439f07c80e20e743370cd87a10e7c31642495610c5c3160e79ae24d3439f0e7831600d81ce1c9933d0e7d38a0c5c03607383160e78fee1c98ec600f8f2a4fd920e4829ace5a0439f0c58fee00d81ce1c983b61fb80360738c123b1803e6d293f60279102793818a23c94310c5c3166b895610c5c036073803e586831639096810c5d41a474809d07cc31600d81ce038803e5ca966a51781531f1876602740e300f8ed203881f20548f2a3848046096881a74a8ad109bc81e1c49d2a6b041f303888820549d3e315844d054c0e231595ad038c26e03881520e740e33b48c2200f81f242483160709536548881a31c8e663c28e6e48f92420449ac21f880e23818de2453958d0c5d09256b41f300f831609b81f2222809d0f6c03e59a439f3b48c2200f881e3c18e4207c91d2027831700795ae0e0966907cd3de237945d054cc2212591aa070403f00d803e12c81cd00fc16e308815200f909207c4153054804a00d81ce41c911a3f58e522db86ce44786ca1b3972a6b89759054c11200d86ce00f815256b801e5d6415330886ce22089661e493b900fc04a3ce803e1fd804a054831609b8b6e3948c82447818a4249559)) (q (ReplayFast.packedGroup 6 0x809215581b2055806218a948902dc232602407b609985a2d597f5018d49216d85b2640401368698566a38ed663e40030009a3e69099ae3388d7e0bc9836168806251e9a3600489aa37091866de83d66d49a3201e89de27d993a0c485a202097e65fa859211e80ca0599a2e2fe8f1a3b19511004da3e6908d7e66b85a244398e20be99e600484ea68e401368f9a423388d1e0e29a3202d916e00494be691892678640b768f8ce244e8415018c5a20bc800260d808268f9a4235f99ae164815e09f81b2001cce226a89ea3708fb668c400316882f2018800602d808226a81aa4d2800267399d2671823a65d98ce03285020e699ca04e89260c14003018800616881aa4d282f202d80820009a8608e999a64080ca69a84e2140839a6809a9204e85ba0f64003018800616881aa4d282f202d89aa0758372338828245f918642d9b7a6d4800212284e2635823a67d43736a0823a63f41d716881aa02089aa138850207599fe6a385c20dc99962498c9e71641d7338828245f91863d990b66de903e6d48bfe000848a67b40b726a9812616985e33882823d9903e2ff9849001c0620bc85a2164800667399d2671981235f921209798ce0be84e2669400701885a2001848e02d9a966a19902075827a66641d708e93a226c9a7a1de9a9251084e268040b7018800612381d608894e604c94de1388502107841a191903a40c8f5a44b80b667f94b263f40b71078d7e02d8a5e37d41d716880820fe40b7338841e67d98f602d927e0f59b5269b807a1de81d5123d10e16843db2498371075da7e67d995e218857e3aa9a89001c0620bc9852616985e0f697f6173823a287864640e90326de8f8a6d4800200181d50f6c2f216883da09898090f6c2f20189852616985e0c2981a16884e6615838a45d984d0e2c93a0d5430b3388d7e170927e6d480026fa94a1018c5a201889aa27a830a6a599d269e8ce20f5918a401430b168806227a89aa0f6806216889ea26a82f20e284e20c29a760f58ff640d8bfe699430b0c2917e46190b66de83d66d499f2000848b17094a10e2d85a6138fb60c240630bc8592168815e018985e020827e06c40630bc85a2018828609f9809018c2f216485a205781b2018808202598126168d8a35f8ce20e2441f17085ce635441b3478d2e67e429f52e829e0f543e73c88d52134431b67c841a67b42f30bc831a10743136389db60c4431b0c682f216883e66a1824a06a93490f9c31a0bc85a226a81aa4d2824a67183e66a0431b0c682f2107da4226a99ae68f83e735f833733894562b7431b0bc831a16889ea26a83366a499d269e8942198431b0bc85a227a89aa0cd9a966748ade3fd90360c684e668043370cd83db67399c235f8cde3708f6640f8bfe66f433701a8d8a4018ff63d990362ff9a660c2cce20a042f30f9848e0bc830a6a59a866748ce2092806a6eb888e69a430b0c299ce67299c625191c10c2cdbe6a09a8e2518cd614a837a52f420b18482090bcc3e612380ee0bc84a614142f30f985a20c282f2640823266682864d242f30f699ce63f9a8e0cd82f214a43db0f699ca633949a0cd43db2b78ff640d83360f6430b0f9859216882660c29a926749a021848ee210a9a7a250858a2b580b90c2c3e6168841e0c29a8e3358d1e14a900644c94be00489262509a9a7869a75107c592669861212294890c2c5a209985923388ade4018ff644c90362ff99ee184842a1e0830a24994be69843e716883e6137841d143da82673824a01a8106249893e2309a75137c5a212384b302c84b26a59a86674824a01a8ade40085523de84c60419a7a24988c112cd24a170900e42d8ff640c864609299c62b79a81107c41e13999e5107c4b2139841d130c24a08c98f512cc5a20f984e667d824a4d2849709899790f9c4960f9434335f8341125c0b2110849666b9a4201a8d8a3fc90b652884af17b9a2d125c49612ada96673924a01a829e362449712599c26748cde35f9bea492449701a8d8a3fc8ff642d9036492831b0c69a69123d9ae68f8dbe69043e70f984e6669448b17299bd0f9c44201a8d8a3fd903613999e60f99a0111bd0da4bd442b4d2948a18e94d5107d9e666999fe68098d62b782f20cd441b0f582f22ff441768f9bb669043fb34885910f9cbfe67b43db6408dbe63f402b00a84d10bbc6020bb9dc63519c510ebcd4e36a861659384d20078e190e7d0be3e5437f0e6845d0dcccd6349925645a916e42d8ff612e80026a7435726c86610d1c5aa3498d6644c90190d0d24a75486310cdc2324a14317495837a413431328794ed0c2d34a53780fe4f442ef28f9cd50b8cc2264f42df36b9b4d05ccd9e274817214f42cf0b394b621a94d90b3c85220d94c90a9c98a0a942cb0b382ca45897550b3d57656b883a55842cb214886a5b742b3164964e2749c090abc0365d442a730f90ca3f790f6765428f0c282ae0ac425b5cc88be5ce41c721b81c64e142571499aa9056cac6056421774e9891054d73e) (ReplayFast.packedGroup 6 0x14800230a81ce104c0361a3973a1c984124d0962e0b5877e50940771318036130865201d903a40d8f763df84ee04189426a39e0263e44ef61592765fd44c762d98ba5fb86fe62b445b08a98c9101cba2117439f13d85a10decc6e12e4017616982661380163608cde26c8dc10d5c316194903a6de9b863dd834602c850e2b799c613199c10d1c78e604431768f99ae60d9a3668c893e0d542ef02c864240e90363d6913a11984ba5009a8d083da3e6829a3a68c8cca360839d04fc092003848e0049a3e6389a0a68e820e332813e3609b89004c6f6004420f0839a3d084c0124b98345083c57e3499a39042cf227778f31003d836616982616a864240e903240d8f5a6e3913a01e9506055800e06c84ba26a940103cc0f268d40b702d9981014c66a19b805265e845e0e4877e1b8820e64c8ec63c2803630a962e0b99749014c66e19a805213f87261a3837a150810a6a398ba673860256e8f420838336116410b13e84fe014837a042840617f85421ce87261a3847a13b8daa1d882ee0c586ca11782121dc809e1b8883e0cd9c523c092ca76785b10c5d7ee60498522a0831513bc5fe1d7440717f85421ce98b66728ce2413900618a8f661d882ee69f8662372410b0de872601484fe195873a15084ee13e8406042445b06297390abc2ae08344071c9854a1cb845e11687721df809e1b8820e1018ec63c280365b78c2a5d4962e2bb9749152c7265fb981219d86460c595ba2498ec61de44ef63e85ea698437b1528053014859d0cdcec64d9422708485d262782426854213697824262a410b62e98fe0899859014c66a0149a1e19587c5014c4fe042805205581b605e86361c986561ce868e0cd8a5a3b882523e7914a51c85da28f8ab608489162e481ce0834337195873a15b84fa13b833666a9a162b7837a78144ef1a28739014c6560148739042c10a63f866a68785d61958739042c66a13b84fe1f687923498cca195873a18c8ade178806a400900656e8f7a3d991323b1810a35993661e689262ae479368698fa1e499c91f6c7da34984fa609996a5fd47db13e9855167c4ee16747c71ce85d269947bb34d8a3e6cf479b68598f6671879304f8ff22b7478f0f5984d1ded3662ae475f1ba86e11cbd89208998c908dc23662c822663d4237090823661f43371748d8266f833626a91765f4410b02c865619a873a19b872e117836a040810a08d8a7a36098d91cbc72e632473b522803657547274d280364e5463f08c863d1c8c5be6f29261123c48e3e3471f68f983668e9a321bfccca250806e42b46f76f284651bbd9e667f86ee66940e368f983669080b268b8d7e3c685ee03846f3689873668b46ef01a9049041c0b204146e71ad94fa06282811b2d892090998d1add7865e08f365e246af2f78a0d10bd4e65ce842e5e045b316c94e61a7c0365ce469b2fb8a091a5d89a606824267d468f5d3803654041470b181451a2d826174984919dd8525fb822e5fd463b19d9a72251984d177c5de18e467724e893e61546636a389ba62d46471808d2617897ed177c5de63585d263645df17a85de677463b63b99ee1759a1118cd9aa66985d663345b7616985e457985516cc5b26a085b662e462b6a485ee69846033498cd6358837a51345e3335954a14a45db17685e268085d268845db6849a6a17699ed178c5ee17899dd16dc9b669d45b36ef89ba26c98ad15fc09215581b2682815636086e663844571159981157da2e174855d060c182628455f13599e503cc23663840031578c223c28ec63b48eb20008de25309512083950e39f93ea4f480f251f886a7488f1d157c20e154c04e53e446f7568d3613d80ba1e085a230a8b925128982057846d14fc47211e859114ececa02e4537665998a26c998d0c1c43a0c1452367d89b267c44eb68585aa67d44df0078761130da7263c944267c42c731382c5129dc521d8448f12398da16a98d50d1d8fa63698fe6358d823328345059c736059448f16c935510ec24a08f98b1105c4c2614823a5fd40b702d98c9059cd2612d40030599a4200084163078439105c002543841654040030599a420009502308843b64f95123c69a2d000c16668f950e48d94e600084723cd95123b18f023cb993e3448f322f68c2a36d80a21559a3226f98a1038cd2e0384167059820e54384165409af242e94de4f4841e53b88a2112843a4d2848b397947d107c5222d08461105cf3654483fb30b993d0e6d50e0fe839a54043fb47680b9041c06604143db62f85c262641670838166166850a000950e0e695023088812530849a1db80f2523809e419947d0e6cf360139511082c16a082438b5ce974a5cc906e5d343732fb8f09083c20e53543431079a0216f99010c4cf2e1b843075fb824600542fb08f98be62e834262642f30bc97ee08a97f50bcc23208f987d059c16608394d602e91da30a950e540993e3cd9511083d50e3d08f3a54082e254440d7035820d0a0d3b24ed8f364ee41d749285c26f24167)))) (q (q (q (ReplayFast.packedGroup 6 0x3484ce07897aa0a19aca01a402b004800600a84d6168402b00184d601f802a004800616486160eb815e38981fe3b7936501fc00600a801201f80233538616008402b00184d600a406301885e500ac01200a808e460809302e8ac630a809a0ac8be63c2402b00184d600486e20238006164815e31783123b18d5200a92f5023c00e001801201f80771328476184812e02e8c2a3c08f0a39a90d901ac076194903a6de8f760d1808e0da810201b806a670408f1e186ce6659d6a65d407766b983668c8076542407f135859101dda322509a39019c41603c9835014c4de0fb403308d8675004c4da001400f46e86e1001c05200485a213c8006014800e004839e67e99fe679989a168800200d981a08f80ba1e08162194903a40d9b863dd8f7e77999f200c98d63c08afe64c82d265e933e043827225199f500cc06608f9dfe02b892600c401301f84f2001808e3c099fe67e8cca01f800e01499e6000803616499a6004815e46d822204c9bae7868075023c50201fc00e00199fe01499e60008036606809214199fa02e8ad601f8556125808d01fc07e67d824a03b40930018052000803613d981a67f99e616499a61bb8ade08c824a3fd98d667d90363b886420c685a61ee9a01023d9e667798d61239d822d5407f332809215599de3608ed663581563b881b267c89aa01b90be17c400f014800e01f84f2168407f003800667f805200080361b88ec63c08f0a30b8c2a5ce81ce65699f2148825a09f813607e407701f99f1003c00e0ab403326a89be6e599f1003c006606805200080361b88ec63c28c2a0fa8c2e07386ee0888411001c05200185a213c800e014848201d803201ec27222840330148482001807602e859a03584820148032003800601d807a16680ba088800200d853e51e86523c08e6a30a88123c2903a40d82de4368f5a44e85a634685b602c84b901ec0e216640770148006003803208885a2166800200d853e0a4807a26a8a8e023804601d8d16194903a3d6809636a8b163469dfa5fd98ee16e82ed025c62e23f8342555400f014800616884f2025805200185a2166848202e878203881060038306085845230988123c286ae0b788e246341070148482001859a16880961e080e2228845203b83062ac921628582060be86ea1b997ed03bc04e0a040e302e80e2035c762026cc2a204409700c805200185a200084f216880160038079023c01668f983668e98a26388cca01981423e1819101ec036005808e01d9b96249865240e849e3dd807a041987e51098b5023da3e60d9a3a628871e33280666e5892642b403301480060e740170bc8181003c3fa0a040071208006003801301480ee0008782058817a0ec94525168f3654b945d003c00613c80521208006140910e0008036164815e02e91b62b5822204c827e75e800e19484c240e9b7a0f599ca51098cd003d7fe0234007014800600482660038506088800200d8556123803268f9a3a68299ba638401300181aa120805200385060018222000803615584a20049c7e2498016194903a127807a0848262228407b61698563329251005da3e60d9a3a68d9a0a3329e0645b913a6b64013120805200385061558006088800200d871e194903644e801622882621238011003c00612080520038286228400f13d800d00cc65240e90323d69b8e01e80b212e837a31f9a1e18f98fd003c006088848201480ba06a8592000803614f835622b8cfa71f8926003830a36a8eca35b400f68f99ae60d806a2b780b254a400712080520008036001850604f809215580ba26a800e00c89ea08382ee00ec5aa16e9a1100cc9aa000803600c88e200e82ee16a9a1a41a9a1500eda3e68e9a366828cca7818d8270d400713d800500ccc2e0254007120805214f859205780ba1db8776058803206b803a110800634d8f0211b9ac9023d9ae1519a31001cc26001800200d8f0a1c48ece59385a6190903a6de8f5a0d180b20de84a900ecc2600e8d3602380970dc89fd023c8e26d7403b309853e51e80e20dc89fe74b9b5e34f8a4a6d78d3a34f8ac63c091123c28af20a091ca0b180d61054033164815e06c803202384b200e809a2ae403b025831600e830912ccc9a33d86c100ec59236a8d3600e853e3ea430b12c985e616830a604400768f99ae6908d7e001413f155809206c815604f448313182af01485a21b88ec63c28c2a00081ce3c0848200d85420ab44c7014800200d86e23b18f023c28c2e30a995a13184ee09f827a14d973913bc05200086e23b18f0a30a81ce3c0803613b85060ab8482150c72a417962d13bc4c601480021b88ec63c28c2a0738c2e3c0995a2f6851e6b284ee0fad1823b18f0a1558c2a3c0871a70a8002073817a00d82ae5b783b60fa849a58b450f123873913bce42000822205e80361a3973a2d984ee29682862a5973e73988ce23499766eb998113bc17a13b826214d44ef2d9892608897aa5cf8a62739985267180b254244c71b88ec63c28c2e) (ReplayFast.packedGroup 6 0x27b808200e800a0158ab24858e1200ac56600a405700080220208266159848e1ce802200085660998621008c03a020800a01c808a015858e0088d4612980cd008c056163847a00280221d8808200e80020348e8e71440230228072020802201f4057022807201580820008dde02840cf0088725028c55a1ce842e1c9868e29f8105022c072015803a3b180823128002002808a1638dde11e8ab24858aba3818a3201f801625a812604680a23c18aca05c8bfa0348cc20f340a301f80163bc837e04098a24978681022c0720158082000800a377855a485802901cc05602080020028d9208880ce0288dde03c8e1e34d850604c808a0439a3667d9a7e67198b269b8cd201c86026eb8f421a340f3002803a38180a2163847a0008ec602080d5028c0ce015808226980020028d9203c8e1e34d8d4a377855a041810e04c897625f8b92028410f486976a5e08a5e5e5410713a9a3503cc00a000803a015808226980ce381817629181ea11c8c4a0348ace3a384f20e38299033c00a0008d9201580ce387803a3b18d4615840cf0158082269803a000800a3818a8e28f8a961239b2615685060a2808a03340d71588e8e034d65a6b040cf020965a0008082269848e156847a6c99ac23b2868e0338f4204840cf5e197ae041976d015c00a00e8e120118e0a3b1800215880563a3858e11e9ac1032c48e1598295025c53a6b040830138039015cd9211c8d0a2c5403b000800a36486e20598096015949e4ce8e2238695567718a4632b8cb23518082032822203384f2156803a03440cf04f8505032c0021b881660258056002949e4ce8e222918d923868cae32c8d460209dc60a080ae13c858e02e876205a8ac630a8dde3b48bc268a4083020825e024c5861414083055878202e85862b18506032808204e8b92051405702581661b88882000800a36485a61db861a228878205880ba3b28056163847234284f613c805a3528e0e02482220798272034864e02794fa40e90323d69b8e0438dde0338d726e540cf1ad80d625d80ce5ef887656740cf01a8c86486846a68540930a080ae4858ab62798b9224440571b88166025800a02e8eca228876e00085860988dda377921602486e202e8ac61e08d9252b8d363a880ce3859b26016895608082060158365033cd9234d8e166c98a462e4896d025c13613c814204d81661b8888200280021db80ba03c9556123856637780ce088813202280960a288a1033cac630a949e37785663648e1a3518d4a38882820088aba28c8b92257936a4558b063ba80ce2fe83c605c40f31b8816605080ba3b2813622080020028d92060858e11e88a23768dde0168e0e064822204c828a022809702580f1064c2822ac8021016c05a3314183059972200041431408137059800a000814204d850505dc55a1234143364933a34d8e166c981420a08a965c88291059c66a1b8415f0898689041c8be04141435c8801504fc26a2284137156848e188955500ec03a67785ae67b410f62698b611997ed034da3a68d9a0a60d8946157810d02ad9ca0f59a71025c0aa19484c240e9b7a0f599a667294aa633402300880d2025412366498ca660872265e40f3628989a03c98b5043d9e66289a3a0659835041d8ae67c99c21809a71035da5e62a89b669640a722c88b6029402304d987d002c00a0138021026c12e00140230028002008847a02640b311e88fd025d8e208b9a35002c002008855a1b8888200280d6008800215985061dd876e02e809e3b280b2025810609a8672555409700080d60028dde14180b204881327418dda008847a04b809604340b300086e2035800a37780ba3b2876e02787760088566220810655580b21b983d9041c5a614986be04f810662698aa1cd98a504fc6f26794137628823a62c410f67999ae69098e20a79a31041c64240e9b7a041879666999be05999b5041da9267e9a62693841a1cd84b5040c45a66040e30388bb503cd4aa61f40e328d8175002c022000855a140800902ad9ae02a98e268c80720f58a1277f40d3091822a63d400b00080221b880d602e87821db8eca3a880e20028dde03488a209c862e555834202c40d30a08ab22ae801664588a21038451002c76e1e087762208d9e11e947a02b8d6e0a094fa37786b600280d2555400b0a49cda07b800a47f8115038c0021598021035c0021538021034daea02c80d268085ca67b40d307585ba69a40b367984ae69040af02b80b268d843a61440b3090824660d40af628843a5fb40ab68c89b668d409b5968005002da3667d9a860758009008d1ba00840934438505023db262d480772d19d99008c076189866a195802100cc4fa00c407f4e593b63d093b101dc5da555406b232945900ac48e269402317689a5001cdda1f8400300a80020138005004c3d22ed400700485920008006008918201d8091000c00200ac4d6001400300485a216486e2000803600a82220018f023b18f0a2f68c2e30a995a0038d4e0eb896201480aa)) (q (ReplayFast.packedGroup 6 0x30780262e784623dc90ba60c9af20028ec61c9947e53794ee1c38b820729095009c026019802a1b1844a00e40674f4802b009802a1b1844a015402b0098aa6475807a20a802638f8b461b184362a991d66bc811237781aa281869a2829b922c089963438e7632a802a02290d62af8065022cf3a022402b06a9cbe3778f2e387865e00a8595022d4ca53f94860b6949501ec1ce1b1844a10d87e62a8807700d9575019c6c610d844a51a832a30f9af253394b638f8b620b394da54f8e7e3ae8fe23508f6e47889063c794d2378841d018d3d63c69dd1016d3d200ec03650940272098c1e6bc8c42009841e2a289921188c66475921e2ce8b422d19b4210282061d68eee03040270168036509805a00d80261139bda4359af20b5803a0168036009844e6f690d66bc80361c980765cc40270168036509872601680365d4805a0199ae201880365cf809e30d8a6e24180763a08025018c0663b19ae201680360119af24ad968e0cc807a435977a01895d25b6885627181f2589407b3c991d1019daf2016806600d97565cf8c3a39f8a6e2418076009c0364b192be03f8b8a26a87e604496de0ed882a58b82d20ec836e61b817e0618fae3ee8baa3d29b560c9832e254894e0098d5e240407703f80360b58076710962d01dc2d630480fe00d87e62069d765b7406700d9731016d4d64f4805a6bc934a537848a53b405b4f4934a01680566bc91d65378a5a2e3800e6b88ec6489804648c94ee02787d20cc842a2ef8739018dae22068785016d3d24d2805a01580fe0039ae253b94f60278c362418abe0e18fae4f3405b6bc94dd014c90603f8a6e181403b4e697365d0830e55e40330cc8e822f1402355c803651d401754594c621a9481004c876027400f00d800b3ce9511000c0021368009000c00a138800e002801603680520049a0e00086e23b1801a00c4003002800e00580da0148012683876e1348d523558cae02e87821dd8b2a0558002159847601395560a080223b28c2a278805a2ae8a4a2fb803a608851a53e80fe045976e3cd9771016d9162e489821ae401300486e2003800a00580da3b19b7600cc3ee0f94013005805209982220038002004800a0368882139876e02e84d22b58d5627e803240e865266b812a1629a31014c012003801600280021639b5a01686e20149af5016c016000800e004858e6d6800a016820a0f18ed2377873e013828202b80e202e405b005800200380121639b5a00280da37680621b894ea014805a02c4063005800a0008012163816a0039b5a1cf80da160804e1db84e608780221348162355878202e803a2b18c2a2be807a2928bf2583837653e82ba0b480de657988265899666498af218e8929016ccae134402336482e9003c00a005861e003802200284ca005861e184847600084d602e804e1638eca016947a025405b0168075008c00a005861e003861222884d64a9401700284e200284da0228002005802200284760188d923538e1e5278092386807e3b19cfe02d806601d8a3a02340630228002159800a11d812e0188006555409302280020028d92353804e386408f0348ace3a384062d7401700284da008801603b807d022c08e002808a182800d023c65a022c00a13880220028476000808a1b8807e019801627b8ab23848099022c00a132802211d80020138282019801627b8aba02e8eca016c8ea3748059020c3b64fc407727b8ab901bd75600d951100ec06a514402300284da00840336de9b860d180aa14a99c201b85f1008c02200c812e0028476001800100cc00a0008d4e00880323b1847603540330138023000800a008902a00c955600e98e264085ca63b403b00e9a4217d9a2d00ec5ce1719a6900cc4763648d4e32493123314023008800a132847600086e222880960a180a5008c00a13284760008012163861604b80961b84013135800b000801215e8012020800a000802201d854e00e8dde09d84fa00c40770008022004808215385de26940575d48036543403b19b801100cc9a601f815e1a54023004803a3b1808200280023848666183807e1588b462d484fe00c8ab22ad89e613e8979004c03a020800200280220048d363818e0a159873a12380920978999004c002377801100ace12011847a1f440130008022161808a1598012141910e020850d004c0020028d920228e1e008801200e8ec6015802a6c98a4601d856100ac08a020802200a8001022c0020088586022850644380025c88021022c03a00480023b180220158566188808e1584013000808200885860158012022850609e825e0328739022c0020028d920048e1e00885660208056068873a123826209781ea6c9808a58e8ba26fe8eca6b0868e4c68f424b0408b1008455004c002002803a00885860158e12004850604c827a043998d004c00a00e8e120008d923b180220158c4a33c81a206685663699b26140862207985622c58b462d4926e74a80125f040735d495765b7912a58b40570008022) (ReplayFast.packedGroup 6 0x32986de0f8908e1d28c1617091de50e40a30fc833e21b9d923f88ca61d0874a1b586d264a99b212f85be3e098d1026c3aa000955651497ba76896c22e2886e1ef40430aa8f52770850500bcb8e3108ac61aa82ba01080de770802e141406b20385265c487ce0f286a900ec04e01a803901fc0ba30a8af901dd04631d8ff901ac0ba30a804e1e081621dd876e2038afa3b48e62146852601d8b7e01a4077314809e01a955621b9d35012d5e221b96a500ec01a56595ad006c01a012803a313803602b807601783c63b7807e2b18b9646e9c5248992221eb407f01f805e0128036073975202a962e0b98e523008a7e044973901fc03a017804a314916601f405f006804a00d96dd006c036006804a4b0401b017822202b8c5201280b20288ec600683b600d962e02787f219f809a5ce818a29f97163f08fce1448fa641d8f9e4509cba2c88b1e2de92ce5de89a61a0885609487a6175874d026c03601280b202b80a23b1801a58b809e19f87f23028b02390809a0e582c25849c963f2409b0178c520128c0a00d9dba0268b761c58b7a5cd409b00d804a0178c5276e80ae02c8ec6006878a2c08e320288e62377962e027867e1fc822200e8b964898c2a302913e45090761449612026977a26988561e9850a0429d0e2ad9a55017cc5201280a200e834a01f8426017811e07640b3028830200e40a302a804a00d80ae3b1801a02881ce0278aee58b40af314804a1b840ab1df8039028c056012c78200e40471fc800100ec0aa00e8c52011804a11780b2028844602b40b302a8c52011804a05240ab314804a1b840a3012805900ec03a00d962e012c04e01280461db80a202a8c520448b7e0a0809e5028c7a4518bce1ad40a301281621db8b7e0118c0a02c80a2408882602783325028fae31e89321a991461d58bce29c96f25ca96e65bf93663a290c62a18eb25728de221c8f1d028cb7e3f28c7a02840b35809389024c0021fc809102ac03a3149db1012c04e01a404700e80463b180aa01240af00d96025b740ab013804731480461b840a700d962e028d40a027404701a804600e858202783f6011803a01a85820278f365998c86024408b3778f01011c43200e8c52121864a0e8870a0708e2201a9556024804659a932a5e7917a0228a6a298977206986b5011cf3621995465e6403b1dd803a029882a3148036016807e3b183361c0973a49c81cd00ec0aa00e8ec60068702073809e2f280361dd803a02a882a0cd8ec61c081ce0b580a24b08f0257c8dda374888601180061f48e1e1478d4e126866e76f40ab1dd80a731486e1028cc520e2403b1dd8039020ca5e020409b00d9201025c00a1e840935ca8f365c9408b10c81d901dc47e11e80ea4a440271f28ced002c826022800a20a803602590923fb802601cc07202740270098096022800a1f98c2260c8b9e0398076024809901dc096022909201d409b009869e0224097002882a3fb8785024c3aa0078726024809e5c58aae3f0922a6d890f21ce40932e783aa00d872636c97165cf8fc26f586a26c3890e6d88bd638481b6585873a5a4886e027408f468809d022d50e209800a20a881e0228fee523947e03e94c1022c82a42481be002408322f8b6a241816d008c03658b942610f96dd003d00e52e400b20980562098c220028036009800e60c80220739bda10d973a30580361f9942655d8b8a20a808258b4023003800a00d80261a797563048abe3088aaa60c8036009942609680c6441882a58b97ce55d819e0088091003c00e1c940830b49279002d50e2098009008c43638a8b4a0f08c223199bda0f18ed22cf99ea24d8d9a3bf400b00294d5003c826015800e5d5800e0208b9e1f98e7e42480e629680220c094d6022808e55d8db20ea962e5c58fc23f29b6241d86a63fa857620796de0b292c64af97323ae9ade1ec9cf20ff8f1e2e08686053818e2cb833a409902e3d5909a2319ad6252408b0038089008c082424800e00987e602594d6026818a00883aa5c58fca17e962e41c81cd008d5323208021026d77e58a900a55b40970208b9e0398a5a424800e00987e620694d65ce808e55d83aa5c58fc23f29b623fa85fa07382ca5cc8b6e0969cf23038b2e58f408f2a4957636c973d020c05600a9426023802a20787e620a94d60628096435808258b92d65cc40834758a5a025818a3058c222499bd602096325b897460b490220bd8fca3f38e4241590ea1c1858a6c440830628c1658b96de5cf82d240883b23ae898a0bd8b263f28082390905636f8705025c18a320962d024d6de433973d023c02a022c0265ce402b0038055009c02642e80560098b9e1188c1e3168a5a42e98326bc802a00d808a0238ec61c997325cf8092072801e019809d024c7265cc973e0d396dd023c02a00d80263078f7242e9575022c02a6bc8c1e009983242e8f722e7846201d83aa00d87265d597325cf8b8207d807b1dc809d00ac02642e802a53540672418b8230f833e3a089a2708402b))) (q (q (ReplayFast.packedGroup 6 0x8ce4253589062af8c121a48b6a08694262ba809e0b9876a0114017088800e0fc824e2968c2201b809a53583aa00e800a0628c160058e420088b9e00c80862af804a36e8f0a2fa8eb23b38ed20a982ca5cf8a925cc9cfa3038046441807e6d89cf673c809e0c88491012c18a29682fe3569c0e5cf40330fc94d60ea8e420088c22002804a00c8f09012c3023b4877201c40330fc94d60ea8e420088c223ff82220938b9e0628a5a36e83922c188ba1dc89ca0279d724384023088805a11382be008401708883f209394d60ea800a0128f023b48dba5b782fe5cf8a925cc8016016844e22780236f68085005c056535818a7478086005877e011400f01b809a00294d655d800e424805a008817a062973a6bc9366377973215c86ae5cf88ba014402300294d6308909201680320b58c120f780223f240332b583a60ed96de3b48f063c28e4234081ba4468f6a02383821ac4023535805631e85fa02390721d98045003c0863068f7201691d62b194d601b800a01580225ce8a9e2a297325cf80fe0038bae26196be5b780323f28fea31e809100cd0220118dde0ad400f3068f724758a5a0168a9e5cc8a8a5cf800e03f800a017809243487520a881b600c40932418b8a4758a5a25388ba3d340330d7800a00c405f0d78fae1d482a206d80332398421003c90603f8b8a4b192be02796060ee833200c8fae3ee8bba2b08fa61d49b5628891923c68dea3798d5e77d912600340230288c1a3dc805a0158b8a0028eca4758a5a2e38ac6535803a31080aa5cc802227c8e721c082c25ac805e22e80b2712809e3ec8ced008cc160628f720028c4202b80b200880a63b483c63ec8bfa439809102cc35e6cd40af002802502ac9aa028800a3b28c1a3dc91d62e38ac600e82222498aae02f8e721e1835e1248025028c00a50b8e6a5ac40932618bee5f640830048042024872601b809a02095760d68085020cabe30e809a535957610d819e31a86c65cf9732096973a24180564248082016815203188224418386027409b3ce8055024c06e1c9809202180563088f3a60c94d6509831e5f3832a5b780465038c71024c3f20028c1a47598324a68a9a016832a2e38aa60158f3a39f8b8a535973a5cc973e0ef95d60248e721b68f01024d1d62a9973a305800a3b29bda09c804641096de3b485260958519021c0f653d4043004868d009c0420094007010800501fc0426fb40770109acd01ac042743405f01090d9013c0423cc404b002879d00bc02e00492c1011c01258b80365234043004923600d92c900fcc2a6ac403b4b0802f00d9231009d0da38e401730490720b99b29004c01602e91da1e081621db801200e889a10c8026013809200b403b4fe801500bc046557971e5058b8a74d804e59f40270e68017004802e005802602e876e05887822e391d6296804e275803a50182d201093825b5955241f886a00f91962e196a22a79699010ca5a2e38b8a553803f0b487f20ed90fe49e9d363eb8bae305886a5699dee0d8403b4ff96864de95420b48b8a0ea90fe3eb8fb26d88512654901659e8a8a59d4027005802e00280121cc80ba1dd81621e0866a2e391d601389d63b286be00e83b61fc867e692885e21693e656c83320b490820098fae3ec8bb2305907641487b656286fa1428dde650403b50683320b4803a00f938e55988764659d365bd8b862a796e900fc3324208fae6d89cf6558403b4e4972e55a90820ea8fae3ec9b62144995240597062a296f9005c76e027802e02e8b8e1e081621dd876e004804e27594c200e803e52080165459306729403f44a947d00ec03a4f6402f19a816200f8826004855200b80465c6402f0da805e00b403f00496ee20981621e08046506403b00e93c64f293c23a2867e145403b21a885e519402f11488a1004c80e02e876e1dd81621e0866a004803a2e38c1a476804e3b496524b480763b28712146826e374855a00b87d60e9950e3a9951251f93d202788762e287be46c99be1b79a4900ec552004c0ba2b1866a1e081621dd876e203801230a804e3b4803a3108b8e59491da4b491d601d8eca0448712296806a146826e056855a00f87aa22e8042549935255495864f895b221c818a0b49885010d3de0b4809e4d395827278ced00fc4be0a38086010403b02e8c2a3b4804e004803a2b1866a1e081621db880e01294525558afa04482d256783c61f5837619e82ba00f97ba5b09da233b83323eb8fa61d0874617b85ba651404b3b4876e01a807d004c0ba30a8ed2013803a19a878205887761db880e2be8eca044871201a851a374855a1598532026965247691d609b802e02a832a0b4801201295c657f935e5778876465404b0b4832a01296d64e096a221e9195012c2d221b9d9274d8fe22c78c7a028836e1f09a2e62a823e30593a5004c2d20ca8b8a4209d363eb8fb26d885126fc80ae00483aa01290164d840af21e81c502ad45a76994064fb833e0ea886e76480a23f78fe26929a2e66f8512) (ReplayFast.packedGroup 3 0x55d801e0ea803e6d8913e2b6974a0168c2a002805601480262de80063818a2e5cf403f004809e764873a149805e077400b002803d009c00a009405f0028569016c00a3b240530028f09005c00a0054003002800100dcf02002c00e20a8fee20780120028032535803601040233b1802100dc0360068071012cbda418403b00282e100cc8820108f42015402b2d9946e0d440230138561005c336003c01200a806e5d48f360048042020800e01b809a0fc8222002824e29680165ce8a8a5cf8062441808a08883f20938a8a5cf81ca6bc973229680220219bda11380560198079)) (q (ReplayFast.packedGroup 2 0x3b18002535802201092c22de8c0a006973a002957601183aa1c08e6639b81ce00189a6009806a46e4027004990e5cf871600a81d272b913d001ce6e399800e3b180763c88e960138006009852e012402300380124b08036376801f3748021002c0123b186ce00b94d65ce87f200696de) (ReplayFast.packedGroup 1 0x800e00b803a0258d02007400300580320049752004800e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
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
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  intro h16 h56 h64 h78 h84 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27442 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(zp true [11,26,47] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1543 u22 22) u62 62),(zp false [3,9,23] [] 0 0 (by decide)),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,bk45.2.2.1.1.2.1⟩,⟨⟨(R Z162 u20 20),(zb 38 5 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1784,(zp false [6,29,54] [] 0 0 (by decide)),Z1784,Z1784⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Z345,(zp true [11,31] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1178,(zp true [25,26,28] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1991,(zp false [18,29,54] [] 0 0 (by decide)),Z1991,Z1991⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨Z501,(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),Z501,Z501⟩,⟨(R Z1330 u28 28),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(zl 41 1 [40,43,45,33,57] (by decide)),(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z821,(zp true [11,41,47] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1578,(zp false [3,23,54] [] 0 0 (by decide)),Z1578,Z1578⟩,(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 47 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u86 Z1122 86),(zp true [14,26,28] [] 0 0 (by decide)),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1853,(zp false [9,23,51] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.1.2.1.1⟩,⟨⟨Z366,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z366,Z366⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2038,(zp false [23,29,54] [] 0 0 (by decide)),Z2038,Z2038⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1383 u28 28),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,bk107.1.2.2.2.1.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z883,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z883,Z883⟩,⟨Z1625,(zp false [5,9,29] [] 0 0 (by decide)),Z1625,Z1625⟩,bk49.1.1.2.1.2.2⟩,⟨⟨Z256,(zb 53 1 (by decide)),Z256,Z256⟩,⟨(R u86 Z1139 86),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1889,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z393,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z393,Z393⟩,⟨Z1258,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1258,Z1258⟩,⟨Z2067,(zp false [29,39,53] [] 0 0 (by decide)),Z2067,Z2067⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,bk43.2.1.1.2.2.2,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 33 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z962,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z962,Z962⟩,⟨Z1743,(zp false [5,29,57] [] 0 0 (by decide)),Z1743,Z1743⟩,bk113.1.2.1.1.2.2⟩,⟨⟨Z306,(zb 59 5 (by decide)),Z306,Z306⟩,⟨Z1155,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1155,Z1155⟩,⟨Z1964,(zp false [17,29,33] [] 0 0 (by decide)),Z1964,Z1964⟩,(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u22 22) u56 56)⟩,⟨⟨Z459,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨Z1304,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1304,Z1304⟩,(R u45 bk43.1.2.1.2.1.1 45),bk45.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1499,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1499,Z1499⟩,bk45.1.2.1.2.2.2,(zb 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z772,(zp true [11,28,37] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u126 Z1549 126),(zp false [3,17,29] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,bk45.2.1.2.1.2.2⟩,⟨⟨(R Z167 u20 20),(zb 41 3 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1063 u22 22),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.1.2.2.2.2.2⟩,⟨⟨Z349,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),Z349,Z349⟩,⟨Z1186,(zp true [25,26,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1995,(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),Z1995,Z1995⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [47,62] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1336 92),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 25 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z825 u78 78),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1582,(zp false [3,29,39] [] 0 0 (by decide)),Z1582,Z1582⟩,(m.sepC 47 (by decide))⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 10 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u86 Z1126 86),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1862,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),Z1862,Z1862⟩,bk113.2.1.1.2.2.2⟩,⟨⟨(R Z377 u16 16),(zp true [22,47] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u56 56),(zp true [25,38,62] [] 0 0 (by decide)),(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R (R Z1227 u20 20) u22 22) u56 56)⟩,⟨Z2046,(zp false [24,29,57] [] 0 0 (by decide)),Z2046,Z2046⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,bk107.1.2.1.2.2.2,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 29 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z907 u20 20),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1640 64),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,bk113.1.1.1.2.1⟩,⟨⟨(R Z270 u22 22),(zb 54 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1143 86),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.1.2.1⟩,⟨⟨Z402,(zp true [28,31] [16] 1 0 (by decide)),Z402,Z402⟩,⟨Z1276,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1276,Z1276⟩,⟨Z2080,(zp false [29,51,54] [] 0 0 (by decide)),Z2080,Z2080⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u92 Z603 92),(zp true [7,28,62] [] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1468,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1468,Z1468⟩,bk107.2.1.2.1.2.1,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z988,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1749,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),Z1749,Z1749⟩,bk49.1.2.1.2.2.1⟩,⟨⟨Z320,(zb 62 0 (by decide)),Z320,Z320⟩,⟨Z1159,(zp true [22,31,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1969,(zp false [17,29,54] [] 0 0 (by decide)),Z1969,Z1969⟩,(R u126 (R u86 (zu 53 1 [52,61,21] (by decide)) 86) 126)⟩,⟨⟨Z471,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z471,Z471⟩,⟨Z1312,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1312,Z1312⟩,(R u109 bk107.1.2.1.2.1.2 109),(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨(R Z665 u78 78),(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1514 u95 95),(zp false [3,39] [40] 1 0 (by decide)),(R Z1514 u95 95),(R Z1514 u95 95)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R Z776 u95 95),(zp true [11,28,62] [] 0 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u126 Z1558 126),(zp false [3,20,23] [] 0 0 (by decide)),(R u126 Z1558 126),(R u126 Z1558 126)⟩,(R u126 bk109.2.2.1.1.2 126)⟩,⟨⟨(R u84 Z179 84),(zb 42 2 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1068,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1068,Z1068⟩,⟨Z1833,(zp false [9,17,24] [] 0 0 (by decide)),Z1833,Z1833⟩,bk49.2.1.2.1.1⟩,⟨⟨Z353,(zp true [11,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R Z1195 u95 95),(zp true [25,28,62] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2017,(zp false [20,29,54] [] 0 0 (by decide)),Z2017,Z2017⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z512,(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),Z512,Z512⟩,⟨(R u92 Z1345 92),(zp true [28,47,62] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,bk43.1.2.2.2.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z35,(zb 26 0 (by decide)),Z35,Z35⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1586,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z1586,Z1586⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 48 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u86 Z1130 86),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1877,(zp false [9,29,51] [] 0 0 (by decide)),Z1877,Z1877⟩,(R (R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z381,(zp true [25,47] [32] 0 1 (by decide)),Z381,Z381⟩,⟨(R u84 Z1232 84),(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2051,(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),Z2051,Z2051⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1440 92),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(m.sepC 43 (by decide)),(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u86 (R u84 Z922 84) 86),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨(R (R Z1675 u95 95) u128 128),(zp false [5,23,29] [] 0 0 (by decide)),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,bk113.1.1.1.1.2.1⟩,⟨⟨(R u86 Z285 86),(m.conC 9 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1147 86),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk113.2.2.2.1.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1284,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1284,Z1284⟩,(zu 39 1 [37,35,7] (by decide)),(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z613,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z613,Z613⟩,⟨Z1477,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,bk107.2.1.1.2.2.1,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1768,(zp false [6,23,29] [] 0 0 (by decide)),Z1768,Z1768⟩,bk49.1.2.2.1.2.1⟩,⟨⟨Z333,(zb 62 5 (by decide)),Z333,Z333⟩,⟨Z1163,(zp true [22,37,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1979,(zp false [18,23,24] [] 0 0 (by decide)),Z1979,Z1979⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z477,(zp true [37,62] [32] 0 1 (by decide)),Z477,Z477⟩,⟨Z1316,(zp true [28,31,62] [] 0 0 (by decide)),Z1316,Z1316⟩,(zl 41 0 [40,43,45,33,57] (by decide)),bk109.2.2.1.2.2.1⟩,⟨⟨(R Z694 u16 16),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1518 u95 95),(R (zp false [15,20] [40] 0 0 (by decide)) u16 16),(R Z1518 u95 95),(R Z1518 u95 95)⟩,bk109.1.2.2.1.2,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z811,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z811,Z811⟩,⟨Z1574,(zp false [3,20,54] [] 0 0 (by decide)),Z1574,Z1574⟩,(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨⟨(R u84 Z186 84),(zb 44 2 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u86 Z1076 86),(zp true [14,25,31] [] 0 0 (by decide)),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1841,(zp false [9,18,29] [] 0 0 (by decide)),Z1841,Z1841⟩,bk49.2.1.1.1.1⟩,⟨⟨Z359,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z359,Z359⟩,⟨(R Z1200 u95 95),(zp true [25,31,62] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2025,(zp false [23,29,33] [] 0 0 (by decide)),Z2025,Z2025⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1360,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1360,Z1360⟩,bk43.2.1.1.2.1.2,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1590,(zp false [3,39,53] [] 0 0 (by decide)),Z1590,Z1590⟩,bk49.1.1.1.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 51 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u86 Z1135 86),(zp true [14,31,41] [] 0 0 (by decide)),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1885,(zp false [9,39,51] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84)⟩,⟨⟨Z388,(zp true [25,62] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R u86 Z1241 86),(zp true [26,28,35] [] 0 0 (by decide)),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2058,(zp false [29,33,51] [] 0 0 (by decide)),Z2058,Z2058⟩,(R u126 (zu 57 1 [61,41,25] (by decide)) 126)⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,bk43.2.1.2.1.1,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 11 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z957 u20 20),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,29,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.1.1.2.1.1⟩,⟨⟨(R Z295 u78 78),(zb 59 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1151,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨Z1955,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),Z1955,Z1955⟩,bk113.2.1.2.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1293,(zp true [26,41,47] [] 0 0 (by decide)),Z1293,Z1293⟩,(R (zl 39 1 [38,37,47,55,7] (by decide)) u120 120),(m.sepC 60 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1490,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1490,Z1490⟩,bk45.2.1.1.1.1,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 38 0 (by decide)),Z146,Z146⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1779,(zp false [6,29,33] [] 0 0 (by decide)),Z1779,Z1779⟩,bk113.1.2.2.1.1⟩,⟨⟨Z340,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),Z340,Z340⟩,⟨Z1167,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨Z1986,(zp false [18,29,33] [] 0 0 (by decide)),Z1986,Z1986⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z484,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z484,Z484⟩,⟨Z1326,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1326,Z1326⟩,(zu 41 1 [43,33,57] (by decide)),(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨Z724,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨Z1525,(zp false [3,5,39] [] 0 0 (by decide)),Z1525,Z1525⟩,bk109.1.2.1.1.2,(zb 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z750,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨(R (R Z1544 u22 22) u62 62),(zp false [3,9,39] [] 0 0 (by decide)),(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,bk45.2.2.1.1.1⟩,⟨⟨(R Z164 u20 20),(zb 41 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1038 84),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [6,30,53] [] 0 0 (by decide)) u95 95),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.1.2.2.2.1⟩,⟨⟨Z346,(zp true [11,47] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1180,(zp true [25,26,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1992,(zp false [20,23,24] [] 0 0 (by decide)),Z1992,Z1992⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z505,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z505,Z505⟩,⟨(R Z1333 u28 28),(zp true [28,38,62] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(zl 41 1 [40,43,45,33,9] (by decide)),(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 24 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z822,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z822,Z822⟩,⟨Z1579,(zp false [3,24,39] [] 0 0 (by decide)),Z1579,Z1579⟩,(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 47 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u86 Z1123 86),(zp true [14,26,35] [] 0 0 (by decide)),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1856,(zp false [9,23,54] [] 0 0 (by decide)),Z1856,Z1856⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z369,(zp true [22,26] [16] 1 0 (by decide)),Z369,Z369⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2041,(zp false [23,29,57] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1384 u28 28),(zp true [31,38,62] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,bk107.2.1.1.1.1,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z904 u20 20) u22 22),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1627,(R (zp false [5,9,30] [] 0 0 (by decide)) u95 95),Z1627,Z1627⟩,bk49.1.1.2.2.2.2⟩,⟨⟨Z258,(zb 53 2 (by decide)),Z258,Z258⟩,⟨(R u86 Z1140 86),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1890,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u95 95),Z1890,Z1890⟩,bk49.2.2.1.2.2.1⟩,⟨⟨Z394,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z394,Z394⟩,⟨Z1260,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1260,Z1260⟩,⟨Z2076,(zp false [29,39,54] [] 0 0 (by decide)),Z2076,Z2076⟩,bk43.2.2.2.2.2.2⟩,⟨⟨Z593,(zp true [7,26,62] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,bk43.2.1.1.2.2.1,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 33 5 (by decide)),Z113,Z113⟩,⟨(R u84 Z967 84),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1744,(zp false [5,39,57] [] 0 0 (by decide)),Z1744,Z1744⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨Z308,(m.conC 0 (by decide)),Z308,Z308⟩,⟨Z1156,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1965,(zp false [17,29,39] [] 0 0 (by decide)),Z1965,Z1965⟩,(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22) u62 62)⟩,⟨⟨Z460,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Z460,Z460⟩,⟨Z1305,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1305,Z1305⟩,(R u109 bk107.1.2.1.1.2.1 109),(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1509,(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1509,Z1509⟩,bk45.1.2.1.2.2.1,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 18 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R Z773 u95 95),(zp true [11,28,47] [] 0 0 (by decide)),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u86 Z1550 86),(zp false [3,17,39] [] 0 0 (by decide)),(R u86 Z1550 86),(R u86 Z1550 86)⟩,bk45.2.1.2.1.1⟩,⟨⟨(R u84 Z173 84),(zb 41 4 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1064 u22 22),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.1.2.1.2.1⟩,⟨⟨Z350,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z350,Z350⟩,⟨Z1187,(zp true [25,28,31] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1996,(zp false [20,29,39] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z509,(R (R (R (zp true [55,59] [16] 0 0 (by decide)) u56 56) u120 120) u124 124),Z509,Z509⟩,⟨(R u92 Z1337 92),(zp true [28,41,62] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,bk43.1.2.2.2.2.2,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 25 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z826 u78 78),(zp true [11,47,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1583,(zp false [3,29,51] [] 0 0 (by decide)),Z1583,Z1583⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16)⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u86 Z1127 86),(zp true [14,26,62] [] 0 0 (by decide)),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1866,(zp false [9,24,57] [] 0 0 (by decide)),Z1866,Z1866⟩,bk113.2.1.1.1.2.1⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u86 (R u84 Z1228 84) 86),(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 (R u84 Z1228 84) 86),(R u86 (R u84 Z1228 84) 86)⟩,⟨Z2048,(R (zp false [24,30,39] [] 0 0 (by decide)) u95 95),Z2048,Z2048⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,22,25] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1389 92),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,bk107.1.2.1.2.2.1,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 30 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z908 u22 22),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,bk113.1.1.1.2.2.1⟩,⟨⟨(R Z272 u22 22),(zb 54 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1144 86),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z403,(zp true [28,31] [32] 0 1 (by decide)),Z403,Z403⟩,⟨Z1278,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1278,Z1278⟩,⟨Z2082,(zp false [29,53,54] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1471,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,bk107.2.1.2.1.1,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1754,(zp false [6,18,29] [] 0 0 (by decide)),Z1754,Z1754⟩,bk49.1.2.1.2.1⟩,⟨⟨Z323,(m.conC 6 (by decide)),Z323,Z323⟩,⟨Z1160,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1160,Z1160⟩,⟨Z1970,(zp false [17,29,57] [] 0 0 (by decide)),Z1970,Z1970⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126)⟩,⟨⟨Z472,(zp true [37,47] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1313,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1313,Z1313⟩,(m.sepC 41 (by decide)),bk109.2.2.2.2.2.2⟩,⟨⟨Z688,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z688,Z688⟩,⟨(R Z1515 u95 95),(zp false [3,39] [46] 0 0 (by decide)),(R Z1515 u95 95),(R Z1515 u95 95)⟩,bk109.1.2.2.2.2.1,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z808,Z808⟩,⟨(R u126 (R u86 Z1560 86) 126),(zp false [3,20,29] [] 0 0 (by decide)),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,bk109.2.1.2.2.1⟩,⟨⟨(R u84 Z183 84),(zb 42 5 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u86 Z1070 86),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1837,(zp false [9,17,29] [] 0 0 (by decide)),Z1837,Z1837⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z354,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R Z1196 u95 95),(zp true [25,31,35] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2018,(zp false [23,24,29] [] 0 0 (by decide)),Z2018,Z2018⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u92 Z1346 92),(R (R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,bk43.1.2.2.1.2.1,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 26 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1587,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),Z1587,Z1587⟩,(R (zl 47 1 [46,45,39,63,15] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 48 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u86 Z1131 86),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1879,(zp false [9,29,54] [] 0 0 (by decide)),Z1879,Z1879⟩,(R (R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20) u56 56)⟩,⟨⟨Z383,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Z383,Z383⟩,⟨(R u84 Z1233 84),(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2053,(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z2053,Z2053⟩,(R u126 (zu 57 1 [56,61,25] (by decide)) 126)⟩,⟨⟨Z559,(zp true [7,25,26] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,bk43.2.1.2.1.2.2,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 31 2 (by decide)),Z87,Z87⟩,⟨Z936,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,24,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk113.1.1.2.1.2.2⟩,⟨⟨Z286,(zb 57 0 (by decide)),Z286,Z286⟩,⟨Z1148,(zp true [14,47,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1939,(zp false [17,18,29] [] 0 0 (by decide)),Z1939,Z1939⟩,bk113.2.2.1.2.2.2⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1286,(zp true [26,37,62] [] 0 0 (by decide)),Z1286,Z1286⟩,(zu 39 1 [37,47,7] (by decide)),(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩,⟨⟨Z618,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z618,Z618⟩,⟨Z1487,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1487,Z1487⟩,bk45.1.2.2.2.2.2,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1770,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z1770,Z1770⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Z334,(zp true [7,47] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1164,(zp true [22,41,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1981,(zp false [18,23,29] [] 0 0 (by decide)),Z1981,Z1981⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z478,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z478,Z478⟩,⟨Z1317,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,(zl 41 0 [40,43,45,33,9] (by decide)),bk109.2.2.1.2.1⟩,⟨⟨(R Z695 u16 16),(zp true [11,14,62] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1519,(zp false [23,29] [40] 1 0 (by decide)),Z1519,Z1519⟩,bk109.2.1.1.2.2.2,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z812,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z812,Z812⟩,⟨Z1575,(zp false [3,23,29] [] 0 0 (by decide)),Z1575,Z1575⟩,(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨⟨(R u84 Z187 84),(zb 44 4 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u86 Z1077 86),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1847,(R (zp false [9,18,30] [] 0 0 (by decide)) u95 95),Z1847,Z1847⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Z360,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),Z360,Z360⟩,⟨Z1201,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1201,Z1201⟩,⟨Z2026,(zp false [23,29,39] [] 0 0 (by decide)),Z2026,Z2026⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1371,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 28 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1591,(zp false [3,39,54] [] 0 0 (by decide)),Z1591,Z1591⟩,bk49.1.1.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.1,(zb 51 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u86 Z1136 86),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1886,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z1886,Z1886⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124)⟩,⟨⟨Z389,(zp true [26,47] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u84 Z1244 84),(zp true [26,28,37] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2060,(zp false [29,33,53] [] 0 0 (by decide)),Z2060,Z2060⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,25,62] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,bk43.2.1.2.2.2.1,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z958 u20 20),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,29,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.2.1.1.1⟩,⟨⟨Z300,(zb 59 1 (by decide)),Z300,Z300⟩,⟨Z1152,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1152,Z1152⟩,⟨Z1956,(zp false [17,24,29] [] 0 0 (by decide)),Z1956,Z1956⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [31,35] [16] 1 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1299,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1299,Z1299⟩,(R (zl 39 1 [38,35,47,55,7] (by decide)) u120 120),bk45.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1491,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1491,Z1491⟩,bk45.1.2.2.1.2.2,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 38 1 (by decide)),Z148,Z148⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1780,(zp false [6,29,39] [] 0 0 (by decide)),Z1780,Z1780⟩,bk113.1.2.2.1.2.1⟩,⟨⟨Z341,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z341,Z341⟩,⟨Z1168,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1168,Z1168⟩,⟨Z1987,(zp false [18,29,39] [] 0 0 (by decide)),Z1987,Z1987⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z489,(zp true [41,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1327,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1327,Z1327⟩,(zu 41 1 [43,33,9] (by decide)),(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1531,(zp false [3,6,29] [] 0 0 (by decide)),Z1531,Z1531⟩,bk109.2.1.2.1.1,(zb 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z752,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z752,Z752⟩,⟨(R (R Z1545 u22 22) u62 62),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,bk45.2.1.2.2.2.2⟩,⟨⟨(R Z165 u20 20),(zb 41 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1042,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1807,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z1807,Z1807⟩,bk113.1.2.2.1.2.2⟩,⟨⟨Z347,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z347,Z347⟩,⟨Z1181,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1181,Z1181⟩,⟨Z1993,(zp false [20,23,29] [] 0 0 (by decide)),Z1993,Z1993⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1334 92),(zp true [28,41,47] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 24 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z823,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z823,Z823⟩,⟨Z1580,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),Z1580,Z1580⟩,(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 47 3 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u86 Z1124 86),(zp true [14,26,47] [] 0 0 (by decide)),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1858,(zp false [9,23,57] [] 0 0 (by decide)),Z1858,Z1858⟩,bk113.2.1.1.2.1⟩,⟨⟨Z372,(zp true [22,28] [16] 1 0 (by decide)),Z372,Z372⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2043,(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),Z2043,Z2043⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,bk107.1.2.2.2.1.1,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z905 u20 20) u22 22),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u64 Z1629 64),(zp false [5,9,39] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,bk49.1.2.1.1.2.1⟩,⟨⟨Z262,(zb 53 5 (by decide)),Z262,Z262⟩,⟨(R u86 Z1141 86),(zp true [14,37,62] [] 0 0 (by decide)),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk49.2.2.1.2.1⟩,⟨⟨Z397,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z397,Z397⟩,⟨Z1266,(zp true [26,28,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2077,(zp false [29,39,57] [] 0 0 (by decide)),Z2077,Z2077⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1466,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,bk43.2.2.1.1.1,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 34 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z969 84),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1746,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1746,Z1746⟩,bk49.1.2.1.2.2.2⟩,⟨⟨Z309,(m.conC 1 (by decide)),Z309,Z309⟩,⟨Z1157,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1157,Z1157⟩,⟨Z1966,(zp false [17,29,51] [] 0 0 (by decide)),Z1966,Z1966⟩,(R (R (R (zl 53 0 [55,49,61,37,21] (by decide)) u22 22) u56 56) u62 62)⟩,⟨⟨Z465,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z465,Z465⟩,⟨Z1306,(zp true [26,47,62] [] 0 0 (by decide)),Z1306,Z1306⟩,(R u109 bk107.1.2.1.1.2.2 109),(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1510,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1510,Z1510⟩,bk45.1.2.1.2.1,(zb 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z774 u95 95),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u126 Z1552 126),(zp false [3,18,29] [] 0 0 (by decide)),(R u126 Z1552 126),(R u126 Z1552 126)⟩,bk109.2.2.1.1.1⟩,⟨⟨(R u84 Z177 84),(zb 41 5 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1065 u22 22),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z351,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),Z351,Z351⟩,⟨Z1190,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1190,Z1190⟩,⟨Z2003,(zp false [20,29,51] [] 0 0 (by decide)),Z2003,Z2003⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1342,Z1342⟩,bk43.1.2.2.2.1.2,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 25 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z827 u78 78),(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1584,(zp false [3,29,53] [] 0 0 (by decide)),Z1584,Z1584⟩,(R (zl 47 1 [46,45,43,39,63] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 48 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u86 Z1128 86),(zp true [14,28,37] [] 0 0 (by decide)),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1875,(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),Z1875,Z1875⟩,(m.sepC 51 (by decide))⟩,⟨⟨(R Z379 u16 16),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u86 Z1229 86),(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2049,(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),Z2049,Z2049⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1390 92),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,bk107.2.1.1.2.1.2,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u86 (R u84 Z920 84) 86),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨(R u92 Z1663 92),(zp false [5,18,29] [] 0 0 (by decide)),(R u92 Z1663 92),(R u92 Z1663 92)⟩,bk113.1.1.1.2.2.2⟩,⟨⟨(R u86 Z276 86),(m.conC 3 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1145 86),(zp true [14,41,62] [] 0 0 (by decide)),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨bk109.1.1.2.1.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z405,(zp true [28,47] [32] 0 1 (by decide)),Z405,Z405⟩,⟨Z1279,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1279,Z1279⟩,⟨Z2084,(zp false [29,53,57] [] 0 0 (by decide)),Z2084,Z2084⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u92 Z608 92),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1474,(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1474,Z1474⟩,bk107.2.1.2.2.2.1,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1755,(zp false [6,20,29] [] 0 0 (by decide)),Z1755,Z1755⟩,bk49.1.2.2.2.1⟩,⟨⟨Z328,(zb 62 3 (by decide)),Z328,Z328⟩,⟨Z1161,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1161,Z1161⟩,⟨Z1975,(zp false [18,20,24] [] 0 0 (by decide)),Z1975,Z1975⟩,(R u126 (R u86 (zu 53 1 [49,61,21] (by decide)) 86) 126)⟩,⟨⟨Z475,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),Z475,Z475⟩,⟨Z1314,(zp true [28,31,35] [] 0 0 (by decide)),Z1314,Z1314⟩,(zu 41 0 [45,57,9] (by decide)),bk109.2.2.2.2.2.1⟩,⟨⟨(R Z692 u16 16),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1516 u95 95),(zp false [3,39] [46] 0 1 (by decide)),(R Z1516 u95 95),(R Z1516 u95 95)⟩,bk109.1.2.2.2.1,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z809,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z809,Z809⟩,⟨(R u126 (R u86 Z1563 86) 126),(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨⟨(R u84 Z184 84),(zb 44 0 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u86 Z1071 86),(zp true [14,25,26] [] 0 0 (by decide)),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1838,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),Z1838,Z1838⟩,bk49.2.1.1.1.2.2⟩,⟨⟨Z356,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z356,Z356⟩,⟨(R Z1198 u95 95),(zp true [25,31,37] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2020,(R (zp false [23,24,30] [] 0 0 (by decide)) u95 95),Z2020,Z2020⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1348 92),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,bk43.1.2.1.2.2.2,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1588,(zp false [3,33,39] [] 0 0 (by decide)),Z1588,Z1588⟩,(R (zl 47 1 [46,43,39,63,15] (by decide)) u128 128)⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u86 Z1132 86),(zp true [14,28,62] [] 0 0 (by decide)),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1882,(zp false [9,29,57] [] 0 0 (by decide)),Z1882,Z1882⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u20 20)⟩,⟨⟨Z384,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z384,Z384⟩,⟨(R u86 (R u84 Z1238 84) 86),(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u86 (R u84 Z1238 84) 86),(R u86 (R u84 Z1238 84) 86)⟩,⟨Z2054,(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),Z2054,Z2054⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z565,(zp true [7,25,28] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u92 Z1442 92),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,bk43.2.1.2.1.2.1,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 31 4 (by decide)),Z88,Z88⟩,⟨Z953,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z953,Z953⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [5,29,30] [] 0 0 (by decide)) u95 95),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,bk113.1.1.2.2.1⟩,⟨⟨(R u86 Z289 86),(zb 57 3 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1149,(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1149,Z1149⟩,⟨Z1943,(zp false [17,20,29] [] 0 0 (by decide)),Z1943,Z1943⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1287,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1287,Z1287⟩,(zu 39 1 [35,47,7] (by decide)),(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1488,(zp true [41,47,62] [] 0 0 (by decide)),Z1488,Z1488⟩,bk45.1.2.2.2.2.1,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 37 3 (by decide)),Z139,Z139⟩,⟨(R u84 Z1025 84),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1771,(R (zp false [6,24,30] [] 0 0 (by decide)) u95 95),Z1771,Z1771⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Z335,(R (R (zp true [7,55] [16] 0 0 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨Z1165,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1165,Z1165⟩,⟨Z1982,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z1982,Z1982⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z480,(zp true [41,47] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1324,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1324,Z1324⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨Z696,(zp true [11,22,47] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1520,(zp false [23,29] [46] 0 1 (by decide)),Z1520,Z1520⟩,bk109.1.2.2.1.1,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z813,(zp true [11,37,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1576,(R (zp false [3,23,30] [] 0 0 (by decide)) u95 95),Z1576,Z1576⟩,(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨⟨Z189,(m.conC 4 (by decide)),Z189,Z189⟩,⟨Z1083,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1083,Z1083⟩,⟨Z1849,(zp false [9,23,29] [] 0 0 (by decide)),Z1849,Z1849⟩,bk113.2.1.2.2.1⟩,⟨⟨Z363,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z363,Z363⟩,⟨Z1209,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1209,Z1209⟩,⟨Z2028,(zp false [23,29,51] [] 0 0 (by decide)),Z2028,Z2028⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [7,11,35] [] 0 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1381 u28 28),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,bk107.1.2.2.2.2.1,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 28 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1592,(zp false [3,39,57] [] 0 0 (by decide)),Z1592,Z1592⟩,bk49.1.1.1.1.2.1⟩,⟨⟨Z247,(zb 51 5 (by decide)),Z247,Z247⟩,⟨(R u86 Z1137 86),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1887,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z390,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z390,Z390⟩,⟨Z1254,(zp true [26,28,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2062,(zp false [29,33,54] [] 0 0 (by decide)),Z2062,Z2062⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z589 u28 28),(zp true [7,26,28] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1451 92),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1451 92),(R u92 Z1451 92)⟩,bk43.2.1.2.2.2.2,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 33 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R Z959 u20 20),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1731,(zp false [5,29,53] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.1.1.2.2.2.2⟩,⟨⟨Z303,(zb 59 2 (by decide)),Z303,Z303⟩,⟨Z1153,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1959,(zp false [17,24,57] [] 0 0 (by decide)),Z1959,Z1959⟩,(m.sepC 53 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1301,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1301,Z1301⟩,(R (zl 39 1 [37,35,47,55,7] (by decide)) u120 120),bk45.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1497,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1497,Z1497⟩,bk45.1.2.2.1.1,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 38 2 (by decide)),Z152,Z152⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1781,(zp false [6,29,51] [] 0 0 (by decide)),Z1781,Z1781⟩,bk113.1.2.1.2.2.2⟩,⟨⟨Z343,(zp true [7,62] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1175,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1175,Z1175⟩,⟨Z1988,(zp false [18,29,51] [] 0 0 (by decide)),Z1988,Z1988⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z495,(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),Z495,Z495⟩,⟨(R Z1328 u28 28),(zp true [28,37,62] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(zu 41 1 [45,33,9] (by decide)),(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1540 u22 22),(zp false [3,6,39] [] 0 0 (by decide)),(R Z1540 u22 22),(R Z1540 u22 22)⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109),(zb 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z755,(zp true [11,26,62] [] 0 0 (by decide)),Z755,Z755⟩,⟨(R u86 Z1547 86),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u86 Z1547 86),(R u86 Z1547 86)⟩,bk45.2.1.2.2.1⟩,⟨⟨(R Z166 u20 20),(zb 41 2 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1056,(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u124 124),Z1056,Z1056⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.1.1⟩,⟨⟨Z348,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z348,Z348⟩,⟨Z1184,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),Z1184,Z1184⟩,⟨Z1994,(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),Z1994,Z1994⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1335 92),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(zl 41 1 [40,43,33,57,9] (by decide)),(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 24 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z824 u78 78),(zp true [11,41,62] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1581,(zp false [3,29,33] [] 0 0 (by decide)),Z1581,Z1581⟩,(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 47 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u86 Z1125 86),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1859,(zp false [9,24,29] [] 0 0 (by decide)),Z1859,Z1859⟩,bk113.2.1.1.1.2.2⟩,⟨⟨(R Z375 u16 16),(zp true [22,47] [16] 1 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2044,(zp false [24,29,51] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1386,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1386,Z1386⟩,bk107.1.2.2.1.2.2,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 29 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R Z906 u20 20) u22 22),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u64 Z1634 64),(zp false [5,9,57] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49)⟩,⟨⟨(R Z268 u22 22),(zb 54 0 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1142 86),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨bk45.1.2.1.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,bk49.2.1.2.2.1⟩,⟨⟨Z400,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z400,Z400⟩,⟨Z1275,(zp true [26,31,35] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2079,(zp false [29,51,53] [] 0 0 (by decide)),Z2079,Z2079⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u92 Z597 92),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1467,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,bk107.2.1.2.1.2.2,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 34 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z970 84),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1748,(zp false [6,17,29] [] 0 0 (by decide)),Z1748,Z1748⟩,bk49.1.2.2.1.1⟩,⟨⟨Z310,(m.conC 7 (by decide)),Z310,Z310⟩,⟨Z1158,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨Z1967,(zp false [17,29,53] [] 0 0 (by decide)),Z1967,Z1967⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126)⟩,⟨⟨Z466,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z466,Z466⟩,⟨Z1307,(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1307,Z1307⟩,(R u109 bk107.1.2.1.2.1.1 109),(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1513 u95 95),(zp false [3,39] [40] 0 0 (by decide)),(R Z1513 u95 95),(R Z1513 u95 95)⟩,bk45.2.1.1.2.2.2,(zb 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 20 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z775 u95 95),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u126 (R u86 Z1554 86) 126),(zp false [3,18,39] [] 0 0 (by decide)),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,bk109.2.1.2.2.2.2⟩,⟨⟨Z178,(zb 42 0 (by decide)),Z178,Z178⟩,⟨(R Z1067 u22 22),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z352,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z352,Z352⟩,⟨Z1193,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨Z2006,(zp false [20,29,53] [] 0 0 (by decide)),Z2006,Z2006⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [55,59] [32] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1344 92),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,bk43.2.1.1.1.1,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 25 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z829 u78 78),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1585,(zp false [3,29,54] [] 0 0 (by decide)),Z1585,Z1585⟩,(zl 47 1 [46,45,43,39,15] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 48 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u86 Z1129 86),(zp true [14,28,47] [] 0 0 (by decide)),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1876,(zp false [9,29,39] [] 0 0 (by decide)),Z1876,Z1876⟩,(zu 51 0 [49,59,35] (by decide))⟩,⟨⟨Z380,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z380,Z380⟩,⟨(R u86 Z1230 86),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2050,(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),Z2050,Z2050⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1412 u95 95),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107),(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u86 (R u84 Z921 84) 86),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨(R u92 Z1668 92),(zp false [5,20,29] [] 0 0 (by decide)),(R u92 Z1668 92),(R u92 Z1668 92)⟩,bk113.1.1.1.1.2.2⟩,⟨⟨Z277,(zb 54 5 (by decide)),Z277,Z277⟩,⟨(R u86 Z1146 86),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.2.1.1.1⟩,⟨⟨Z406,(R (R (zp true [28,55] [16] 0 0 (by decide)) u56 56) u120 120),Z406,Z406⟩,⟨Z1281,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1281,Z1281⟩,(zu 39 1 [37,35,47] (by decide)),bk107.2.2.1.2.2.1⟩,⟨⟨(R u92 Z610 92),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1475,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1475,Z1475⟩,bk107.2.1.2.2.1.2,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 35 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1022 84),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1756,(R (zp false [6,20,30] [] 0 0 (by decide)) u95 95),Z1756,Z1756⟩,bk49.1.2.2.1.2.2⟩,⟨⟨Z331,(zb 62 4 (by decide)),Z331,Z331⟩,⟨Z1162,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z1976,(zp false [18,20,29] [] 0 0 (by decide)),Z1976,Z1976⟩,(R u126 (R u86 (zu 53 1 [61,37,21] (by decide)) 86) 126)⟩,⟨⟨Z476,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z476,Z476⟩,⟨Z1315,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1315,Z1315⟩,(zu 41 0 [33,57,9] (by decide)),bk109.2.2.2.2.1⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1517,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1517,Z1517⟩,bk109.2.1.1.1.1,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z810,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z810,Z810⟩,⟨Z1573,(zp false [3,20,39] [] 0 0 (by decide)),Z1573,Z1573⟩,(R u126 bk109.2.1.2.1.2 126)⟩,⟨⟨Z185,(zb 44 1 (by decide)),Z185,Z185⟩,⟨(R u86 Z1072 86),(zp true [14,25,28] [] 0 0 (by decide)),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1840,(zp false [9,17,57] [] 0 0 (by decide)),Z1840,Z1840⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z357,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z357,Z357⟩,⟨(R Z1199 u95 95),(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2021,(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),Z2021,Z2021⟩,bk49.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1358,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1358,Z1358⟩,bk43.1.2.1.2.2.1,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1589,(zp false [3,39,51] [] 0 0 (by decide)),Z1589,Z1589⟩,bk49.1.1.1.1.2.2⟩,⟨⟨bk65.2.2.2.1.1,(zb 51 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u86 Z1133 86),(zp true [14,31,37] [] 0 0 (by decide)),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1884,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),Z1884,Z1884⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84)⟩,⟨⟨Z387,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z387,Z387⟩,⟨(R u86 (R u84 Z1239 84) 86),(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),(R u86 (R u84 Z1239 84) 86),(R u86 (R u84 Z1239 84) 86)⟩,⟨Z2056,(zp false [29,33,39] [] 0 0 (by decide)),Z2056,Z2056⟩,(R u126 (zu 57 1 [61,49,25] (by decide)) 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,bk43.2.1.2.2.1.1,(zb 2 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z954,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z954,Z954⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,29,33] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.1.1.2.1.2.1⟩,⟨⟨(R u86 Z292 86),(m.conC 2 (by decide)),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1150,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1150,Z1150⟩,⟨Z1950,(zp false [17,23,29] [] 0 0 (by decide)),Z1950,Z1950⟩,bk113.2.1.2.2.2.2⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1292,(zp true [26,38,62] [] 0 0 (by decide)),Z1292,Z1292⟩,(R (zl 39 1 [38,37,35,55,7] (by decide)) u120 120),(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1489,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Z1489,Z1489⟩,bk45.1.2.2.2.1,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 37 4 (by decide)),Z141,Z141⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1772,(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),Z1772,Z1772⟩,bk49.1.2.1.1.2.2⟩,⟨⟨Z336,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z336,Z336⟩,⟨Z1166,(zp true [22,41,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1985,(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),Z1985,Z1985⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z483,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z483,Z483⟩,⟨Z1325,(zp true [28,35,62] [] 0 0 (by decide)),Z1325,Z1325⟩,(zl 41 0 [40,43,33,57,9] (by decide)),(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1522,(zp false [3,5,29] [] 0 0 (by decide)),Z1522,Z1522⟩,bk109.1.2.1.2.1,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z820,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z820,Z820⟩,⟨Z1577,(zp false [3,23,39] [] 0 0 (by decide)),Z1577,Z1577⟩,(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨⟨Z194,(zb 47 0 (by decide)),Z194,Z194⟩,⟨Z1094,(zp true [14,25,62] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1850,(zp false [9,23,39] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z365,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨(R (R Z1222 u20 20) u22 22),(zp true [25,35,62] [] 0 0 (by decide)),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2032,(zp false [23,29,53] [] 0 0 (by decide)),Z2032,Z2032⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1382 u28 28),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,bk107.1.2.2.2.2.2,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1594,(zp false [5,6,29] [] 0 0 (by decide)),Z1594,Z1594⟩,bk49.1.1.2.1.2.1⟩,⟨⟨Z249,(zb 53 0 (by decide)),Z249,Z249⟩,⟨(R u86 Z1138 86),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1888,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z1888,Z1888⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z392,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z392,Z392⟩,⟨Z1255,(zp true [26,28,47] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2064,(zp false [29,39,51] [] 0 0 (by decide)),Z2064,Z2064⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,bk43.2.1.2.2.1.2,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 33 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R Z960 u20 20),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1742,(zp false [5,29,54] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Z304,(m.conC 8 (by decide)),Z304,Z304⟩,⟨Z1154,(zp true [22,26,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1962,(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),Z1962,Z1962⟩,(R (R (R (zl 53 0 [52,55,49,61,21] (by decide)) u22 22) u56 56) u62 62)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1302,(zp true [26,41,62] [] 0 0 (by decide)),Z1302,Z1302⟩,(R u45 bk43.1.2.1.1.2.1 45),bk45.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1498,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1498,Z1498⟩,bk45.1.2.2.1.2.1,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 3 (by decide)),Z159,Z159⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1782,(zp false [6,29,53] [] 0 0 (by decide)),Z1782,Z1782⟩,bk113.1.2.1.2.2.1⟩,⟨⟨Z344,(zp true [11,22] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1177,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1177,Z1177⟩,⟨Z1990,(zp false [18,29,53] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z500,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z500,Z500⟩,⟨(R Z1329 u28 28),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(zu 41 1 [33,57,9] (by decide)),(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨(R Z748 u16 16),(zp true [11,26,28] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1541 u22 22) u62 62),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,(m.sepC 45 (by decide)),(zb 17 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
