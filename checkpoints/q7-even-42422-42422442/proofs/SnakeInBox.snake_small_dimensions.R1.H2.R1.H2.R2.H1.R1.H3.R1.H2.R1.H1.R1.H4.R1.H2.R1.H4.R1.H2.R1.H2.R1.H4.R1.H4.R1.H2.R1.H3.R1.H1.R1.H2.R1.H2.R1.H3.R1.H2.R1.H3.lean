import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s34592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 1153014974235623462) (lf 57349)) (node (lf 8486322021408760414342) (lf 9150341744470226436112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 1008922871206674476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 1153019370268934152) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605869320014209030) (lf 3359103) (lf 9002839868166017318962) (lf 79791760605869320014209030)) (node (lf 61026049810471) (lf 9150341748868272947224) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 116553870213178) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 7231952416195958210572) (lf 7584210991) (lf 7584210991))) (node (node (lf 927820697673220230) (lf 92369916002344) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091751) (lf 86864505962526) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974903) (lf 1153019371074240532) (lf 974903) (lf 974903))) (node (node (lf 31337759285257) (lf 112163272884288) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341791) (lf 900812289283194920) (lf 4228341791) (lf 4228341791)) (node (lf 12765696388744587329562) (lf 1098994318561935396) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3514795) (lf 107764890763326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1153018273038991402) (lf 1597587)) (node (lf 97318121824421) (lf 1116971880478523408) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 109955995140142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 6493920523659648335884) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379382255801213173892) (lf 107212047761424) (lf 1153055657374416952) (lf 7379382255801213173892)) (node (lf 62125695688721) (lf 954846689523777560) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523123217) (lf 1080977167783411770) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946257) (lf 81373390077966) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316511015053) (lf 109962102112300) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 819741997492781086) (lf 3825655833) (lf 3825655833)) (node (lf 581655) (lf 1004407179904008204) (lf 581655) (lf 581655)) (node (lf 136905775554745) (lf 104464611000356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 972878684850651272) (lf 927853686511222860) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 175926222979120) (lf 100059182383148) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401323098192) (lf 1062965522482430002) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522833) (lf 130857453863016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 8781713122063677227050) (lf 13221601413)) (node (lf 128104984289417) (lf 927820693310537744) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 900819985864540214) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 130851279847436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624500363) (lf 107212584632344) (lf 1153049061915164752) (lf 13624500363)) (node (lf 131953274978448) (lf 900803493190172696) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085573325) (lf 1008918473160097856) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419314353) (lf 101165002326036) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 13086752814) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1116979577060065310) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 11006533668) (lf 2023575) (lf 2023575)) (node (lf 9445854496202495295672) (lf 17181229094) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288063580369010702) (lf 1117015865977405536) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 125907840344261) (lf 1080963973643681836) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1099008066416705644) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 8781415881189735350308) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 1153022671488221232) (lf 11208351879)) (node (lf 59926672416811) (lf 9150539902853831098384) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 8265042165009354391606) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 6789167508031340363788) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 878301993499017246) (lf 43432789811215) (lf 43432789811215)) (node (lf 3422855189) (lf 9150503878454858579992) (lf 3422855189) (lf 3422855189)) (node (lf 123709085524113) (lf 9150503904843137646664) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131093) (lf 6494019607249497178132) (lf 8121131093) (lf 8121131093))) (node (node (lf 954846693886673028) (lf 1008913531129298998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 92363272060968) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 15839518828) (lf 14564368537) (lf 14564368537)) (node (lf 210014909153390) (lf 130853695766576) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 3020234789) (lf 6198817656675055681552) (lf 3020234789) (lf 3020234789)) (node (lf 98531217785703672605851654) (lf 136347495432236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 7674674287159932289060) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1153018272770555942) (lf 1138821)) (node (lf 22542605918217) (lf 79169132527632) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 1117015860944044076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 7231979435594699227144) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 3473791) (lf 1153025970157371442) (lf 110510650499207)) (node (lf 91276186993368266130636814) (lf 83567179038744) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092566125297862) (lf 918844280247222330) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 1153022669072302092) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 1008898686447255592) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 900806791724892190) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 9150539936938691559502) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 1153022669609173012) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252196339615170568) (lf 123156241842240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228243487) (lf 1008898681950699560) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 1004403883784994864) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 130854635290686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 7231952432688632627242) (lf 1409359877)) (node (lf 97318121824393) (lf 8264961079325340647440) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 131948912050222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 9002677717688710758412) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767399556) (lf 918841536031588368) (lf 9003074061943710777406) (lf 7379454317793767399556)) (node (lf 35737416605713) (lf 819738699360550936) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 1117009263874179130) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 96766553096206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114910844559503) (lf 113260637044780) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524816023607) (lf 86865714036766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 1099000914021089292) (lf 1827033) (lf 1827033)) (node (lf 141303956283625) (lf 129753378816036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302683) (lf 1080976073842098252) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 112155286683692) (lf 1614019) (lf 1614019)) (node (lf 193520556769360) (lf 1004407182856798264) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473689) (lf 134156257230956) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 1153055656434892842) (lf 7231862348606289805445)) (node (lf 8560118009301034107016) (lf 1116971880478670864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162629) (lf 1008906378532044854) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 6493992581253686394892) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217707533) (lf 918841536568459288) (lf 1153055660864077932) (lf 42334217707533)) (node (lf 1466419) (lf 1008889885857677336) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 1008919572671742016) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014896) (lf 129752305074196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 123158389325870) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 7822338308443889827870) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973385289) (lf 14966636582) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 107763548586026) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459926) (lf 684626311150501904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377247941) (lf 112155286781996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1152998479547695112) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 6789194542823244169252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 1153029268558086192) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 711652306961285144) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722662989) (lf 9002776796880513089548) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 43433863667727) (lf 900827138461597726) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852204069) (lf 9150512885654113337368) (lf 7852204069) (lf 7852204069)) (node (lf 8855378520966094717072) (lf 9150512912042392404040) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114405) (lf 1153014973027663892) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691241495) (lf 109962102112314) (lf 3691241495) (lf 3691241495)) (node (lf 4362592315) (lf 954855485616783400) (lf 4362592315) (lf 4362592315)) (node (lf 16711885001) (lf 2097363) (lf 16711885001) (lf 16711885001)) (node (lf 1720442135784570942) (lf 104465550524466) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1026913085091496068) (lf 711647910256951312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 1008916274136809516) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 6493992579054663139336) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 1153022670682914852) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1153022670817132582) (lf 1138823)) (node (lf 31338833174537) (lf 954842291477250064) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 1008906378532012078) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 9002947931467330224136) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 13086605347) (lf 9002866893062316474424) (lf 92918464454789)) (node (lf 35737416622125) (lf 954846689523761176) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092016033906830) (lf 1080973869248479290) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 1153029266142167052) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175837705) (lf 13086605356) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925158) (lf 1008893184392396830) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109332) (lf 9150666041026793046100) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528440393833) (lf 9003074038853966594068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715094462601) (lf 136350381572160) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564830) (lf 8265042157312772997160) (lf 1564830) (lf 1564830)) (node (lf 1126021966727823514) (lf 1004417077924724784) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3162383) (lf 129755526299716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 8781478934883053535274) (lf 2483200005)) (node (lf 101716705222821) (lf 918813493921529872) (lf 101716705222821) (lf 101716705222821)) (node (lf 7181295691) (lf 1080976068271767598) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 93467883945996) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 8707800059272789360708) (lf 9597722763)) (node (lf 62126769446953) (lf 83567179153432) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 918844280247222336) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107185) (lf 7010591488410552565774) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114910844559497) (lf 123156241842220) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362543145) (lf 954849988058759198) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 14966489108) (lf 1728711) (lf 1728711)) (node (lf 141303956185305) (lf 93469628776486) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10671579275) (lf 1080977173353726030) (lf 10671579275) (lf 10671579275)) (node (lf 46734412161093) (lf 131948911902764) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668568) (lf 1099000916973879352) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408159) (lf 7010510435711887654948) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 9002812845468741419056) (lf 4764803079)) (node (lf 58827026571307) (lf 9150485859658302554128) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947084) (lf 918834384642506806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 8707601870102859120652) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758472331) (lf 1080953530968047640) (lf 13758472331) (lf 13758472331)) (node (lf 63225610002451) (lf 7600959361861928157208) (lf 63225610002451) (lf 63225610002451)) (node (lf 132505178595473) (lf 1080980466318344256) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 6272631656766815633428) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 107214597996598) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 9150512888952648220702) (lf 136351858475160) (lf 136351858475160)) (node (lf 8120967257) (lf 14966718512) (lf 8120967257) (lf 8120967257)) (node (lf 16846332141) (lf 17181261866) (lf 16846332141) (lf 16846332141))) (node (node (lf 319523) (lf 684626312492679184) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 131948912001068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 8707655926492527198244) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 8781695110963702595632) (lf 22541666230281)) (node (lf 11068532859376786243596) (lf 7600770210677578252312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 61028197556239) (lf 8265096208204882935862) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177963) (lf 7010555458514021908492) (lf 16175177963) (lf 16175177963))) (node (node (lf 113809185431691) (lf 1008913529518686238) (lf 113809185431691) (lf 113809185431691)) (node (lf 93694038668630720082395158) (lf 8855446045267516456984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 8855446071655795523656) (lf 942163) (lf 942163)) (node (lf 1117027414004498644) (lf 7674638249566820237332) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282175639) (lf 116561319460922) (lf 12282175639) (lf 12282175639)) (node (lf 35738356146207) (lf 1008898681950552104) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007709) (lf 950357388916310052) (lf 1007709) (lf 1007709)) (node (lf 141303956250849) (lf 17181327410) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 30239724216359) (lf 8855148803294062952464) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 954875276826345516) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 9002947946860493013028) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 7010555475006696325162) (lf 1204363)) (node (lf 31338833158153) (lf 79168729890832) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 109955995090990) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 1153055654153191432) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110511187435657) (lf 878288798419763216) (lf 8707908139066776682552) (lf 110511187435657)) (node (lf 26941189333009) (lf 83566776401944) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843434573) (lf 1008918473160097850) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436235982) (lf 9003074034455920082956) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10035389090457605750796) (lf 4295327779) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653868811560468630) (lf 86865311285278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 950356287794053132) (lf 729111) (lf 729111)) (node (lf 13872496543863466033208) (lf 93469494558756) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047669808) (lf 8855392010868080934952) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 140751649767472) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 130855843250256) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 128105521160357) (lf 1080943082922786832) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772278987) (lf 1080987063388209198) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 107761535320076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403045515) (lf 83565836787736) (lf 1153052359644790852) (lf 10403045515)) (node (lf 91882494649641645356941328) (lf 954846689523875864) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843385361) (lf 1080973869248479296) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 91269397528596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248256136) (lf 136350381572140) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8120639529) (lf 918821190502973470) (lf 8120639529) (lf 8120639529)) (node (lf 2023647) (lf 950363984912433172) (lf 2023647) (lf 2023647)) (node (lf 9445854497302812360888) (lf 104464745218086) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10335977612) (lf 1080980471888609364) (lf 10335977612) (lf 10335977612)) (node (lf 97926681079912863791333380) (lf 918834384642424876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1099000917376532542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 6567806592340562624548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3457387) (lf 8560118009296671146032) (lf 10134560903)) (node (lf 128654337392778) (lf 7822347307946563190800) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724082829) (lf 1080963973643763766) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 6789149493632830849036) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 89620801224734) (lf 1171471) (lf 1171471)) (node (lf 133052920774802) (lf 9150485864056349065240) (lf 133052920774802) (lf 133052920774802)) (node (lf 132506252353741) (lf 7600977402648716738632) (lf 132506252353741) (lf 132506252353741)) (node (lf 66528306159701) (lf 8707601874500905631764) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 918841538581725238) (lf 10268876933) (lf 10268876933)) (node (lf 11584834533905444192282) (lf 9150666011339979096094) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8120901657) (lf 14161526846) (lf 8120901657) (lf 8120901657)) (node (lf 2105589) (lf 107763951239216) (lf 2105589) (lf 2105589))) (node (node (lf 1368227) (lf 7822104113566684741648) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 113254932676652) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 104462731952136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 8707664933691781955620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 1153051258790969392) (lf 79790579942186610048679940)) (node (lf 61026184060967) (lf 756688304174596120) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920481182758551566) (lf 9150666024534118629430) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1080994218402152652) (lf 6789203536828359393292) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124955787) (lf 107213658357800) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091763) (lf 756691602709479454) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 8855365009061525962828) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 1153018271562596372) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 136352529055802) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 918826688061063208) (lf 34638576148511) (lf 34638576148511)) (node (lf 679963) (lf 950363985986175012) (lf 679963) (lf 679963)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 756683906530738192) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 954876376337989676) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 6789194527430081380360) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 9003074047650059616292) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 7010555472807673069606) (lf 90119)) (node (lf 1035927981061849222) (lf 79167924568080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 1080980466318344236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 7010591485112017682440) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869320014209028) (lf 3383707) (lf 1153022671622438962) (lf 79791760605869320014209028)) (node (lf 34637770743823) (lf 83565971079192) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 123151745286202) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 8560117989505461846028) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927828394321764490) (lf 107213658521640) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015777091735) (lf 819741997224263710) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 8855446073854818779212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 7010591491709087449108) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 113262784528448) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638307647519) (lf 918826688061112360) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 1099000915631702052) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 114361960628286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 8707664936990316838954) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 819734300911386640) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 113254932676654) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 6567707499954620760076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454313395251101828) (lf 107212047859728) (lf 7674728344649111994430) (lf 7379454313395251101828)) (node (lf 35737416605737) (lf 1008889885857529880) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 1117005965339246650) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 90169483231246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059469) (lf 109964249595948) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 819741997895434270) (lf 8120639543) (lf 8120639543)) (node (lf 974871) (lf 1044951121422778380) (lf 974871) (lf 974871)) (node (lf 141303956300009) (lf 107763145932836) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269787) (lf 954875282128011340) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 3892690988) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 1062972119552196658) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375385) (lf 134155988795496) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 9003074050948594499626) (lf 11074183301)) (node (lf 128105521160329) (lf 954842291477413904) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388921925) (lf 918834384642457654) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 134149814779916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 107212584730648) (lf 1153052360450097232) (lf 7453250302387237781643)) (node (lf 16107577488) (lf 918817891968090136) (lf 16107577488) (lf 16107577488)) (node (lf 132505178595533) (lf 1080976068271767616) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 107762072190996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 109964249595950) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 7822320294045380313118) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798002143725928598) (lf 14161313828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 96768432144426) (lf 2056315) (lf 2056315))) (node (node (lf 1288063580368977934) (lf 1117024659922944112) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 112713432342661) (lf 1116992771199516716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 9002776810074652622884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 8707718983484380266544) (lf 13355835527)) (node (lf 24741897609229) (lf 8855446040869469945872) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 8855337975369133785142) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 7010528436916257636364) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863553039) (lf 107212987383838) (lf 43433863553039) (lf 43433863553039)) (node (lf 7852154917) (lf 7822347312344609701912) (lf 7852154917) (lf 7852154917)) (node (lf 132505178546321) (lf 7822347338732888768584) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852564565) (lf 6567806583544469602324) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 900812289283031080) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272265) (lf 15973736558) (lf 15101272265) (lf 15101272265)) (node (lf 210014909153342) (lf 134152230699056) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 88255274378863047984037892) (lf 711647908914774032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 918844280247222316) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 8560118002699601379364) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1153019372282200102) (lf 1204357)) (node (lf 57727112241189) (lf 900799095143497744) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1117024657037197356) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1153025967338799112) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325703) (lf 3506559) (lf 9003074055346641010738) (lf 92919001325703)) (node (lf 91277957943850287122169870) (lf 900803493190008856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 927851479636181050) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110620845065368920025317422) (lf 8707718963693170966540) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9346855575561) (lf 1008913530189774888) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 918821190502809630) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 8855446074954330406990) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1153025968144105492) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 123158389325888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819284126) (lf 1080956277062369320) (lf 12819284126) (lf 12819284126)) (node (lf 2056395) (lf 950363986791481392) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 17181425726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7674674290458467172394) (lf 2483101701)) (node (lf 128104984289447) (lf 9150404794865009737744) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 136347495432238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 1153002877862707212) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1006739467) (lf 927848735286345744) (lf 1153051259730493502) (lf 1006739467)) (node (lf 62126769446957) (lf 8264961083723387158552) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 1080987063388209210) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 17181032462) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97316510998665) (lf 113262784528428) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772715033) (lf 900806791725006878) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 14966439950) (lf 1777863) (lf 1777863)) (node (lf 141303956283577) (lf 130852890460196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269907) (lf 1117004870861127756) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 113254932529196) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 1062965522885083192) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490073) (lf 17181802604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 6789203556619568693296) (lf 1006706695)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1080963973643714614) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 6567779557548658819084) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887797105876965343236) (lf 927848735823216664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 1080947480969347096) (lf 3959873587) (lf 3959873587)) (node (lf 114912858284177) (lf 1080977167783411776) (lf 114912858284177) (lf 114912858284177)) (node (lf 8892402629997261095088) (lf 130851816718356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677893651) (lf 131954482479150) (lf 1677893651) (lf 1677893651)) (node (lf 136901614182553) (lf 8855355976573503766558) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901717) (lf 14161362986) (lf 8120901717) (lf 8120901717)) (node (lf 17249034485) (lf 127554758180906) (lf 17249034485) (lf 17249034485))) (node (node (lf 999903581552459918) (lf 684626311284719632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747289221) (lf 113254932627500) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 7010555471708161441828) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8560226095687728234544) (lf 1122313)) (node (lf 59926672416805) (lf 711652307900809240) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027648652) (lf 9150503894947532996662) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722466349) (lf 1153014972490792972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81604190059559036492267526) (lf 918841536971112478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7852204053) (lf 8265096191712208519192) (lf 7852204053) (lf 7852204053)) (node (lf 8855446076609906966672) (lf 8265096218100487585864) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712114389) (lf 6567833605142233874452) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 109964249595962) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211759) (lf 1008898681950535720) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564270233) (lf 2097375) (lf 14564270233) (lf 14564270233)) (node (lf 17249018097) (lf 114361155321906) (lf 17249018097) (lf 17249018097))) (node (node (lf 1026913085091496068) (lf 7600770206279531741200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 1080973869248479276) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 7231979450987862016036) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7231979452087373643814) (lf 1204359)) (node (lf 57727112241161) (lf 1008885487811002384) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1080963973643681838) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8781695088973470040072) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325701) (lf 107214597963811) (lf 1153025970560024632) (lf 92919001325701)) (node (lf 26941189365777) (lf 1008889885857513496) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 1117002666804314170) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 1153035863212032012) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 44533509398537) (lf 100066497314860) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 1080950779504066590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 9150666047623862812768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 1153051256911921172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094446217) (lf 136352529055808) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819284126) (lf 7822338313941447966760) (lf 12819284126) (lf 12819284126)) (node (lf 6510321749) (lf 1044951123838697520) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 134153572876356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 1153022671085568042) (lf 4630683653)) (node (lf 97318121808009) (lf 927820693310488592) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893214411) (lf 954876376337989678) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 96766418878476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 1080971122617221136) (lf 1153035866970128452) (lf 10403029131)) (node (lf 62125695639569) (lf 900803493190123544) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 927851479636181056) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 7674728318260832927758) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 792713258540826760) (lf 123158389325868) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362543129) (lf 1080950779504181278) (lf 4362543129) (lf 4362543129)) (node (lf 2023635) (lf 950349691261059092) (lf 2023635) (lf 2023635)) (node (lf 141303956185273) (lf 96768163708966) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269909) (lf 1117005970372755534) (lf 1269909) (lf 1269909)) (node (lf 55530505183301) (lf 136347495284780) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668560) (lf 140752455139384) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440927) (lf 7674593222366639472676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 1153019372953288752) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 7822338300747308433424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 927841584031465526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 8781388846397831544844) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731940485) (lf 1080971123154092056) (lf 9731940485) (lf 9731940485)) (node (lf 100067571941522) (lf 7822320290746845429784) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085556937) (lf 1117009263874179136) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 6493992585651732906004) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 100066497396790) (lf 10268876947) (lf 10268876947)) (node (lf 1116994424628641944) (lf 8855392005370522796062) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510288921) (lf 14161428530) (lf 6510288921) (lf 6510288921)) (node (lf 2056437) (lf 97868346441776) (lf 2056437) (lf 2056437))) (node (node (lf 352291) (lf 7379382255796850196496) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 136347495383084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 93467615510536) (lf 1990851) (lf 1990851)) (node (lf 3309873) (lf 9002803831672416895012) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 9003056039848619868208) (lf 40133852274697)) (node (lf 26941189349415) (lf 8855148807692109463576) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 8855392018564662329398) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177957) (lf 8707655913298387664908) (lf 16175177957) (lf 16175177957))) (node (node (lf 87420906365063) (lf 1080971123556745246) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407855654) (lf 9150593950447406153752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1745107) (lf 9150666034429723279432) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8560081965106489327636) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 123156241842234) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 1080956277062221864) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 1004400584444756004) (lf 761883) (lf 761883)) (node (lf 141303889133792) (lf 104465953177656) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 88859811120685952419553314) (lf 9150296708473952649232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 40136939708425) (lf 1008918473160097836) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 6789167505832317108232) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 9003056033251550101540) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 8707655929791062081578) (lf 1335435)) (node (lf 57727112224777) (lf 79169132544016) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 116553870164014) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 78074720927756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110512261177481) (lf 79167790276624) (lf 1153049060304551992) (lf 110512261177481)) (node (lf 62125695688745) (lf 83567179055128) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523155985) (lf 1080976068271767610) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877774) (lf 1153051256375050252) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389090457605750792) (lf 10939269164) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1515577) (lf 86865713938462) (lf 1515577) (lf 1515577)) (node (lf 974931) (lf 950357387305697292) (lf 974931) (lf 974931)) (node (lf 113643491687329514818043960) (lf 96768029491236) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972878684850667668) (lf 1008916280780783688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926223028280) (lf 8855446054063609479208) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 950360688390766642) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 134154378182736) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 1153025969620500522) (lf 13221568645)) (node (lf 128104447385737) (lf 1116971880478621712) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 1117015860944044078) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 114358605185036) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 89620398571544) (lf 1153055658179723332) (lf 11476787339)) (node (lf 132503030800529) (lf 1008889885857628184) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192721) (lf 1117002666804314176) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 93468420816916) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845489248239752) (lf 136352529055788) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8120639513) (lf 927828389891932190) (lf 8120639513) (lf 8120639513)) (node (lf 1826967) (lf 1062965520469164052) (lf 1826967) (lf 1826967)) (node (lf 9445854497302812229816) (lf 127554489745446) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 1117009268907638868) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 927841584031383596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1062965523690389572) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 6789167521225479897124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 8707691961886615994416) (lf 11208302727)) (node (lf 128654337392778) (lf 9150512881256066826256) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871749) (lf 1116992771199598646) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 1153012773467504652) (lf 16846282987) (lf 16846282987))) (node (node (lf 43431850270731) (lf 107212987269150) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825623077) (lf 7822338305145354944536) (lf 3825623077) (lf 3825623077)) (node (lf 123709085556881) (lf 7822338331533634011208) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131123) (lf 9002749779680795328532) (lf 8121131123) (lf 8121131123))) (node (node (lf 14295441557) (lf 927848737836482614) (lf 14295441557) (lf 14295441557)) (node (lf 11585104751532957909034) (lf 92362064101416) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272277) (lf 14966833214) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 114361021104176) (lf 2105581) (lf 2105581))) (node (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 6912811079) (lf 116553870213164) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 9002812838871671652388) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 1153052358302613552) (lf 79791760533807327459983364)) (node (lf 61026184060943) (lf 756688304577249304) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920481182758518798) (lf 109955995140154) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1957999) (lf 8707664920497642422284) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 107213658374184) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957927) (lf 7379454321087469649950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9150512914241415659596) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 6789203541226405904404) (lf 974963) (lf 974963))) (node (node (lf 12282159239) (lf 109962102112320) (lf 12282159239) (lf 12282159239)) (node (lf 4228341815) (lf 954855485616898088) (lf 4228341815) (lf 4228341815)) (node (lf 1007691) (lf 1004407181514620964) (lf 1007691) (lf 1007691)) (node (lf 3326211) (lf 129754720993336) (lf 3326211) (lf 3326211))) (node (node (lf 819747502366670982) (lf 7822176171160722800656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 1008919572671741996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 7674638242969750470664) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 1153051257985663012) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 7674638259462424887334) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 819734300642869264) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 1117009263874179116) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 8707691939896383438856) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 3408255) (lf 8707718984583891894322) (lf 84122371432583)) (node (lf 61027123585067) (lf 819738698689380376) (lf 61027123585067) (lf 61027123585067)) (node (lf 113813078204559) (lf 131948912050234) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960527) (lf 8707691942095406694412) (lf 7449960527) (lf 7449960527))) (node (node (lf 927828394321764486) (lf 900827139132686376) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505339063) (lf 86865311268894) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 9150666036628746534988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 8707691946493453205524) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 116559171977280) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309039) (lf 927833887450071080) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 950357389721616432) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 127556100358206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3473749) (lf 9002812842170206535722) (lf 1089541)) (node (lf 92919941079177) (lf 819734301314039824) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 116553870213166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 6789068428839538032652) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379454317793297612932) (lf 107212047908880) (lf 8707746012778725933118) (lf 7379454317793297612932)) (node (lf 26941055115281) (lf 1080947480969199640) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412305) (lf 1008922871206674490) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 91268994875406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015049) (lf 112161125400620) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737953558569) (lf 8855256897381701435422) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104419557378146326) (lf 1062965519932293132) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303956299961) (lf 114360215797796) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595987) (lf 954875284275494988) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 4295344172) (lf 565315) (lf 565315)) (node (lf 193520556802136) (lf 1098994319501459506) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408153) (lf 17181769832) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1153051258388316202) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 1008885487811166224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162635) (lf 927841584031416374) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063144) (lf 17181016076) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 107212584779800) (lf 1153052362060709992) (lf 1155085)) (node (lf 131953274978448) (lf 927825091357048856) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858316945) (lf 1117004865827602496) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419117745) (lf 114359142055956) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013756563) (lf 112163272884270) (lf 12013756563) (lf 12013756563)) (node (lf 101717107875993) (lf 8855337962174994251806) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 14966620196) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 97867943788586) (lf 1007675) (lf 1007675))) (node (node (lf 10551816850382935736334) (lf 1117024662070427760) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125908377215173) (lf 4295442476) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1153014974101405732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 8781505959779352690736) (lf 11208417415)) (node (lf 59926403964965) (lf 9150593946049359642640) (lf 59926403964965) (lf 59926403964965)) (node (lf 936861435992506508) (lf 9150485880549023481910) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 89620801388574) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852154901) (lf 8265069170114444247064) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353681) (lf 8265069196502723313736) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712114419) (lf 8707628896098669903892) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080579607) (lf 10939269178) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244527) (lf 918826688060948520) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711950553) (lf 16376389748) (lf 16711950553) (lf 16711950553)) (node (lf 210014909087806) (lf 17181311024) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 92370051022980) (lf 6715326490739862650896) (lf 92370051022980) (lf 92370051022980)) (node (lf 15503794375) (lf 927851479636181036) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 17180983304) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8707691955289546227748) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7010591501604692099110) (lf 1335429)) (node (lf 26940786663433) (lf 918813493921415184) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 100059450884142) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 8781532959386884407304) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370119) (lf 3539327) (lf 1153051258925187122) (lf 110511187370119)) (node (lf 1450033) (lf 918817891967926296) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 954873077803057210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 1153025967607234572) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854089) (lf 1080956280485314600) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 927828389891768350) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 9150666037728258162766) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1117028513516142774) (lf 1153029266679037972) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10330573028832560971784) (lf 131952334995520) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564854) (lf 7527172394363048755240) (lf 1564854) (lf 1564854)) (node (lf 1663131) (lf 1004407182319927344) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 114362363281476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 8560118005998136262698) (lf 4630585349)) (node (lf 128105521160359) (lf 79169132642320) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 918844280247222318) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 90169349013516) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885787659) (lf 954852740864573456) (lf 1153052359242137662) (lf 2885787659)) (node (lf 62125695672337) (lf 8855256894083166552088) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 1117015860944044090) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312604388730732592) (lf 6789167509130851991566) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 114908697043081) (lf 116559171977260) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136297) (lf 918821190502924318) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 9932791828) (lf 2023641) (lf 2023641)) (node (lf 136905641238713) (lf 134151425392676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 954876383787122766) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 116553870065708) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 1071979319209607224) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522841) (lf 17181868148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 7674647272159237783600) (lf 1543577607)) (node (lf 32438747504683) (lf 7822320286348798918672) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947140) (lf 1116992771199549494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270329483268) (lf 954870333587488792) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691405331) (lf 1116976278525181976) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353743) (lf 1117005965339246656) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818463007429755056) (lf 134150351650836) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46730922074131) (lf 136352529055790) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717040758936) (lf 9150503881753393463326) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385241) (lf 14966669354) (lf 5973385241) (lf 5973385241)) (node (lf 17249034477) (lf 129753781469226) (lf 17249034477) (lf 17249034477))) (node (node (lf 999903581552427150) (lf 6715299469142098378768) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412670172896167502018) (lf 116553870164012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1153002877594271752) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 7674638258362913259556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 9002947953457562779696) (lf 13745036271623)) (node (lf 59926672416781) (lf 711652308303462424) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 7822347328837284118582) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 6567833600744187363340) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 81605370723237347941498886) (lf 927848736225869854) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7852040213) (lf 8855392002071987912728) (lf 7852040213) (lf 7852040213)) (node (lf 8855446076609906933904) (lf 8855392028460266979400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 136905641205973) (lf 6789194534027151147028) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671562903) (lf 112163272884282) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 1080956277062205480) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711884953) (lf 950356289404665892) (lf 16711884953) (lf 16711884953)) (node (lf 17249018081) (lf 129754318340146) (lf 17249018081) (lf 17249018081))) (node (node (lf 125355399856260) (lf 7822131135164449013776) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 1117002666804314156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 6494001586253917896712) (lf 15906709733) (lf 15906709733)) (node (lf 3473729) (lf 8707718976887310499876) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 6567833617236861780010) (lf 1335431)) (node (lf 26940786647049) (lf 1080943082922672144) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1116992771199516718) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 13086752803) (lf 8707746009480191049784) (lf 110511187370117)) (node (lf 62125695688749) (lf 1080947480969183256) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 927853678659469370) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 1153049057351761932) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10035389073414974177288) (lf 10939220012) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076626847213796245654) (lf 1116979577059901470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 950349690724188172) (lf 729159) (lf 729159)) (node (lf 13872496543863466164312) (lf 1153055654958497812) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119309428007049) (lf 918844288233209928) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356228145) (lf 8855355982071061905448) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 1062965522348212272) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 17181474884) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 7231979454286396899370) (lf 9463472261)) (node (lf 128104984289445) (lf 954842291477364752) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772262603) (lf 1117005965339246638) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 101164465455116) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 1153049061109858372) (lf 11476770955)) (node (lf 62126769446929) (lf 918817891968040984) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 954873077803057216) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 8781587005880947834894) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 936828446616682632) (lf 131952334995500) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120705081) (lf 1116979577060016158) (lf 8120705081) (lf 8120705081)) (node (lf 1728663) (lf 1004392886789505044) (lf 1728663) (lf 1728663)) (node (lf 136904835801273) (lf 97867675353126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269901) (lf 1008922875703066708) (lf 1269901) (lf 1269901)) (node (lf 55531042054213) (lf 100059450884140) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564909264) (lf 1062965523287736382) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473695) (lf 8560036937906308562980) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 7010591507102250238000) (lf 4765048839)) (node (lf 11476942986) (lf 8855355968876922372112) (lf 11476942986) (lf 11476942986)) (node (lf 114912724082885) (lf 954863182198341686) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 9002749775282748817420) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758505101) (lf 1116999920173121560) (lf 13758505101) (lf 13758505101)) (node (lf 133053122240674) (lf 8265042148516679974936) (lf 133053122240674) (lf 133053122240674)) (node (lf 132505178579145) (lf 1080987063388209216) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846315699) (lf 6567779561946705330196) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 107214598045750) (lf 117108257235091) (lf 117108257235091)) (node (lf 136351858360472) (lf 9150539910550412492830) (lf 136351858360472) (lf 136351858360472)) (node (lf 8120901705) (lf 14161477688) (lf 8120901705) (lf 8120901705)) (node (lf 2056429) (lf 101166881374256) (lf 2056429) (lf 2056429))) (node (node (lf 417827) (lf 7526956208386795044880) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 109955995140140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 96766150443016) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 1153018272636338212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 1153049059767681072) (lf 40134926016521)) (node (lf 61026184060971) (lf 9150296712871999160344) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920481182758551622) (lf 8855446061760190873654) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057823949) (lf 9002803818478277361676) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113809185431687) (lf 1116999920575774750) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855638) (lf 9150666008041444212760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 7822347340931912024140) (lf 1728707) (lf 1728707)) (node (lf 8121147507) (lf 8707655917696434176020) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159251) (lf 123158389325882) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 950360687451242532) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 107764488110136) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 756683905188560912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 1080976068271767596) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 7231889363602151653384) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 1153049058962374692) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 8781442906086034505770) (lf 1597579)) (node (lf 57727649128457) (lf 954842291477266448) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 123151745237038) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642313) (lf 81373255860236) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261243017) (lf 89619861700624) (lf 9003074058645175894072) (lf 110512261243017)) (node (lf 35737416622097) (lf 900803493190025240) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412361) (lf 1117004865827602490) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 1153052355886694412) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605734408) (lf 4496818220) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362543159) (lf 1080950779504082974) (lf 4362543159) (lf 4362543159)) (node (lf 679959) (lf 1004400582834143244) (lf 679959) (lf 679959)) (node (lf 13872496543862660726840) (lf 97867541135396) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822186296669536392) (lf 1080973874818842696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 9150593959243499175976) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826975) (lf 1004403883919212594) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 17181573200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1153029268155433002) (lf 10000375941)) (node (lf 101716705222793) (lf 900799095143661584) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772246155) (lf 1117024657037197358) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 83567380365336) (lf 8781695128555888640080) (lf 13624270987)) (node (lf 11879645328) (lf 1080947480969297944) (lf 11879645328) (lf 11879645328)) (node (lf 101553901283135817486237712) (lf 927853678659469376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347153) (lf 96766955749396) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 107214597963822) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 954849988058808350) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 1071972719723921428) (lf 2023623) (lf 2023623)) (node (lf 9187586568371679461560) (lf 129753513033766) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288046537603203086) (lf 1080987066810892384) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 97926681115943859833552900) (lf 954863182198259756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 140752455336016) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 7010528450110397169700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 8781478938181588418608) (lf 13355786375)) (node (lf 26941055131685) (lf 8265096187314162008080) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 7527172402059630149686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 6494019602851450667020) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270727) (lf 107212987285534) (lf 43431850270727) (lf 43431850270727)) (node (lf 3825623061) (lf 8265060162915189489688) (lf 3825623061) (lf 3825623061)) (node (lf 132505178579089) (lf 8265060189303468556360) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852679253) (lf 1153011674492731412) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235077) (lf 954870335600754742) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 819747494782402600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564368585) (lf 13154017348) (lf 14564368585) (lf 14564368585)) (node (lf 2007277) (lf 127555160834096) (lf 2007277) (lf 2007277))) (node (node (lf 1466531) (lf 8855121781696298680336) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 123151745286188) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 1153019372147982372) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 1153055656837546032) (lf 79791760605864921497911300)) (node (lf 34637770743847) (lf 7822176175558769311768) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920480632667160590) (lf 112155286831162) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856929871) (lf 9002812825677532119052) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 711647915559436422) (lf 878301994170105896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957911) (lf 8855193846986918133790) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 8707664924895688933396) (lf 7986896951) (lf 7986896951))) (node (node (lf 1253401) (lf 109964249595968) (lf 1253401) (lf 1253401)) (node (lf 34638576082975) (lf 1008898681950650408) (lf 34638576082975) (lf 34638576082975)) (node (lf 614427) (lf 1062965521542905892) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 134152767569976) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999074) (lf 8264898028930557345808) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 1080977167783411756) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 8560081958509419560968) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 1153055656032239652) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 8560081975002093977638) (lf 1106053)) (node (lf 26940786663461) (lf 79168729874448) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 1080987063388209196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 1153022668803866632) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454791) (lf 3441023) (lf 9002866889763781591090) (lf 92918464454791)) (node (lf 61026049810447) (lf 83566776385560) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 136347495432250) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 9002839847275296391180) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394254614662) (lf 918841537642201128) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 86865713922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 8855392031758801862734) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 9002839851673342902292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988180) (lf 116561319460928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 954855485616947240) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 950360688256548912) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 129755123646526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3490133) (lf 1153019372550635562) (lf 872488965)) (node (lf 101716705222823) (lf 7822239221555506102288) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 123151745286190) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 8707529812508821061644) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767399558) (lf 900827137522073616) (lf 8781713133058793504830) (lf 7379454317793767399558)) (node (lf 62125695672361) (lf 1116976278525034520) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 1080980466318344250) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 93468018163726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697059465) (lf 112163272884268) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558553) (lf 9150404802561591132190) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 1098994316951322636) (lf 1777875) (lf 1777875)) (node (lf 136905775456441) (lf 127554355527716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959676955) (lf 1008918479804039244) (lf 3959676955) (lf 3959676955)) (node (lf 581699) (lf 109955994992684) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 1099000916571226162) (lf 193520556802128) (lf 193520556802128)) (node (lf 3424537) (lf 130857722298476) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 1153052357899960362) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 1080943082922835984) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 954863182198292534) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 6272631652368769122316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42332338626571) (lf 900827138058944536) (lf 1153055660595642472) (lf 42332338626571)) (node (lf 131953274978448) (lf 954846689523925016) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085573321) (lf 954876376337989696) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107210014928) (lf 127553281785876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 116561319460910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 9150485867354883948574) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288981) (lf 14161330214) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 101166478721066) (lf 2056435) (lf 2056435))) (node (node (lf 999886538786652302) (lf 5829855753602429288464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111478853765) (lf 109955995090988) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 6567833613938326896676) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1153025970023153712) (lf 13356032135)) (node (lf 59926403964941) (lf 9150666003643397701648) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963875027697804) (lf 7822338321638029361206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722712141) (lf 8781415867995595816972) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43432789794823) (lf 107212987432990) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825508373) (lf 8855364980474223640600) (lf 3825508373) (lf 3825508373)) (node (lf 8265082710607389065360) (lf 8855365006862502707272) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443662549) (lf 9002776801278559600660) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691192343) (lf 13086752826) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244511) (lf 927833887449907240) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272217) (lf 2097235) (lf 15101272217) (lf 15101272217)) (node (lf 210014640652350) (lf 101167015591986) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 125355601207458) (lf 711647909854298128) (lf 125355601207458) (lf 125355601207458)) (node (lf 13490512007) (lf 954873077803057196) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 6125057697579801018376) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 9002839860469435924516) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 8707691956389057855526) (lf 1597573)) (node (lf 57727649128487) (lf 927820693310373904) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035271) (lf 100059853537326) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1153029265873731592) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432581) (lf 107213658325027) (lf 8707718987882426777656) (lf 84122371432581)) (node (lf 26941189365801) (lf 927825091356885016) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125265038) (lf 1008916274136809530) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 8707745985290935238668) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 1080971124227833896) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 954849988058644510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972894631594852500) (lf 8855446078252865290324) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 1153049057888632852) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 131954482479168) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819284126) (lf 7822320299542938452008) (lf 12819284126) (lf 12819284126)) (node (lf 2056347) (lf 950373882396278832) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 127556503011396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 8707691958588081111082) (lf 4630618117)) (node (lf 128104447402121) (lf 900799095143612432) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 954875276826345518) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 91268860657676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 954870333050617872) (lf 1153055657777070142) (lf 2885804043)) (node (lf 35737416572945) (lf 9150404799263056248856) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 1117024657037197370) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 7010555459613533536270) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114910844559501) (lf 116561319460908) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524279136281) (lf 927828389891883038) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 14161182740) (lf 1777815) (lf 1777815)) (node (lf 136905641107641) (lf 17181212708) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671579283) (lf 1008919579315667022) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 123151745138732) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 1098994319904112696) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359007) (lf 6494001601647080685604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 8707664940288851722288) (lf 2617319431)) (node (lf 25841543503883) (lf 8855337954478412857360) (lf 25841543503883) (lf 25841543503883)) (node (lf 100344237589254090412032012) (lf 900819985864589366) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 7010501415318493364236) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 1008913529116033048) (lf 9731940491) (lf 9731940491)) (node (lf 7717969971) (lf 7527172385566955733016) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573265) (lf 1008922871206674496) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 17181081620) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704425491) (lf 100066497347638) (lf 5704425491) (lf 5704425491)) (node (lf 136351858475176) (lf 8265069173412979130398) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510288969) (lf 14161412144) (lf 6510288969) (lf 6510288969)) (node (lf 2105595) (lf 134151828045866) (lf 2105595) (lf 2105595))) (node (node (lf 303139) (lf 684626312090026000) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 123151745237036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 8560081973902582349860) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 1153035865627951152) (lf 40133852209157)) (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 9150512902146787754038) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 6789194529629104635916) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 9150539907251877609496) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 9150539933640156676168) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 7231916391796985692180) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893319) (lf 113262784528442) (lf 10268893319) (lf 10268893319)) (node (lf 4362592311) (lf 1116985074618040360) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 1004399484933111844) (lf 761931) (lf 761931)) (node (lf 17248952545) (lf 134152364916786) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 927853678659469356) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 7010510420318724866056) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 1153025969217847332) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 6789194546121779052586) (lf 1597575)) (node (lf 57727649128485) (lf 1116971880478507024) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 4295442478) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642343) (lf 1153052355618258952) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 1153029269094957112) (lf 92919001391241)) (node (lf 35737416622121) (lf 1116976278525018136) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 954875276826345530) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268750) (lf 8781713105571002810380) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 82209907429028706310520840) (lf 13086703660) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653869361651826838) (lf 819741997224280094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 1004392886252634124) (lf 974937) (lf 974937)) (node (lf 13872496543863466164280) (lf 91270471270436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828746454143238280) (lf 927851487487967304) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047669808) (lf 8265096200508301541416) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 1098994319367241776) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 127557308317776) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7674701312056231444522) (lf 10000343173)) (node (lf 101716168319113) (lf 1008885487811117072) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 1080980466318344238) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 104463000387596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 878288798956634136) (lf 9003074065242245660740) (lf 13624254603)) (node (lf 91882494649641645491191848) (lf 927825091356999704) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750363153) (lf 1008916274136809536) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363505) (lf 90169885884436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 936845489248256140) (lf 131954482479148) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3825541145) (lf 900806791725056030) (lf 3825541145) (lf 3825541145)) (node (lf 1827015) (lf 950356288330924052) (lf 1827015) (lf 1827015)) (node (lf 9445854497302812360920) (lf 101166210285606) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220749) (lf 1008922877850550356) (lf 1220749) (lf 1220749)) (node (lf 46734143692805) (lf 100059853537324) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 1062972120357503038) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 6494019616045590200356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 7674674293757002055728) (lf 9597689991)) (node (lf 15704875170) (lf 9150503874056812068880) (lf 15704875170) (lf 15704875170)) (node (lf 130306155323595) (lf 1008906378532094006) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1153011673955860492) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 878294296917508126) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089971177395601554) (lf 8855337958876459368472) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912724066449) (lf 1117024657037197376) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 32439015923739) (lf 8855446048566051340318) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 14966784056) (lf 5973286937) (lf 5973286937)) (node (lf 17248985325) (lf 104465416306736) (lf 17248985325) (lf 17248985325))) (node (node (lf 1351843) (lf 7600743184681767469072) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 112155286831148) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 101164197019656) (lf 1597603) (lf 1597603)) (node (lf 3408183) (lf 6789203550022498926628) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 9003074054247129382960) (lf 40134926082057)) (node (lf 26941189316623) (lf 756688303235072024) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322785372643846045710) (lf 9150593966940080570422) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175177933) (lf 1153018271025725452) (lf 16175177933) (lf 16175177933))) (node (node (lf 113810124972175) (lf 92369915838504) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 756691601769955358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 8265069198701746569292) (lf 1990867) (lf 1990867)) (node (lf 991351) (lf 9002803822876323872788) (lf 991351) (lf 991351))) (node (node (lf 10671546503) (lf 131954482479162) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148527) (lf 92363272175656) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007699) (lf 1004403882979688484) (lf 1007699) (lf 1007699)) (node (lf 3195139) (lf 114361557975096) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 756683906128085008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 1117004865827602476) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1153014972222357512) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 8781713118765142343716) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 9002803834970951778346) (lf 1335443)) (node (lf 57728185999369) (lf 1008885487811018768) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 136347495383086) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6198790635083801870468) (lf 79169333854224) (lf 1153051259327840312) (lf 6198790635083801870468)) (node (lf 62126769446959) (lf 927825091356901400) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 954876376337989690) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 1153055654421626892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 13086752812) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 1116979577059917854) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 950363984375562252) (lf 974919) (lf 974919)) (node (lf 13872496542763149099064) (lf 101166076067876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 972878684850667656) (lf 1117002671837872200) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047669808) (lf 9150666016837537234984) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 950363986925699122) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 129757942218856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 1153049059365027882) (lf 11074117765)) (node (lf 128105521225897) (lf 918813493921579024) (lf 128105521225897) (lf 128105521225897)) (node (lf 8634004080183119200394) (lf 100059853570102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 129751768203276) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476885643) (lf 107212584615960) (lf 9003056057440805912656) (lf 11476885643)) (node (lf 16107577512) (lf 1116976278525132824) (lf 16107577512) (lf 16107577512)) (node (lf 114912858317001) (lf 954875276826345536) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419314385) (lf 97866467393556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 13086703662) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 1080950779504230430) (lf 66524816023593) (lf 66524816023593)) (node (lf 1630359) (lf 140751649538068) (lf 1630359) (lf 1630359)) (node (lf 9445854497302006923448) (lf 134151559610406) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1288063580369010710) (lf 1080987068958376032) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 117111747322053) (lf 1008906378532012076) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1099008065611399276) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 8707628904894762926116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3342703) (lf 9002839867066505691184) (lf 10134610055)) (node (lf 26941055131661) (lf 8855391997673941401616) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 7822320307239519846454) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 6567806579146423091212) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 7852204083) (lf 8855355973274968883224) (lf 7852204083) (lf 7852204083)) (node (lf 132506252353737) (lf 8855355999663247949896) (lf 132506252353737) (lf 132506252353737)) (node (lf 66528306045013) (lf 1153012774004375572) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 92362869407784) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885013) (lf 15839420524) (lf 16711885013) (lf 16711885013)) (node (lf 140754267570412) (lf 129754184122416) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1351717) (lf 9150269686876188377104) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 131948912050220) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 7010591500505180471332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 8707691962986127622194) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 8264898033328603856920) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 113254932676666) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 1153019370537369612) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600770206283894702214) (lf 107213658472488) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802102669491) (lf 9150341752166807830558) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 8855392030659290234956) (lf 64327135043605) (lf 64327135043605)) (node (lf 974951) (lf 9002812830075578630164) (lf 974951) (lf 974951))) (node (node (lf 31337759301641) (lf 112161125400640) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341807) (lf 1080956277062320168) (lf 4228341807) (lf 4228341807)) (node (lf 1007643) (lf 1062972118612672548) (lf 1007643) (lf 1007643)) (node (lf 3482023) (lf 17181376568) (lf 3482023) (lf 3482023))) (node (node (lf 1035920284480454790) (lf 8855193839290336739344) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 1117005965339246636) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1153018270757289992) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 6789167522324991524902) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ae2888149030d48a6279850ca44f211442151b196da46c45ad522594ee488e0ad8510a4430504169521fa1e2061a90ec16523a9486e0bb80a987ce150a053c0a7000e02a290cc5190b49485e0398402a42b05442825213853e0e7a908c56d0335483e3408764a41b0c8417a520b910620ea904c7af037d481e2d2883b240b220c901c7af1102472a900c08523ff023c88751c78ada471a57fc17715fd47f60d880ef038d47362a684ef23991f763f987dca3f7435c8fcc39b23ef210c8fac8450fdd47ce2b4863b0e7d47c641d91ef910622028f6c70106de1d8a8f5c83b21ad47a638083870ec5208641086eb16d1476e8ed8b6ca3cf154c2d251e58ec6478e440888323bb1f9c1cd4821a3ba20828efc15902a6008a8eec59323b1476e14f8b5a904313bc36b91db10fe20848ee850502a229dc2b6875923be2dac8f0c5990b61477e27791db10fe208436b8b6123ba14140a88a770ada052486b8843108a1fbc8dd859d02da43540cd836106360e6a8ddcb6123762bda8eec54723b1476e41e90d723b32dac8dec5992379475e3168504a3ab0d9c0d381bea3a71024401c82110fe200a411c8731045474627785470a0a18b486b51cf90fe22128e6c505030e1e96410887f0f49472e87f81bea37b15948de51c982da066a8e3c17103354716070811aa1b30c6c1a48b5d06da0e6c3f388830f5e43640d38b5ea3871b9437485d8a3772d7c0d3836723760c6c1a4839b16ba1fbc86c91c1908a1eda8ddcb5f0ada23dc8dd819b02e205ac5ae82d3063a46fe1658f66a3770d9c0d3814902b62da427785930a8e435c41d883d1086220c43f88450fbe20843f7850507360b7c8dd51bd8eda16c28ddc74506b946e6421884510ed46de1cd91b58f5e46ce44187e6a3630afc14f8f64a35f2d6c5b081c701de27d405182bd053a104c6a78542a35b10f42c851498b3245228d5c55d0a1d46561df850e8f7f0d042ac818a8c2701f43df887b0f09184630986110a85460e0ec8613230546060ec91810612150c3099194a30307640fe834f0e0a460289ec5cd0ba244f28d4c877234f21143d551a58bda1912075c0af01d51f462f8840d0c8d096e0ed80b504b51eee3e887baa34702fc2c846598cb2095a8d0c1dd0282466c16c86d30eb61cea8cfc5410339467635d85ed0c1608ac322519b83ba453a8ccc60b045645c28cbc7070ad2190439e519580ce07fa8c9c0bb04b11fee41c87faa32307742df82d6a31f089c100518d88ba16428c5c6070bb146261f38022a30f0e9427f83baa30b15742a1518380ce08028c0c6130a85445602291148e731ce42968740a2ff17cc8b2517d910621b23bac77500091dde3bb800490bb21ac42e517b8eaa02ca1eac3a908c20f521dec3a50bd613fc1de41e383ae078a22dc45b0b2145e60c587838f061eb242dc5b910b621ec42441eb83ae07aa8bbc3a907a945d60338542a2e7075c01f81e4a2e301840ff47d190fa1f428b7c5fd22db075c0f3516b8b721f0443e884a909f21ec3df477d8b721df442746558caa195c2c85169875a16420f6c1d70bfa1b440f6800b05ad459e0eb800903d945960eb81eca297075c8a551638752011c2ff83d0a2c30ea402385ff07a5457e0eb85f303cd45761d483d50046456e21b8466a2b3004c1f381610ad610a28abc55d0a2145563c7915390d61fe28a8c1d703c907a60eb80470bfe07a23dec86b0f79198e33180c104b5453e0a0914d8da20b628a5c2d305aa002c2df81eca293156c2d7514783a6014c13f81f4a28b1e648a1c8830f5d450606f8c28820b14943d988731059040e0818011020944fe0ee913d83560b6289dc04f0c0607d289ccb6f0c422fb289bccbb06662b6289ac1ad01821642899c5290a4e02e405e8590a2631bdc38e8afb873e1e0643888730fd51afe35f8afb168e187c5a2477f90ea21dc3bf8781100e1eac2038521031144be38f8409225b21d4895c867100d44a62cc856309c216ba57fc0f322351afe35f8aff0c3a2bf235fc6210c462d62325c6bf0c93192c2dd8648a24f1b141625125856a0a74552512385420a4c5ef4deb841e081c6f551218b3215943b885b0a23f004c0038161037144762cc84c10866122a88dc1a9038d43e62cd90f8881b105c20685429a43347c6908542a233198412c51178cb61a42215c1b100451096215852b084944561d4850b0bf60f52889c1d70bfe07b232dc65d0cb61642888c56b0339443e0d581ad004544362b5819e8c5b20f4315c87f104116de31685b70c55442e217844ea21310ec24851079e4608c47ac51059c5a08c471951038afe15f429185210ec619fc880c88b08ea20663c08818a1ff148c3b150fd8b360f8c21984bf091543ee2cc84c721f30f8c24750f78b32134c2d646998866118a34bc6990b8a1a5a87ac55902ca0d040e190f3831643c63d788830f4543be1a4856d033d43b60d38745038243ae3b190e98f6e211444541a18e1617620cbc1a10a5e065a873c0bf04b5439630086510d15438e19a839aa1c30c741b190df85960bd286ec53d0a5a027421350db8ab20cbc38c50d986da434a86bc5470b26169286ac1a90391316e86a83330642316a86acacd063a2aba869c169037d434625d90cf8aa616a2866c595096202de2a985a0816702cc05b8590a19717442de81e3808607b20e7c1cf03c5) (ReplayFast.packedGroup 6 0x63428c81828caf1cec39c85330e0a1c0c2f685910cae17623d6c7ad08f21fcc40d52638ede498a956c6810d561d9c8f78860a557061c954d1b70fd54a562799294a46b13cc91a52a789e64652952c6230aaa01d41ec84a1080d4a8e42392a18fe20e8294fc6ab10cb219c432529d8a5e150439d529b8cee1d7a926c5910ebe493433b843ea5331c143178736a52f0f1428652958dd614425d8c2b1052e2ec2949c67f0d554a3644487cd90ce1f328dac36702ca0e6c8da91d4a4b30a7406f922f073943ae1c08af6862315641884b6fa5061c625b6c61d080d2dae219859096d310442a14b6381aa10cc33b846696c3154492c4b5f8afe1d8a188c18723521c62187c30f0a820c425aec1650dee2d6e1c0874515ef43ac0df4a7782b605c42b0819a93eb187435541e596b629dc0f28b6f0ab22d7457b816516c20d045af91d50f5e220c3d1818716d627d42ad815116d12d6e5b5856713eb2dac2cc85af0b622d7457b8b6116c61dbc4fa8b5b16d92dae5b581e516de2d842a88b5d15ee4a3453b834102ca2d7c1b3925ea51b2d7457b81e516de2d845af8367034e4a342b08b690b264864871528d834e2d841b381e516de154419a90e30fd6490c90c88730a46164c4388b690e3213cc0ad86d70a212d760f28b6f16c22d742ce817921aa2d7c1b0928d1102220c3f390e296cf1bdc1b491e496cb06fc8da839e96c716645b085b10b5e1dbc5b6837516c52d6e16382b513ea2bdc5ad80df0d023aa47b0848302052d8e0f28b6f0dee124c89484db099e2d8c5b28b6707b24a46217867f22021d9a947d1b307394a360f28b6f06c24a2e37b92898e8a1d8a943c09922194a1688781b8a50718ac437528181aa04ea93fc08f010a008a93ec335248d49ee2ce81a9038e2bfc077812723be066293cc1a724f1455e2799156a4f30bd43ebc35d0fae49de43f87e0a4eb13bc1d88500a4e700d406b47d591061f528ebc4ef0b26435c37091d6a4e31c64937d17d0fa948069008196a4db1d8c935d1ef10d949a6441882b0a4947a62bf91e8a4cf13cc0ad85610a21499636b8718a47f21c42ca8873247d498e2cc84df0ac616b2930c36d02d2497e921839aa47f20fc2d24b5d96c22d740f28b6f06521be41b7923e8fe31fcc3f85259a1ae210c4228877248f1b8438c52239112205e4338816a4071f9c1cc51d981aa46ee33b84dd08cd46be039818aa1bf1be419190de9ac747c42d248f989ca16ca47bc5550c3a1c720f2c1e523b120860a881848f6f0e2490745a185d60612243c54f096a1682206c4f3244507965b0848715ee23dc53b816503ca157c5b490d71076220c3d791d516bd079647b8a770aa6121c57b925916c20dd43b58b6d03ca14d45af88210e8a069c90192071106164c2ca883b16d22d942d4850d096a0efc5b141e596c2121c57b837511ee079492c876b16da166c5b3867f0d2e358a0f2d2590ed62db43db8b5d0e0e0794410873d14ee154c5af8745034e480c90388830b2620ec5b485a909e6143425a840d16c523de8dd848796c216749238179223643541b08b5f16b61d1447b8a77090e157c2b48b6916c6435c41d888311021d943448b6701ee27d415e80a7053a01cc6ea44878b3a491c0bc911b0e0e49643b58b5b16c22db415f8681053e353c7b08543090e1a5a47bc59d02f2446c38381a903ca208447b88f90ada43bc8e3873d006e015c8d791dea48f49643b5924716b949762cc85650b61496692c8b60a4b71344247525983ca3dfc92c833314ed49660f288210ada1cec383831d16b9495e26c85aca4ab18d492685d8a4a714840c2525180e60612927c3b11f19493633887490ebd492e2a784b70b4548663f387ef110621143d78843243206fa924c3750d020a7c1ce87e711061ebc44081bf0a461d9a923cb6d03ca2d845ad82bf053e0c747aa5245a3ce059442381bf0f731fcc3dc523d89b616ba918c127033d1f6643987d8a44b061c8edc83f236f21cc3d350e98e0a1c0c2ec47b7904248f48f488811116220c422883b0f6e48942b990d2a1b31d1491890e923d112068db81be83cb2d842408af703ca47641ba831b21b229dc0b2855324860e7c3b591daa4871f9c3f78883108a1ebc42181bf248315cc2d2523d904215fc2b890d32416489291cc8830faa0bd20f2cb6109022bdc1ba8f8b247220847d688f705f23dc417282e31d9e3cbc02181e4a4730d345b0848115ee0dd47c58349071d12065b0923d090248e43b68b6aa47b167418d852f0a8a157c2b290d516d22dac1b0859323f216928f1c36f23c546ce8d98880a47316745b0923d14ee48e486a8179069948e62a9831b10420d845af874507361f9c3f5888310e622043d390ff2472061a91ec349236316740b6838d21a912062ce84810b622daa240c1a916c20c6c91e836116be1d148f18b5d02f246c43838d690b3a208439b85430c1218ec24051e3a3c647b291ec59d247a4352240cb631ad2167447c81c70a86018c1f680f7090227d425b8f9ca47f2d7c3a291e4a47b3e2c0bc836f16b948e60a48151247148260d385a31076220c0b2837d2411482e90587aea477154c0d3921fa43e06fa8fac7b723ea0e7291ccb69246f13cc2885235877e1432912d0d70b4a2da42a2855309e64892919c0d5098a10cc232523182d24752917c7ef23820702916c42d08d1)) (q (ReplayFast.packedGroup 6 0xec440290b48b5746f45f081e517be187c54483430b56282416380710566218c05386491bf9218e2ac85990ac637e4438887310c616bc24993230d5537e637b871c900b00ec1e745ab951207948948bd500ee46f43248be117be187c6ef88050a5616ac7cb84ab093e2f5c5ec911d246603d401d80a4900b07945ef88051511220601d8464900b16642d78493247a44a42678bd717aa2f642ab80770c424caa3d3c73b0e724a6438192548e8305240dc41e7a436079c54488051512079419b8a8903ca28240388bdd0f4e220470380a70ad218ec39f87410e0e2edc0b391790dd62f6a440cbdd0ed61e9e54481e5141201c42a98bdf058e434415984bb107e362495790571bf2361c439856908221e9c0c5816302ce150c3838bb6900b2f740f2888117aa20145ef83370ed63dfa86ac59d21a9201603b8553096a18842d4883f10e620143d384070a420cdc0c5488183ca246c2b488810c76138c3b5873f0a7a1c1c382842908422edc04481e9065608047f4909b04164042440c1e511020cdc7bf5295a63a061a440cbdf17ba07944408bdb066e15a42a9933b252a211c3c19346a6a719fc3b2488197ba079419b8880a6a305440c3534f87ca150a9a6c14926914d2e2ce8aff019e047c01181732235486e5ee921b03cd4d2606a81b8a68f246c48f814902be055c0c3816302ca2c1c2ce8aff247d4d160de93438afa11da9a0c3e3099610a2975c4a325d64b2a415c83b110620ac27787010a494cfe0098160a2f3154c8bc90d6a6374c2494d83d0a4374c6c54481e524362f5403b831b25e24cf62a981830f4e21cc41f85a50b52165424984b5096e12745eb8bdf14122d8c5ec53378866119a98dc55f17b62a2418d8880a2f345e4423523b82ca48ea978c14902a24bc294bc5690ed618ec39b52158aa61b5c3758bdb09de164c90a521b8ad20c6c544855303ca246c48f834d0e0e22045ed84f30dd64a5491a814902be055c5eb85950b4a20fc43987a7030e060c0b1816500e22c1c504859d243648fe8fe80229103154c86b8151107620fc441887311021e9c0c3922b8a46210a0f3c35503cd4656935871890874b945e241e797ba079c294852f10862a240f28bd517c2188c1a185530dee1c7498d886d10e205944418873160e220441f85a50ae21d8c1b090d49087157491f8bda880b187c99b41e795122f74202919503ca2f841a1891b247e2f6c37781e7252e2f7c30f84f30aa64cec421883f108a21cc43b87a724554cee2a985a521a216a42ca8a0909262f5c1df923501aa4ce63ab846aa52f1bdc1a185530a22052494b85a50b5216542498bd70cee0efc231846b086603545ec84a514114a5e1a18843107e211443988770f4e1c740c1821b1e3d48fe5f086f717ba0794544834316c146568ca8be08ddf13cc3779296a32b07941a18f7e8a231bdc27991950a221b5c5eb923f0e314cde370871ea5c3054497047ab8dee2d82202c1e515122f845ee8bd50c461eac2028bdaa66b034c0af81b88f572f545f08a8903ca1eac86b5333819e008a998c59b07c6150a997c4a517b14cb693b87b0a6570f64217867f080e4ba423a53298336067c0aa927ea3fb16748fe5327875e108a992c59909a616ba991c5990cfe2f6426385aea63b059c5db485d85661aaa3fcc85d0ff14b5e96b8804901f211440752df8dae1ce292bc59924ad201e40184008f57210c41f884510e621dc3d392de8a1b4a0c38f440589e601dc2ac8343263a148c28f818b0f521eac4338845100e21dc202871f075e1b5c286532190ce147c403840681df03bc0798022a5bf15641a180770c464b7a98fc4e30132066429f8428a63b13cc2ac83430c464c6c38e852110ea21dc4338845100e1eac2028183075e0524287531b8ab20d0c03b86232633062c8d4871ca62f1304231522b8e3a1c7c29186d724554c560b281bea627127496d5311a36e062a986c6f70e8a0da4986530f829248da986c2b10ec645f68d98398902345f4408530b8fce0e72984c7490e8e1762983c87310094c168ed8182a6074aa40c552ff8ce64bfa980c51723c94b7e96f818aa5ff19c42ec52fd82da02640cc52fb892a2fca5b3c74516cd4be62cc876f0b6149b6936871ca5ef220c4408762a00b363c80291830a852da6383856d1eb6353c5b490eea39f1d141bd87010ec51f868e787e0a40f481c97ac5190a2e2bda979c70706921cfa978d29517b523e62cc88f8a45b1a0c5d246a78d4e11d4332922ca5df15443a28381240d0cb619692ed8df21c72975c0f717b10a6614c81f11e654ba69598800a5cb1d14972450389de140a973c59d0ace16c2972c76306fe2e92971d2ab07414b8637091cc8f5f0e7c3f387eb110621cc3d78871037e4b7e291871ca5bb187c3118beaa5b70f6420352d9a5661e6296bc87310c54b560708bd8a5a70524968c55f25290c9619282b1073d4b3e035809914120acc08d52cd87122e92965c4af096a128c5eb8bd5259343f45ec52c78d022e923bcc00510721de2962c165030d4b0e1c390d2a583037c5d252bf82e22eda95ec197257706640b8834ea57303a45d252b78a7e066295ad12b0f514a7e38e867f104f4a7c43a47f3908a209a3d0c7f30f414ab60f280a7255a37fa959c88310214ac615882af14294abe0f280a71bf24ab603880751515063637b92ac8307) (ReplayFast.packedGroup 6 0x1eee54480310676029c5448031030205246ee809b0122021c0e78bdb1236247c5f0855f0c37443c2879237269213ee2fd83d0839f2a240e7833b0061073e5ee84fb039e164c54485530b4620ec41f91ef236e48ac0c244fb97c22f742c98a890aa6168c053806b039e20f4315850325622f5c41d92b32286496c6f58b06839f13ec01880a71512246c48f81490302377404380910136443c5ea93490c3500c605380310572073c3dd47bda50614023ddcbe11eee3774121809b1f2e2f5430e8bdf0ede16ca3c7c4330911073e0e78ec51eee01ac053803122922f6c15c8be1225216cc5ea876f17be18747cb823f027600f406a861b97ae0f3c92742b98aca16ba0e7c03122924ca2066c74506f22bda018cbdd26be00c43c78b0717c2246c48f8f771d8a4dcc3de8bda806303349af8be1014e04241028f771bba090c11b823d01363e5c7928f5b17aa186c018861d039e1eec15c5361885e11da066cbdd26be03343c78b0726ea2f6c48d891f1eee3b143decaff02be055c011835102f247f23c7ca890aa605949b08186819b4dd45ed935f1236247c0a48f77019a2c1c0d48aff266a06e40678351004605e40a382f9039103367bb802900d62f7408480a7040a2f149bb859517ae035471d813b019a08c411f878f1e4a1ef47cb537790ce2a229bacbdd26be2f8480293738b262a242a993718b4620f4315932aa6df168c3168504a6bf4d7c5ee52f382e6051a401c80308051ef62f187bd039d496e41d883d256618ac28183af2562496c5eb8bd501aa48cc23292f3026a2f6421680d908ed4d7e54485531eee4db45ed92d126be4d1a9b6ca890aa6164c0a885a323b64a529b5c77910654b1e8e0888b258e1d9a9b4c3f724d14d769ae8714a6af20dc9ab935b075e1b5c289513b97aa44ec5ec536782ca4d429b2cbc510cf219c5d25363a6be062a889c04722254d865448be10ab24d7e8db9358a6bb147c200535b8c3a1c7a9acc83f0b514d5e98388370c3a100428f871ca6ab15642d4533b885e11d2995c6e10a094ca68028bdaa64b185438f531f8a7a1cf298ed2b308e94a560538a8906360d1c94a52fd808a0f42979c3d707b22f6407b92f18866122a977c681070a1d9a958c3af0762496c5ea52af8cfe11d292dc641084949563759228878b2a245eb8595016e20fc8db855322ba029c5448641078a0f1c8b2824906364d1c9685209875e448a8e8c5f1079945762af80a715121bac97892d1030e057c18d832107a22edc31b91598e0e1cf289dc3d921d9448e0a885029bd72a246f58bd502ca401428183af07e648cc5ec90eda5724d12802c151151137ae0358a8902ca04240538205123a24641f785690c824d04214842517b20f5c1d793450a0603940738029029a01f43bb87869b230f8c2104bb1806e00ec287405d80ba150a0bac175004520262268475256620225b4c04522b9220e6c8900490ff05c45b4487d8c5e495243dc56126511dfe2ab877e90e7001c8ac48718ad64c7a435c1a725dd219e2a9920890bf164c8e84859807e444a42bc38121d9213615192b09097166c92d484985462ec232cc1db0cb108361068dea908b0a748914839842644ea0fac1d103e907ce0e881f284a7074c12943b9874a0ee21ddc3a50775141e27785068a0b13bc282450189de14022c0c8450b011dee422877a8f3f21143cf478990d61e22418c87d10611dde43e87768fef21f43fb465390ce194a406c86710191e76433879c8fff21cc3ff483790e621c2417c87f105d202e43f880a8f9321fc3e447df91061f7a3f2c7e510bd20d63f288568ffb1f943fe43e190720f823cac8390f291e2e41c878a8b7321ec2dc477590f61dd23c8c87b0f21194e42c86528b7321242dc4833909a16e2418c84b0b71160641b8580905f20d42c04525905e1492416c8330a491ffe41685248ef720c429243e18ffe0f82002c77b00094ab637b90eb8e8a069c87541f783a207da91ec01905b10bf6368814305fa0b5a91ac55d246948860d4921b82da072286dc6f921b5471e2cc923ca35715b497951998ad64bf28cbc349238d464e0ee9220a31f13cc8d543bd80660ef28bcc1db232545c61a39196a29b07648b84aff8b3a2bfa88dc59d223544660ee914ca213076c88c50f78b3644221e6c3a907990f4e1d483d2a1cf076c873414789f2051a100c1d90401080e0ec820284ab076c12a45b38b3216ca2d7c5990b5d07fe0ec81fe83fb07640fe41fb83b207ea289c4f30a25143e279850e887f0eb421f43cf87520f3a1e8c3a907a1122e2cd848a8b6b16642da43ed87560fb212bc1db04ad09660ed8258891b166c24644898b361222247c59b091d12462cd849085b3077416c42d783ba0b5a169c1dd05a50b560ee82d4a1df05c487741cd8b3a07320e3c59d038d07262ce81c8839716740e54fe18ac64c927d9c1d92331198e0ed86629c2b158c87b486381a6033c402c02323be16c60b581988b5715b430a821f0426086c10e8425085207a429f83e707ca3f847e68fb321de463a0f3c0d5057e04ea053c1e7151207942d585ad141201c493180a70ede37922d6c59909ca1dbc2d945aba37a2f842cc8a8903ca2f7c30f85ab0b622824163807105664ab46ff90750ac6107c2d645b197c207945ef861f0b32247c2d891290b66156c5ea864909b62f6c03b8e1517ae))) (q (q (ReplayFast.packedGroup 6 0x18548ac8bb6a7632f7c5ee939f0b26168c41d91ef107a18ac9d882b795122f7c9cf82b717b94ec654480a7242a45c49d7cbb7275b473c5e253ab80820f429d4c0d906c2072a3a0c0c50e814e0e9c18888a73f124c0188a09097612e45ee939f17a94e9e23a93a5a4461d823bfc61d0efe37e29bdc16501c20614942d1b726f51eee0c292850f754e8e07d911aa74302c406b480389b213345eb8bd907620f644018500a73f158c2d7539da60e101a929c409080e13fc9294b638ad214fc2a0842716c61cf29ccd31126f54de63bc87188fa7052419d81828ef3155c36b8513075e10249bc8402856f4e645f040db822a047406e80db01c60adc3bc87d2a5bf05942ac842f01c206f43d987b5106e46dc40b818708ee052428f9265246d18de320863707a1208e544854d236e208c94a92df0a0903360d380cca68b03849a240a9902e1ed202fc05f015147360a891cca7374c242c853998aa605447cd53978c564e563708500a7270cec0c393918a461c629c7c3af0c2a109a400d1ef10011e963d28182a71b11d49c5c57b0ec14e2605980d6a59b450c8f791e9a3d24b0a963c6f7151200c450480730ab2187425c816509de4b3496380d901c22f6488e83d70a4a44ac20352c981b2038496452c7a58e070a9c3c33b0dc2054418853858ab616d29c1c81708f14e0637b8760a6ff4d048d492eca6fb00dc050534781a24d1a9bdc7b3102a4d12993d3270a0120862a68820a6f31484389818aa6ef157c96886eb029248a40c283af26eb148420153738aa6187420484070a42147c0c284ff0e294d9637b8762a413164c33b8a890aa600c450484a517b210cc23185a5107a18ac904530f8dae4c3a976c32f25d94d7e34180e31d694d560b3832103154c7e1eb83e3263d2d8e36b8b62a68f10dc232534182ce0cbc0c5533987b211da994c6251062214a98fd36117b14bae2bd8476a56300ec1e7528581b2046c1508ba49bf728245d282c3108a37ea5b1c3af0a0100c6018849316c64a145eb91290b662f543b784ab17bd05d60bd8174a50b2d8c0188493151216cc3b791c70aca2f84249852b1fc22f545ef849f17b210cc88e848901b203dc33d8b07174a059437b83890ece222c91fd1c1038548ae2b287710b69448e91a83bf26712d8e0188bdd16c62f5c2548bd50926029c04d923f0c7e125c5ec8a890aa610941d793410aba2f6c5eb85950b4a20f4315912296c700c45ee922b17aa12745ec923f09262d8a915c0a7247e0aec9158be117ba00c4249809b0c7e10941df8bdb0cee1b2c33d90d710761bdc8f787610e8a2f12316c62d0a01496e3aa85908787035491981b90786443a91fcbdd00622f7c96584a317b22e942578bd7086612d45ea80f101ea166c9758b071236247c91983c3077e008c8878bdb09f2435c2c8883b0e8647bc3db522b97ba00c424980a7247e2f7c31e82bb0ed61b3433b8bd70952125c5ea922b17b1493e06a9284a47f12d42518bd517b2026c2b48641268148ae04d856926814576315883d0b4944ee1d88503089a440e40688249f37164c9b84deb95fe048c06780d31bd534b623d92230ec91a9e281862b107a168a018c6a717c22a2419d8030839f165c0e748078e8a160443b41cf8762201c2814031951200c40e784e117aa155c7cd84db17ae13945ef84cf17b244ec0c38165160e2f14291851d02c610bc696934721aa2f6c1b085970e8a4b94881914f8b02222a89dc3d9085e1e8c959922d08e934b60e78a8900621a9c7cd84e117aa2f842678bd907b2155c69681650f762c1c09190ed835206e2696cd2d030e1e8c37b9268a19f20644344f9b829205445ed855b246e3dae3ac91e08d4f46f40e7ca8917ba073c9aa883b23de48ac54481cf17ba154c9aa883f236e1a9c19d818696db0f645b646a795122f740e79355107647bc91581490062246c48f900517b61a9c5838aff03524cd40dc8123019e37ae88d86ed82e6008a353ca8917ba00c40e7935510764acc8a18f6b17ae16549b241cf97ba2f846f58a890062433c41f91b70aa6073c03581270f7606120e7c1cf1512154c48d891f0d4e2f6c0af8157219e20fc8db934706422edc3768b071f3605940c24f9b923e246c0af81571512154c01890cf107e46dc9a38321176e1bb458380a710764acc8a1855f02fe3dac7cd86eb22ba48a27cdc55f099619048b88bd90a16109c1eb90ec9ed7135c262913a8ddb2bfc0bc923e8d4f2a242a98031014e164c9b685a3107620f441f8841256647bc31591b710ca141428186d7075e3dac5ea83b117ae131426e80d517b22f7c1ec86ed030a0ff45d286830d4d219e297911a8ddb058c2918165160e435433f83610ecd073e01880a71236247c0e78087012204b494241cf90ce073c5448553014e164c2d1883d0c56141428186d7075e3dac5ea83b117ae1bb49a44f6b8ad219041e2d31f084d073e5448553014e4db41a3929517b62edc3d181672286073c1e24deb97c205248028867a5a22f6a1e2c55f0a1e00c49a481b9025e0f123ddc16302ca446c58346ed83522f144338b06839f068c0d48bc5160e0de40df4031839e00c454491bd0dd9073e5448031039e1bb619d8be0839f1eec76281cf17b600c4544891b02be0c845db87071bd61bb48b28f2505b6453c7b54deb8abe0c6c7cd92290e7a0ba42f891651e49) (ReplayFast.packedGroup 6 0x10941f1911517b2125c7088ff1043642fa3d6c63b0852109429e9115252d16ae5ed85470b2614345eb80310ad606640b68b070b56138c2028a088a1b07945ed80311236247c33b84d50f5a052441586150c762f8437083390a1a1412415c153084a21cc1e08b6901a2477a3d6c4d50b5715ac0cc853f085218ec95e44058962151c2c985a310764acc8a1840509922f6421780e108ee14840de81a71789101625885470b26168c41d92b30b5620f4018856b084610141d7939717c11016018856b0b26151c31d84050852168c1f1932e8b570f8c96a931e880b20f431580310ad618ec3d6842906920f5c5db816910550f0e5ef80310ad62f745ed85930a8e0f0c50484bb0b562f842d18803107620fc8a18837178a21fc0cc819b013a0c6c20281e490ff00c40b8816d176e2c1c32bc379034e434a2d5cbdd17be0f0c50484bb0062246c48f86570b56025404e808d221e079416382b310fe2c1c2ce816d038e220c27580f923be035c0dc48839236247c88780311b1e2d6c0c991df20ae454405e8fcd0b220ba43a9906c90ff2f7c1e18a09097600c44418d5110fe2eda2d5cbdd0cae2f7c1e18a09097600c42b5891b123e43bc5db8883160e06a40b681c7221a06641a5815922a216ac27580f901f6477a441cbdf0976164c2a385a310474b3441d465797be0f0c50484bb006215ac48d891f10462c1c2ce81a902da071c4418057012a02740f282c705663bc420a8411200a064c8ef80d1086e11a43ad875d0eaa195a802d1970372034401184f9028e150c38182d49de300c448d891f1b1e2d6c8ef80d1086e37ee92d846696b700c48cb8ef1176e2f148a882cb1f9a413417682d50dca41b2441c0310786208c583816d0352071c06c8bdf141212ec2b5910d03320d2c0a4815903ca454415985ab097e2f6491685930a8e168c41d883d10824acc315886508f6140c35583d7271d16ae5ef8a09006244341a581e505660b1c877856b123637ec7e685ab041241ac393888290472f7c50484bb0b26151c2d1883b108e450c95987a1104520160b7880495130ebc9ca482397be282425d803125922a245b18bd9097e208c5ad4b638cfe11ec23c852116bb15f40de4b5b94122f7c018856b16b610a432081e5058e0acc8374b5b9bf628245ef80310ad62a2421184290c821ccc0f282c703d20acc82b82191f992a261eb83e317b219fc23d4823813a4b3c0f247ad96c644421e1cbdf006215ac2c9854701320f0c3d68be10b4620ec3ea8803033246640b18171178a2c1c5db837921bd200e2a381491f351f4e0b6927a8f5b00c404c90ef176e2f7c1e185930a8e168c3bfc83b23de4eb2288c2bf02650f0e018891b123e128c96584af17b22f5c07a80f123be0f0a15bc3af0dae48a2053d22d08f500c60188a0915121dfc15b80a7237a498c3b78be117aa47842d980730ab6124c26c8bdb17ae165c3708802814f2f740188a090f5a029c2ae8bd5096e2a24039882317c21dfc2d4883f236e1f4c0188a0915122f743d680a70aba2f5425b877f10462f8403985a9107e46dc98388370dee1de419d8718814f208c5f087ad15122f743bf82b7014e14440d181a9160e2d745e240a7806228240538493096e12c42528bd517ae2f6431f83bf1b211446544882317c21eb419d803114122f743bf851117aa01cc37b85a9267a20fc0a48837260e46dc9bc484389e6164428781b9008211749c445119512208c5f087ad06762f743bf86f70a2216a40a4883b107e47bc8db818702c6059458381c9178a0d8494448238f5a2a243bf82b7014e1dac31e92d10dd6157c39c873702922f1418d8347252a1bcc5db87a302ce0dec16592388f5b2f745ed803114121dfc15b87ad092612c49048bd68f5b40142c9877f0b4620f441f862b0a0a1eb4400c6e117c11eb63bf82b7014e1dac31e88228eff2a242a9855917ba46f45f042b797be0adc40091bd17c21bdc544877f034606a45838bc502ca2d6a3bfd1490ab62a248de8be10676210c5eb86f723c24e7c0188a091bf205243d68bd500e61dfa3d6c03114122a24263932317b210bc3d68b07258e061c3d192b323de11e49d48766a58f058c29081c908ea0d84929c81711121d9a3d6c16501c21eb40c34df98eb248da421d1bd17c24e7c0188a0915123f842608bd517b201cc30e83d91bf244b4203480197b62f7c15b91bd17c2210c5ea861d151200c45048073273e20045eb815123a520065ef82b7100206a458391bd17c2210c9638bd490032f7c15b939f10862f545448031141201cc8de8be10c3a40148e98bd7100214bc9638b0703920d845d288450319474e1d8859723a6140a400ca89237a2f844218bd50c3a00c450480730dee16bc9cf84c117b20f645e2840710024b92421d1bd17c23f84421521581c2215a421c6f717ae165c54490050dc20cec3ddcb6f0a090ade5ee82b717be1eec5f0939f0b5220ec8f786f710851eee0188a0915124e7c96886eb02921eec5ea807326b24c1c8db93768f772a24053923522e22f5c5db859502ce0c8491285a2856f2f6c15b8a890062282490a856917aa01cc5ee8bdf273e164c2d188470f4220fc8db90050f7548565ee803114122a245ef939f0b26168c41f91b7260e20dc41e862b27622f54039937317c248549b6900524a54ece1c09314a4a714140c2925302ce)) (q (ReplayFast.packedGroup 6 0x44ba6dec0a7006215840ad92d1257a2ec491b850f09e62f7448d891f254e0264046841517ae282488784b11bf206e46de87532711445643b90d3a44e169285fcd6b0a85186e0ad8561010a186a339c6770ce60f42401c6eb100541be41b8718a0db0c8c38c50058062029c0ad9004a0d701ac0cf4e1180620c6c1a28e110e31415e0b8819ea09b0f8c24450058062029c5ef856117ba4b44287923717c20ebc36b8551200a2f5425a861d1c024d62805c16f033140165ee8bdf014e4b445f085510062158491b86d7254e2f5c25785950b4620fc41b840503ca027480287190df22edc1a2817122214016018831b06464afc88844058c3e10127e6c57b08a1380641b930726b91eb6045816f0f592e9604c8196923b05642b688030696036c37485410a6614e4382819f23864c2404591df221e46b248cc041079d21fe2b6834b01b6216e2a0819a908b163423348038ada0d2c1da477f808217ec1e946dd81c2070218fc3d92675036e2b6863d06961cfa053c0a7063e2f545ee8bdb0b26151c01880db02921dfc5f086a717ae200c282862b107a168c24984b7093a282436e8bd890071b845ed46a78b26151c25483b10d4d200607a80228eff05245ea8bdb0b26151c3bf86d70dd21414315883d0b4612742548bd917ae19dc32687a7808a0f4a3bfc0310ada1dac94c891b123e054c0ac83b5178a0d2c0c9834903ca45445db82d3059638047ee820903fa402a36ec43302b2035491984670cea0f4a337d15d0a090f6e06a923308660ede1e985f708cd0ed63b587a681b70c7c5ea8bdd17b6164c2a380db17ae12a41d885a3107a18ac280880117b60c7c5ea80db17ae2f742c985470952168c41d91ef0cdd036e053831f17aa2f7433b80db092612dc24e8a0917b210cc06a846681b7029c33b869d063e2f545ee8bdb0b26151c01885a3107620f441f91ef0c5620dc98386dd0a0214141d783b70c9a2f641ec866f17c20ed40cb806b07b6101c31181e50126022c5048bd90a8e164c2d188470f42247448d8919123e443c0dc80c5029e036a36ecbdd17b6151c2c985a3107647bc33788008d331c4c7bd466f8062465c9d743db863e2f545ee8bdb0a8e00c404b81e50c460f6a326c4c30d310ed6018831b0e3e1c6431186f903ca0d145db40a7863e2f545ee8bdb17be12d40538be110062f745ed831f17aa2f7c0538be1076a164c243883f260e20dc30e84b50a8e00c40cb806b080e147c370871487b700c448d891f00d6023c0428409221e0ec49a48bd6876b164c243883f106e151c18d86e126b5045e04b8196814f2f7418f8bd517be2f6c3bf8fcd1412151c5ef8593090e20f431581490a060ec45eb8505076a0ebc4208865108e1e8441f9307006215b425a891d1236246448f86dd014e2c1c0b6911b01b22e9442283db03ca0d2c0cf806b01161a0408b91df0d52031421b866508d10f6e3108075080e1ab435583db0c9a216c33740a78062151c5ef8593090e20f431581490a060ec45eb85050dae0ebc4208865108e1e8441f9307107647bc95991430ada12d448d891f014e2f64219887f03ca0d2c8f48bb702e243bc383808b0e7a477c11780d1062a46842344fcd829200c448d891f1f9a2c1c7f8c16d23fa2bfc8ef4fcd97b6151c2c98487107a18ac28183b117ae0ebc41d92b3096a48cc5ec83d9245a4ae423d477f8062465c5db8bdf17b6164c3bf84869de301ac18d81969d6311ec08686aa9c231be45db487f80ea21fa5b4c3b1216121fe31082b30812101c08d86ab07620f5c1ec80d90cf62f5c5ec843309211eb62b6834b0339029e96083d9014d0f9631f84e3057610941248045078717fc8bb431f87862f745ed85930a8e00c448d891f07ca01ac04a8099013a0234504831f17c221fc0a491df0dc21414315883d0f5a2a2633b84d501a2456a43fcbe11236247c8878031037221fc06b80b11b1e2f142c9886b160d21fe48d891f221e06e45f080310ad60344011816b028e066c1a782f9244221fa18fc91b123e00c404a808d221e02740f280990c761dac544818f0326477c18f873923e6167488d86e90a661c1405e939a951318ec018876b23562edc48f891b221e06e45e282cb1512035c00c80b105a62da46c7c16d22352da65db8bc506f60e3c7b44a898c761dac33b84d50d9b0af4366487f960e282433b84d5259221fc2528bd921fa10cc23380d101f921fe2c985470b4620f4423862b0f4204540628a8908d50c7e5838a090062246c48f863b0ed646ac39c91f3176e1b9437485330a721c1418f93090b2217641c38439087a2f6407f80e1071e3ac23d6cbd70962168a202c3390e3d0f965ed85930a8e00c41f2863f080a05243d6849316d215ac1a5876b23e620ae2a0819e8f5b247c48d803107ca18fc5ed840510562f5c2b587ad08522f841f18bd9092e200a415c67709aa20aa202c0310ad60664438853f02da28242148b0709aa10145eb45ab902e2102286c16d033d0f960188bdb0b26151c0f2850d0b5605240ac915110fe124c1f28b69a6e22f821f2c493006205242b585930a8e246c48f863b07ca109c1d786a696b7148423b43e582b214f4298853707ce0f9494b91df221e1ba48e19309235921fe0a480310ad62f6c2c985470f5a2f8419c86e10a0a18ac437932510fd220e24b933a90ff2f5c018856b0852) (q (ReplayFast.packedGroup 6 0x37a67d78de89e77377c79d82091e4d44e60f292dd2272302aa13c037014950964e0861d13354dbe2a3936ea8471e8442352e58a8e4b92a10c4c10b690a3e126828ea83f3f0c7fc82611fa542ae72a8ff904da3f4a840cfd51cae09b47fd50239f56099c7a85015a076419c12e826104be3fbc85593fb1d19197e32f82569fb709947644faf84263eba147c28f1f6d3ee611991509cbf397c7dc826504c639ea7dccfd904ce392a72fd0231f7209bc72f4eff9dfe3f6c827825d1fb13f6e13082651f8d3bfe811901504d63ee277dc5f903c53b5677d8eff1fb60bac76a4eff85d20b9c77f4efba1023bec1768fd6a83b17e48b6541b8ab64782a0cc5510b49505e23c856f0b454d6631f9358a82b16542d1541381f603e401154118aa612dc03985a923b64d02a07c8550c4d091e0ec81d7048d503602180470a1d4e1e2e485cf0d294c3e0b486f90aa20e1c9c3882390461692953c837236e4c3a188c55d246a4a9c36b814906214ad63da8817281a1eca204c5590c3a01cc0c592b50811503607083d90ffe15d423b540b8ab2061a832c68120c94c3e2ac930f21b550262bd8474a80f20dc47b530fa61e061aa02c889102e4aba188c6f90621500e271863f0851500638c926b0ec105de29f817709164ffe21d8022a7c315749535101807a0104287442b8d120f6421791010ed103be9f080ef27c207340e5817708554ff686a93e1035214bc0bb81cb0372143c0588041004502460d681ab0122021c01153fb807e4eda9fcc0b102014fde04d9280a6970ab47af528189ae4a0209cc0f7026e04e4069934aa7eb026c09c53f389464c7a9f8c745263d4fbe09c813308be138c48c53ed8a5e14fc21353eb8136135c21253e987d603d424553e784d63ef29e3c09b278d1f768e787dd26e5482e90580b6a7cb4cb41ae533381a64cca9f1c4e302754bce0d792f28fb70de40b4871b034e1f6c8e081c4a7c305cc86a53df8c4e01f49eec78b10a94f6e24b93d9885e11e29e5c71b2796195a9ebc67f0ecd1bb60bb86eca7ab01cc0c152af895610bc1ec92ae8faf0b2c1bc87d70e354f4e26785b2a7a3152c2aa8ad297bb2f7438e53cf906e1c729e6c4db0b652dbe5b78500a79747043ed44538b2e0ec422943f18dc20fc29bdc3d926f54f26126903aa78f18fc2718424a67f001c99f53c5808630362fe9164962f4f1458b838906fe2c8258bcb17070230329e2c38506f60e1c58c53c38c3a06329e0c0090032058291dc38124751c6e0b4937287e313bc1f8881f105218ac934878310de06241fb871aa43f059490f43f38ece49ac38e43f189de141c1f981890f461e0c934887907e10fce1f983fd24d221b438d537b80e64dea9dfc5710b494ef63b391f10b4510762cb8504881f107420785428c1318243038542a5074a0c28253b58dc24ed29ddc67701ad4ee6380931fa63e168a9dbc5f922c94ed62c987baa767489486653b182ce061a9d7c14102c14eb62a593a98dc2165c3dd539f8762140a9cdc7192372168a9cac559106e46dc38e8523030d4e3e0048258a71b13342d953878ae615c457b47dd8fba2232188c16706214de626c85b2a6e70dec86f53718ac647829b6c3fd1f294d661f184c908514cf625d85a6a65f02741a2817122194c961e3815f231d4c8e33b864ca63f4bdc41d52e5a41647a296ac07103054b3e33b8462a59715a431d8420a593182c10152c78012028289dc54922754b063408766a57f07948b88bc6a5730e245d6529587122a0a944c33b16c149ee3a2837f0ec548e616e835ca45b0544190818687e30fc438d520fa44e435a904c0750235481e1d78464a2bb0e248ae51e98b26168a8dfc6150d5546861bf920ea2bb037c0e1515b86fa0702802c6f7270d3dae44391e897c3069c1c08745240d2f7e01f916497b71bdc38c483390661fec1dc4b5d81c22d7423c4bd98c821cfa08ac0e102292f5e07081bc97ab069c9d94bc5978a2a442a98c00978b15342a38a92923741a427f8ef8814f18f439c40318062246c0ad80a6836306c407c81c6976f18742aa86f7085e0f6433f8475102a205c6de88890aee1d82583c0d9038d247e1f68542814f00c4053891b0ace48dc2b38f6a923700c4053856723c22f6c05390050ede2f7c05391bd17c200c42b386f70a962f5c2cb891b02921b84282862b10de1c5438c84050c3a0c6c19181e517aa2edc04e90569237029c8de8be10062159c37b854b0b5e2f5c48d891f178a1b845ec8b0702da1f4c0d4915b22352f663a2859709de029c0d383810ec62214315882f0a0210bc1d88bd9098e2f52066c1690199456e0cc81b9006a4e82881c0e12671114e280910308a544be2cb910b22061402835c50125061c52802cbdb09de00c405385671fc216bc5ea849309b213042a48bdf17b20f648de8be10c3a1bdc33f8dbd1c232054443938c9b7b20dc98387ff0e3a101c0b1831b20d52f763bd887696b71c043ff888694132d6c0de48038bf60f3230dc43708d1029e48f891b0062029c802861b10062f842b0815b246e2f143738a0914ee2edc16a8323237d282605380310ac2056c91b86d7178a2f7448f891b200a186c4018be10aa20d147088bb710da47bc8e7461b8062029c2b08bdd1236247c0f2815b25a2143c91b8be1257a0ebc36b8551067201ac5d88dbd17aa186c3118a09096e) (ReplayFast.packedGroup 6 0x10bc1ec94c6a9e309642de9164a9df0eac27a8542a8cf164427993c0a34b19ac35445b18b86172c321824682ab15840aa85b08f7b152c3de45eda34a17b4a3354ed98e24ea465254eb842e158427d840c900b14bc40254e9a96a3292a0fc5270a6a066280fd41f203e09ac12e9042a03f41dc132901ea9cf05ac0a3485b8a5a216a95dc56b01324aec5d254e58b1e06e2713d41d22da17f43af40c3835a10ec0614e218dee2dba70fce271c3e09ac71054e383ba076418a54e18a6613dc16c8314a56f14ac95b54dfa1423c2427f90969b8302646e094a0a9bb10a421185f122ed532e2b094caa9b715ac0cc819b013a0d3a923c54b248d53662b5821702b610540cc53a9a96a1d141659327910a49dc1ae531da5f213a42d7529f89de165c41740838cfe020c3558515263a2182041c6f7253d02062a586e127521c640a4886f033218ac29f93268003020400080828e2f1c5c28b871ea3a712ac30e91d2a9af47bca5a54d58dee534e33f876729a3488c9ec48278b2e152ca684405904e10125eec7d70aee2f72a68c61d07621ef63de871ea4e31be4938871aa99f085c2068de709f553360b88097068a067a46fc8df11c2008a046c16f011a0662a65c21702b610342fd81b922020f425b7c5550b2e0ec43708b6ea9931d6420654c78dee1d1433f93a6a98b0aac1cc54c38ac6131c2d754c18ab205449d454bf86d20dbc51154bd8cfe126435453f589c64fd28b5c6cf22d607d2a5dc2a9073152e68f79269296f15dc9b25463899e16bc295852f091616340e3545f8b2e4e7a3ebc1a70fad4dfe2ac937ea3a715248e941cf8a92073a9adc54f26b549661b89258a89f0e24a2f536fa8c6513a673ccd919cd33762518cdca5df1c0497753418b264dba976c55925d90f862ac9340874f0e9c1f0435b8bf60d6a7dcc0391f714f462ac93d0817702ec12a450f8ab6143a377c55d0ddd52d63a2836926c9527e33f94090ec94ffe1ae87e324ee4704442949e891f123c24683eb27fd4616279918488eb12741ec8474901310bc4044faf8e8a3ebaa59d4b312820ddc4aa54b386ca0d8c49e54b18aa615344db4dc18b921704323820f0c89368e6d18d7f05c63702a57c55f24514c5e1d483ad262d52b62ad9228a9470eb42e783ab0b92133ca5154ab87520eac2e485c10ac61384210842301361912a54c4d72915529e1d483ad01aa11a27cdc5511f35529637b93f0a9471a4c2444f0789ae119276dced51e0e0b6c76d54258d2612427dac23303d537f64e089610fba25d26f8d425137d08562c9931e841f138ca45420d841e37f41068fb5042a37c2a50c3a9075615ac213549f834e52761c091caa937148c0df549989ba4b3aa4bd495205e09ac80b549584ba099482d46dd87021b72a49c4c3259d524624992cb259e523ea4784970952265aa47c9a1093a2652967c3a9075a4b3a10bc561042d52361d684f503521642a45c3a9075602642b58422a9130ea41d6867708d1401e7378e8504c239826fec20f1bfa3f3c1049006a5970ea41d592caa8e308d4a3852e5834e4b92a43c55f0a1d52162b684f507561c1c0b88542a5cb4b940df54839d7e0b8c75b526fa4de1c6aa40c9810762261a96bc34128151ab624f92db25ae1ab2a3fc6f725113646078843b0915142e2648d9086b7142c1e9435986b615fc1ac4baba8fe2eac06f8a0ea8ff03a40708a02a48b15c42bf924487ab01042fb83d4a8eb095412b800928e951f61e984649073074441c547b82560af2a3cc39f23661d9aa3bc1db04b2173c01154758b7a07aa6a8cd511a8951ce05a82549aa3354412e8d4ca8e317cc01f81eaa8df4a8c86b4d219a4235ea6dbc05b0269348629b85390a7614a46db8d20a8db182c0fe49099216242493f546b834e4c52a34c5f3047600e40f554678b8a19e26dbc26f1b6d519630582009a57038469554638b3a51741c4837f165121ae2c9886aa633059498c54618c1e07f20fdc06103f551761b9945ca8bf0dd41c38c0ea8bb16741b483751631516e01b80a2a8b3016c0ff54578c1607faa2ac04b00f9033638080cca8a70dd41b78369164151462c98be0a89f167460b8381163551361c88312a897013c0fb544980b6008aa23c0b101fd1ad635a8696a887169c2d4856f2885511641d91e8a887145423b51e98a8e47a2a20c449171950fe0fa943d8c4e50ee41a87c4a873183c8a6543780c2041aa1ac56723c145562b6873e85e70dfc1c48b0485e30bcc29182f0819700bc1dc9155019550ce2b391c6a8631a243b24cf987b2127423b4ce799ce337c24e8cf8a85f0b9c16e8fc6a85b50b417382dd1fb150b67f282e120fd33662578cd899bb126424f8cdc99b3128c25a8cd899cf125c2548ce6a8573b3c79782e71efd49562af9254a8530ec425590b08d1f1a3c1f484888ceb10cc26186750792118a20dc41b0be200ec1e943c58ad20f1208ac49b0229114e2a48452827f153c24e85a2817304fc05c8022a803153c2d452dd958248d456151a18e8a46827d7c4a30cfe37b43b085170a3e168c2d584749bdb22244458817244e11d428a85a29bd319fc957870124a5379e2b0808f02ba06625c8c15b0ac2143c91b85fb266a06e49a480cf07a202644028198843b187c30e8b9084371bdca00421782b6143a107c21b042e083c10e8de6843737a410d820b1bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x56a61c48a9aab4f0d447bf55a58ab648daad1c51f267546261d59188ab430aac1d0411d895a0472acfc3f70ffd56763cc811aa5bf12cc96f555b819200c296fc0e125bd5306aad8c2489f7156c88084faa74b21b447b4409a9fe10229ccc6f72a0149d62cb927488130cec20452df8cfe4f6440d88170f7222240de857f27011026a3585590dee5304640855b264228b49cc8c850966102463f867f25be03849ec857f274910260b285590ab64c849cc8c85145a12cc20494c318f54e6651692630ede31ec9c284ad099a4e62990c6f7225216b463d85af190a133c47b8c7f23a321b495992ae8e3f08fc1aa42b7906e4c1c38f82b70801114625980c90cd6114287dc0d90cf643ea7c6d145023121a67c691d11f2d1ea643493210f5146a63418c24881310248d483af0dae52b28d4c55900e618740c591a90e2d4e660b28a2d18f631fc03980e107b24e62acdc389182d56662679148ab2f1be41948718ab2b10bc94f5593ab260a7c1558baeab2730e41488c0696e3564c61c82b116e1564e14b829f173556465b8829103c901a60348022ab1f0cd4a87550b86ea1bdc4368879228647bc3f8876726ca0e7c13d9518a9f3450c8f794f8a29f1be42ac87e70fd61f5441b91b705ea436c172818681eb03d455d94ff19050fae3a2914f296903d607a958e83f31264074950a81eb56245b3406982ea07e404380f507d601a2ac7d46b1591563604d8428ab170dc41b38c1caac305d4ab05589866a0cec56455878b92174c38694ee8c8717042e4864288770eb421d91dea84b17241d585cf075a50924afc9732796257aac2d3ad1949559e370956702d231c2ac1c54b0f7556062bd844eaaff0c5c187870905b14f8e04c93e294fb29f403a89d8a0d71874835557d949a4f0c50e557b949a28d4abcc61d2ad50f0e02383c2aaef187cab555758762093481e557387622ae2ab8d397102555be0398de4aadb329c67686232ad71bdc3a2838124d955a641b8f6b1891107e20f8648aacf1b8465287dd18e155960a082d88ba3170c2e8867889f7156c91b84fb0a1d558e33582ad019239caab0c3e72309557e3318590aabb157491455378eae5524a9b555b85420632aacc61f171d49ae93588f6aaaf17fc0f1555581c211daaa9d54f1ef555462a5855915d9553e76481811bc155362fd804122ed2f5e0b28bd6aa9750b47828ed905b63bf2294c5290b2155262fa85f70a25551e0ba910f019e06e2aa2c54b0aaa33aaaa1c42f092e1a246f68766aa831c242ec553d892e5052400c0f110010626443806b236e0622a9dc5fd03d554e61c08389183954c68ab95309ed71ecc7b55537a2ae0f44289546b8dee544aa08cc8f0c462df2a07c59b07c646129fec33b29811ef6311859707621ef29d9c3a7281d4b862ca85a4a4cb15442ca93b2a3330e0494547118636499220ec41d0e22263466a898f233205240ad8ff119a254dc52351998b2a488497084a9096232e48cc8a46a1bf3fc48cc4711883a263466a898f159616542a88711197212a42d1883b0faa51ac62c81672822291c9fe81490d4e33440af90df01dd4ff620e8acb19aa1c4465c946b18b215442ca84a90b46059c37c883b0faa263c4c694f319a24ff486fc36121be3212a35ccb90b2a12a40bc90d525c351ac642471199aa15442ca8acb0b4a20ec41f91ef25c20cec0a493951c021c44642927b18514b8619d85510b2a1694970883f19a220dc8ab94a58dae2f6aa35c55106c252929d9c6e10c594d160b393b2a28303dc88d4e018aa2169441f8837236e4e4a20eccd5167e51aca9c841d1c021b5ca9d8cd528d62cfca9c841d0dc238062a88595197212a42d1883f02e211043168cd11c02085a20ed46b19aa2cfca9c81710aa21654387856b083a13cc0ad840d2a7e1b5c523953d0962169441d883f22864acc41b87190de6148c28f9331268a332a20eccd10dc251ac66a8b3f2a7205c42a885950e1e169441d883d107e450c3158837083a0524a9e87190a464504a9fd32f257545065238c85034e45040de553d8ad60c6c19c819d013a2e2aa9dd26719a154e662c85510b2a169441d91430cae3212700c56102b653ac1d78bb11c0206743118345171551ae66a8acb2a3e20ec8a18b3f15963214a35837d185154de2588f9aa0db1be48365535876242ca316c4a9076218b42d1553386764b82a98d1630a2548e620e9239248d54be2589414a4e30c8c938552d98e64f2c6534c6398c64f2c6484a4f8952293aa95c71916a61b5c933552981be0702a93c6f906462d82a92c42d0915548e126835eaa4349143b1551f8b2a479aa8ec38127e1476e8ed91e6aa371b8493a55198afe0702a8bc15b29d62ec40cc5515853e0aac541551382ca43aaa88c61d1b79209e3708826a5c3530429192e0aa1f0a7c37b950d8d020dcca3c550b8d064f62a84c37525ee14648985507909a0aa40f25505885e03840de80a908ed540e15882ab03c953fe1ba94ff29f7450c8f794faaa030dd4240857f23c93f362b88fcca9ff0d048ee52e18b2e4b82a7ec15702be008a97bc6f706ea0e7c5b287e70afe4bdaa7dc37529f34d942bf93148cd319a43338830a9ef0da48be94b4a9eb450c8f781c10afe4d9298cc55906821c72434c5592631203e4078868a9e72dbc83583230c3a3162835c5550b2e0ec4370906aa98f) (ReplayFast.packedGroup 6 0x1b842a5837520de103464854e9a65e1b842a586f706ea41bcad882af16fd532e07a80810ede50d29aec323144949d662c8cb90df253ca888c59707621874888506b864631623decb8b19961ef42638cb8901b0db4194880c936b152c2cb8500901b1be42a592590e31020607a935d0dae499cab389b5066a0202206c4ad0dee165c1d88501103e2094406914323de53d4895810b0ec6100c2bf8521037d02064da80f501021b5c93394c481031bdca9c840d010226d407a844120de4d3c64782af0aaa2df438c906b10de32943159274901b207c41291ef101a56043b1440d881a0cd44da440d81ea15ac9ae86d7081a26d4a62c6e116ce32929aec9b501020cd4ada906f18394d3e37b92f70a3256c298ec70b269d4a3619a95c0880b187c1598404a4730c8c37b9247106e3daa4dac0f5251a15ac91c8c832a7226d291cc6d70dc2103466749b58e8a4d944438837110a18ac93b86f7034e4a3407a89b5199e152c91c49b58e8a4d9444387d90e36315c41b86f702b626d45c483390e321464875528d996e155407a8441190654e43a2871526ca188c4428887171218ac3ec871b18ae41aca8d8ccea0d715840ad94eb176241aa92cc8790fe20e6a2fbc5f7079944462aa935ca0d705c41a2819c9c43056c95d4dfd8ad6056c992808d0937085c1d4849a99d71f5492c4b97819e041a571c3e30996537254fd4b507cb46cca62408181020f9443149b582e202741a2911092bf0a8c4fe4863866a2d9c51b43e5866a03d422083e5153e1bdc1ba89b510c605249d68d0f066a4eb4ac294e9034e2234a7687f1265e0e641588b9690c71c3c3b980990ad606ec04692bb2a7e2e940cc895f071e058c0b58f0b1bfa0b4c431908903720b848878fef0472011c9f649b5813215ac19a84410e1e083c2718aa1029205649d694dd136a0f9c43193e3051a45f4a744aa1a57618fc4384a9f888203d41f283350dee2a7c675924710da47bca5a8c8e953f03d422083e50dee551419a8b6f153e31c40b487dd19492a7e0b8837503763294a7481a70e8a1c54442862324ee2e5c1ae8345299a0b24296944c90d30d1408b43e583761c3c10b856102b60ea4a9c83e5264a0234a9f895f0937443c5c843e58ac21034373815b042e5324a8b94cb22c605c489f83ea8103291407a8869199e1bdc040841d20d632dc1f28149275a0c6c191849b250d0f96387953f19064f2c62b4081999e165c37b8441153e32dc2b5809909c6020418d8339174a0f945c44a9f8dc2165c2a586f70762140440f91ef184e49ec6414869931626242b0815b172206ac0d68c8324fe1d143eb8199093705c462b43eb871e422478582e11fdd03d607a849b07d519ce946828a893719cc24d8409066a21a45508e2124c61bdc1ba8a9f056a56e41cf8ae30fd6440e41b9246953f1bdc5738a9f15d9388619a8ad115a61bdc1ba8a9f81c2491ca7a886c90d32a7c5508e2122060cd455c86f706ea21a492cc86d248d440e19a8ad315ae1bdc1ba9247056a2bea710d26315652a8654f83351c422ae254fc1a7102249643708aa090230cd483746738812126c40891d10ce60cd455986f706ea56d488195b9153d440e19a95b524c62a92408c409093619cc8e88857066a2acc1ba88690fce44941cf46738936102498e84090936556c8e883ef066a1bdc1ba91030ce61b5c4088ab68ce71dbc2ad94ad246e1d7c0af8672a2071d0c9b28ab71112205c88152158dee4852aadc857263b4c7415a861d066a542298ec3352b6a2a9242bc76f099a4e1224dc4090dee215c56280e109364c74563955b0b2e152c1d8957122054c762048857158a126c07086f7263a556e5609263159656a4a69531d8ab6215c084844107de4c7287dc6f720d5215e204885729862b0242bc40910ae2b2c2aa861d1d272ac438ac6f7034e0e043a2956b26ca22144439277106e1c5416f835c90af1104931876f099a2b049c284ad158e0ec485989192ab63a4a1f5c0f52b7e102442b90fb13ae1bdc1ba83eb13a6498c4ee849929a603a44e551d1866a2d9a1f5c3750dee275c1f589dd0cfe494c95743eb93ae10bc8e889d909de165c4e781a707d547463b7941aa1f744a420490fb23a22b4437b8375093219fc3b38889102e4cec29092ad1565474620490fb066a4742a92c2ab2349474630e85550dee55ac47b91d1156d43ee2d690fb15cd546e2cb951aa1f716b48948ad7157a0dd437b84950e8a10ac55248698dee47bca7a90fb0ecd215e204886910ae277419a950f13954e5e3f890e290af21a4204876f099a4e142da89d90a5613bc2cb89cf0dee069c42b83eb01b25492434c409272e133cacc912910d20cd4abc486988822acc55c861d095621a2ae0c6f7275955e61b38409272e44a4abc94b5111a1fc4a628a8aaaf344a4acc93d12af14e5e2d68abd0b5a44a456b959915da0ec42cb93d1296a4e5c44255bf81ea102422089d1225216b45608acb0c3a12acadf8ac52b32133c4348ac6ab7f16b45659129158256f625594c7156156ee2b184c70b6956e625995b781c2534a837c6f7296a43ac443851920dd56d61ba829d01be0e7ca7a87e69023155488188110e314d7628088250c5644ac437935cab67187c38b55b195f61c62ad7c2b50741442e24d910aab5b0a7408c55ab906e4e42434c3b110d1440e256842f2205)) (q (ReplayFast.packedGroup 6 0x53fc56a5567a7360cd45b38ab2aac30dc460c555b87b21254201555982e2545aaa2c3d901d2433aa96d33f020d433e34190cea23b036488e4243848608fc09d551b8102330aa83c53d0a5a18fcac654f38866041aa74d4e9182d53b61c48c20a9d31bdc1c49520a8fb18743118b8aa40f481c25a849d1941481e64584a31921480606a9349032e48042c6808f0b8651f2900d20126911fce04b94e88a03489c3f985a30a02124c903539986724e62a74c2bb027522062c68881221d536e332900704ce09b480b54d98b1a443c1e58464a1e7059487981bc87cf0f9c08354cb92ca259c63e8b7701223212964c165255a31f2144c057004507be3d887b524ee1f341ac8289059207bc18a43b7a77e4d92124c3b708c909160cf8249048a05bc96454c189b645227c6cf8d038144d689a8254a89f06ec1c853eb853a046a048c4dd01214f3e1e48512a79710cc2628466a73f12d49ab51018fe20e724ffc4d90b5d213642695072a0627fa36ec1a70db92ec6154839c8123035415d9349012204ea1e3d2a9074101261e38bb12202503402451f5a3ea06fa18fc495063d449689289cb053e27729cdc55106ea1bdc0b294fb248a490641d924115ed4e663118716a69b0efc10b500b8b1a4d320d5cb910ac2056c10b81ad03560f2c011927f20154e461df855d231202242114afb95f61c5a93ac3bf27c24d1c93a5361877e4faa9aed35d19be188c5ca535d8c3e18745c65321868246d296fc29f07394b0e26085aea54308dc8b95275a64a5584a7e52398aa24e6a8e9c6e11021433e35590cf08f533b611f864899c74a8443c4c9f87421fc441449d793ae129c25c8ad093af274c24f89d698db14649c84c5f82924b12622c523279d209e28c95aa856f18742aa8837056e147c47b47bd86ce438a162c33f055e0e7a07ac49726c1020607a80810ace50d4a6482c489c3187438a4405867256ca162c2c5080a03d404085670b5e124c97c8cd10f7a13842678cb5176e331a3dec2c5080a03d404086f70ace4be466885af0926290c3de95b9198e131c65a861d29811ef61c48c24858b101407a80810ace16bc249943529960b1441394c90f7a133ca968c452796474c6464c4598be2edc63647bd81ea02042b39435080a0cd441394c929961ef2413c0f50102159ca1a94c901ea0204a6191290ace16bc20282c5066a532c24986f7104e31140b493cb193e4b7c51a4c4598da289c1ba95b6904f31cc0b49398881b085ca75815b0076065a162c33501ea0204220856702e21034a8b94cb080a0b14a6687bd8f7a209c2aa861d19da55ea413cb6719190b1607a80810882159c0b8840d2a2e532c20285af092650d4387864b188a209c16284cf19c61554ab591d3976e327a671c82719c62e3c21782b1010533b615a9508858b209c1628ced13f60dd4158957c99db0ad47ae4c45973233b42aa956c904f1874aac440d81ea05c4a6584050102159c2d784932252530c99794d9066a10344fd8a59101a297a206d4cb010203d4a6185670b5e05c4a6c8405066a0dd437b95b508191ef65b38ca6881b30ccadc8c36880b10343de86f729961014413832329e6313a413c40d0f7a532c20292750dee209c3a283810ec6201e8818886880b0204a65840d0f7a1bdc89494c3080a41ac9ae832318a6513cadc440581ea0204a619129299610343de86f70a96159c62284050dc24eb4923809d029221bc0cc862b100e26d41d793ed0c2a55ac61f91d318fd311691c8a24880b03d404094cb081a152c2b385af0926201c2028c44a3a70e1cadc47bd881a03d404085670b5e05c43de831b0336067c0a4806b23a61384a6684e52585474e07a808102e2159c3de831b033e01ac0cd8149081a165c2a594cb26424e7c8e986e10a0a207c8f7919918f54e7e0a4840d0b2e152c65c939f103e47bc8cc8c84a587318c8e992c2a643532c07a80810ace1ef420685af0926530c99792c32642101419c89f8a6430ce45c252c386722e2a631c33917011ef6206854b01ea02042b385af0f7a138426794cd09ca4c8496188068f7b1bdc07a8171081a152c04085670b5e50d4220876f18c613a423693ad0292066c1a287bd104e4b0eab591118c3e18745c04827904e31ea3dec6e10f79318e04080f5286a159c2d7840d0ede152c24994c3265e201c622840513f255dc51644058cfe1bdc2a595b907022ddc3708404988b31fcabb8b84900f1bdc2cb84ef19963214923842f034e201a406c42f0562187c041440d866a1b84206854b01ea02042b385af0926203497c8c4522221bdc1ba871910da450c8f78763296a15fc9618c40988b152c37b871910de18ac63183b113692036206854b0102530c40686f706ea1c64436914323de1d9c3b194b50cfe15fc9618c44901b1c3c07a808124c610342cb854b0dee1eec38c814910da536c8a18163101a4754625440d8dc203d404085670b5e103427284e1099e152c24994e922221bdc1ba871910da47bc3b394b50cfe322aa74c54b0dee1c64436886f23de18aca5a89b507623242206c6e129d2103407a80810a96159c2d78493222253b437b871910da47bca5a8a2ea9db53a420680810a96530c37b83750e3221b48f78767296a19fc51954e98dc2103415a906f86ea4d3a206d4cb0a96103437b86e10e3221b48f794b51471103607a94cb29d2) (q (ReplayFast.packedGroup 6 0x323e0a4835118a20b547bf866b2a6e50b20bdc17b2a8d311693b835e988752644c747ab89e60354a6c93490f56164260dc49d19952e5e20e8cc286870d0c044869d172e167c89480811836136c8e391490a8a310c5bb84e11701310e30f8e93121a05941f8d56b18f6320437b815107e1306e658935d0aaa2e6638a8c7c972f0224486870f06aa1a7460d4b618b3e16b4a8d4a7b811233545c483f709ba19dc06a91d908d6198c01881e903c239347f282671f750d0e04483430b5a2b2c4ded46b1909243619d833914f50d0e3878355068629ec5648ab10dee154419c871517c22d847bf86230b2a2b1c3ac92dc868700c41a18d571aaa3dfc3a787590eb63df47bd890d1d8206dc0d98e350b22099c3318f46921b0b941768f671e3e1efe8a8916d001616fc16c434382ca0d0c9568b7687ef0204660421d87622baa034cd9100d1022619a8b97010208743df83f701121c3c0dd89bd121a50cc3b995391efe3e2c1a2838e921b18742aa890d19321bdc2b388f7299a20dc7b58c42937b02044de943317312e5e10e87bf07ee1c3c0dd859f0ee63dfc1a28b96937b02044df89bd1a0606ac68786e1102232aa5cccc9b10221b5c370926719fd2e5637082ab15f52e36022835a96f3547c04047bf866a0fdc04485550f7e0dd45c6861d16f2069c6224b7996f254225c6cb6715792dfe155839c96fb09bc7af4b7baa2a2a941488a9496f32af41558a86953b12d42d443f7866a0fda487c4dd01aa1fca1dbc86d076e21da3dec5ff07a50fde10e87bd012e16b4044855503760fdca9c8081121e1bdc1c78dd9153a0ffc7c184dd16ce326254ed56b2ad21c721fbc21d0f7a025c15d80890aaa0fbc0dd8a9d06ea0e3c6ec86f71ab20fdc1fe83ff1f02500441d94f5297203640b18c4127dd2a763de821d121f0d1454e4883a43e4b142b991da8f7b16b464794ff16ce2aea3d5c43729f9087619a88830f562e34044855507de1ef410e943301022d9c5bc421d97362df410e890d834e0d9c62247bd921a500441f8847106e1fc43de935b121e1b5c1b392670dc22dea3dec7bd16fd243e42387f12a060e7a486c4b5095224344878b7f172a06ac8e98b9891071eac044833506ea16b41f78883191e2d9ca084c8f86ea55f41cd48838aaa3564ab58b7c8f5f0f64a00883b2566220a3d5c08907de1c3c3d58649171a022431185550e1e3e943b9859f2866020419f95092ad60ac464d47ab8f5602240dd838f06ea188c2aa8f8b1f0a1b0464787af1ead323e19f86230aaa35623d5c33f0112188c5c6855506ea1eaca8487af8b5a0cfc151956b179d1eae19f86230aaa1eac3d78c8f073d3ce686987ee8f571554311833f02e20fbc15187aa988b438c2408c450fd5356637b8ceb0e3a15c488a47ab988255ac3d58bcc99d71bdc9364c5d808645423dfd4fb06ea47723d9c34102ca155437b94fb06ea2bdc43687a3262a15dc38e87bf2b3e1eca5c6c3350e1e0d5454ec1bb06ea0e447b943db898a0f6a4a7d57315690226044894f0ace2e3489494330b3e533454e8081191231740d393a8971b253c0448567225250d42d694330b3e0204a648c8919b62e349ae854b067e55aa123c0990c7e091c2b5809927ea0aec9f194030162462260dc7731efd05768fb90d6809315ac0ae804892e70dd41cd471b8df233ac38d49698a961b84938494f811225a44a783352a722d9c19a8081013225cc64c8dfd25025314146934e929f02244b4833516ce253a550c297073d253e19a870f0376253c3b98aa1172f0e3c1ba8f8a954343d44a7c70f0ad602640dd84e3129e0e3c1ba8f731ab635641a793f526b21fcca838b96929f1c3c5508149129e15442b58099037605c4997928707220dd46ad8d591bb2460479c91d716f6306c37b950b04261c7287ac94f0aa21c3ca9f932f0292475c2a88b7b194e306c14d861f24260dc43d78c8f8fde15cc869494f8e1e38846fe932f24c2253a4b4c33501122d9c4b44c418ac2056ca678b65a69216348ec4969991e25ac4b486f7261e2d846208c8d02e206ac567c561299d2a761b39560811302248948b65153a2b3c3b78ad71566069c9244acfa252167c9e68081159d2d96044912906ea2d9262fc6e116e31bdc8ca94b496cb0d042ac859f010255b406a84db16ca0a3409b813b01b201ac87a4a7f847e10a2044d0f92ace022455d81a7154654e40408add2b12561453f83990fce1fac8a1883718da071406c80e921fa2b9253fc28d052e4a0404d8a7e811343e4a9c9567068215640dd80812b02135c06a8b65051a2dc4940813723b22a2404494f296cb05945b2839f03461fac9a491b718bd2dc614693f716e1561636b86e1246a2baaac0d1b5193155f62a887e70fde0ede8f79227076d55e62b89364a1f3559c9cd870f037643e40d38367072255f47c581c10ee603649fa8355066a3dca87cc70f03762a6419a83712af2138c87c839109e615746ad8f7306aa026c9fa82bb2a0e4d6409d8b9780be2e5aabcca9906e21544abc8abd0fde490c14f92270a4656c486b85a50dae2ae42ca9235156955f68a187e70f7955ee42387f10f79498619a855124c143e654c8ab90dee435c41d91ef29ea1d9c06c80e90cf643e455b53f585764fd2abcca9924262af2abbc61f05621aaaab8c0432a7555b68da8c88a4270dc49095567aace) (ReplayFast.packedGroup 6 0x4af495b8a7e87e3021c041804900be026499782bf25010f9e4c2890107ce2632041c069011232d40418c4f06461c6c63d40838112017c65c8069196a021c0249433196e020c0a481591f360f6c1e0c4a31965020e06a86e1286632dc2c9855110d24d245c0858d080a140443b405f8092021c38781bb0782020c2b5809909ba243c8ec8a8901aa0d3c2c38583086604d40bd805f020d0f060348087009206ec0b88083013215ac0cc84dd259e19dc8ec8a8901aa161c2c18433086a11ac09a83c1020e0054439805f0c625502041c049010e243c04142b78b1a06e2041c089010e0124a198cb700d232d42c985510dee318c37087bb02922d92034c08700924d340438049011225f44bd81aa8093021c0448069010601242aa83f7198232fc2b385ad0b5e13bc6618493099e1bdc65e83d90cfe5444708404980d202240249129010232c2041c069010e02242b0808307e20fdc6608c510b5a45241918cc30926133c1c382b7197a205444383d9293d0fde034808087e3021c2b08049299250d2041c0870ac205c404183ef2a2d0fa614d818c87ab1a24614424787d2150a041c0870ac2533404480490b5a44a48a48cb91962124c2678cb3085e2e04631861f01060a6c610406981120f54034824718a2549c65f406987aa167c02480870112091c4c0897f197e0fc45c194cd10d214ac0a4815902a63e6c249849d00d232f21f8c5510c462e62123c5510b2a167c02484a901120f5493286f7048d0f562cf804907de1544043808907aa0fdc62886f907e249bc63e43f7810e167c02483ef0aa212a42ca85a3107e20dc37b83f1881a1c4493343d5810e15842cf804907de5562024c08907ee02242e8804907e20f546288cbf06461c6c63e43d58b2a1c3c0dd808700920fc43d580890dee02642a88b97095e54743f9831b0646065c0a483d48fe715442d1883f106e491c64047ab8ad6026427187ab27ea18fc9ac87f3016221c443981068f5715ac1a792bd033e14fca6e804508450fc602480870ad602642a8808902e24a1c0cc831b02920fc465f86f727690fc60248595010e02642b5817103320524943831b0aa202240ac8ae30dee4eb46638497048f54746404049810e02241f880890f56021c02485950aa22e5c25785a3107e20dc6fe926712a61b5c8364049810e012404c815510560aec123482b810e1c3c71047ab810e1c3c9978e208cdf1654aa145d1811219bc2e88c4f02d21f7463d466f8dee02246588595010e023c04b8c6329d632d43709247247221bc31589b518f6110c0d38745253d17460448cb10ba232d404486e10b2a154404387ab0636065c0a4866e8f571bdc923886d23de31ec93d8c208ba3021c0b88ace87e325fc6fe43e78aa2164c370928308090f567cd8c548687056c0cb432d8e1e15840ad92bc837f54e49458c8283131d14675417b8a5a20aa048c61f0659021e1a18089010e02440bd8ab1031244a48e38ac10a8a13820c4c089012205ec55883810e8a4d9444592270d3a1c3c0dd8ac90ee615440c48ac70b2647a424384a315822b1401890fd01e20e4454d8255279106260448ab10e2a185430e9361158105ee04481650ab205ec89484db2292062430e833b07e1062663d8cb50dee0e043a281be82f702240bd81892a72320c66787450dee06fe9b28887106e0cec923418982ca0224a3f8c8e82f71c3c34e87730ab202240bd8c830e2a185430e9361196d05ee06a8d6b067605ec26b809b0ba24a020bdc33b0ab2059406a8089037e309ca72861d153a05249ca883e812302240488ac30dee02042ca84af0aa23562048c089012244a42048cb10c3a31f42ac8714812302241fb870f0d3a1dcc6b5855902ca4b242578b791f3a20fc8db8d0f067605ec9628c2702924e7a043c34301120f5406a808715962ac42d682bb09ba47641c08745159204ec09b842d08664d9404d80d9158a2224560881719f1021e04481650ab2021c2d6912909b6471c6428cb9229214ac37b81a707021d14668936509de221c44587ff23820f640e2911d1995021e2ac816501aa0224621808713123354a9c8c830676024415d84dd0e8a052409d818926c9021e2ac81650112310c19d947f191e021c9568c84810f035415d84dd23b204ec09b85830b1601ac04380d921e61eac0d3896487ab0d0c04481bb16c22e5c1fb82bb19322b0c6c88ac101364f1c9fa84e307ce04ecaa683d5158e034c370803122ee16f42ff9179203d36462ca86f7011215442548d59aa3a2ac21f3c09b0576138c09d80cf27ea1574a01935907cd343e0b292c92a66323a64cc08907ee05949648b7910764ab48f794e896c302245b04c8fa55a3202613d2ad18f51e3e2c983e308661e3c280867b0f9e0a2a2e8c3bf2246109411f8f7e8817309c121c2952a8906fe19d855902ca0354044947f0486124c26285a9107620fc4209143236e2194962818b029201ac9a481a3037e06f406c8133051a53b430e93570d5646a46634243a8fe0cec06a8089081632d430e84b51f2e090c7bb440b8676156404480d5081616a47ce883f0eb646dc233900b2589102e25a84a312fa25ec65987ab08664fa20bdc551092616a441f91b7106e1bbc992855d02ca1a74044870f254e4b140a49157231e00c48b286d70dce0ea420587190de64614647817b12fe174433587591f55)))) (q (q (ReplayFast.packedGroup 6 0x20c40b851508f5310625280a9905620ec0544c27866646d2612c54928bd02362b5808c984351749b74c1b8aaa36f22eac5d524992f7619792a6976f12645db491d894e3ac243fc91d10fd2e662ac939290fb1dac43e4909812e24225cbc4a1256910ae24a842a82ef05cc0bb4b8f8a3e1da25c4c3bf24a92a661c48a98970f069c8f791430e8a52725b5c3750cfe2d7254cd143170e2a62054c0e1094a2dac2d485730ade14540e080a92aa92e1e06f9518970b056c96845fba202211a20dd2cd14fd00ee20d803b07a617ec39e4b8186ea48125bcc1c1038615fc87f4b77896e50025b5c4a50b4e20ac41d4b65863a54025b1c15126812d8631e873e96bb450c8f787650ece15fca4d4ae386ea1f9c3f7924323de489c567d3bf21fd2b2618e91e2953347bc8a1838921fe4572544c7050e7d29fe41d85a694f700840078160941327ec0398b8e936b17cc0f1498982a248924b2cc0d279e45924a9d3c12a5916862d0818a921f1d9c28f949e92031b5c42f487ba862222c074923e90e31e8c8db9143107e21c21e0c65b0d2508361e0820d19710f0625a83c0865701c41954873a44e4704438d1e70ae64c521c3c55302ca0e1c3808823248a15cc57b432b8656062a437c017003a0eac07e848a8c6b18d439c482ba566450c07081c3038214849a147f382ca070a1f8c55107e11f6e24b95a28f770cec1918aa88f5747dc2d443b78aa20eda3c7d24502ca154437b94f924811c6e072868726d51c4606f95ac8c7f0f5ca01437d86fa30fa318c32906da0e7a2eac4f522d11746148839c8b070a4454c452b897616a2288c37521c514068878590893711a4235843309d910367e28ffb04ce395a205c171068a5132202c67709aa118a188c33b06210fde370906c87e3164c99543e78866130c23343cb85520abc0f243c98c7e108219cc59b16d50cb625b807326c50ade0708b6285371fdc42941e781c2079a121c2ad2349079e5ae852108f5017e0d3805e837f10cc25f904c837b01cc08d41a181c228220aac24d0515021e0de8b5d0ae64acc41d80b681071ed48a188171076505a02fc0df22b5012604380830112012402f808f010a025c0aa94330342064c5c483390c460fbc3878a7b0062454434e81e10c923f8a0d0d4331312262c927415582aa021c0418085011e017c024808907ee06840df809702920f9ca3e83ef0e1e19240c98085011e0f6c018820d08160cb48ef8437049204c47cd8b8706720a9c82c41bf87de137433b91bb259e11ac21b83d30b86477a0d0c3f702aa021c0418097010a023c02f804901120684a3e83ef0e1e19241ed93490062454410681bf221e261c2c18902837f0a6c48041a1856e46ea0aac08702b6022404380490106055404b870f069e15840cd816b079105560438083012e0214047805f011205c41f7870f1882085c933849b0c9251f40f4803112021d640f08ff48107021c0249433011205540d08ccf037e020c62b41bf837e02240438049286605540d0805f03ce335430e886928660fbc0ac803107b60fc20dfc089010e0124a1981550342333c37081e719aa2e240df840483cf022404380492866055402f81a1199e1b840f39399121e2e220f3c087009250cc04481bf90da47bc0df41a180920224043943302aa26244c581aa82ab079c0a48155081a068402f83ef0092021c04480d502b20f2c01883db0485079e0f38087022e0c6c0aa840d040a068402f8049011203549a4858d0796144430e8501098a04ec233823f0eb64302280c61d0aaa140462a8cc7190205a437c83d917b914062aa85930dc2140443b935a8a230124220808918b2334438d94ca8797124c25a813501b214aa0aac40d0092021c04481550793085c93380d507520f241e59119006206ac8b2875d03b6254c4b282cb1cbd10360f3808710d205240d0805f07de53342b080490112056401883db041a090e121861d065b3e6c6684243841a3e6c6688cc704863092106c4b51835079e043832d0112021c02f81a103ce124c2068049098a03541068007001214440dd81068b071b848f491b9273110365c58b870dc247a47cd883f029220dc0cb831b26b5083602480d503420834288429b8e1e170c2ea89850de21b840f08ff2841b01240f384c50926022402f81a128fa0fbc3878649025208340a48f9b19a23094663829b2a89102e7cd8986841b012406a80870e1e06ec95e94e522664544a1b820c83cf06840f3804886b716ac09f41a1810e0124487804909ba4b3c33b805f07de021c044870f037606841a781970292035409d813508d6119c0f4804506b6161c2c1858b0b1a10cc21b924d020e1b0400a816f00c221ec2058b87170a12747cd41a180921374967867700be15541f78087011206ec1fb813508d6119c0f485870b0610cc21b8435020e001c00a806300c206841e985f108162e1c5c28593093a1bdca8e8b768817188c79d41a182e215841e485430e1206821fbc0d50091090e24f824287e3332424f840a80d33114442405f810e0124a19808900d20fc402f8c57199e020e191871b1905017e2a883f10092020c26b80870132017c03480890e1e4a0406a828d026a00c406c83f7029210342c9852b1f361b8425185050c5621bc8368c3f181e314c1be824d0f1d14ae62c87db1909103662a87db19010fde2b58099174a) (ReplayFast.packedGroup 6 0x4be48ca8a530a5e159c52c849521aa446c4ec83d9085e0d8406c816708ee205440b87ff111252da0e6d1bd14c205e486a8a1d06c228d4a5a888d0fe207344ec834107320a4450841cd946a46f453094b5111a1fc444388370dee05e486a83610ace4be452f8335039912f614f93c2839b23dc1cc8a4d056212f205cc56701720732033c06703fd02e605c81c88d9b159c2d746a19fe620ea1a9ca5d0c122984046827914a61a8452f84af06a6169a350c7070ed60e6c199833113b2036c4fd46098aa2358ca5a46078fce2b8c90c91ef0bd3145c5af427994ba02345298595144e1c042f489d90aa6059c19385a51076211c3ea91ef0fe20bdc3b3839f04f228722f4c08d14a6165451a8be1236227b22d0c76b10fd0c2679d8a1c811b023452f8a11146a290c1b48b7f06121f9a1f2c369063a0f948e744bda65e27ea230c32723c5023651a8a43011a1dac230408d811a28d452183690cee284445788ad0ebe4de452e91d114c212f44ec887f13f63e0c713833103c20e647f487e7069247bc8e78a26897b290c1b487450666478c1298f7f144e124c39683470d99023651a8a4306d21d1445788ad0e9e1d1c3a9937914ba4744530887d0e720c6c25e89d90aa647941cd91e31f5a1bcc29187eb144e4a5c8db8347011a168225ec74f0ea6284451a8a4323a229844568747115e21f439c831b06d221fc8d58f83144e0e648d991ce88c34744530440f8dee0d048f2435390760c268f791a114390c1e62a8b871075094e19985530f560e6a116d3c1267e0402100c523255507f61b98a1c83130dfc0c441eb874a20ca0ead5490a2648dc230855d275502360468a0900ee01c4526408d94fa2b4a032c44907f60ee2015c22d061207548af802b03d6094c305820100ca07f40ff82fb1e3a0bb47b783550bde023432340658c161cb439a830705da3dbc6b28064860f3514183406585f60192129c1eb1e6a0d4c129915f1e2e351c6a487c70c9217bc17e86d10c8a18242ae86f0860f019417d8f1c8403182c6a982fb03f907ae75f8eb905f651b2015c22d061207548af82011d6e3ae40158ec903d64672015cfb31d4234bc698860b060e17a40ff805b00ce372c2a1802b0e6a103c3e88ec51d860fec08784490772454c40e84bd1d961acc32285ef05c63b3225ec6a109790806116830903aa457c10087270c0e182c2f786450d8242fa790cea31e420a0c78c50bf85c23cba25ec46f0979103e361840f0c910c1e297830700c9181e39a87330c1607f40ff830700ce181a393c2e105ca3cb2303cd69217d0806116820086a71ccc7a04201a2be0b8478b41eb8e663b3a0eac22d1e660804a3682fb1ea617cc0ea81ea84030d4c3998f6480cb460c10080650a850d4e75e8f1b1e6608b41a982fb05c23d4a1a9cebd0c1608041a9808d0c8e17bc1768f62861308b43038727061207f2393c22d1d723ccc12986070e4e19142f985ef1e2e1f1e1768f3e84a71b047a0422d847e08b479940038f8a1f1c0fa800304a5474e19393b0a35f155c8d751bb89ae4c949f083bf268e055c9c894fca373202c315844ea353015ca2d51958ede4e323d2c7a5184946060b780f3038d45a62b08dfd0356533a8aec37515320a74901515b8932534a780cf0105ce0b848414f019e120b6c780514f9d9e0b847b8405180a201fa00dc01b001a035a899c499252144c624c94d4a2470b4c8c981430331447633f8ff2852f564414b82a3175d02e60cf819b00ae00dc05c47418da20b52227c3b1184a1d0422751158352167412a8f6b23fa14d4aaf51018bba180c1ff86a30c4d43e62f0883907721fdc3e050f580ae02840048100a1e71464290840682ff155c290817f080d438e1c690d4a1830ad489850a182d24b92280c197033e056429a853b02de1402836c59d291941667fa900ba3e252d27fac5510b513fce95991ef1d613f8e2ac83410e3118d638287030bb2470c31a47dba3de4acc34487db0ec116d62b285b49f3715b439d427780a609dc0fa4ed79dae0b947f341cb8352072a7cbcf2d1d6e13fc7914f858c22247a7c1c3cb054627ea7c0c33518b53dde38082f69ed7198412b41a1a566450c0d04f678b2a12c42d34f159e2a42841738ffc9e770dcc96041bd896e06f2758c47b08f2147c9c54e9381ee518a2bcc53f038d04160828763110e222c3ff91c10af20712082c57f0aee04140e24e218ece488c23e47778d120dcc14e94788383070c0e085210a4615f42bf847d24461da20e6c16d039907560218ebd05ca3d8c2fe916d007e38cc0218ebd05ba3d543bb8f43015a011c7ac80391baa00941028239044607547ae8f330f0a1fd41fe85e1009e01fc0a883ba8eef002412a40c7874a1f043e187f70eee1e2c1dc80c700f93846005800904b2173416c41d5808e3d641d280391baa010c75e802503aa0b7409e8f550eea088c0278f329b7b009c2ee844b1b230ff41dc4d5989ca48aa687c2b525464cf2667c333073533065d18cb7a3a200c264cc17921a9323e0b3914f07352e9e5d18031174e309c5414ba780622e9c0448a02974f55ec2a885a516ee435c2ca8ba7175a4d345d44c83a65e07925bcc37516f1318e0b88c578e0e0d24a714c55834e1d1497a85a896f347bc8a18b7898a3135431d86770d8d31163b591f283cf4acc8a181e6855f0abc90440838f6a)) (q (ReplayFast.packedGroup 6 0x2b840398ce08cab0754a9885f58bea010c0f185f30bf2454411885d48beb010c1338f4f03c617cc8a88f4b04621c4c7a345d59f521a647cf41d58daa075423f86550bf217d40f180470072175412f8ebb1e92374c088875d1e9e13fca98808c8bab075436a85d50eba390a2eac1d508fe19542fa80391b86011c71c86d50bf2078c70e84ff0d7a023415482ad022638ec2ea8cd08d7b1b5c2fc81e32a61195632a8e3104ba38b232ac26904be3c622fad3b70da9175635e8e4488ff075436a8f431c66098c78d85f903c606e40d681a91d7a1d748b295311ec6001c02380391eb213fc0468a7d01fa3aa20eac6d514ba35446a691d7036e06d42fa86550cf21d6c8bd87550eba035c2ea859103aa00d40208f6504ba3e5c6e7808d021a044c751847f1e4917d62fa91d79a9e09746a145f5836e47dc2fa85bf22f6035c00582d9240a09748eb52059e5a0b9478e51f79d7a097475b4d4d94ba1b5478c81b71d761d741768f4e94bb4fec36a47498cf21d2405946d5a3aa460c52e8d4d1ac2357c7a6825d1e5206dc01f8ec92712035c60680191f521b548f3c2e51ed9353613582611e3235346a5803f036e035c9c48019181a1b548f38f448dab1b5416c51e79d760b947a74a5da3aa460c7a18f5f04ca3c6c01f80d7003206dc75e803f17be30342df8f6305b229728f1c2eb1ea9475e7a982e51ec547568ea826d04ce3d0a8eacf4d04be3d7a8c1ce331c7e098471850f3812e31d24c4c54d02ce0c9c4c490d68f5305942ac83410c3a12e403987a9235d2f7687991ae95ef059c5ee451d86ea2d7228dc51d0a362bda8a9c7b9111a1ed440b80e10cfe3ac23d8c8850f621d1487f91d497b315a4383834717b144b61ec8cf89f03145c0c54e21a6fa028401a81b89bfb53f49684c758ada31d2696c3d9094211ea67cc6891a5931e6929847a8d431a848f441cd8af6073263ac34b033d0abea1182ae98e70a741ce4c6d8aa212746368cf92566205c41d88892af2168a636c5510dee15ec2b7931e98b31a241ec842f1c41312e2c98608982750d42b394c88fa7446c00b801d020113a636685670fa64be40b6911b09d23afc07c91df02da446c07c8e930ace06a40cc9273037111d609f868910764acc8f7938b08e92c961a08c6d25ad1de6250933882ff1de40a48183030a1c4c0bf4aad8cf61d92388c747228a1c423a3c3712a5118de1b9866e88b73e04ad3420198b244b463c8b2523622ab4100845b18e505760ae874688b73164199915318ea435c42387f118260e6c62c420198b22ab4199915318ea154c968814918b2312c1b4874523ca08041cd434da5a2495402286eb0abe13cc39d8737069a17c431986372612116c3af4c79a2a631d48eb8c731bfa2ab462c939b230631e26fecb851bf9476e0a8921ea3af454c63a859317c2312a8cec331073d460e62c837522a631d42a9887118b20ccc962814902a24b44639515398b246f4896cc7923a2312a886c16506824bda609c3731825197632e843ea1a70d841cc479f8f3e1fba867c5f10e6d42fe2b4933083fb165424b81fca17315b406780d3100a021493f91df02d64842402c805033d415606a81a91fe206e26fed05518f106ae0d58dfd29d54156625905518b2204436b86e124ce31ca82ad46b15593ede2b48428840f3f7c806820720a93e0e2418696817305b405c4d918bc2364270bce17218a0ff485c4f358dee1d9a1f9c3730d121bdc1f947358d021cd49094ecb877e118a762c09d22193afe0b793a28ba30d942e84ea1a60a1692713c6e10676560a42ec61f10b93596a878a1c9ac70b6c8454d538b2e560a6a4c44d0d3e100264fcc9f1849351e324823f1a6309040cb4d2fa25a4a924c8c43723bd26160b681c692ff038c867497b801a25ec4c8897f131a53ac87d898499830a7c15a8a2098ab2ccc1658b24975f056406981b896ff0aa44594b738102335a5afc2a316e50a9e4268031054b0a945c582ad13f10a9615282a7148d2b8e4f48081147d2b4e05e810094fb38cc0858dd494c31ff43c6807a81970ff406548e58352239c472910e94bf05bc02e4a5d85ca3d4a52cc2671f6d294e60b8b1b06f2303a526c43709d1290e37b9246946b1b141614a278d021a245fe4a1d94122eba508c76f26f128268de8cc1176527ee3b8943493db159ca6649d986e60da45d148afaafa0e72456c121038d21fe11a915e90fb1a3482648338052177c1fe84ff07760a6e14d8628903b08c48b647d58d12038c9c187608de305c418943538e8a069c1c093fe85e3004c88c42798e8a0dec1659327239d02360468a4284e72214443888d24ee1f643f8835904e60bc20fec689085e37b4a18408d811a07f4513836f04f107f637888470fe207f43ea808d06a628d2378c7d5011a29742d2855114c21c1c2a989d90692153c5268c4514be169c25786f08fab023452e85950de11f4679c839c8f8f145c86947ab8aa6169442387f1199d1d1e1b4839a839b147c23e408d839a27b42cf808d14a602048de8a608e6b2d743f346f1811a294a139c27307310c2606c9130839b073439a8a4c839b46f453086f114be07345138fe10ac6530c52985af14b2124c184867f11122194a928a108e6b46f453081cd144e1bc452f83290df223dc43691ef06131be418446f1a37a29849318a4d0aaa073451386f9011a) (q (ReplayFast.packedGroup 6 0x8c41108f371c5e1c4c01f8c0d1e7d111e2238dd10442373a223c22904663c5a168c5e70f8217b43e241f3840a111c11a85e700da099c13083d1053613c4119823d05a204f422083b90fea1fec427885503e60c8c31444f19e3638cc01c823708f330347aa81b71ec60bac75e4447840a179c03682670c9e09840e983d1049e09fc140827d03d60a6c223862710a61fdc1dc844108920b4423f8e33025a3d6a223c69d0d460ef41198e2d1e4a3cbc0958a34877b3aa47b08f831eb50b461198e2d1d4600d409593a08537373c6ea8dc3046200fc6eb8c0d036e378c1758dca83d7179c1d2804f03d621444298855109e16e43fb878b289613c40328d91077601fc03e81670dfa19ac223854d02321e643ce92b308f24ecc29241eb809e179c1d286290c4e44043358d9103d61fd43fe86f5109e1dd43c6944b00fe01f40b382d1065e046417a87d90f3508d630183fd005a179c87c88390cd650f2036c29b1e8e0ef47a4823507a23c6433280470b6e08dc1188dd323aa179403691828b6f3d3c2f383ef22a245b40058043007216fc2f98ebb1ba63d2c31287f5109e1af214dc3d11e32199414d80471e9e454402182eb1d750a6e10283bd1e92179c1e88f190cca16dc023887f1f7208847a78f4b1ba63cc43898603053620cc0368e308b6f0f4478c83bd1e92179c11a83ef040a19948ea8f43230600fc6068f4f17be17cc7a586a50e2616dc42987f700da18960199186877b0f448898f18846b0f4478c823522263d2211ac66507a23c641de86250f7a08c46e983af008e3d3c35d8235036e38c23dec62507a23c643de887f1e951ef61e88f1918ba0ef46e983d11e3207a47a48ebb22e638c46de87f5109e4544005916f22da3d3c2df86bb0d7b0b947a282d705de0bec79881f7809e180c10981f68d771af475d462587a23c6433291d5230600fc8a8866523aa460c0db83d11e3219948ea9183007e0ef46e98ebb0bca3d248b189650f7917961e88f190cca47548c1803f1e8630347a785e50c4a1fec42a86bb0d791b562f98bde8d77081411182391e623d2c30183fd0d4a189a312c02907a23c6433291d5230600fc6068f4f0bca461c1fe917f1e950ef61e88f190cca00e4a348f4b0bba1aec8ea8f4323061a946068f4f0ff2081411282371e623d1c30187130c4a2144429884f0fee09dc753811f00ae1b540509267036e11043de8ebb077a3d223fcc03922a11aee1e88fb91e31082e11e82bc80a7082c3018053287d1a6622083b88cdb06d42c846558ff219b22edc12f05850f4613283d10bb63d3a2fac23f0e5a0d522edc7591ea10f46132866504de38c40db82ed07a104f678f82651e8d011e8b793c50bfa30345ef8205004a011c01c85f523aa176c43f8221046219547a68ec91f2233847cf95531e7a074c05683a50c06013c03f8785109e1dd4a25813d05de07b47b6465584ce3aec7a48f4b1e8e3cc41fe8dbd0302013c2fcc7fd0f1a01fa2fac2051c3a460c71f8e391b8621fc11082310bce38f47178e3507fa180c027818100fe1e1c3c685ed8fee20d41dc866b0c4d17562cc877287a33f6c75d43c580820f448ab917680db06dc75d4005800a0f14131806c800b00140ea85d51f72176e6f082671ba5175600281d50bf217543ad8de48bab00e47da43c59e32099c1e2414baaca44fc0dc4005800a052c1338263078b3ca43ad8f2e8297001478c806d84de3d343ad8f50800b052c03686550786075411a80050bf220743ae875b10fe1ce2002c2670e1e0f0c013806b1f2200142fe881d10fe45bcaa98f9f19c2081411085e11e7a180c027862927ba01fa002c2671d920f0c7c8806b1f52001427f85f3011a29f406483c527da15a41188199172601c456d414b8caa0f0c0ea814b046b4f140f185db0bf217d20a5c14b1e8e19541e18f4900da1c3c03581d51d76065c0c082350eba29747a7423587863d247a686990bce21fc8b7820504420a6a0a5c1d504620af2036c1d50caa175403683c31e9208d47a585f900d6078c40e875d1d76065c7a38f4f09fe06043898aee80db07542ea82350bf219541e1806b0eba01b47c98f8f03c6207476181971eea0604389814a80db07542ea86551df601b46a642358d7608d42f64d4d8eb63b3a0a5cae10192277a036c3a5015a074c2fc8027000a20747be818110fe50747d1820504420ff479f8603009e01fc3c2884f0eea07dc09e82ef22963dba002c3a5015a074c013806b09fe023406483bd0ffa20740cb8adb00da052c0024a5d89fe02340648ada8d3301ac0cb8f4d1d763d3c7a38f490302112c27f8ada8bab075432a869900d621fc52e85db0bfe17d42ea823106aa4af42b58a7d04ce3aec7a78f4b1e9213fc22583fd19b529f67d48f9119c23b2427f8cdb019202322fac87f004e010c2fa9151040a088414d82671f3e3e446708f3d0c06013c314885310aa1fdc3c583b9019201f214dcf4d1e963d247988dbd07fa180c14d45d580d6175252ec87f00d6078c40e9165008e17562ea82671d763d3c35ec2eb1e8d17560cb85d51f52554c7c88ec909fe2bba32ac6550eba1a663ac90228cab19540ea869914fa2974a9886bd1df621fc2ae850914a23384133844b1e9133867cf83fd1f2129f652b8a5d8abe1af234cc0c90d311af6a98955724511a66a9881e30bfe48a410b94af0aba) (ReplayFast.packedGroup 6 0x98478d8d451a8602bc025810f00c2087c10880471e4e3c5c79585f10c160764143846f261203b42c8879308ba1e249d583ef00f501e60da8d451a8604ac032c23500fd018675b806b0096043c0c08029032e01e43c28791046a02bc1338e2d04c23c6c6a28d430166164403f845d00c20934076846d08de10fc32d8f2a80c329e455a82bb0cd62af2023c205043e0afc3598f26806700ac000806d04ce444c71c8f75007e30347c981b705d63b0a015c00100da099c13083d1005600cc71c910503d100ce5ef91730bfe441a015c02b1a86351478d8e2d1e46010402380331e4a117c06b8235016500ce02380330416373a019c6a3008e17741ff80331d4605340308f1703e63cac03282c283e718043138851109e0a0441c4061844e01820a6c20500c100ce03580d9015e012c0878032808f1774084812b024204bc6e78ea31e4a02bc02586a3006700cc795828708de439402380ec8067373c75183ff00663c5c11382bf00cb1adc79740338c06084c313943b228d00ae01980651c5a3c9c0158f22808f1f943cb402b9e3608fc327802b008e0b1a03fc041231a4e22015cf1b047e0a14792806b0212048475180af009601fc34e86b31e560a1c23780ed0f2e1f943458605036e00aa03fc14d047e01fc0db872d1a8e105c95e407f8be201fa0a6c5f10bea01fe0db80d5078901960a68f5910b238ca000c06d04ce09841e8800100ca01fc0a68e330daa3d720a6c23110fe45cc71e407f9e363c9c11f8047057d01960a6800100da099c13083d104663c6c716813d1e4e07cc75b818100fe3c5c1158fb31d46019479282858d8604bc1634065809600b42f383fb00ca043c530407f9d6e06041338e2d04c23c6c01685e7009e084403f8f2507f617e4032407f9d6e35146a1812f05ba3c7403f828385d63cb203fc07f001644620f9c3d1046601b413381f2846b1d3c7974233800201b413382331c7a06dc01f8c0d1f463de41758ec6846701b413386650daa21fc8c1414d800201b41338261029a08cc6ea8dc328e2377a119d4691f723d720a6c3d11b9e0f440008f2700da098478d82671c5a090409582c700020f44793806d04c23c6c023c6c11e5d00ce1198f1b1c5a373c11e947a800301b4133826107a200041fe83f9029a011c0198233846645cc8a880391b8508ce11882371ba900ce78d8e2d1b9e00cc105414d829a07ce0db8e2c829b05340db8e32829b3ee40db8dc2808f00041fe806d04c20f440238eb71b963ee475e404787a201b4023800107f20ff40a641eb90b645520a6c2671c5a3c941308f1b006628d4797407f8ea601469c484590cd9011e00083fd00da0984332804700a2478c0288fb905d6375a028cf631f72378a019c12b025e3772000c06d04ce09841e8800100663c6c8b98e3280670004036803304ce01448b991511f7245b40038dc30b7607fc717805b842608d2028c3af0cca01448b9846b057a137415f4051849e099c327826103a645cc02882bd057e016c717860304fe0a0470d81251b8600b410981ea80b7014471b805b1c360a1c720860f0d7236dc0ff405b8c2a0ebc0fd812502520c046e184251c76016c71a405184fa0a141418e2f1c8250e470d4033800218541d7806d04ce0f4471680511e2e0184751807f00660a1c7908f2b28c20af4180812b025e04f46e78f25084a016e10f94408067185402d81ff0c1e00ca02dc3af000e004402d80d7025e3c942128449185900ce0198f2b029a1124792812f05821b14797414d8bce0ee434f864f0ca901fe03683d10002099c71680d50579018609082bc80a301b4133864f04c2074c1e8860300a201846e7821305a208d48a3824f050209f40f5406187a201b41338e2d000251ea028c3d100da099c7168033806617b2000c06d04ce0f44000802d00661aec028826704c208cc14d405184ce09842788dd4800301b4133826107a2000430180511e3638cc799803f044611e2028c0010c0601b4133814d07a201b4130864f04ce00040288603088e012c30082050bce38b478b8f2b044e04f403080651e4a1ae42ed40618ffa1e3403f81810bd9014630086030bce014422381f31c5a3a8c78b8f2b024201849fc84831e4a1a8c224865500c907ce301814d8462088479b8e2f007e303479f81b705d63ae2028c6031e3638cc7548f3303ae00fc0588061044630347aa8f6305d60b7c5ef8ebd1ea617040a0802280030814036826704c20f440a681f300023c6c71984f11e6600fc14d8223181a3d547b18713106601360db8ebc800305340f982050bce01b41338001044214947178ea50c5200fc058812110a6035c3fb869880030f440a681f3088e08142f3806d04ce193c13081d31c5a3a8c78b8121044e04f400083b90ff62154313869d058500067168d410bce0e94224866b036e189c75b885110a621540c085b90fee1e2c0008051077601fc08c86fb09fa01349348798829b081416885e7074a01b4133826103a60f4405791470b6e214442988550fee1e2c1dd83b9088211fc223804b00fe1dd40a685e504421aee71685ed836e3ada2f2ce2f036e3ae223fc20500da09841e88f1b1e6611fc112810928aa37522dbc2050bce18a4313866b0d460ee43fe878d0b6e3c6c7198f33007e088c6068f550e263d8a2dbc205088e012c03e81090a4a3cbc51a8f248a4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1e8441787b2127c33f940927010fce039861d097223dc43a88772256469c5ee43e9984e2f4a1dec57f19d504be039812e867f302c0408bf48457164422c93888057105c2cf8a1d005608ac2d69129237a2a5c60589ed286a1b343408031057e192c89c84cf053e1a5c838422b805608ac3b79435067d08ae015859f143a0cfc0b886cd237a00c41618493011224ec49c8a17181608ac1b983ef0d020ef458a911b09d22f4c06c84c10e8a10fa1dec0df07790cfe8de8a96805700c42cf8a1d08ba1dbc19f802b2b1e2a52015c2c30dee167c50e856702e21b342498089086a0fbc2aa8a15066a0a741f4846d098200aca8b8b6f18050fa63878a270d2e2ff482e83f3068a44e219fc3730e1e44a404480490aaa11bc4f686cd03ca44e424984cf067e0fa41f98bfc88df2a5453484351d26127c547445d8b3e2874a1a845d0b5a02242d98a95092610d222ed4350b3e28741b989c9053a117454a82c30d0241ec34b845f2b762a2a22fc4b908691176a1a86f724c62a2c8ca9379151e2a340718c58882f00c420b859f143a02248de845f08de285c14e845d092612e42d9876f181511be8de841708be2c542cf8a1d06e616b460583330e69117e044859f143a0dcc20b845f009216b45898681088d117e1a084170b3e28741ff845f08de53fc4f1446fa2ba0a74589876f1ec9117e1a086f70b3e287414682c3221a46544f187771619117658a8a1701be2a64039959c882f105c01843018e0e0d1c18044498e0e18f41a3873e882f105c0bc911b237a167c50e837308922f448e88c0a8893036404483ef02fa167c50e876f0b5a46542d990f5092637940398a07141e1d148964417882e05e488d44178b3e287420b8493057200c41ff80890972127c50b8e9317fd111e37b834124d63cd221fd12d17fd10d61b984bc882f167c50e86810d3a00c414f80d9077a0b0c74981290d2e3e621ffc3412a1d0fee96693a487f3059c37c92ed26d20f821f3c167059648321efc7010c6d0f7628e91ea87a31e8c8d743c580d64d52184c3b1242d0c062b2877116c10bde5c3930a85a3129c0754285a3de4acc33f84a7121d037615a832925ed022606e80890062530c89492630d9a50d47f0859f06020a1418482f705a10c268948308850b00c45fa8a0d050a2fba180c6cd09260c045fa8a0d01d62fba180c6cd0926167c04082d10b3e0f148de8300878b03ac8de8bfe81d70dd4075432b941a020450b4309a98646f41958bd3160a2f2c0b6922122360d84184432b8b3e3f8401891bd29860c042b385af0926530c8de803106562c545ff83690e8a05b433f911b0eca0364a68432b8062159c2d7849329861bdca5a8369110e222441b87d910ca0cac586867f2266217429081e5265e4dcc581432b8dee05b4609911b01b2456c19a8a4317f10c065068a07142e283c04083692262278c06c8d8e85ef00c404482f724c62f4460194b5110e20dc19a8a4285ef304c06e42c182da0e340e44089806203742b3808925f22faa044c0dd0d9a124c8de8bed1242248c0448b0902da304c274911b17ce130406c8be5066a290c33f8ff310d9022606e86cd092646f45f6859f011202041ba8a0b17c613045f280eb8cfe454c07081c081bb00c406e8a8b05ee2fb416080dd0b3e03ac5f580310b5a282c14e8a1c85ef0374075912117d50b061a094f7178d03ae06e8a8b0062167c8de830117d9037616080eb01b90a1615a828481bb3f842b180312252530c54789c9056a16bc24988b9117a2a342cf91bd152e020437b867f14d209dc4438889106e1f6440b886527b24cec35594bd2aee036407180dd0a4214541ee86190cce446c0e5817906c22a1419495971eee45ac17a40eb85823f842b1859f22524dc4a6185af237a00c4075830117fd03ae018849301d60ad434e8285943a1ad416182851ec1070e0b280e106ea454c0e142779e762872075ca0d141e285c04086f70cfe278c07591ef1fe61d9c06c8361039503ae37b803106821f9c436886126323f8c0758745140d03ae30c8617006219fcabb89e30dee10bc44f889b27024e9c44388890a420f7c3ec881727b2036488d81cb02f20d8450282f705ea1b3c07586a5073103ae33f842f297a0a7c13b87c10f8620c43ca80eb0ca50c4e947876486030d046b242c1a4c60b02168d1bd18150b0689485630b5e124ca61859f17fa28540188a1d0586289c071829d07790a6e33f821a850b11b4513412f866604ba140c33326cd08d62ab92508467038425083d902ca4a148d7422b942e0a846054227a81a303210fcb13162a18745844211a2ea3e12105c43523b107ce33b83e683d31c14317873e83cf0e141bd8ba283b3171c38582d9062506060168d90829b01cc1ec80e30942046c96c847a827b01141e7412f82a21e92087c55f24aa1bac96892990e6e17c494b815f263503b62a98167065502be264904c80f72a140b48a6880f310b421791d917e501b61ec831f08fa2fcc21691d880cb48bc1cb406181c2079cace404b89b24e12023c2cb24f100ce019849d25f500ce5f4849717c500ae5fa84cd17dd00a61ec882c80030f440368267006638b40008f23005604f41308f1b1a8a350c0da80291e4a04bc032402984ce38b40db81b504c23c6c6a28d4300f2373c0148ea302420192014ceb7005206041d482671c5a) (ReplayFast.packedGroup 6 0x1d1410591fd278210dc0b185350a8205e42c88a850e9e1f741a68a968417087c45d81a926922bfca7e8bc51522164c10581790dda2a1402293b92466128c547420ba236450406c820b151d087e0d4934902da415488d815b2282036449689290417128c33f86a083cf0ccc0364177853e0c4a036c55307361f9c3f587ef23de46dc9138acf030d00ae014802b15fe00c40368c07126a24dc5e890550e8a0da454a840f020a0ccc6058bc102ba05e460191fd1bf901b60d480312692052406a8aff005219dc26e949923b211ac2c5843708660ebc0368931179e2fec82a94fd0e8a0da45498c01178a0ccc50e9431110a221c31588370a0e290c36b8c090ed61d7a036c1a92692137406a867708d601148ec8437293200c4036817902da1bb448a891311760da4082406da3b210cc21b858b0b0e137406a867708d6082ca4c81a900624d242ce90d506c20e3403681770ed64a6c5c68c510ad24c7434d417783524d2457f893920aa53f454b8c05066647ea036d0d506c22bfc2ce85510dee01b4443888d106e1fc419a80450e3a0e6430a828d0d9604ec34d85bb0b961c2c30694fd0a8610641e9406d8dee52d43b38bcb0d122e8a015c02b00da05dc0f382ef00521c041bd91cf110e1f6410f91b104ed087e1778079052e087c8d88a8c852f46c4547421f8b2a473c4459227092e169a03cd1cf110e1f641bd807883cf00a45e78bc91796079c380866f174505de0368aff0352450407b8173043e245c48a8bd1266613440dc8135006e05da13bc3e71525043e3b5810e843f473c44387d90e0245040b190e1006104168e788870fb201e638083e680db00a40368bbf17722ed48d88a850aa64b8441d8079177603dc1c681ca80f31d143ed8ba080db16740148179223643548a0803101b20d840828c0717e62f3c50e8c0917f61dac3a286890e0e01e4a188889102e01b49ec847d17d2124c1eb85690c762f642a18429052e04946cc410582f243541b0914123fa2bfc0828bc917ee24944938ba917de1d146fe943117e2483c445410582f243541b0911b01b200c48a091fd15fe06a40758bff179624a44958bfd0e0e37f43a28bf90a8e4b8441d883d0fbe47bc405862b0eca19ec08284a917ca311418d815c820b151c2ca810517ca113c353862d0afa0b941ae41058ed6138c31d92970eba1b1a075c49701d64acc40b883b1112505428b866f0ec61d145d140eb885e125c2ca93d908ee1a2428a851f27e22e8a015c02b00521bdc0758bcf176a2f240bc8ba3228200c431b8bca81d703ac1b0837f21aa05e45d040eb8e8a1bdc0149365110e22244468837102e1fc40448c0717e62efc0bc8a1d22364504018833501b22fec1cc8a4300f210ac3448297180211f45f4809b0aba18fa044c74526ca222c913855125c22ee4492892702f2446c8a0803101b22fbc636840f17c6437c546402b85de46c40158a87239e0dec19182cb006209cc541402b865e00c41b78c8e805300ac01480eb020a16b48de8089181646c454a81670fba2f42044c089043e471a044d1bd0e02022474985ad0b3e00c413b836f065509de19488f710da47bc13b431f9112205c18f432b98162ffc6f48bf6820b00ac01480eb065646f4018876f0b320224082856702da16bcac3836d00620dbc2b385af092605b404483ef0e021dbc88d80d9067e302c49c84e909822ffc1ec867f18f10cfe018831d02da446c06c8c130ace16bc249808907de1dbc19f8935180613a452184c110da2ff495991ef07b24bac8f6433f867e02221b6c49302da0fbc380889d142e2854274911b065223dc26080d910da44745074105a37a00c4044876f020a272454b8a95067f117c50441058062041450b8a1506de111c3408a02865700ac01491e1043f14bc8714105843e1c040828167235e0fcc3d194d717a1087e0828a971816059c15a836f01b904161938329152d040e1b78167235e52e43d140eb805200ac01891bd178602240758a050b5a3a4c5e08bbb093e10d45d040eba37a2f0c04480eb0ede2f0422f8ba081d750d422d40dd873e4aa48d7407b856a0dbc1429202805300ac04491bd005216b406e8b1516062c4c03d803081bb012401891bd01ba2a5c5e185ad18160db41938735141103762d691bd18162f0c0448567286600c42d78bf706ea133c6f48bfe80f71be419488f710da47bc79d8b00805300ac014856725f200c48de808900f6285c4f18a050dee285419483fa80f7159c2d7849325f200c48de859f00f62c0c1008bc301d602045dd84c1177101ee2b392f9006202241f791bd00f62c54589821f0aaa0ca41b790c080f7159c2d792f9006246f4044837500f603345e9407b82d2167c2aa86f900f60cfc2608bfd07b20384082407b8df20ca415a88f70f0218c2014d1bd00560cac0148a9714d22a1403d81030ede00c406e8a948207167c8de8a9701022a3437c80890aaa16cc2608a8f150e2e5c32b4029865602241f791bd0aae01cc0818b151606059c1f0937f0df21e0c10f876f232a359c0148b0c82070cac1e883bd232a040c5d58eaa877b0cac04491bd07790f468de80890ede0ef61e88030865746f4044859f142e278c4e4832b140a1554197843f0b661dbc0188a150f660dd430e83bc887f46f450b832f0df2022426c83fb14290f461e882010f522f0a1e8c165259a)) (q (ReplayFast.packedGroup 6 0xfdc76a82df05c63b5a25ec3a9075a3c1a214c215237a041407587451316231445285530852239c27889550e020dec473898b01d6082c4c0859527e6263c15d948f097913c64c5874502f20ef42b4897d07b2127486a911b06c2036467c89408853085408288c5237a10a44c544bd8b2a4c7a240c59707f510a61c081a70aa64c548a187b910762234075843f085111fe0b687d288df0eb427a845b8366164210ac46f08b646f408280eb0752262c45284a50e8a1c041bd8217130e151c10a446f88b615b408280eb003a005c4528955290a0ef447380ff1a55116e8de810508b603aa236c3a924aa23ba22dc3a9131649544c3859308b625f4a54820f1302263c22fc42f1f5d116e4c583a924aa261c2c9845b23de117c5f088e688bf15b41de91cf12a9116e4c5849d288a261a22cc45b12b1113e3dc888d0f6a205c33f8381171e11ea082d1bd08be11b422c80eb020a0fec3a2842f034e165c227410588b2117c23681a706ce03ac4d38105137e526445880e129124b3c06284931f1a0aa4499410588b20414467845f08da069c1b3846f12c205a418e848088df1a7407585cf0ba600842e4948506921c1c348867f05b236b420583311215117e22c810508be46f4467446d81d611644788105116e27ec4798017003a003c0108599290a237c1b185cf0b921a441c7867f1f111166075846f08da0ea422c925511de435c41d91ef08fe23cc241c369087d11fe0078021003a005c3b5874506d21d8c8e786f311be036ca42834911ae0cc46d9445986ce03ac1838be1094652442c9845888db041423788b706ce11b418344798752085a237c10501d60ea492a845f119a1d141b4846d23d220ec8f79431118111b607584a32922234a22fc59d290a46c222ec1790fa511661d492551371113e1b487b10a3620ba1f3c5650ee2495a15dc4e3259504161b48745184e03ac1d49255057623bc08288f121ae20ec8f7943111b904161b4800f0042007400b83e7020a237a1f3c76d07524954477817d001e00841f381610666054478583031e110aee1d4925506d21d1407591bd29620aec44688472862473c21f844f085225844cd8569077910a61d4925521ae10a42d4444f875249548de94b101d6113c24e85a8889f46f44a442bb8f0603ac1d4925506d21d14227845d0576266486b883b23de50c44a142bb8752495407591bd296241b41b487450e1e0e8c24e85a9107620fc8f793070eca50c43b1843f21fe19ec34386850df61164448894b0ed60d5c03b807311f622841a382bb0c7a029c3a886c886af0f6424e835688b30da43a283a924aa46f4a58849d0b5220ec8f787630df61d94342868721fe10fc8e7883f260e0f6438783a308b2224c3b5845f06af0d5c0c584030bc20cf4994445f875201dc47e863d26da3e9222ec7f1237a24cc2e8894888b7059c5ad91ce889f1e0c1d49255237a52c41b48569077a113c0828960889f0ea492a83690e8a03ac22784591116489c86b85a9094626e222cd1cf087e0802227c56907520eac3b594910c7616a4213883b00d647bc3b190ff0de6062c18d91f2887f1d149a94429a92226e21fdc3a924aa26da13bc07304ed0e9e1d483ad08c503ae4b780eb1196260c1d38c2711d90e9e07588cb130625bc1b483fb12b60c9c1d391dc87f710a41d3886d01d6232c4c183a902f20f9c4d983410dee156438c86d7295a290c4d643e78e0e0f9a1d3c429130647bc1fd88ed12de1d141b494b5239e1d8c4d9895b0de615941d3442981d6232c4c189af12de10a44d6843186660572214c98312de0ea492a91d11365106626c92ce87a301cc6e340eb87a2256c07588ed019a25ba1e8c98307a226bc2cc9485136647444b740eb87a226bc2b3859902da53bc20c895b1932446c3e9830501d510661e889af0ace05b42cc82ef237a561a1e8c3a9042e26b42c983d111da2f844b743d187a226cc37b83a9042e26b44c1922120da0d843a18763066a201a1e8c3a9042e26b42c9854707a21064476859d244241b4a4283610e864ee44ad44198752085c4d683d123d220ec1fdcb8712dd0fde76a8edb05ba0b847f343e78b321594a7743d1a92226c425784b5097626844cb94a911550ef638383a78b3a05e4a77436d8926522ca4743578a9e4c4a1a6ce4d1cc20994742433f84de3f22197c33b23990bd62ef83fd0c4907d611b953a8123152c1fb4055a516221c41b854b012213bc3ec8889110a1d140b3832f21b64bb47bb82f50ffe1b7c36c861700aa07d43e087c3106219a41d384310cfa194c1ab929e865746f461e4323923a4b6a116c22d03710a5e48c813d037109de1ec83b1085e556c9748476843f1d149b291f12831079e1d4925481d7159c91886cc8113036488d402b8062276401581e7043e022414b838d0396036407b827701d62a340828bb8852f05e488d914101b203ac5f78a8d0946094a075c4af01d6094c5474277979203ac5e5408982da446c910914101b20e34177829704ee022437b8bc9179618dc5d1429782da167462b9197290a3fc213bcbf701d62ffa10fc1e7005224c44998bf3179e087c549816d22d246c486f8ff118022fa48cb90fb1811087e34e821e83cf1a74014820b03ce24c45e790551526087e1998a1d2b2645f48d0420ba0da1d54a5341e783524d240a481e70b3a00a410f8a871176) (q (ReplayFast.packedGroup 6 0x1d141b49431129901b608280eb00aa01ec03688d52252498c45a89c508fe0b4447a406d80aa041403d9263295622d407589c5094e0ad41b481c3050a23d43f3839f08ba0c9c4b1406580da270423c88d5075252b42ae92632956271445a8333056a022447a8367034e03840324089a3c21d2c836406d8752085c46a808902920ccc1b4806c81130ea48c7407b80aa0414075808900f6106419489c1133e153c1918a9c86530154044807b084a0ca2223c8f10102269a212c0eb020a10642a884a3201616a220cc99d138a26fc24e9058865301ec08280890c8637c42e785c9137e03ac34887730cfe4312191c83b23de120a081c4a323d220fc983883d1016164c2a783d9085e0ec46a487ae80f7022402a8419020601ec08280eb133e0f6424f84830cfe221c44491b7102e4abc23d89ab01b2082c88d845d116a11fc0b1896311aa0c9c8d7407b820603ac194845d08fe0da4a5a867f110e2224983881710ca01ec44b8323118d01ee33f8341088e255c03d88a68653082c01482ab296a19fc44488650652265424c91a48653127c4fa4103a0da1d0c08280eb133a27141b486f70206082c4d4842b1295040e4e286f70aaa03ac1ec845d11660804194810308fe234a20cc59f0112015408280eb083223cc4e294b50102222c4d491c117aa234ca1986dd1165106602a810501d610644cf88f507b2127c241867f1112222c40b91c108f64abc5ea80e113562354a1988b48833173c04485c90d220414321805501d61064474849f0c3a52d433f94c7110e222485e88eb260e205c43284db0646226220cc0550b9e02242e48691020a190c075841901d6187433f8fa08833167c0408995296a2224445881723822f5446394330d9a229c24982b684ef3fec74d82632089022602a842508ea16b43b78419020a03ac13b943507b2167c44b88c911aa128421794b50102222445b881723c211dc297808884ef0414075827723a20f644d588b511ea125427e42778aae0414075845d23c216cca0d852f0926446c06c8459135622d413b89ba88b3155c1ec84d708ee15d4217845889af205c44494b488eb015408291d1133d109602a810501d610944cf899b0aa20da4a5a888b111a489c3f8953d132a52644538bb11245109621280eb093a153c02a8475020a16a442387f10ba241644a6447581d612740829059127510a606c8c6c884b10944d394990851117e1b295228853269c08289c101d60154458845f0852535c3f3442981d622c425081051382007400b894902020d9423a832912c205c4214911b11e110a60d384290e21117e25089c1119e0d04039845f129111d6a5d893288bf0d9414e80e327d61e7c1cf4425820a03ac02a8495085e27041ec808111e2109488d90d501b20d8423b9397103510964e0816302f21f744b043d1813e108a02ac425020a264c07580551316229425284d71fe9015621288a507a2240c0828993075217242e0805524c64be44be864708321dbc2ad8623290242d2212c0eb020a264c212898b0dee1d141e8845f1b8250cc4be898107b2125421793a70d12250222fc0eb020a264c212898b07a2240c00785cf0b92170400b88c50b5a263ca5586450d22187c33f897d014a01dc7094425820a264c07584750a4a117c21244758946125c28d445f8b2a082c4c0442593261bdc3a285510a0d0f46082899301d60f444528425118a11d44c5845f07524f1c4be849d0afa135e41d91ef09ae25022bec3a923d2085c4c3445f81d604141e888a5084a23142be84750b9e264c4c7898b0aa2025c1d485c90d22117c33f86431c2e25f22bec4750ee5149602488e688eb264c2cc856713da0124473816d2b0d10961e888a5020a03ac212898f08ea16b44c5451b9886260223ac98f188626042ca83a9278e25f44c986f708e9135e3a286f70d121d82212c4250d3a041407585cf0b92135c1f7864312821a543418fa08a1f143c9e294ac89af04144c9855907a222944be845f81d6041434e94ab1316128c2e789930b921a443b987450cfe4e04861888b09ae489ca0a8980884b1a741e888a5020a264c07583a90756185430e897d2956026c4c58427084a157426b89871302164c22f43d187a20156075898f094e04144c987450cfe4e04445922700aa3fd44c54055931e03ac08289930cfe1d149c08887260e222440b8865064625f444591c1094e146c2908055034e0e0407081c480ab03ac08289930cfe1d149c08887260e222440b8865064625f4084800f002e239c472906d08ba3f844aa80551301146e99d8fe113010c8e25385550c3a0f64191405586f61bdc3a284a7112a0ea41d1842f298e44c43ea897d01b24dc40e3874b02da52b44628055130d0f46082899301d6146c1e49215006225f408483a9001e007400b88e725f21dbc20c92e70ab6260406b88c50142520406483d08a37264c37b898b094a1d142928981085e146a292c3a9075a1014252874512fa11d42b7851b8faa250223ac4751281141e98f837f12810f261d483ab0ac6137c1e444fd834e0594a824429818a522210ac0e10e8a129c2274105842a46f4082898a842b085408288c508520854010800f075249540b080eb020a261c25291e9107e46dc2a980210ba60b6400785c102a22d8c36b916507ee0c6c0c3818302ce01c44aa8347120513c60d38bd687ef) (ReplayFast.packedGroup 6 0xc1a196c557065901962ab806480f701ec8dd42b389f20aca1e4c59509010f1617c82d4876710e443e429b875a0a6a1d1d42500a90e56a51805483eb00e40fa4371a62e01521b6d49300a90d5e14e829300610cf62ab93768653154c9a242438966090a15bc55311050ace29a94e0855f165c89d429b90de0152107c54f1539082e2a992c483f30cd448641c38ec2488c69641c18e0a182c8aa41a58b8a080a0a2c2af249504fe0a08509008a058208ac14522310416135826d1c59040e48d907c81d73f941368e4c815316f49c740779c4a38a416f8e2280df15ac04a819880db0e2443d406589424dea02ac06500de012402a896700ca01bc07588a300da25d425280a906e224fa036c8a312ce040c4618341046625ac03680768207159c2cf808112da27fc03bc2d112ed019602a807700ca25d483681030a5e1d3c8f0410380ee0154032897500de040c4618967068241b43a190d506c24d9444388370752156437b87190dae52b45218970820701dc032805512ea1724037870f02da16742b394ef0ba61c342d781a902da16742b394ef003a005c0e481c7060a0404093850c81cb2054443841680cb01dc032805512ce230c075806f020615441a081050b4a20ec8f780e4820b15441d483ad0ae216542c9896d12e248d420286d7053625da081c8c312d61274a00883f236e20dc41d85510752040c4a8817921aa446c1b0842882070f8497683f907fa3572032c05500ee259c03780eb02da488488d836101b20194636896a80cb01dc037870f08fe019408240e58dee24fc05bc68906e61d9a043c0011ebd01be037808700aa25d2043d1bd038501be0e1808700de02dc0758055092e165421783a9020637b4072876706c249544b886a101b2072a081c689127d03fe460894b041e250a073cff314fd039624b85950a2e147c2d185ab267502de02a896c80df021c0378077016e251407589a90946020a05bc06f01d6125c03b80b70106252a05bc0eb00ee125c2ca85a710762dac24b85950b4e20ec95981f9128101de02a88e280df02dc04381c301d60aeca47810301fe03ac0e18087016e0aeca47810300de021c0e180b70576523c03b899512ae165420d407781d60aeca478083280220ec966893c80df0aec34e83a3022a154c0b281c100ee081404186870d0a0dd492285a910e621c441d883d107e222c5bc8b8110164c1ca9080e708e611c42b981a50df6250c448894506ae04fc037840107661c6a03bc1650aa60e8c04186870d0a0dd492285a910e621c441d883d107e222c5bc8b8110164c1ca9080e701ca11cc2388573034a1bec03b8907120a223c09f835700de4dac1d9840080ef0cf40c580771285045608a81c18106250208ac1150106230208ac56d01065334a42834911f60cc46ab4103822a07043d7810283830aec0418942822b0aec47587af11d103b6a00851d107502de04381c3016e03b2081c083128903fe34488dc81db040c00b801d01fe03b42cf805501d60ea41d581c109ce15a431d842700d6238c1d49255094a25b44b891e9108e1e8408a80c9122d07061d49255094a4b2c47180e11d6625b44b883b112d5061e1d88942820703ac07684a50b3e0ea41d584eb030e038447588f311ce11b415a810323d223a4420867f0ad2108443291be830f167c2758017003a03fc07580ed094a01542e785c912ee1a4433f8eb4816f070c04380b6827f4ca42f085dd089902de02a896701da01544b6859501d612940c388c3016e20ec8f7813f0ed60ea492a89710b3e07044a883bd0ad225ac2739534838347b43a1906c830f01544b6859d01d652144a8896707be24fa09fc0eb01da12942cf805507520eac275897706da082c4b588410ad2108443286150c8223fc1599292810703a4344838901060702076c0551145021e0e1813f00aa03ac45184a5065225dc1b6896b041620fc8db82b7118603b44718187010d03b62a9856907520eac1de895101da23fc32083c5084d0ade0758055027e228c1948977094a082c41d92b322860adc14288e306c248821b6c59f00aa03ac45184a507de13b402a8977114603ac00e8017127e04049c3935e865304fc02a88a301d6259c48b832912d60aa41ca854f094a079c4b8859306da230c2b683c911c6488483683bd06c21d0c9dc895087930e5441d80e116f10e56252820b8752082a1b6c8470f4206f4071893e86531354965420ba3d249544b8413f80aa04fc4b341878d0624fa09fc055027e230c2a9949900f625ac9039401107620fc42091b710ca061c0b2820b11c5061e8f792b300aa03ac1d48329030e4d440a4948712e10ca603d896b07b2529c332949912ee19fca4f83950d5104fe02a80eb12ce52644bb94a912d612741d4821712e247a441d91ef25660f6409f895106de527a09fd49912ee52a44b5849d0752085c4b891e91076164c06a856d077a2dac1d483ad0ada52a487794cd11d201ac46b854f093a04fc232883f09ba4c1c479862125b50c8e1d483ad09b61192043c16501c212940418086838701544bc410580f615441d4821701320db4a508615066a041441f88370e2e1c7437086f912b90416a0a91e9134901ee06a84bc80cb15aca668dc080ab01548e8806480db0ea400783ab002e158c1e484df07a10196082805500da2704075807b00ca26ec86b883b23de)))) (q (q (ReplayFast.packedGroup 6 0x16bc67f8d0109261af404682d119ea530c66d8435185d02e664b8cbf01720c6c1a483451a022e4c2b392f9261a33fa05cc9a3134a32fc2b3817101720d8461792f9237a16bc67f8d01092610d414f818d19b6187c7628b928d8746f468046bda37a012468046bb853e30ba2bcd1ed064e45f2186c57919e90c2e185830d042115d62ba93a68d6b0e0421f44298ace05b40cc406380c614c42c8842915a51ace1338e048d533bb482f82e5209507e60fc833306622a0227ec5531d410d3627e902f069a098c7f2457981ee1344246884b0b1a15e2238c6a90d3609ac23846a985b60b7c85546a585da4142351cd331ae20b946c0469f9ae634d41728d828d37392c7e3826d1fb11a667d682ed1d9d1a56027860327bd122e1d6848a89130eac1d6848900a9191e4a78ab2806700cc5fd8bef09522f92245c3ab09160152322c6451da518d60f0828e8917134424545f58c8e17d20f4c56d03d2470c31a8f9a8d1702d4a3b4687a0963f5c135907e8d0b1b8455c45f58bea3f2233ec24d06fe4062312c561044d0506abf83170282216a302c6050c4919b6000866f0cda3d7a337c0011e9919b612e8f28820b19b40828f2904d238fa336cf1b16fa38ca294c4750a5119a612a80bb017e071a034c745049a0dfc034927a8ccf00e4a348c0d0e71089e88982268cb72f341c08b0e844b00e411291508caf0bac744465583c616fcab2460b84ae09542de916688f3182c708916488ef11e423b4227844e48a2329d085211e0b7c854464b84ba09a4735462f8c5e3f52294c5290c9609bc52c464b9c92099472e46258c4a3f2a323d4971f7609847f246458bde098476c44c79e02131c76e46439afe09b46b7463f8e8a069c1c093e517a918e60f08fd48c6f44242c846318c6218dc77682e1209518de17382db1dd518c67e4942f1da518be81082631ced18b683c826f1ced179e2f38e708c4b418c13290188c470b7c6b846199cae3f5412f8fc48be311fc2f840eb81d63f2230bc26d1fc9183e78a860d8c1a0ba41758edc8c1b3c241768fe88c1716f42df923d04b1181e8488f0305da3f7a302c6051fda097481c460584c24f9a300c5fd17bd17fe84f93fb1d1117e61328ef48beb525480b45f1822a16422f7cee51dc209ac76845eda7f63c4a2f3ce8b04d6393a2f2c28d210209ac1348e9a8bb713042d945d197c2164c04645cb811e065a2e2c0e319f116de16a87410da63e6a2d1c1a92669162e2b8821a8afb0aac5af452988ea3f4480d82631ce5149615482a31401146e873955e8a1347548c143e18c7243721bec3e106fa0ddc1c18b2886fb0df459145078a0e14247de82671c9d142613782651cc5141e7458fed04c640e227ec34d04ce09bc7dd44f789ee13f482882db1fa513f617482df1f8d13de82f8fc905c6412a276c33115410ee6a5692fd2b4900be2f3802f077113ae11f82be824304849fc44e7800238fc7a682631e51137e2af854289af0c0c2a144d59fde0b6c84444c79fd20b747ee40038efa000a250c52f09424a7225ec33b281512862f7873e879f49fc0cc43cd8e8a0da41cd91e50f8e1fba054c3cf01520f320d2c0110349126620a92b0890b14d4293819e87bf0ff41ef44818252449a23fc4f709f20b62144c03509ea13e4058828888f7149c2944147836e008c0da814688f3536c803825f205d11dea6d905a88eb11d4134826d04be3efa23ac4751ca20974732447584c209ac723447384d209b46be447185d2358a236cf6716ee336a22ec4b70976337a22cc4f30b2111365bc883a8853166c29884850b210c961cf91b30ec9061e384918a82370f3440190ce81bb0ccc06e40ff864a252407f8941023625342499059127d046e02a811b01fe13244a184c3128a0ea492a894707621dac7ca40ff864a252408d818701fe25349658943095210a207fc1871282046c1d680550756122c19289490d3a4b3c4a284b10952228407f80f7273623720c3c11b064a25244a092cf128a16540c3894d0aa2168c41d91ef296a24fa0c3c11b259e25141d492550ed64b2c4a38187216510a61b68944884b015420cc4cd24550c9602a811b099a0ea496788570ede498c4a2894712860ec485984ad27a6228208dc94100aa046c1d583ad0b9e17243498489098e250c2608945072a228400b801d074603f41d4800f064a2304050807320da376c6f283b1128e1d2ca564325864a1e648f7811b072a005c00e83a301fa01542cd816d0ace53bc379922120da0d843a18762864b046c1ca894b083201541d583ad0b9e172434984890982251424988a10746036408c80c91221046e19288dd023617242e7894900aa0eb41d58693091213144a2859517c224fa192c11b00aa03dc1d14145803a005c07e83a2823724fc4a488a1129612ec1d48429129a051408d90d123d2230410b8946823715a421289411142252c1d483ab003a005c42387f10f420e8c06c80fd02360ef4035893d2966109c192864111f50516214894d129222844a08425129612ec4a1820f108e1e840f389470b260e8c450801d002e036407e811b028a06f403588fb118205b463a44299296252445084bb20b22502212c425131e250415088a4884b10644a5829d1165106614f82b5114110161fe83ba880307845cd43f986ea181a1f0d45314a50f7e01690f887a32e9c50e430786ce) (ReplayFast.packedGroup 6 0x32a401ca55096a292a3ffc3350e211fee19a91368fcb0f2c4af8a128fbb153414046618cc245e23edccdd19ca12ac67b47d9957e020455a47d3949232ec1198ccc843b2b7410e8ad48f8f309c657474b834e1d2a1b5cb4d06d62d523e1cb7319851ef6561808115991ede4ef808113a91ed689e85908f6700d49c4446386d2279a1e9c3d3167e0da459943d386ea0e04642425b84b62cb41b48b3884b70dd41c08c7c8083198c231846700820f4c2de825a8f6305e433447af990e012459447a380023e9a322c3812b3517e63d184e68bdf19142f7825d0bf11ea66438c8518f631fc3d2c2ad082d1e8e456866c8f3f000476446b58e8a565444286b4846b01cc2ab9307236e08d230bc2690c2d1e6e3fc91510086065a3ccce5105c639ea3cbca49148228f41078a468f2b2d0459d8b37041e2cfa143c2870ec91e4e60491991116470402f8a1c842b320410a8cc68f232a64614478999a60124046442b990a32e46618ccb18521d1421543d587aa1a0433f8c2287ab0f54665440788663b2a1c2c385182d08d69ba8234863f0dfc18f410d9a5e4e62072c61d0aaa12e437b81c301ca0f6420b9307021a101a107c6f70cfe1e241ec820e8f131bdc30e80e507b2306a3c0c175281d0e8e02a80f709160e8a3abcb2b0eae2cb23bec49f082f187420b4777886e0922295c4a70c3a14aa38ccce30e311d5e5db8b2e8d570a7ca8644c98ab60ea402a837124521d5ca1044178cfe1aac43092b323de105a247c489091d10162f084048943084c880402f889600ba1d9c54109410de626483b282ff15540bf43778b2e46e2063c027018d011e1bc804684e70ddc139444f8e8a113a2f1c54d23b5014e2f180528eeb0e043d8477182a2389a364c2b50d91143e889850e8db308046358c6f18ca10fc62642a3aa061b641518c0a8ecf0cccad745fb8d1217ea3b0d2f3079d091e2cd870b048d125e344849686b70d6c38dc42f0e350f3e0b691fd079d1d565a883d9168d1d4615a82f686030eac1d683008e970d9c8fa41d983b2516239ac33304151cb61b992de8e3b0154268848884f709ec5bc471b892a4ce2271c63b09c516ae8fc8f66892f125c2d593da887f0da4a02843e8e2f0ccc28bd1e50736148c28b92aa863f1a2418f94308b5716ac2d34711866629d2386c37306d2307a37ec36906ea2cd2271c09909c63eda17bc37505ed1be614880868deb0c741988b748b1305b42ce81b10bfa162401146f186e631ca0e6c63b0ad2142a053c347014d02de1b98689016e0734a18451da2c211aa13dc27b0a391b7e18e917c8dbb1c1c37846c380ce0c52308d2ef23661b0a193c16f010a067a0c5c327031516262c48a5e80cf150c308806682ef1a041b981768db3540c5cf436b87622d1a0b5c16b189a0dac60f46cf8d9e0a741548bb28d9f28841488a168a4b14941e58a168d97130499b43c7864e0f1c8e9416b86ca0d8c60a4013802605ac48f46c9853a2c72363c149120116262c481c68d8b127456b46c3853e0dac1ce46bd8fd20e5a35dc29f095e1aaa2fec1b101f6008a2fdc0e31a5911463f585232621090e121880f08a116b642788388b0f12e407293070ab201cc5b6452b87b214aa2bec51f273915e60b7819e8aef15dc6838681186515de344867f186d10ae1bf842a866f0cdc96a4215842a1b72030c67f00c1070e33f81c28a570a844bf4519970e20ec29585190a2e43aa2bac36518e514561a487071f3506260c4933c88db19a4126866e88c304447aa443586fe087a1ffc2910af90c962f985fd0e790c4e14888ae8603124402a418b86de154c1cd830108c1044e2a991ed064e15e40b38887111646dc913818b022616a205cc0b9197d0c361c4868116b90c062b88f38841f15dc2ba418da80e03920c4c2b50bf50016002811881bb0ccc1d040b9992e083c67a8189011a1d145648c67017233f425280dd169205e41b4818d223616a461780d90a2a33e2107c745041e02e45648c66841f1d1467e8ac918ce062404683690e8a063423680dd169205e4617829d115e0c4c680867b0d0215a43838cff2662161c057418d908e1fc46398c2e83131d1406e8b490312336c0c6820f19fa0c0467a80f72282363c0bc8adb08c2319a180c74506d21274a00883b23de50c4617420f8d7616b467f418d8312336c0c68cfd01ba2d247498cf50e8a0da41ce83130fce19fc8f78cff296a3564680418d8e8a0da406e8b490a9e0e7418987ef0cf6489c10785a919fe1274186418981ba2d243a28369134a268c86f8adb08c2319c0bc8bf1228230bc199829119ea1a2419240dd831a33fc06e8c67031233f41ba830115b630bc34087350a3a20ec1078cdb06624cbc5c94301831a33fc0c48cfd06ea21cc922888b0f6e30ba0c6cc97031a34043b580dd18ce1c1c1ba81a7170e1ec43a28c270fce49dc1ae8adb07360b6c8d580db22be3cba0c6d1d1192d062605c8c6701bb033464b40b9831a2b6c36180b9011a16b467f8559068244a46178cdb192e18740c440b981722d2406e829d185d02e636180b915b60c0467f83ff185d0c0637b80b915b60d0461791950eee33d206ec0dd1a0244340c68ada81bb0dd43b682b90926037467f92630602133466d8b9319ea01d4070882b2b3903761ba82d119ea56ec66d943515b6059406e418d81722d242b392f9237a)) (q (ReplayFast.packedGroup 6 0xdec55446458cc611620b7c5990ace05bc366452b8702219a28ec0911ee61914437444f834e113c0e244b390c227a2241c51d06990c0e5608303158912060348a9a88c72b142958a9a887728ec3a589f2884f32844158b3286570dd423141cf94aa0aa45fa41738d122b9a048c1730ace1dbc36687590eb61d3c3b68029012210a428692211b1e06dc05d838d068a317424085288123499c36684930ace166419582ab012250cc89484cf084e05c44f68199033e052418d84830d7e10ec5aa8755169a073c5a34483a25201241ba83990fce1fa495991ef0c5612cc2418ce91a12309467d44b3994632749578c92884f0aaca29842700920cd421dc89f0ead109e36c86df0d550246155809102e206640cf81b703660d1462e868481230aaca29838f02de0c6c1cc84b30fce1fac8f78837084e473c59a80911661109e59094b5164d05be0cb819f02b206dc0d9846f0a6a14fc0b785910cc6141c0eb9113136a201421d8427149912ce15583990fce1fac41b92cd055612cc17b8c4c8967227c37b9247188d0cae93385670b3212cca19832b02e227b40cc819f02920c6c3658b5916a64a345a546cba25201246888d0519e60a8c64f432b87a6499c2b39123071e0804195804921b232ba259d267096605c40cc819f036e06cc1a28c5d054e1a1616385a38a52198c2c88d6d1b2a09bc68c44b387a6448c1c7820104e20cae5ac8b5318aa1b84843427182d21c045b2417382e61dbc2d1875b0e9e1db4014827106560aac259833302d73a4c8948685093e1f9c1cc8361193205aa24fd2b323de1aac0bc911b01b2127a355c6d902d61c048e793d719451a16749912909b620cc38680d907321f9c95991ef093f127c8d084831869127e6518c930cfe127c75844b386660aac23ac1a90b32223a195c029195e01e4100817908da0caa138c3330ede1db42fc82710eb61bf423a87c70cd60e447c3427185561db43a7875b0eb21bf41ce87e70fd21f2440583330d0a0a1423d87c70966032433582711f9a3ea4176851688f74b0c3658433036a11ea142c6fd050a1aaa3e3cc9d236a2d32355cb5105ee328a342ca3b236a27ca2fcc7c716b1170e3f38cce8b4705cc3b7876d15ea2afc014836905560f9455785a302f2446c55380d90d02093433991a08b471dbc3b68af505562afc26bc2f714e911d63ad80d509b6115442281b92796254c09a4305a226141a181c6f7031905ce2fc870f0ede16643ac875b0e9e00a445781a920da11d4181834103aa44a457f8e930c8e05cc279855b0b46143c22c83b909f6198c2dd85c3069a0fb40778351060a135a0b9c66b22520d04155870f0b3205cc64c836107321fac41b86f70d56227c47b8c1882e706a41a890e32aa636ac0b981b702c2164402186630699191e155889f19121df464a41d583aa0c0e23a906d03521c3c2cc88a10cd60cd4459912915fe0c0c450866b0d0a0a5c44f8647216d22ce15581a90b3222e4342850f2b4a11640db8663116522e616190768d0b227c3424475a0da06a4387859908ea0d0445c912915fe2304181c5a30a1e569422c83b909f6055c33185c300460d3407791fd06060d42460c8bd2252232c64c836106821bdc46094b5111a1fc41cc829127fa30da465d12906821bdc10080791183329c5b78c90917b0d0464d8369296a22343f88399052230c245cc47503ab0d04387859903a922ce161852883ab06a443e835102f219a416181d488eb41b40d48599157a23441b494b5066a221c44688370fe2290c1cc94bb15da27748a4850f08b237ac3318474915f1dbc43b48ab913e279a450cab5066a227a43bc74f0eb61d642cc88770a1e56940db81b308b2198c273489f86d22a7a44ec6e102a22c922fcc76f0eb61d3c01484550bf11d2e0b2874a912b023444a94b51137221c44cc8371485225637b8a390d562862448cfe105522244449c36910b9224655c8abd15660cd4370861d0efa2bec55b83610982212a22ac74f0eb216642ad92292b4a16bc22a8719836611622fcc6f70e1e166443b81a91fc24f442fc885906822d9c38c82a9111f21f41a8817911070b0c334808690fb3dec6aa955f00011c660468a390dc20aac38c485990fa21622fccfe1035203548e384db08d614bc02091130bf121f637b82a910fa0da4a5a91b3176121f655c83350dc21c6243bc87706822d9c43d82a9055628e40248b3290f70d045b385590dee443438c86e1166121de43b82a9055621640248a7290ef1bdc8e88a6b15720dd42a583350dc256c243ac6f70102544c63e486f9652219e1bf8b1a90c30e0451644fb836e13ea42ed28f296921668e889ce90af0a444e547bd8f7a29b2359c6b31b8921460db84e68d671acc6f9484ba1aa14bc2d7483390ce16ba418ca990fce1bc2417c16506ea0e743f591b71f025402416cac51676102465e481d949232ec2568cc48f6f1edc4e34495892a09941318e9690374104733826f1f8112567fb82671ca51016016840485a7339c6788d03092a342a0a1c14305a51f6e66c87da80bb0044963405980b20172403c0392a75200e027880689bf001c401419383264552065c4f309bd02ae055810b01951bb6376911a902b05d418a480f96fe263a023c169008d201e013807c88bb08bc0ff444b889612c422e48038b7607fa225c803095e293a065c5dd0896) (q (ReplayFast.packedGroup 6 0x1bdc107837d96562cb45b78b3083ab1b34249859f013a530c42681d501020dd41a8c0b905130cd41cc88990fd5075619a81d5041f0da41a841d5965e2cb4599880d15f10686014876f0e9e1d6c02e86cd0926159c00d847b09a6075419a8b67034228bc519820f147106861ba86f723ca0e6c2bf857b0fce1fac0d08427106e23dc64541d583aa0a2419a8351a96a22343f8889f297627c2144c9e716562cbc59982a90ef907561b483d31656083c59740d3844e45241dc84fb01a50106894809101aa136c422846b00824d248898483267e509c11e852880bb006c3b788770051006e04885990352017436692211b1e0d84093876f0eb61d3c60980290176075404e80951fc20b1c3fc852900360a2411541d5866a1bdc44a82a907321f9c3f591ef106e52d45218c8d11ee329a02ec05d024b00a43ad8e9300aa024409a81a9222a0e340bc911b23fa049c092811f0b5e14a40dc852d03ae00e43fc82250caa08dc40a405d812200549318fe10eb21d6c3a781d5005100560d48015002e388200ac1a91c420174003801500ae1bb21a1c5590dee1dc4370858a86074c041cd845123c9034e09885bd01a5086e3b68b40839708f41634147894e471209ec1e1173d04d60e581271095034e28d8528819f069c35a40918eda034c067831b01221dbc66b906b06060e12069c1472252033c18d80910ede16643ac875b0e9e1db401880d3026a13ccacc83432b4a0ee41be81b30b7610a488b866b06a104d6894831b026a10ac2678e93020e178c10d866b0092553c89b8cd3027a50a2215c31b026a44a42cc837d085219acaa78d5f03664f042c8865d06a110a619d8cc486fb2b345618ac12b7a2b1209ac1350dbe1eba069c09100621d6c0a391290ede136c06a94c108d64cdc02091130d2e0f54069435187aa3e9a12dc33b199905be12d89d0828f033c18d816f026a02440a389d106761db452441478122033c18d816f026a1dbc1a88acb0eda051a1a8c09100620ab40b781a90ede16643ad874f058619120b7c351019e0c6c048876f0b3e00c43ac875b0e9e1db40b78303070a1ef410d8875198a321c31f866b05be3ea21a8c76d06a23f84067831b01221dbc018875b0e9e11ec214813506f910a6018831b02de0c0c1bec385067627445608ac513ae1e920b7c03106360df4153838f02dd0e160a38aca86a302443b78cd714923f8465d84b9019e321c3ad874f08aa11ec6698ccd0e8a0f641a883610b8a30aa1a8c03114920c6c1a885672442415c1be816e86a30a9c5668c9902a2019410d431f947601e451543038ace415a153c7bb18b5096e19d8a4884370cec5a041478676335a09ac5670a19041e566804914d9033e048876f019e041c09a91291d2632e46658c85043603540a3421b81221dbc067898f131a04d408381a903723fc45658e93225232143ad876d0052335c37b807904021ec434b842b07aa136c235911301a5051e6618c2902771d1418f4135820e02443b780cf190a1d1409a81b708522b2c3ac875b0e9e1db4ad28cd719a2554437b86e127fa086c661847b07a904d604880cf0ede321452381070eb61d3c3b68029027604d41a8817908da30a209dc2c308c1041e048876f019e2cfc048876f019e167c3b68cd7190a02048cc8cc3110e115441b8a4319a1033e3b680ce81a7125440d40cf820e06a41c280910ede1d643ad874f005241b409d912915fe096c0db80d3019e10a41a88355193205e417c88ad0b62051a12dce9320da06a40dc825b06a21ec434b83d50f45096e8948ff1286625ea09dc029027606dc21495a506a232641b08685055a11d209dc029026a0d440bc82c30cd2142209ad221054e0e32083c38501221dbc3ad874f0eda00a412d87af026a041c06a85e30cd60e442958f86826b1db412d80910f5e44a43b787590eb600a422a95990772178c2dd85bd0cd61a441c8852b07aa429a083c7af22521b7c1aa8107046204ec0998493099e136c06c83030bc604d459e9533168104d602481650702113c66641078f5e1b7c01485990722041c2f1866b0a5636d489a8506820f4f2c26d8467086e04d4422911f020d1b7ea1985e30d9a133c2498567225204243ca80490f12069c35a8ccc8db32ce443a8cc48d57059480287d284b71dbc04887590eb61d3c3b6802904b606dcad285a305861aaa181c30315991aae15681b50b3219160438d4f2abd096e3b782c304b514763938f6f05da3c72287c66304b211a42de87a684b700a43a7875b0eb2166412d95a50a1e06cc322852884b71dbc1c2875b0e9e00a404887590eda1aac153851d2226168c9a5866b0db206e40d1858d08d2096a36cc0290eb602443b683850ede1d3c3ac86ab054e147486593c104b214222d1c4b30d091476082802884b7096c28e42a78b32159c0b8834503320a9c16381b318ba168a355c351071e0df42b392670d56471c2f1866b1f0d1aae1a886cd06fa0e3c2cc86850d5606dc0da941f0456164401f866305861812355c2c30d551b2e6ca84731a491aae1c7837d1eae38dc0888dd88d0b28b4524808d11364a2a1c2c385035216643ad874f10fa00a21c2c3910709178e66280491671148e5718a488387148c0e1451d967202e42f18ac2870b147404881a91932486c7b986850d560e1461f46ab86fe01e460744619bae118471a46859562) (ReplayFast.packedGroup 6 0x2cea030c00d1c2a32ec2ac80d300c9014600681310036017402880730d3a00c4161806080a300348f085650ab616cc260801b00ba385465d8cb3003e32d200dc00d24ba038404a805d003601040728b5100a22c7a072c165066601cc2ab93032b5d006e03985570682006a070c09500ba0ad40068e150ff656bc3f58837236e034c070874b192632342ac828081c32d1c44e8b4281a70034a0d40cf8e9644346494095801a04c402e956f001a478429781a903920d840e380d90aca156c2d984c109260ad470a87fb072e1fb43ce8119018a08b2032cb37197632cc65a81650dc20cbc19d81510ae64b148788bd680bb003406785b50982124c1f380951c2a0f4c02e8cb9190a2cfc665835304660b74032405d8b86109c5c38745168a01cc02e40cf812a28440a380290bf20aa488688931665029643d82a90051025600685b323c214bc0d481c70a4e166401480bb00023eac048c45724b501861568dfe80a30a84341814c808300342ed401f867619fc1a1401b897256bc1f9861d0afa1faa006c76d003e44a4020809100360034028808f29d61b3426784e50926049c2b3859f0f2a01243e186df190d01463b6912915822b0c2cf87bd159a04d47498361158a0f647498ac50dee44cc3b78aca803f01440e7876d0122014436680410932006c2cc859f0eb61d3c3b78031003e25ec04a8523014a032403087c3010219ac65d8cd3076236ec3d98e8e80c3018459f40a59962331405c8b39198631f42a484e0812b41b4274401f803600c43b7874f0eb6014402080910b32167c04e809529860a9416384150a46029400f87c30cd6558c6ca9388803f2cec59e8b3f0b2e007a052ccc501722ce46618c7d1706152c30f871480a31db4020800d0036167c02887bc8083003400d80412866471c2b28125020d01063b6876f001a006c04887590eb611541b88031008202942b386cd2586124c26980cf01a6292465d8c87199a1d141c080e10386113a069c4930062039406981b703aa06ec01887970f52069c8cc8381110a49dc19f824b021b0e4428340e5819e1e5c3d487450fae314c0728c4e81a7033c01881a1054a0b1c20f91110ff23bcc7e782ed20e5033e0dd8cd7148e32e46428cd119960f4c945855512d21b84070810d110a22241008b8b0c56205c0d08779029215bc28240a5959a2ac437b81a70901010600d876f00621d6c1b8874f0eb2003404885990082159c36692c30926134c3ca81a9082a363c14682a50176024c0fc81b70456472423f8d4b046e09743514041826229b201bc13f1999003600d80910b3200343ac875b0e9e00c401b912900820294279855b01a50296894801b00621db43ad8091256204942f187af0cd601840248cd319760ec406784ab199a133c858406184362cdc87d8b3c808300dc3b6876f0036335c0248125167d00de00d80310eda1d3c3ad800d0ede05f404885990b3e014429181470db219ac0648d5f0f6638fa00fc42f0cfe090a006c17d003602440309129238e0354a6084db064600342968565006e1ddc9d7875b08d6143c99f81610062444c052801f008214a418d82a704522052030c76f02fa006c048806b02621d6c3a7876d08aa00c47f0847b028e06b40e582ad042a1aac12d84a700c1072e0b785a2835b086c4f48b3b0b0e2cda0a3ccd7137a2cfa09fc4f1228a051a098cfe1002904b6a7194491029003606a9349001a16340038248816306dc8cb405181220054a6180550eb21d3c1dc80b0803702442cc801b00a2072c3b7813f0d9a025c098812d0eb61d3c3b680290dfa0a8c1c881ac827f1dbc0e580512252006c048806b027e1d6c3b68029060a0aac2289599099e4ac41b5835f15b22b8457784ab0cd62da21b5cb47169a0dac255866b21611146215835f157e2b64574843f15c110ae59a8b4716a210fc5a6435f870a20ba182c5f915e904fe0e580510036471c06a84db298214b429785650eb600a4422846b008206e409f831b289a316a006d3490b1a22040068248824f1b340938d8e83970494028c01b012216643ad874f0ede1db4014830503961b3420a82c30dfa0c141c88050867f1d141af40519b1606b401a8050835b418c738833f04de099c0d68fcb203200e4a7844158ede0b0c6c780bb0e9e41b40d486cd0eb61d64048859903f200d40db822b08fe34dc6c282e51b2d07e60d48029037214a40eb87f903aa027427441cb80361dbc3b68029060a1d3c3ad8759012216640fc81b308de0ee41c28645039621f21dcc037002a158ca6185af082a48a40b0933f2782007c08086ec83f3006c3b7876d00520c143a7875b0122166405881f9070b1bf41ce87e706661c445c38abe867f362c73890630b22099c331901883f30b0c32281b51eaa041411b81f8816316640d4801503723f8401a80d7271202c429a911a860b33041548a6683f307e41aa85250ff2416c19f8e6e8607119c235866306090a2669c8d9f05c235e2107c26f1f95075601b81d70ff20754045899083ab444c9db8468834305c41a2819a80bb0ccc181401b81221664387801b00ba1b340e781a12252012404b808f010a1394098812d0c921afc1ca875b0e9e00a43fc852903b6198c88785910d96348c1368d92839f1d6493341a180ba006c048859f0ede00a40d081d5041e02041ba80b905120aac0e7420f866a))))) (q (q (q (ReplayFast.packedGroup 6 0x2340188b77107647bc959814d161e363c06c80b717590a160a68b0f1b1e0364497892d21be415407b8be7017208541ad8bf8829b05345de80cd179905360a68c050e0e06ec5e6865b050a00c404a835307360b24198840b03c90a165e68a91184e00c20a6c049011a4c3c5de92b90f1e55f45488031058a07949978be716ee20ec54c8bac808b13141ed9233008a0532140c84907fe079212dc70b0b8e559418a424982e2379a0e5c1cb1d81076614a8681049a46841bf8672828305c40ec814084870ba47d6416f9ffa43241378e9e828305c40a0830e8273124c09c816e846b2b940748aa284670154265848884130ea4919805482e705cc55240879fbe380c1048086845b12fc203422ba64a1e02114c6331511086e1d583a90841022e045857880cf0c5c6c68d8b00cd08666c48d8700cd08562ca85930171011e3a28701008d083e8338e0b02223a320fcce191c1e13fc6e641ef904e20fa0f4c235107d07561868ba2839f55c4403819683970ba475b41c38b92173c349848883471a5c69e40e381c6068a0d7c3490e0e31120d6c3cf02da16740d792f3038e0b5407b85c70da6004a0d1c4a50d12039a0d0c31b294906360c684a30d89063657384b515a105f619584b282270dbc089416f8fb60b4a0b5c3490db905861468470829b2e9490041478b2a125a009c4f9002504fe109869482771dac0f440d181a21d22031c53700c504d693b86bc82630dd4052412780023e1a092c24d0e8a0d9414886812342221444492770f9a117c14581a3160d02561ba809482474cb419f411d86a60b2420587e482332f843048b14820f27243788a8281cb09b410740e18bca18b484040df8c5e192c30c40d386d214aa067ce6b04de3f12054c6890ce650c2052c39d012b1f9c1fc914323de15cc2b891ca80d31bdc1bf80690ae6087a048c74701be07ba043d00d1f6208646f7406f82da4bcc03785fc80c30aa43e8405d8dae499c652405180023eaa00fc23d0e7d006e0a88eee801b17dc1e180a90a0d00168de800d0036007ca1a800511f24f4ca0d85b3092600a4894805100ba334c6778d111a1210fc654405d80a244a42cb806115ea2ba402e8ad880c344a4028815100c219ac0438c25055e207c2179143199a328c90e849f0855021e8948cbb0ff6324c15591b502d610aa030cd0d19e632bc09d8c3c80bb0ec433f866b07b22022028cae1198a34140308333055605aa002c00d0036001400f943514ae277c51d831f0052292461389f323c206a40bc855b0ac60a5c5108669011a55d4528401f800a006c0068051005250d402e912911f24f4ca0d8049010e20b459e8a6d003e2cfa043c6f70ffe0df4a5a889f110e440c5a9405da86a167c3db8ae32836156419d808d02a21b8437b8d5300b901460069435003616cc8f081a90a5e156c2b181c9038e0d8402888f927a604a409181b902924454014869701220f542bb928d010d024683d8e9d04be411a043c33506a2191c45e8b7a80a300348f0852f035207241b085630036156c2a29435000a01440b7868480a31bdc046805d010e01444e94087aa66023202eca31002b0cd462f4005801a50d4006941b000a0054566800d26e232ec0398109003620746628cd30a9a0ec40a88c25104a20a48958783080614844104015800a003400a937115820174a0d8ac680bb006c56184ad0a960ec401886e1019244bc2298ac50cd646545654015800a003402e941b081254cc0848b3d23c2158c00a956f1969017600d800d0b3e31f437b86d923c206a4297855b039202e41b0928b110e20dc2149246800b006c006805d000a2afc54b82a909ae2a5c5708abf23c206a4297855b0ac60a5c0e38aef15b202ec1d8903d049a2a9a002c05d0036003401482a9000a018406486fd070a0e5c3f387ed0f3a021c04880cf168d0246039811c810f498cadd82850bf10016199800480c30ccc3e3405d8036003402e80290552167c44987d914d60cd4002c2a923c20014297879d21aa1fb4869405d80520aa41a0801b001a0e843f6879d000a506c0524005821216cc8f084930a5e446c06c80bb0009014619a8b6e80370034a1a801a80831c1c0b883490629006e00693cd003500de19a837524b2290a00dc00d24ba006c01b800d149201040b78a411c2a28f437b9379031a291a01bc00d24ba006c006803713be00a44e7805101a602343708811138d014619a8e1513a616cc8f081a909b214bc2ad81c913ba02341b0861d1729012e1488a18806f006c01b80291422012c155843b068253fc455404b860a27c49908a38806f006c00685990b6647840d484d90a4e14bc88d8037012202ec16180290556021a01bc00d23c2156c53383411129006e006925d001a385400d803715822b3402585b30982118a025c037003600349bc8aca806f46f401b800d1c2a006c02089d700520ad402e804b00a20b440328ab680a30144538405d805200dc15a869d001a16642d991e10352149c29780911105012e0258ad080a3105c53a404b85a229ba01bc01b001a00dc01491bd0552014402e8065157a012c030406585520bda030cabf0aaa216202eca75112629aa028c5b323c213642ad889115e900de0068e1526f22b5a00dc00d24ba00342ed805d003600c4028800d1c2a018425c8073055a1a7403287a928d600da032cb410b0e) (ReplayFast.packedGroup 6 0x2c4c5858b0d06220efc9a386750a160de45818187045501c62a98073096e2ddc41f8837260e46dc0bf8bda808b00c403880450056000c03792d1162a4744582407180e20114001806f25a200c402483e880e301c403d8049152d01ee038800300de085c1d4807b019a012449c8bc3049206aa03dc04917a501c6022806d80060a62035c333056d0116001806f02b600ac0228a69252a00ac001806f02b6011453488bb016e22fc0d981b700d614ec0b1815702be00a40188095063a0e74542828d02ea01c440080bd151e2a0c22c874300d901c60158a69006200a409b8493060e2a1a035c149005201c403d8083036e026c2a9816510e2490c0c2806b02660a341ce8030813706dc041807b00e2000c037815b016e00a4018809506620e740f2828d026604dc04d84931516500441d827b150502de0148031013302541cd408f8056000c03786d70dd62e6458a4083800601bc015815b14d2011603d8149008a15c438b8030808b011401485530b4a211c3f8839b006101c6038807b805601ec1798b0080f70dd4018407181b2000c037815702be056c0148071011e026445f8a8310022a3c0418147093a2a3403d8a8a8133023c0a48029008a0ada047c00300de057c0ab80d9005600a446d8b0110022c343448147161601ec58483d9093a33e42b880e680e3000c037815b029200ac01488bb11b20e1c3c788710416244c49c831b0e0e538a015c02b006201c404c808f000601bc45f88bb15062a1c8e88745152e05dc383810f152902660188071071a488454281fb150d01c60188071068200c401489d92afa0e7c8e88a0706ae2e8a038c09917a600c4001806f0052495437592d1075e052450380c3066602dc5e381e5077e01c45e4859509f902de0148bc7066645c41df8bb506522f2204cc0310b3a026405b8030818712dc0f48b76816f0ccc150409986d21d14001806f00520ccc50b89391276044c1298bc323ca16ac24984b70de62fdc93a8bec811f000c037815b24ce15842ce81a900561d4c42140038006026404780b70056285a05bc003011e00c401490d7108e1fc43788bb2811f023c0188c4b00510266018808f000600a42c98118811f000c0148bd3011e51fc543408f80062f4c0df8b05035200c4014854724360d841db8188800700c401485470b26169441d883d108e1f7c8f7862b0fe2023c3a283690ec61d9437986ff0df602642b680b702da05741ce831b066248440cf81e50292217c28186d70dc60ba416f83a50e7a0d64a34822f03a609d432880031e2d02de01881bf0052151c2c985a5107647bc8e7836911b62364581817102ba0cc40f285a121e62c4c08e89e28133023c0df80310052026401485470b26169401888470fe210c40158106811f00a42a385930b4a20ec8f792b3037e00c458281a901862a1c4c48bb502f2071c5d180d9016e2f2c07b808e818706fc58281a9122a245c01485470b26169442387f10062486c1b0802b140e04745e885a1018506fe01880290a8e164c5f085a5104620fc8db81bf176a07543b5814d150e465c363851483ab00a42a385930b4a20ec5f081d517a106fe01485470b2600c42d2883f106e2f845e981898dee49f208ec593031102662188a68811f026404740c383ca0f2c8ce40998052151c2c985a5107e46dc018833302a251fc0ae885f03062f4c50386d700e60cdc95f408f8052151c2c985a5108e1fc40838030810b0ccc0a893d48067151c2c985a5107e46dc3ee4029805200ca022c333006100ce0198045162206fc0184045823a00ac5094033823a284c4988933008a06a482a90df1b1e2e445f98be901b203dc0378bfb006610bc38d8377102501160228bbf162203345e74045850a3024588811d142624c4499817121de465c8b4806b0132023c042814902a606dc0378be923be15240228bf30762309440f88250fbe44acaad8bfb1002030c1258bcf034e00c41b3833e808b24c4499811d142605c48b4806f050a3024877809917d215248cb808523be15b4a6681e506921c1c01d81b700d6011421b934717f611a426e8665180e188435682b100610a16588811d0092284a08ecbcf023a2efc01881fb8e8a2b2208ecbcf0062047458891d100622f3c0fd8c090e0e465c877815302b215b41b48745126224cc2c48a1d17f650c4444888d102e1fc42fd84ed19062fa208ecbcf0f2600c45e781bf03760424383811d05ed07ee5498bcf00620ccc0fd828515260a861b487450a2e05240a88299a5a201ba142c1fb0e8a0d247bf8a1d0ed605dc60341fba3a230220dfca93184e2f3a0cdc5730ae20d720a6c7dd0e6a4b4c03740e3894a0dcc07185710ade171428f87d481f34c948c4918480df01bc0148c0080df05345878bcd00de00ac046406f806201bc1b28bac80df01bc548855301f21f9c3f791ef244e43345bb85a90b4a02e45f384a50ae22fe455681be81f331cc5d6406f829a2c3c6c7922102da03641b08031050a02341508be700de2fe425280f907360e7418d8ec5079503e63f387ef2566489ca21406f8ad60a14046814d161e05b49108d8f125e24b475f80f9175a477c0cd819900de027417c81e5057a07ec14c8bbc854300c4142808d029a2c3c91083611b1e0364497892d16ee12dc42387f10f420a845fc8ebf01f22eb48ef835727d63bc41cf42a1850a)) (q (ReplayFast.packedGroup 6 0x2de257807b0792169c14f884710821fc443280b701ba231a05bc02900aa15a42658233043619ec30a86ba803703fc14f807b014200a41048055134e233c19981e714f626dc00d815113363be4776856909961ccc10d401b919e0ea453d89b70762006a050c029041201541d482170b36521407f806f0b9e17240e186930746124c1c980a1042a0dcc05b829f20c902de47980af88360802050c07b00de26fc3088960810b00a403782090752495403d898f131626044b38987095e039c8f4407b8052015426782b880df015420c808500f601bc01480ff091603641d182091316239c4c08389079212a490587f2810b01bc4c5807b00de015401480ff074613442cd83a904120214a428217072625544c094810952428c1c188e6810b01bc462407b80de00a415d897c80df00a438e867b07460aec1d4806f133623a408583dd118e085c4cc406f80de00a407f837300f6028438e867b0746082404240a180de015401480ff06e601ec2a7871d0cf60e8c2cd83c9095203b49de88b70e025214470408587522324475821707ba02e203dc055005203fc38e867b074613442cd83a9004200742e48017119e23c4a428217041201ec4b080b704060e4c4db89a702d21da427783b10a92222c80990a30ef607c41fa89091c1101be01480ff0916036438e867b0746155c1b9806f11e21fcc3dc888d0eca01ee3a2897480df00a407f83730e3a19ec1d1810b041223ac1e485a5107647bc3b2874511c500a602a800f002e01ec01480fd023202840378085015e266c4c58073023a130c1d3848901fe1ac4089411d8052046403780af133602144d380fd131604bc1fd4113853a3752057c42500510216037802900aa1064458406f805201541d49323075249542cf8029023203f4042806f0119021605780fd0aa608542d2883f236e00a408c8113132a021405c4113815e03f42a982150b4a211c3d0883b23de044c03d800f002e00a408c80a10b9e0074258811d133223bc039876b20da25c412c80ff1bee1d0c1b4828727d5047607e807b001e005c014811901420ea408e80730762376a08ec0af01fa00a408c843112d5046602a83a9039902be08980fd0aa600a403d83a90b9e007445288e724aa0db407f8987130212c4a97906d12ce096441d883f0e860dfc8f79307015e19ec3b4851f0e0225541de8569061225f2057c8a50aa654bc42387a100aa0ea400783ad002e0c0405780d9014225f403983b1037a37d413a8e0c822703f42a98029021622941b689812a5e20ec8a18bd512cd042e2a9837510e6491444587650cf61224180849301b211342d4410781b20c0207ec07b112e231407f829d075249548de88cd1186233c1b485470b261f42073c83b23de468407f406f82a201ba014c1e700f6003c2e980210b8200148b28a7b01ce2294462898f130e262ca5884bb02a247a45b1883f0dae46dc014833705b22554481834707ed039e00281e70006039c03d80550b3613d41d5810701fa233c4db94b102a20ccc1e383a125c625843f581630e0e46dc2a181830ad201cc4cd40fd83ce01ec00180e70216234c07e89b8821701ec00180e703ce041c53d85c1001e45942e98021021623342c98d0f06360b641618630821701ec00180e703ce041c86888470fe21d9a083c005011a225c45880fd8b26153419992a30b49030e25d8f5a80f701542cd9485236246f41d4821700aa166ca4283ad0b9e0eac00e85c9002e03fc07e829b07162c5c248849301861a4c35c807b01ef0a4400140f59f8e3f4c1728ed281cf203c15682ab1149030e4c588e712aa261c8508966816f1c044b0408f842a169a03dc5c9002e080c07f85cf003a096458b9019200609fc757406f9152023445886a7114d01ae0358b1906ea305a035c38906e62ca2022cc1f1632020c60b403182da48848cb90ef0692318c0a981592aca162418a86c3265e0c2a015c36305960e6c3f387ef0fbe489c0cd85a48053059c916400380d600ac014803106ea000c438814c800700c4001807b00560dd4014809507362a1c16f83528007000c037807b008a2724015802900d61bac7d6876b152a1464543407b80d6000c5c2806e80d700c4001806f00f6056c0478a97029200ac014837500d5023e001806f00f6056c0158045005200c49cd8335139245741e84083812a144203dc02b000601bc014807b011e02dc889851301061d640188ecf012a0dd416e839a816f00ac014807107ee00c418d809b812a25ca047c2c9010700ac014835300622a1c9cd8bd280f70114001806f09e6158410b92670c4a1b9c038913f037237e43a98d6b00fd01c63ac806da29e3cba015c02b00da2c5465b8b0480db000c037802b00da2e14534406d805601144f1800300de00a40368b0900e612dc5bb883f260e46dc038833d162901c619d807080db00ac001806f00f62c540368b89161501b6015807b162a00a402289e3219a20fc41b91b700da052419b81e501062c0c047917081070c84194407b800601bc2ae80290aa600ac02289e311b2236c279833b00f63fd441d883d107e4acc4058837236e2bdc3778bdb16061b5c8ab92352aba052458583af030612f40b1852101062c342cd940f048e1c2498485d908721c62041c5952216042c07a407b800601bc2ae802b008a278c46c88db0052124c25d84b1094a) (q (ReplayFast.packedGroup 6 0x290c370923910da21e48f787f125160e6451c828d02ba051c09c41899a224744653418796662d64a5a86f70aa2221c41b81892a550586a1a800f03760f4c04c412d9986107466b4047801e04b40088073170a08040238161194e151c2c9836f10462ccc0ae800300c228e20b0c161008d04b60088047001e00441008b85042a04b4008816183f60802096cca70a8e208c8d88b32823b464c8cd851480231c1c8d5834902e214548cb90ef02b2054c8cd812d062a00440e0845c808f3214100837b059646c459f838f008e0c6c2db8f6881cf05842474091a5a2023202ac005001f000c66a8c3919560d94ac9800f10ba344a007cc3919aa0dcc02a870719aa564c61c8cab049a003c3a58af102e20d240488a6321e62e6c15f84010f360cc47e44091834e024202accd52b2630e4100831d195609341658054801f2d5c66a8cab02f230e4ac9824d0cd2352c0078af10666039c53191411a161a5c3449031203a0d1c15f40e782120b0c7a1400f8e0e16740bb856d0a2a1b94007403b8eda061466a8b8519a200ec52390d70f2220ea01dc18501ce06140c3815302922e14668876d19aa01cc2b6817106921c1c877814d250e047465c803b0eb61a9c30d8cc2830f465c073cc85019a0802072c5e701ca039a0c2c17f02ee2cfa0c1c2e51dfd05de0c1817102fe2c741b981770eda2e142b683490e0e465c5ab8b53030a27c4a668afd18ba0afc140833104320e4410341858b26151c36487d0830705fc58e8201063a1c045998c5504e649ea0bfd221071a00140398d8f035216743b9834921de465c02b8119017a1d3c2c8875908fe0acc11280fe82ef00143b940a18cb23dac3af408f85b60b7c79640318142023a007c00f006104e6007813882eb003c3b0416f801e504a0b4c00f035904b6007812c8277003c09d4167801e43a20b1c00f25fd043e007810e82c3003c400415d801e41520adc00f1bf9053600790b8828f003c86f4145801e140209bc00f29f904d600781748267003c7f8412f801e1682094c00f0769047e0079308823b003c93f4119801e477a089c00f2385042e007910e8047003c01140cf84ee103413280ce811302248554107820e042c173828282173df41768f1e820f072c76640ff81fe35d46d782e31b3503fe07f86231b0103fe16d82e91b4903f67bf82431e5d03e62b6873c81e73a7c74884ff1c5503be23f87b481db03b4077907f05ca4272077c0ed05d60b7484540ed9e223bf416f8f0481cf3fb42f3826920c5037634d904f04d239ea06bc2eb203d0226044826f20ee09a404440c38b0a06e205cc45b0c86345a05bcfc31ff2099c72a40b59ada11cc68a40a184d209bc83b82e3209d023e044879905c609ac73640899d3209ac73a408587ee13dc0db81610d0e185c74382e31c99020633180b5036a18da03fd033213e099c744407b9ea23cbc1318e4480e7000c0ed800100e61d743ac805080e7075c0ee80730eb63ea479482e31ed901ce0eb81dd1e5e3dc41718fac80df363c0d4816d0b3a13cc2b0821724ce056c0dc87530332047c03f4055826a0d62015c529000500a63318f6b28ce0952010c7eb236e1f9c8f79143262a17a4962401d801e03cc077802305f24bca00dd0612066098484f4017801e15b485c8327032e47fc0dc400f80de006c00783a9042e005c4b388c528d6239a00dc017001e006c00e8975099200844b6808111c5008600783a90ab60224a56401da3a2005a00dc01723a2006c00b88a300920e8c471401b802e003c02a83a90212006c36b801d06820084014896b231e0524700859512da4c8c25f897705860ad40614029802e006c36b801d068215445b84021802e2ddc0f7832c803b003c1d48217003a005a00dc00f0752085c00b801b003b4744461401b801e0ea428981492aba005c1a0801b23a225aa00dcb7700e64c1200bc00f00360ea400b89c10ab652b44c98217011225e446a8c2711e9005e007801b00aa166c1d480210bae007410b897911aa154c4c98333184e00ac47a896320da05e43a1914106d2479445a82530de612dc07c899e801f01bc02a800f002e00a4266829a8053003c0378144802f01bc00d801711ea239c47788e3189623c200bc017130e259ca28898a802f003c03780550752021400b932300f6000c155802911621d444ba402986ea006c04a8307073e0cd44bc401780de005c014408589260a6a00bc21517c2259c4b8808f07ba20ec33d810716f1003e104806f00aa173c00e800f0e3a465407f8259010a005c35786b70df2000a00bc3911ea23e2c001824d00d5003e104801b0b9e17041ca87730cf2003c010801d002e000ca3b805080df0e8c03740858036264c4b3898b042a10d203dc01b138a25dc82c89be80df003c00e806f01ae005c010801d001e51dc00181a920da01542cd83ad0ba613d42e081b90e9e496c3a981e305b2397c20682e302dd01be836805500de0dc4260874d0b6501be1d480552646005c010801d001e51dc00181a90036166c1d684f50ee6496c02840298036111c4e0401b803601bc2e785c90d25006e00d8029091204a4180401b810a01bc07f80a10036234c037807b137e154c014820913520f242d288470fe203dc06e401b814203fc014820907520a7c00d80b711920ccca379255017102de03d83c9016e121c42387f10e59) (ReplayFast.packedGroup 6 0xcfc1258261202a1d643ad8652801b000c002800d001e01140338017034e0d9c551824d00c900360228003006e01d43838067002e069c1b381bb000a00cc5518049001a017c4ed400d80060014551824d00e6043c57584ef09a20e440688745067e2b743f185970b0210b4347800d0d1a197c089867d206e4a5c3588443088a021a006c48d209a02ec006821d20690126551824d034e0d9c572823501060a2c3e587cf24ee470422f857b0091020e3448aa280670014019407580ce005c1388005184e2aaa033c00304e2001403380751452020c00b4087a14a003648c800c80eb005c0028075001e000c15582f680eb005c1b381bb00ea0344001407580ea00dc2b68073025209c4033800500ea499c6388c69006e005c1b381bb06962dd4043853d0e061c1439284e3071e31841d8926700e6000c0b181e10ebe163c5d7829722a23faa043c27100ce00145ba8c6900ea499c63880370ada005c1b381bb00064a5c3b581e1071e318408d87370762457c7f5407584e2019c002803700ea0d2c5ba872b002e0d9c0dd80030dd207848b6838f1fdd01d604a80a500ce00dc00b836704e206ec002838f010e28a43a8800f0c7a18ec37a8b7518c201d470140878376019c00b838f000a09c404a8037014a1ca42b68367064e067c24281970a7606cc0ac80870c7a18cc608800f0d020f048564087802e0d9c13880050dea2dd4a9d9465010d029601b809502f61d648aa40958376019c00b838f06ce09c400280951452025c0e786f516ea3f7c0f08002812b019c00b800504e2000c041c05f1821019ea278171006e0d24383831702d6020c0018017006e0d9c002800f055605ac0b883490e0e0c5c2b680d50586019c8cb90ef233608bc07c40838e0e1dac28a91ab01b60bc4a2b4045984e005a01bc03723a2005a01bc003000a30ec0228037002e069c1b3824d07321f9c3ef833e80cb0cfc3f091a0809303a40e2828b0a421f3c40c847c808b001407b8c3a806f001400b827118ee0ccc5798331173a000c0b8831b037600dca66852d289a0b241a9403780ca2992010c1b7020d005e0018021009200dc0dd807306ea026c04a831b073a0a3414882ab003a01142b6814d002e1dac09d8129278a19c40704049809200dc010827101060dd45118a3b013602542b68331073a27dc155805d0039020e01b82a9026101763b584488093020c01bc005000600840528cad066a012451b82a9006e017483740a5800a09c4624802103760e4460e80d5106228da019c29115450086057800500662aecac58005001e000c19995a10fd646dc3ee8ca50556059497b802125a632b2019c0af06ea038c001803305560292057c375015e038c00180950b060e72057c005157654e419994ff073632b401080af02a23292071c55302ca0ccc92f40d58ada0d248cb90ef299a054c0a040d18cee034202fc381034e0934091805e815f000c039855f015d034606a84dd07220c0a067c21104b60fb2066c373062502be113876b0dd64b4408780a1253206dc3818163019d02662ee86030426189a042c5e107fa04fa030ce7f1c560b9474f403b9df2414c172907c806700ec5398061001e2af45f080cd0b2600cc100403b957a01540d4803b040205e40e380d9154a00cc2c9854715960da43a2808522822b9c0b994311112000c3e68b7b02a9021689287d0807707ec5654033803a2bb402a801d007602140198a72810b015400e88d102f22b2c01d89dd21aa2bfc8fe8b7b06c2056c55e885d15e900ee00e8085007629ca042c01d157a007456581790b3a474457a870701962a942ba80e30fde2b9c91383e316ee2b5a01dc4f3003a01cc55e8be1170e0e042ca883b18822b7c5bb8ae715ae166c25f843307c6157437793e1045a0efc87e84650846034402b8136806706ec00e83d3006600ec6428abd27360ccc4388caf25a6082a01dc01d006606ec1e980730076309c2a98165248a21cc52392ad17c22e1c4458cd70b2a20ec3b292d10dd6330c2d4867b02ae057c91a849301ce083201dc01d006606ec1e980731596277404a8be1060e47441a9839b0b2a124c57a82c906362b7c96887071712057ca26818d0a7e04d407892f0806700cc01d945115d900ee613945119a100ce6428ca700662af200ec01d190a018400e8085148e02640248cd70076011a04cc061003a263459f818502ba011c096408580c2003c00e8085167e06140d4921b00de011c1b08cd119ae164c10f408597c2164c2ca8b8719a2330c41d934d16ee32e2030c59f00a90076002801d0ee62e140bb800f0376000c3ac875b0e9e0f4c030808506360262042c56d010a31748b687f9233e0c92042c1bb07a6021423f944f020e356c093866308b5021615f808480c301cc2b6834b00c206dc05784e7020a198c0a28097058502be0db834b136a078c88980f907c215040bd90f3015d01861a58060815f15b488994690936456410a844b015d01862b68107032e216ca34873c803b50d4023800f003a0c6c090833513862d640d4921b00de0d8468885470b260cc45cf800300c2299c099811682430dd40dd83911f150076a1a800f008e000c0b0818700de06a490d8d8f01760d840b680730312151c2c98061027232bc5339181058204cc5d7914123fa21a40dc8c3d003a04845cf813d0f360a3a09cc5930dee)))) (q (q (ReplayFast.packedGroup 6 0x17ba03cc08d0c6101de03c8076813303a40738d9c81231ccc38f408f8d821ccc676408d811a552c075869b04da0b7470f408d84d209ac74282db01b9021e34d82e51c3e09b476c407f80fe0bac16e905080ff3bdc16f8eea80f301e473e82dd1d0d01e617582e51cf101be17781f680d308e48af406385f6088c005405d804e007a00ec3fd0c060074314405b8fea180c109884f2895015e73482651d31005e29a801680ab1d643ae80e0809706dc05a80b880932c5c1c780e4807b15b41a58228806f0ab4006402f81de146a013c06104ce432484682e51e25007e8138ee905ca412200bcd7906322c5a003c34d002e11dc0038fb90d65001e003803708ee0d3400f802704ce3ffc110916d0b7645340558eac804f3964110916d09be454200fc007006e00b41d285dd069a0744301804f00b6009c0fb82ef005e3984327824f2296007c73c402f800e00dc027821307fa00b423b8267005e00743fe84a10f1a40ac03e807f021228d201bc34d006e099c8899028806f0d348898e80804f1f1441a87c10fee0ff40c0866b0131001e23b834d205e3a140e980ad1f72444c359909507fa009c1d285e1000e42748b793c5040a0884782900f009e00dc3e080c70fee053c2024037809e180c0e981f710720bbc12881ed20fe007e16682cf26d5001e88990950bc21b5c00f8c5d22da454478280ed0b76001c17a800b0fea0bbc42781f703fe403a00fc3fd074a074c1028221201e180c00e86290dc21b6c20287f5109e16e41288838803b0ff442988550fee1e2c0c080c9100500562f085df0bba42da008c241003d003ea3481f50e7d00360078011002a069c0068279144900560088745001e00dc00a801d139a2894a5f8431081e023438b92d31455007600780152362279200ac015002207ec4f44015801e46c4008807903f62742008c011139e003c00a91b113cd00560068a2c8023003c5118037031628b2007c037001e28b400689e7002a00444e78333000600f4046804b28dd004600a800f145a003400889e6802b003c51d800f006e28b400180cd1431003e01b8015003a01240018055170a02342c9854700aa15b41b4800d006e0f343e88331001e0174043405586d200343a289c70e2e03e40a480908093005400e803d011a004400180370862151c2c9836910ae1f42008c04902fe0042024c76b01b500f62ce81790e0e032c2af84f3035201cc00192d1021e089c0db80f122360b0c031874f01bd007600a87070e8a01cc002801d0b3a05e401e92d1021e032c0af815721aa291c1eb911b02de0d840248a1b01b233e4520403d803a16740018037011a00f44e8815100aa01a40378a1b022a093402b406f948234fc3b58a470cfe068a034c59d1436093402b80bb0cbe045412a853121ed015e774876b022d015604689d102a205e40018707036e4cfc9e0911b0202095450d824d022e352c85f8a3d0d4e07cc51f403d803a06a42ce80030e8a00dc039856d069243bc05892211b1e04848e4836101b202ec02b8a1b1482046412681fd0d121a8405e8d4b147e124c6fd401d806e27a42e889e9006e4b442af86eb170a052411389d12476023c1a9401580aa023401b80151492000c37b886b251227a44e8922106c2286c945824d110a221c93b862b106e0d641f882dd1485005601b8055011a151c00a8055011a00dc2188369001a1d1403989df13e6000c0b88d8f0352036405d8a210d9e0764126801d0152352c52d81b101f604640dc8069068a00f49d093bb0c9a0ce43a7932f22c21dfc0524069944228048b982bd0c6901563a2803700aa01bc0348a4913be0da4001833307361eac3f385730fbe117c5104069806e47440018069143501560be805513d247444f94055806e0034524855125161e3c44389d1106e499c0d08a76806f00140018a45006e28dc0918a65014e01541f28a2902f2049450f4123800a218c52240a7800a000c091876b148a28dc1b48a1f01420a44126903b20420e3405382bc82471dac0028a37006e29140018073143e0934091812f13b60ccc03c8a2902f20d1c3349032824700145228a1f052227f48b782bd0c71036e0d4870701b626148779197035e46a2090c1791d7e465c0d88118823734ec6df82e51b41045e1618f4305220a54523408b823215b4045409f80b2027a08ac6631ed6468c12a400ba2a245b40059190807b00d401e8196810b00b404240f581ea199a083c147026647240b690d502ea0be40b440f986d21d1419981510a2d03de3fb840480131d74606800904aa180428440f5846e1fe2078c1b302f2071c331866108b503a607482e905b6369a074cd8305be35ca073cdb105c635da071c4d521250356ab888070339034e0bc814281a30e440b54087810e2782035c0d300d502be07a80af1dd60b8c77b40af85c21a92052cfc51dd20bb4824409b85fa1b4408a83c50391025628e94831d99021e00689f8810711fc07f4075962e0faa033cb17071e42bc7f782e3211101968578fef05da3c2a02fc6991e5d01160028049001a011425d84a313d501260248cc9094e2912024c4bb09462902022c045094e00da022c005169e00346644037800a27bc0068a448067000ca398000802f40b484c82671d05003e15482ab13e1003600b81bb072200340d383670006026c098877506a60c6c14692770592) (ReplayFast.packedGroup 6 0x6e00c8005001200040018fb927f6006c00c800327f63ee4300802105d6009c01180191f720132013c01900064fec7dc860100420bac00081b71e25008e00c800327f63ee4300802105d600240008261036e3ba2010c00900024124864826120f9001600c800502564a84001800900023d440148f2e800b00640008005004600846b48d6b006a00ac17f802706aa1cbc04f402b80461d04010402984ba3d92010c01900024a84010806c800b006401192a100420004002809b00d900160028027069e06440ca8019254200d4010800900023d44797806d1ad235ac17d82f905fe01647a08f8b0a86028c13e83ef08260f8c2088fa5288e3e74755804500a5009e00c92a10012000411e8f511eca3cbc12e80028047000401080192542017a00cc01900023912010c019000206dc722401980320314004800100f6000a00fc001218e0bac78740199f72031401c800300234edc0084017800242ec1758f0c8027000432b8e2a80230024284400f803e018412f803a801b040c0fc811101e50026001865900020284305947300121d4c3318255017e003c0068590801f167461083911a41003612a801904ae173416c85350cd20e440358288801306cc0148255072201ac69080131a3e00846bc40058012003400286d10162052a006c0050e820022002c009000a45bc00180090eba001400682bd020a00240db8070801b00240068721069200142b6838d001e55c43ae8073020e000c0db8b170a0e3484008802d002e347c010c26f1b69003e2b68009001a0d240398001000a05d48b78074801b00342b68009000a00c4a9d8073020e00040078b17071e038a009c75d0ea6141c060845a802304543ae8020801f0034039856d020e0342006c005057a15b40008009000a003c8b9804b01aa201c0068171162e0e3c107400f8002131c00181b700aa0022005d1730002507462e805c8013001400085150006002458b838f001e5074a3a917300163174013903a801f000428a838f162e019c08e80648013000428a91b0800b15b4000834b000a002439c929d033a08ec3074009801200141a5819680130d2c00280090a764842004c001000a0024000800301ea00143d680730126042c04e803d0696044c3ae87530dca003c31894e72a9601e401182610d16352c059400f8ada0b5416c85f10e0e10e40094009869634c40f5400586960004008800521de31d494e8003001200ba002c01100e60d2c0458153036600042b6818f000a064c39d800f045e06dc00080030eba047401580410cd20122002c097000200f41a58073000a1c0c38382d7000604bc02380f5006e00fc27b401180e60d2c04581b3000200f42b6804f0482004439c803f8dd200fa027c0730696022c000803d0ada31d41d9929d023e044c21e8144807f14e4299807302ce047c8d6402f869615b4122402d84aa069412b401d8bc20072000c001000500561188c5c80030054016860b000100b601680150e9e1d640008d431a8a00bc0548094805302ec2ce8985005100b600a82650eb61d64027803f005a06dc02b902505c23b9a02bc2ed05c63b8a016c1df005900fe3ac8015009e09bca39803f00ae02a469482e31a39015e3ac801504de013ca39803f01860452027c015009e00cc0a585cd04ad013e00a82650eb619ba01fcd1b05c6349a016ce5f05c6015a010c06b0219005600a875b0eb23ea46b08d5f1e520bb476480a910a100563ad874f0eb200848898077040a3e7c7d48d611abe3e4400a80871ef608c411b82231ebe378479e807f007e00b40848293271211041ef402d809e0ff4016808500fa0a542d6878480ff378471f807f0105021e7d482eb05be3b2432a8f6c81070ff400e88030dc203dc3c34081805a0ff4027861303ed01fe7af8e3f0222378203bd16d0b7e45cc62e947502961d6c3ac879f23ce3ea2017c663005d012e2b6816d01a900860108002806305642e540218eb200c436a81b700420fdc399804b011a08fc04792bb0121012e01886d5004206dc05780770cca09ac351869f036e012a03bc0310daa06dc010875b1b46046c025c081014a060c2f74031804200c4034887f001226d403b807f04da1d6c07640318eb61d64041804b00420fdc05380310112021c05740838042397c01586c10eb2015c16f84eb0699012e010804b014e020c39480ff013202a60d980a88107029c36081b30baa1d643a780832abd029e36084ea809700843ac80310e9e198c0254057816e015c131826f208502960448081203d0236360823f058d00863ac80050042023436087730e6621fc23f80a7014a0452053c08d000a1b04001887f0ee61ccc010875b0eb20e440358507036e00cc30390a905d23fb2046c0a700421d6c1c8806b011a000c0348604811b1d64053875b000602342f98bdf0a11029e001875b004211e41c8806b28e60392010c59d0352029c010847f01531d3caaf40a7814e1ccc39187310b3a1b0423f80d30a8602a41618aff21c643b48a080cf0c820afa054c1a9115a0b0a010c0a70e661ca43ad80a9004200aa054c5f3136a2f7c87640a7835216743ad80050ee61d64001874f0d8211fc2c88663014e02342f989b517be06e2046c02b036e0232053c59d035211fc2c8866300d219b2046c08d0be902961c8806b1af636a41748db880ff01fc354408d81ae)) (q (ReplayFast.packedGroup 3 0x72007c00300161b5c000801b01f90036004800120660bac17482df1dd23f1432a90268017000c36b8001001600340db805e801b0004005800900f5002e36b8009001e003411887bf0015003e00480010031003600a806922261b5c00280090002003c008914b0f7e018c01282ef040a00840118027005217ac006903f04be41d2014c005001200046fb825f1bfd00361fe808103ee00343e087f70775009e00480012002097c80440238012000481e825f20d100866e48e2b1d223a5472d805b05e900560db8043002a004200dc00900023bec028400f801200040074019a7f60142002c019036e000400d80052855) (q (ReplayFast.packedGroup 2 0x17fa003c0010c1a003477c825f04c217b40094005800218340068005000e0bac789803304ce004a003c87f001200040038033213d0016000860d10fe444c36b800527f6507400982050442004470390111e12425ca6f909b05ca101484187f52296213c03740118dae001400082eb002e007c6e68edf0e26) (ReplayFast.packedGroup 1 0x180090002001c00280011f59001e3ae8050800b00040058003001a003c3068005000e0bac830825f04c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34592 : (runProg 6 (evenMask 217) (s34592,get4 s34592 0) p34592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h78 h80 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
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
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R Z7500 u64 64),(R u1 Z3 1)⟩,⟨Z986,Z4796,Z986,Z986⟩,⟨Z1858,(R Z5494 u86 86),Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z6838 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z166,Z3880,Z7695,Z166⟩,⟨Z1161,Z4949,Z1161,Z1161⟩,⟨Z2029,(R (R Z5711 u93 93) u96 96),Z2029,Z2029⟩,⟨(R u63 Z2796 63),Z6994,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4274 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1391,(R (R Z5208 u86 86) u87 87),Z1391,Z1391⟩,⟨Z2176,Z5825,Z2176,Z2176⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7247 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z579,(R Z4560 u96 96),Z579,Z579⟩,⟨(R u63 Z1588 63),(R Z5373 u96 96),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6342,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3337,(R (R Z7370 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7577 u64 64),(R u65 Z32 65)⟩,⟨Z1016,(R Z4823 u87 87),Z1016,Z1016⟩,⟨Z1884,(R (R Z5542 u87 87) u96 96),Z1884,Z1884⟩,⟨Z2647,Z6905,Z2647,Z2647⟩⟩,⟨⟨Z189,(R Z3996 u87 87),(R Z7768 u64 64),Z189⟩,⟨Z1211,(R Z4973 u87 87),Z1211,Z1211⟩,⟨Z2056,(R Z5734 u93 93),Z2056,Z2056⟩,⟨Z2843,(R (R Z7037 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z382,(R Z4334 u86 86),Z382,Z382⟩,⟨(R u26 Z1416 26),(R Z5247 u93 93),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2223 43),Z6072,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3082,(R (R Z7299 u16 16) u80 80),Z3082,Z3082⟩⟩,⟨⟨(R Z617 u80 80),Z4624,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5419 u86 86) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6518,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3399,(R (R Z7389 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7627,(R u65 Z68 65)⟩,⟨Z1034,(R Z4861 u96 96),Z1034,Z1034⟩,⟨Z1943,(R Z5654 u93 93),Z1943,Z1943⟩,⟨Z2674,(R (R Z6929 u16 16) u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z239 65),(R Z4068 u87 87),(R Z7836 u64 64),(R u65 Z239 65)⟩,⟨(R (R Z1250 u86 86) u87 87),(R Z5012 u96 96),(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨Z2077,(R Z5763 u96 96),Z2077,Z2077⟩,⟨Z2884,(R (R Z7178 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4384 u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1432,(R Z5274 u96 96),Z1432,Z1432⟩,⟨(R u107 Z2240 107),(R (R Z6233 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3104,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3104,Z3104⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4700,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1769,(R Z5450 u86 86),Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7420,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7651 u64 64),(R u65 Z126 65)⟩,⟨Z1099,Z4891,Z1099,Z1099⟩,⟨Z1988,Z5675,Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z6961,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,Z4208,Z309,Z309⟩,⟨(R u26 Z1315 26),Z5033,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2093,Z5793,Z2093,Z2093⟩,⟨(R u26 Z2962 26),Z7215,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z509 u90 90),Z4496,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1572,(R (R Z5317 u86 86) u96 96),Z1572,Z1572⟩,⟨(R u107 Z2272 107),(R (R Z6280 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z7340 u16 16) u80 80),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4768,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1807,(R (R Z5470 u86 86) u96 96),Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,Z7447,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R Z7511 u64 64),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4803 u86 86) u96 96),Z992,Z992⟩,⟨Z1863,(R Z5500 u86 86),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6856,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z174,Z3884,(R Z7711 u64 64),Z174⟩,⟨Z1169,(R (R Z4956 u86 86) u96 96),Z1169,Z1169⟩,⟨Z2043,(R Z5717 u93 93),Z2043,Z2043⟩,⟨(R u63 Z2807 63),(R Z7000 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z353,Z4294,Z353,Z353⟩,⟨Z1395,(R Z5213 u86 86),Z1395,Z1395⟩,⟨Z2196,Z5840,Z2196,Z2196⟩,⟨(R u107 Z3041 107),(R Z7256 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z589,(R Z4570 u96 96),Z589,Z589⟩,⟨(R u63 Z1592 63),(R Z5377 u96 96),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 Z2324 109),Z6456,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R (R Z7374 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z7590,(R u1 Z37 1)⟩,⟨Z1021,Z4844,Z1021,Z1021⟩,⟨Z1888,(R (R Z5547 u87 87) u96 96),Z1888,Z1888⟩,⟨Z2652,Z6915,Z2652,Z2652⟩⟩,⟨⟨Z193,Z4020,Z7813,Z193⟩,⟨Z1215,(R Z4992 u96 96),Z1215,Z1215⟩,⟨Z2060,(R Z5740 u93 93),Z2060,Z2060⟩,⟨(R Z2864 u64 64),(R (R Z7056 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z389,(R Z4342 u86 86),Z389,Z389⟩,⟨Z1420,(R (R Z5258 u93 93) u96 96),Z1420,Z1420⟩,⟨(R u107 Z2227 107),Z6096,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3089,(R (R Z7303 u16 16) u80 80),Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4636,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5423 u86 86) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6540,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3436,(R (R Z7393 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z87,Z3765,(R Z7632 u64 64),Z87⟩,⟨Z1041,(R Z4865 u96 96),Z1041,Z1041⟩,⟨Z1955,(R Z5658 u93 93),Z1955,Z1955⟩,⟨Z2679,Z6934,Z2679,Z2679⟩⟩,⟨⟨Z263,Z4092,(R Z7851 u64 64),Z263⟩,⟨Z1254,(R Z5016 u96 96),Z1254,Z1254⟩,⟨Z2081,(R Z5769 u96 96),Z2081,Z2081⟩,⟨Z2888,(R (R Z7184 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4404 u87 87),Z459,Z459⟩,⟨Z1449,Z5286,Z1449,Z1449⟩,⟨(R u43 Z2244 43),(R (R Z6240 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7325 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4736 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1774,(R (R Z5456 u86 86) u93 93),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z6730 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3528,Z7424,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7672 u64 64),Z139⟩,⟨Z1107,(R Z4922 u86 86),Z1107,Z1107⟩,⟨(R Z1994 u110 110),Z5682,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2746,Z6969,Z2746,Z2746⟩⟩,⟨⟨Z320,Z4220,Z320,Z320⟩,⟨(R u26 Z1322 26),Z5039,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2098,Z5799,Z2098,Z2098⟩,⟨(R u126 Z2983 126),(R Z7226 u64 64),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4518 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u63 Z1576 63),(R Z5321 u86 86),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u107 Z2276 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7345 u16 16) u80 80),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4774 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1827 107),(R Z5476 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),Z6781,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,(R Z7452 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨Z997,(R Z4807 u86 86),Z997,Z997⟩,⟨Z1870,(R Z5527 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z179,(R Z3918 u87 87),Z7746,Z179⟩,⟨Z1203,(R Z4960 u86 86),Z1203,Z1203⟩,⟨Z2048,(R Z5721 u93 93),Z2048,Z2048⟩,⟨(R Z2834 u127 127),(R Z7021 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z365,(R (R Z4316 u86 86) u87 87),Z365,Z365⟩,⟨Z1408,(R Z5217 u86 86),Z1408,Z1408⟩,⟨(R Z2204 u110 110),Z5857,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3054,Z7288,Z3054,Z3054⟩⟩,⟨⟨Z599,(R Z4578 u96 96),Z599,Z599⟩,⟨(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),Z5385,(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6472,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3382,(R (R Z7379 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7594,(R u1 Z43 1)⟩,⟨Z1026,(R Z4851 u93 93),Z1026,Z1026⟩,⟨(R u45 Z1904 45),(R Z5562 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,(R (R Z6919 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z4032,Z7819,(R u65 Z221 65)⟩,⟨Z1219,(R (R Z5002 u93 93) u96 96),Z1219,Z1219⟩,⟨Z2064,(R Z5753 u96 96),Z2064,Z2064⟩,⟨Z2870,Z7129,Z2870,Z2870⟩⟩,⟨⟨Z398,(R Z4350 u86 86),Z398,Z398⟩,⟨(R u26 Z1424 26),(R Z5262 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2232 107),(R (R Z6172 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3095,(R (R Z7307 u16 16) u80 80),Z3095,Z3095⟩⟩,⟨⟨(R u109 Z659 109),Z4660,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1742,(R (R Z5427 u86 86) u87 87),Z1742,Z1742⟩,⟨(R (R Z2484 u80 80) u110 110),Z6564,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3462,Z7403,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7641,(R u1 Z92 1)⟩,⟨Z1046,Z4873,Z1046,Z1046⟩,⟨Z1967,(R Z5664 u96 96),Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6942,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4106,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1270,Z5022,Z1270,Z1270⟩,⟨Z2085,(R Z5775 u96 96),Z2085,Z2085⟩,⟨(R u113 Z2928 113),Z7189,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4472 u93 93),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1462 u90 90) u96 96),Z5295,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u43 Z2248 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3189 126),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4741 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R (R Z5460 u86 86) u93 93),Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,Z7430,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z7679,Z158⟩,⟨(R Z1121 u30 30),Z4930,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2012,Z5693,Z2012,Z2012⟩,⟨(R u126 Z2762 126),Z6974,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z330,Z4236,Z330,Z330⟩,⟨Z1381,Z5047,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5807,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2996 u90 90),Z7232,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4532 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1580,(R Z5335 u87 87),Z1580,Z1580⟩,⟨(R u45 Z2300 45),Z6306,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3307,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3307,Z3307⟩⟩,⟨⟨Z941,Z4780,Z941,Z941⟩,⟨Z1840,(R Z5482 u86 86),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z7477,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,Z7570,(R u65 Z28 65)⟩,⟨Z1003,(R (R Z4815 u87 87) u93 93),Z1003,Z1003⟩,⟨Z1878,(R (R Z5533 u87 87) u93 93),Z1878,Z1878⟩,⟨Z2639,(R Z6883 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z185,Z3984,Z7759,Z185⟩,⟨Z1207,(R (R Z4968 u87 87) u93 93),Z1207,Z1207⟩,⟨Z2052,(R Z5727 u93 93),Z2052,Z2052⟩,⟨(R (R Z2838 u87 87) u127 127),Z7032,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4329 u86 86) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1412,(R (R Z5224 u87 87) u93 93),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6054,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3075 u64 64),(R (R Z7294 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4600,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5404,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6490 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3392,(R (R Z7385 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7608,(R u65 Z64 65)⟩,⟨Z1030,(R Z4855 u93 93),Z1030,Z1030⟩,⟨(R u109 Z1930 109),(R Z5577 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,(R (R Z6925 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z231 65),(R Z4061 u86 86),(R Z7831 u64 64),(R u65 Z231 65)⟩,⟨Z1227,(R Z5006 u93 93),Z1227,Z1227⟩,⟨Z2068,(R Z5757 u96 96),Z2068,Z2068⟩,⟨Z2876,(R (R Z7174 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z404 u80 80),(R Z4358 u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1428 26),(R Z5269 u96 96),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2236 107),Z6202,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3100,(R (R Z7312 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4680,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1754,(R Z5446 u86 86),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6624,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,Z7412,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3806,Z7647,(R u65 Z116 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4883,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1973,(R Z5668 u96 96),Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6949,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4194 u86 86),Z300,Z300⟩,⟨(R (R Z1305 u90 90) u93 93),Z5026,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2089,Z5789,Z2089,Z2089⟩,⟨Z2949,Z7198,Z2949,Z2949⟩⟩,⟨⟨(R u78 Z496 78),Z4484,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1487 u30 30),Z5307,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2252 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u94 Z3197 94) 126),(R (R Z7336 u16 16) u80 80),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5466 u86 86) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,Z7440,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z162,Z3864,(R Z7684 u64 64),Z162⟩,⟨Z1155,(R Z4941 u93 93),Z1155,Z1155⟩,⟨(R Z2020 u47 47),Z5702,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2783 u86 86),Z6982,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z341,(R Z4256 u86 86),Z341,Z341⟩,⟨Z1387,(R Z5197 u93 93),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5819,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7237 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4544 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,(R Z5365 u93 93),Z1584,Z1584⟩,⟨(R u45 Z2308 45),Z6318,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3325,(R (R Z7357 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z970,(R Z4789 u96 96),Z970,Z970⟩,⟨Z1849,(R Z5488 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z6819,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3635,Z7484,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,Z7504,(R u1 Z8 1)⟩,⟨(R Z988 u87 87),(R (R Z4799 u86 86) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,(R Z5495 u86 86),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6840,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z167,Z3881,(R Z7696 u64 64),Z167⟩,⟨Z1162,(R (R Z4952 u86 86) u87 87),Z1162,Z1162⟩,⟨Z2032,(R (R Z5712 u93 93) u96 96),Z2032,Z2032⟩,⟨Z2797,Z6996,Z2797,Z2797⟩⟩,⟨⟨(R Z350 u87 87),(R Z4276 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1392,(R Z5210 u86 86),Z1392,Z1392⟩,⟨Z2177,Z5828,Z2177,Z2177⟩,⟨(R u107 Z3028 107),Z7249,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4564 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1589,(R Z5374 u96 96),Z1589,Z1589⟩,⟨(R u109 Z2319 109),Z6344,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7371 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7584,(R u65 Z34 65)⟩,⟨Z1017,(R Z4838 u93 93),Z1017,Z1017⟩,⟨Z1885,(R (R Z5544 u87 87) u96 96),Z1885,Z1885⟩,⟨Z2648,Z6906,Z2648,Z2648⟩⟩,⟨⟨Z190,(R Z4008 u93 93),Z7797,Z190⟩,⟨Z1212,(R Z4974 u87 87),Z1212,Z1212⟩,⟨Z2057,(R Z5735 u93 93),Z2057,Z2057⟩,⟨Z2852,(R (R Z7053 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z383,(R Z4336 u86 86),Z383,Z383⟩,⟨(R u26 Z1417 26),(R Z5248 u96 96),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2224 43),Z6082,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3083,(R (R Z7300 u16 16) u80 80),Z3083,Z3083⟩⟩,⟨⟨Z618,Z4626,Z618,Z618⟩,⟨Z1678,(R (R (R Z5420 u86 86) u87 87) u93 93),Z1678,Z1678⟩,⟨(R (R Z2457 u16 16) u47 47),Z6520,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3432,(R (R Z7390 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7628,(R u65 Z69 65)⟩,⟨Z1035,(R Z4862 u96 96),Z1035,Z1035⟩,⟨Z1944,(R Z5655 u93 93),Z1944,Z1944⟩,⟨Z2675,(R (R Z6930 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨Z244,(R Z4080 u93 93),(R Z7841 u64 64),Z244⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R Z5013 u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨Z2078,(R Z5764 u96 96),Z2078,Z2078⟩,⟨Z2885,(R (R Z7181 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z446 65),(R Z4388 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,Z5279,Z1433,Z1433⟩,⟨(R u107 Z2241 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(R (R Z7320 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4710,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1770,(R Z5451 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R (R Z6715 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,Z7421,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,Z7663,(R u65 Z127 65)⟩,⟨Z1101,Z4894,Z1101,Z1101⟩,⟨(R Z1990 u110 110),Z5676,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2726 113),Z6963,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z310,(R Z4212 u93 93),Z310,Z310⟩,⟨(R u26 Z1316 26),Z5036,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2094,Z5796,Z2094,Z2094⟩,⟨(R u26 Z2966 26),Z7216,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨Z1573,(R Z5318 u86 86),Z1573,Z1573⟩,⟨(R u107 Z2273 107),(R (R Z6284 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7341 u16 16) u80 80),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z906,(R Z4769 u86 86),Z906,Z906⟩,⟨(R u107 Z1815 107),(R Z5473 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R (R Z6777 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,Z7448,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7521 u64 64),(R u65 Z21 65)⟩,⟨Z993,(R Z4804 u86 86),Z993,Z993⟩,⟨Z1864,(R Z5503 u86 86),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z6862 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z175,Z3885,Z7728,Z175⟩,⟨Z1172,(R Z4957 u86 86),Z1172,Z1172⟩,⟨Z2044,(R Z5718 u93 93),Z2044,Z2044⟩,⟨Z2810,Z7012,Z2810,Z2810⟩⟩,⟨⟨Z354,Z4296,Z354,Z354⟩,⟨Z1403,(R Z5214 u86 86),Z1403,Z1403⟩,⟨Z2201,Z5843,Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z7271 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4572 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5378 u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2325 109),Z6462,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7591,(R u1 Z38 1)⟩,⟨Z1022,Z4846,Z1022,Z1022⟩,⟨Z1889,(R (R Z5548 u87 87) u96 96),Z1889,Z1889⟩,⟨Z2653,(R Z6916 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z195 1),Z4024,(R Z7814 u64 64),(R u1 Z195 1)⟩,⟨Z1216,Z4997,Z1216,Z1216⟩,⟨Z2061,(R Z5743 u93 93),Z2061,Z2061⟩,⟨(R Z2865 u64 64),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z391,(R Z4344 u86 86),Z391,Z391⟩,⟨Z1421,(R Z5259 u93 93),Z1421,Z1421⟩,⟨(R u107 Z2228 107),(R (R Z6108 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3091,(R (R Z7304 u16 16) u80 80),Z3091,Z3091⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4640,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5424 u86 86) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2478,Z6554,Z2478,Z2478⟩,⟨Z3437,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7633,(R u1 Z89 1)⟩,⟨Z1042,Z4868,Z1042,Z1042⟩,⟨Z1962,(R Z5659 u93 93),Z1962,Z1962⟩,⟨Z2680,Z6935,Z2680,Z2680⟩⟩,⟨⟨(R Z269 u14 14),Z4096,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1255 26),(R Z5017 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2082,(R Z5770 u96 96),Z2082,Z2082⟩,⟨Z2889,(R (R Z7185 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u26 Z462 26),(R Z4408 u87 87),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1459,Z5288,Z1459,Z1459⟩,⟨(R u43 Z2245 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3185 126),(R (R Z7327 u16 16) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4737 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1775,(R (R Z5457 u86 86) u93 93),Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R (R Z6748 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3538,Z7426,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7673,Z141⟩,⟨Z1108,(R Z4926 u93 93),Z1108,Z1108⟩,⟨(R Z1995 u110 110),Z5684,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2750,(R Z6970 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z321,Z4224,Z321,Z321⟩,⟨(R u26 Z1323 26),Z5042,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2099,Z5802,Z2099,Z2099⟩,⟨(R u126 Z2984 126),Z7227,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4520 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1577,(R Z5322 u86 86),Z1577,Z1577⟩,⟨(R u107 Z2277 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3301 126),(R (R Z7347 u16 16) u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4777,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1828 107),(R Z5477 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,Z7461,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7539,(R u65 Z25 65)⟩,⟨Z999,(R Z4808 u86 86),Z999,Z999⟩,⟨Z1873,(R Z5528 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6875,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z181,Z3926,(R Z7747 u64 64),Z181⟩,⟨Z1204,(R Z4961 u86 86),Z1204,Z1204⟩,⟨Z2049,(R Z5722 u93 93),Z2049,Z2049⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7026 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z372,(R Z4322 u86 86),Z372,Z372⟩,⟨Z1409,(R Z5218 u86 86),Z1409,Z1409⟩,⟨(R Z2206 u110 110),Z5863,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3067,(R Z7289 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z605,(R Z4580 u96 96),Z605,Z605⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),Z5391,(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u45 Z2330 45),Z6474,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,(R (R Z7381 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R Z7596 u64 64),(R u1 Z44 1)⟩,⟨Z1027,(R Z4852 u93 93),Z1027,Z1027⟩,⟨(R u109 Z1918 109),(R Z5566 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,(R (R Z6920 u16 16) u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R Z7822 u64 64),(R u65 Z225 65)⟩,⟨Z1220,(R Z5003 u93 93),Z1220,Z1220⟩,⟨Z2065,(R Z5754 u96 96),Z2065,Z2065⟩,⟨Z2873,Z7152,Z2873,Z2873⟩⟩,⟨⟨(R Z400 u80 80),(R Z4352 u86 86),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u26 Z1425 26),(R Z5264 u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2233 107),Z6174,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3096,(R (R Z7308 u16 16) u80 80),Z3096,Z3096⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4664,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1743,(R (R Z5428 u86 86) u87 87),Z1743,Z1743⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6568 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3463,Z7405,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7642 u64 64),(R u1 Z100 1)⟩,⟨Z1065,Z4877,Z1065,Z1065⟩,⟨Z1969,(R Z5665 u96 96),Z1969,Z1969⟩,⟨Z2705,Z6943,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z284 78),Z4108,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5023,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2086,(R Z5776 u96 96),Z2086,Z2086⟩,⟨(R u113 Z2934 113),Z7190,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4474 u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1463 u90 90),Z5299,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2249 43),(R (R Z6250 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R (R Z7332 u16 16) u80 80),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4742,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,(R (R Z5461 u86 86) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z7680,Z159⟩,⟨Z1149,Z4933,Z1149,Z1149⟩,⟨Z2015,Z5694,Z2015,Z2015⟩,⟨(R u126 Z2771 126),Z6978,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z331,Z4240,Z331,Z331⟩,⟨Z1382,Z5048,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5811,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7233,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),(R Z4534 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 Z1581 63),(R Z5336 u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u45 Z2301 45),Z6308,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3315 u96 96) u127 127),(R (R Z7354 u16 16) u80 80),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z958,Z4781,Z958,Z958⟩,⟨Z1841,(R Z5483 u86 86),Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z6808,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,Z7481,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z7574,(R u65 Z29 65)⟩,⟨Z1005,(R (R Z4816 u87 87) u96 96),Z1005,Z1005⟩,⟨Z1879,(R (R Z5536 u87 87) u93 93),Z1879,Z1879⟩,⟨Z2642,(R (R Z6885 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨Z186,(R Z3989 u86 86),(R Z7762 u64 64),Z186⟩,⟨Z1208,(R (R Z4969 u87 87) u96 96),Z1208,Z1208⟩,⟨Z2053,(R Z5728 u93 93),Z2053,Z2053⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7033 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4330 u86 86) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1413,(R (R Z5225 u87 87) u96 96),Z1413,Z1413⟩,⟨(R u43 Z2217 43),Z6058,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3076,(R (R Z7295 u16 16) u80 80),Z3076,Z3076⟩⟩,⟨⟨(R Z614 u80 80),Z4604,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5408,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6494,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3394,(R (R Z7386 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7611 u64 64),(R u65 Z65 65)⟩,⟨Z1031,(R Z4856 u93 93),Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R Z5578 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,(R (R Z6926 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),(R Z4062 u86 86),(R Z7832 u64 64),(R u65 Z232 65)⟩,⟨Z1246,(R Z5007 u93 93),Z1246,Z1246⟩,⟨Z2069,(R Z5758 u96 96),Z2069,Z2069⟩,⟨Z2879,(R (R Z7175 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z405 u80 80),(R Z4360 u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1429 26),(R Z5270 u96 96),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2237 107),Z6218,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3101,(R (R Z7315 u16 16) u80 80),Z3101,Z3101⟩⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨Z1755,(R Z5447 u86 86),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6638,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7413,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7648,(R u65 Z117 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4886,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1975,(R Z5669 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6958 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z304,(R Z4196 u86 86),Z304,Z304⟩,⟨(R u26 Z1309 26),Z5030,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2090,Z5790,Z2090,Z2090⟩,⟨(R u26 Z2950 26),Z7200,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u78 Z498 78),Z4488,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1488 u30 30),(R (R Z5313 u86 86) u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2269 107),(R (R Z6264 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R (R Z7337 u16 16) u80 80),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),(R (R Z5467 u86 86) u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2522,(R (R Z6772 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3578,Z7442,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z163,Z3866,(R Z7686 u64 64),Z163⟩,⟨Z1158,(R Z4942 u96 96),Z1158,Z1158⟩,⟨(R Z2021 u47 47),(R (R Z5708 u93 93) u96 96),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2787,Z6988,Z2787,Z2787⟩⟩,⟨⟨Z344,(R Z4260 u87 87),Z344,Z344⟩,⟨Z1388,Z5199,Z1388,Z1388⟩,⟨Z2155,Z5820,Z2155,Z2155⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7238,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4554 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1585 63),(R Z5367 u93 93),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2309 45),Z6320,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3327,(R (R Z7358 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z983 u87 87),Z4793,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,(R Z5489 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R Z7485 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7506,(R u1 Z18 1)⟩,⟨Z989,(R Z4801 u86 86),Z989,Z989⟩,⟨Z1861,(R Z5496 u86 86),Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z6844,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z172,Z3882,Z7708,Z172⟩,⟨Z1163,(R Z4954 u86 86),Z1163,Z1163⟩,⟨Z2035,(R (R Z5713 u93 93) u96 96),Z2035,Z2035⟩,⟨(R u63 Z2801 63),Z6997,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z351 u87 87),Z4280,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1393,(R (R Z5211 u86 86) u93 93),Z1393,Z1393⟩,⟨Z2178,Z5832,Z2178,Z2178⟩,⟨(R u107 Z3033 107),Z7253,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4566 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1590 63),(R Z5375 u96 96),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2321 109),Z6450,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R (R Z7372 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7586,Z35⟩,⟨Z1018,(R Z4839 u96 96),Z1018,Z1018⟩,⟨Z1886,(R (R Z5545 u87 87) u96 96),Z1886,Z1886⟩,⟨Z2650,Z6907,Z2650,Z2650⟩⟩,⟨⟨Z191,(R Z4012 u96 96),Z7799,Z191⟩,⟨Z1213,(R Z4975 u87 87),Z1213,Z1213⟩,⟨Z2058,(R Z5738 u93 93),Z2058,Z2058⟩,⟨Z2853,(R (R Z7054 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z385,(R Z4338 u86 86),Z385,Z385⟩,⟨Z1418,Z5254,Z1418,Z1418⟩,⟨(R (R u43 Z2225 43) u47 47),Z6086,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3085,(R (R Z7301 u16 16) u80 80),Z3085,Z3085⟩⟩,⟨⟨(R u45 Z631 45),Z4628,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5421 u86 86) u87 87) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6526,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3433,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7629 u64 64),(R u65 Z70 65)⟩,⟨Z1036,(R Z4863 u96 96),Z1036,Z1036⟩,⟨Z1946,(R Z5656 u93 93),Z1946,Z1946⟩,⟨Z2676,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2676,Z2676⟩⟩,⟨⟨Z247,(R Z4084 u96 96),(R Z7847 u64 64),Z247⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z5014 u96 96),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2079,(R Z5765 u96 96),Z2079,Z2079⟩,⟨Z2886,(R (R Z7182 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),(R Z4392 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨Z2242,(R (R Z6236 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7321 u16 16) u80 80),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z750 u47 47),Z4712,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1771,(R (R (R Z5454 u86 86) u93 93) u96 96),Z1771,Z1771⟩,⟨(R u113 Z2511 113),Z6721,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z7422 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7664,(R u65 Z128 65)⟩,⟨Z1102,Z4895,Z1102,Z1102⟩,⟨(R Z1991 u110 110),Z5677,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2734,Z6967,Z2734,Z2734⟩⟩,⟨⟨Z315,(R Z4214 u96 96),Z315,Z315⟩,⟨(R u26 Z1317 26),Z5037,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2095,Z5797,Z2095,Z2095⟩,⟨(R u126 Z2973 126),Z7223,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4514 u93 93) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1574,(R Z5319 u86 86),Z1574,Z1574⟩,⟨(R u107 Z2274 107),(R (R Z6288 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z4772,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u107 Z1818 107),(R Z5474 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,Z7449,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7523,(R u65 Z22 65)⟩,⟨Z995,(R Z4805 u86 86),Z995,Z995⟩,⟨Z1866,(R (R Z5521 u87 87) u93 93),Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z6866,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z176,Z3886,(R Z7729 u64 64),Z176⟩,⟨Z1201,(R Z4958 u86 86),Z1201,Z1201⟩,⟨Z2046,(R Z5719 u93 93),Z2046,Z2046⟩,⟨Z2816,(R Z7015 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z359,Z4298,Z359,Z359⟩,⟨Z1404,(R Z5215 u86 86),Z1404,Z1404⟩,⟨(R Z2202 u110 110),Z5847,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3047 u127 127),(R Z7277 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4574 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),Z5382,(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u109 Z2326 109),Z6464,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R (R Z7377 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7592,(R u1 Z39 1)⟩,⟨Z1024,(R (R Z4849 u93 93) u96 96),Z1024,Z1024⟩,⟨Z1890,(R Z5551 u87 87),Z1890,Z1890⟩,⟨Z2654,(R (R Z6917 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z200 1),Z4026,(R Z7816 u64 64),(R u1 Z200 1)⟩,⟨Z1217,Z4998,Z1217,Z1217⟩,⟨Z2062,(R Z5744 u93 93),Z2062,Z2062⟩,⟨(R Z2866 u64 64),Z7097,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z392,(R Z4346 u86 86),Z392,Z392⟩,⟨Z1422,(R Z5260 u93 93),Z1422,Z1422⟩,⟨(R u107 Z2229 107),(R (R Z6169 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3093,(R (R Z7305 u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4652,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5425 u86 86) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u110 110),Z6560,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3439,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,Z7637,(R u1 Z90 1)⟩,⟨Z1044,Z4870,Z1044,Z1044⟩,⟨Z1964,(R Z5660 u93 93),Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z6936,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4100,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1257 26),(R Z5018 u96 96),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2083,(R Z5771 u96 96),Z2083,Z2083⟩,⟨Z2892,(R (R Z7186 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z463,(R Z4412 u87 87),Z463,Z463⟩,⟨(R (R Z1460 u90 90) u96 96),Z5289,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2246 43),(R (R Z6244 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3186 126),(R (R Z7328 u16 16) u80 80),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4739,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1778,(R (R Z5458 u86 86) u93 93),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z6763 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z7428,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3858,Z7676,Z146⟩,⟨Z1111,(R Z4927 u96 96),Z1111,Z1111⟩,⟨Z1996,Z5687,Z1996,Z1996⟩,⟨(R Z2755 u62 62),Z6971,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z323,Z4228,Z323,Z323⟩,⟨(R u26 Z1327 26),Z5043,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2100,Z5803,Z2100,Z2100⟩,⟨Z2986,Z7228,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z545 107),(R Z4524 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,(R Z5323 u86 86),Z1578,Z1578⟩,⟨(R u107 Z2278 107),Z6302,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3302 126),(R (R Z7349 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4778,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1833,(R Z5478 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6794,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3617,Z7464,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7567,(R u65 Z26 65)⟩,⟨Z1001,(R Z4809 u86 86),Z1001,Z1001⟩,⟨Z1876,(R Z5529 u87 87),Z1876,Z1876⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z182,(R Z3934 u96 96),Z7750,Z182⟩,⟨Z1205,(R Z4962 u86 86),Z1205,Z1205⟩,⟨Z2050,(R Z5725 u93 93),Z2050,Z2050⟩,⟨(R Z2836 u87 87),(R Z7030 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4326 u86 86) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1410,(R Z5219 u86 86),Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z6042,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3073 u64 64),(R Z7292 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z611,Z4592,Z611,Z611⟩,⟨Z1630,Z5393,Z1630,Z1630⟩,⟨(R u45 Z2331 45),Z6478,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3388,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7605,(R u65 Z62 65)⟩,⟨Z1028,(R Z4853 u93 93),Z1028,Z1028⟩,⟨(R u109 Z1924 109),(R Z5569 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,(R (R Z6922 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R Z7826 u64 64),(R u65 Z226 65)⟩,⟨Z1221,(R Z5004 u93 93),Z1221,Z1221⟩,⟨Z2066,(R Z5755 u96 96),Z2066,Z2066⟩,⟨Z2874,Z7160,Z2874,Z2874⟩⟩,⟨⟨(R Z401 u80 80),(R Z4354 u86 86),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u26 Z1426 26),(R Z5265 u93 93),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2234 107),Z6176,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3098,(R (R Z7309 u16 16) u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4674,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1745,(R (R Z5443 u86 86) u93 93),Z1745,Z1745⟩,⟨(R Z2486 u80 80),Z6614,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3464,Z7406,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7644,(R u1 Z104 1)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4879,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1970,(R Z5666 u96 96),Z1970,Z1970⟩,⟨(R u113 Z2712 113),Z6944,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4112,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5024,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2087,(R Z5779 u96 96),Z2087,Z2087⟩,⟨(R u113 Z2937 113),Z7191,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z489,(R Z4476 u96 96),Z489,Z489⟩,⟨(R (R Z1465 u90 90) u96 96),Z5300,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u43 Z2250 43),(R (R Z6254 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R (R Z7333 u16 16) u80 80),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4743,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,(R (R Z5464 u86 86) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,(R Z7433 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z160,Z3862,(R Z7681 u64 64),Z160⟩,⟨Z1152,Z4934,Z1152,Z1152⟩,⟨(R Z2017 u47 47),Z5698,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2772,Z6980,Z2772,Z2772⟩⟩,⟨⟨Z333,Z4244,Z333,Z333⟩,⟨Z1383,Z5051,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5817,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3002 43),Z7234,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4536 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1582 63),Z5358,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2306 45),Z6310,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R (R Z7355 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z959,(R Z4784 u86 86),Z959,Z959⟩,⟨Z1844,(R Z5484 u86 86),Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,(R Z7482 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,Z7575,(R u65 Z30 65)⟩,⟨Z1008,(R Z4820 u87 87),Z1008,Z1008⟩,⟨Z1880,(R (R Z5537 u87 87) u93 93),Z1880,Z1880⟩,⟨Z2645,(R (R Z6901 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨Z187,(R Z3990 u86 86),Z7764,Z187⟩,⟨Z1209,(R Z4970 u87 87),Z1209,Z1209⟩,⟨Z2054,(R Z5729 u93 93),Z2054,Z2054⟩,⟨Z2840,(R Z7035 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4331 u86 86) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1414 26),(R Z5231 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2218 43),Z6060,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3077 u64 64),(R (R Z7296 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z615,Z4608,Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5409,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6496,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3395,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7617 u64 64),(R u65 Z66 65)⟩,⟨Z1032,(R Z4859 u96 96),Z1032,Z1032⟩,⟨(R u109 Z1936 109),(R Z5581 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2672,(R (R Z6927 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z233 65),(R Z4063 u86 86),Z7834,(R u65 Z233 65)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z5008 u93 93),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2072,(R Z5761 u96 96),Z2072,Z2072⟩,⟨Z2880,(R (R Z7176 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z414 1),(R Z4376 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z5271 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2238 107),Z6222,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3102,(R (R Z7316 u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4694,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1756,(R Z5448 u86 86),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z7415,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7649,(R u65 Z118 65)⟩,⟨Z1096,Z4889,Z1096,Z1096⟩,⟨Z1976,Z5672,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6959,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z307,(R Z4200 u87 87),Z307,Z307⟩,⟨(R u26 Z1310 26),Z5031,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2091,Z5791,Z2091,Z2091⟩,⟨(R u26 Z2956 26),(R Z7201 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z500,Z4492,Z500,Z500⟩,⟨(R Z1489 u30 30),(R Z5315 u86 86),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2270 107),(R (R Z6265 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R (R Z7338 u16 16) u80 80),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4747,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),(R (R Z5468 u86 86) u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,(R Z7443 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3868,(R Z7687 u64 64),Z164⟩,⟨Z1159,Z4946,Z1159,Z1159⟩,⟨(R Z2022 u47 47),(R (R Z5709 u93 93) u96 96),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2790,Z6990,Z2790,Z2790⟩⟩,⟨⟨(R Z347 u87 87),Z4268,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1389,Z5204,Z1389,Z1389⟩,⟨Z2170,Z5823,Z2170,Z2170⟩,⟨(R u43 Z3015 43),Z7244,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z565,(R Z4556 u96 96),Z565,Z565⟩,⟨Z1586,(R Z5368 u93 93),Z1586,Z1586⟩,⟨(R u45 Z2310 45),Z6334,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,(R (R Z7360 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u87 87),Z4794,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,(R Z5490 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6824,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R Z7488 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7507,(R u65 Z19 65)⟩,⟨Z990,(R (R Z4802 u86 86) u93 93),Z990,Z990⟩,⟨Z1862,(R Z5499 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6847 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z173,Z3883,Z7710,Z173⟩,⟨Z1164,(R (R Z4955 u86 86) u93 93),Z1164,Z1164⟩,⟨Z2041,(R (R Z5714 u93 93) u96 96),Z2041,Z2041⟩,⟨(R u63 Z2804 63),Z6999,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z352 u87 87),Z4284,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1394,(R (R Z5212 u86 86) u96 96),Z1394,Z1394⟩,⟨Z2179,Z5839,Z2179,Z2179⟩,⟨(R u107 Z3035 107),Z7255,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4568 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 Z1591 63),(R Z5376 u96 96),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R (R Z7373 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R Z7587 u64 64),(R u1 Z36 1)⟩,⟨Z1020,Z4843,Z1020,Z1020⟩,⟨Z1887,(R (R Z5546 u87 87) u96 96),Z1887,Z1887⟩,⟨Z2651,Z6913,Z2651,Z2651⟩⟩,⟨⟨Z192,Z4016,Z7812,Z192⟩,⟨Z1214,(R Z4976 u87 87),Z1214,Z1214⟩,⟨Z2059,(R Z5739 u93 93),Z2059,Z2059⟩,⟨(R Z2861 u64 64),(R (R Z7055 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z386,(R Z4340 u86 86),Z386,Z386⟩,⟨Z1419,Z5255,Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z6094,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3087,(R (R Z7302 u16 16) u80 80),Z3087,Z3087⟩⟩,⟨⟨(R u45 Z634 45),Z4632,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5422 u86 86) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6528,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3434,(R (R Z7392 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R Z7631 u64 64),(R u65 Z71 65)⟩,⟨Z1038,(R Z4864 u96 96),Z1038,Z1038⟩,⟨Z1949,(R Z5657 u93 93),Z1949,Z1949⟩,⟨Z2678,Z6933,Z2678,Z2678⟩⟩,⟨⟨Z251,Z4088,(R Z7848 u64 64),Z251⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5015 u96 96),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2080,(R Z5768 u96 96),Z2080,Z2080⟩,⟨Z2887,(R (R Z7183 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z455,(R Z4400 u87 87),Z455,Z455⟩,⟨Z1448,Z5282,Z1448,Z1448⟩,⟨(R u43 Z2243 43),(R (R Z6238 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7322 u16 16) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4734,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1772,(R (R Z5455 u86 86) u93 93),Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z6724,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3525,Z7423,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7666 u64 64),(R u65 Z130 65)⟩,⟨Z1105,Z4898,Z1105,Z1105⟩,⟨(R Z1993 u110 110),Z5681,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2737,Z6968,Z2737,Z2737⟩⟩,⟨⟨Z318,(R Z4216 u96 96),Z318,Z318⟩,⟨(R u26 Z1321 26),Z5038,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2097,Z5798,Z2097,Z2097⟩,⟨(R u126 Z2978 126),Z7225,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4516 u93 93) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1575,(R Z5320 u86 86),Z1575,Z1575⟩,⟨(R u107 Z2275 107),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7343 u16 16) u80 80),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4773 u93 93),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u107 Z1819 107),(R Z5475 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6779,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,Z7451,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7527,(R u65 Z23 65)⟩,⟨Z996,(R Z4806 u86 86),Z996,Z996⟩,⟨Z1869,(R (R Z5522 u87 87) u96 96),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z6868 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z178,Z3910,Z7744,Z178⟩,⟨Z1202,(R Z4959 u86 86),Z1202,Z1202⟩,⟨Z2047,(R Z5720 u93 93),Z2047,Z2047⟩,⟨Z2819,Z7018,Z2819,Z2819⟩⟩,⟨⟨Z360,Z4300,Z360,Z360⟩,⟨Z1407,(R Z5216 u86 86),Z1407,Z1407⟩,⟨(R Z2203 u110 110),Z5853,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3052,(R Z7286 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z593,(R Z4576 u96 96),Z593,Z593⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z5384,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨(R u109 Z2327 109),Z6470,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,(R (R Z7378 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,Z7593,(R u1 Z42 1)⟩,⟨Z1025,(R Z4850 u93 93),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R Z5560 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R (R Z6918 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z4028,(R Z7817 u64 64),(R u1 Z206 1)⟩,⟨Z1218,Z4999,Z1218,Z1218⟩,⟨Z2063,(R Z5747 u93 93),Z2063,Z2063⟩,⟨Z2868,Z7110,Z2868,Z2868⟩⟩,⟨⟨Z395,(R Z4348 u86 86),Z395,Z395⟩,⟨Z1423,(R Z5261 u93 93),Z1423,Z1423⟩,⟨(R u107 Z2230 107),(R (R Z6170 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3094,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3094,Z3094⟩⟩,⟨⟨(R u109 Z657 109),Z4656,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,(R (R Z5426 u86 86) u87 87),Z1731,Z1731⟩,⟨(R (R Z2483 u80 80) u110 110),Z6562,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3460,Z7399,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z7639,(R u1 Z91 1)⟩,⟨Z1045,Z4872,Z1045,Z1045⟩,⟨Z1965,(R Z5663 u96 96),Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z6938,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z275 78),Z4104,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u26 Z1258 26),Z5021,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2084,(R Z5774 u96 96),Z2084,Z2084⟩,⟨(R u49 Z2902 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4470 u93 93),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5293,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u43 Z2247 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R (R Z7330 u16 16) u80 80),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4740 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R (R Z5459 u86 86) u93 93),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3542,Z7429,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z156,Z3859,(R Z7677 u64 64),Z156⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨Z2006,Z5690,Z2006,Z2006⟩,⟨(R Z2759 u62 62),Z6972,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨Z1360,Z5044,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5804,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2989 126),Z7231,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4528 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1579 63),(R Z5324 u86 86),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2299 45),Z6304,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3304 126),(R (R Z7351 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z936,Z4779,Z936,Z936⟩,⟨Z1837,(R Z5481 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6798,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,(R Z7467 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7568,(R u65 Z27 65)⟩,⟨Z1002,(R Z4810 u86 86),Z1002,Z1002⟩,⟨Z1877,(R (R (R Z5532 u87 87) u93 93) u96 96),Z1877,Z1877⟩,⟨Z2633,(R Z6882 u64 64),Z2633,Z2633⟩⟩,⟨⟨Z184,Z3976,(R Z7753 u64 64),Z184⟩,⟨Z1206,(R Z4963 u86 86),Z1206,Z1206⟩,⟨Z2051,(R Z5726 u93 93),Z2051,Z2051⟩,⟨(R (R Z2837 u87 87) u127 127),Z7031,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z376,(R (R Z4328 u86 86) u93 93),Z376,Z376⟩,⟨Z1411,(R Z5223 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z6044,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3074 u64 64),(R (R Z7293 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4596,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5403,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2334 45),Z6486,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3390,(R (R Z7383 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7606,(R u65 Z63 65)⟩,⟨Z1029,(R Z4854 u93 93),Z1029,Z1029⟩,⟨(R u109 Z1925 109),(R Z5573 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2669,(R (R Z6924 u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z4056,Z7828,(R u65 Z227 65)⟩,⟨Z1223,(R Z5005 u93 93),Z1223,Z1223⟩,⟨Z2067,(R Z5756 u96 96),Z2067,Z2067⟩,⟨Z2875,(R (R Z7173 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z403 u80 80),(R Z4356 u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1427 26),(R Z5268 u96 96),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2235 107),Z6186,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3099,(R (R Z7310 u16 16) u80 80),Z3099,Z3099⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4676,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1746,(R (R Z5444 u86 86) u96 96),Z1746,Z1746⟩,⟨(R u49 Z2490 49),Z6616,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z7411,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,Z7646,(R u65 Z115 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4880,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1972,(R Z5667 u96 96),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z6945 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4192,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1304 u90 90),Z5025,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2088,(R Z5783 u96 96),Z2088,Z2088⟩,⟨Z2946,Z7192,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z492 78),Z4480,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1483,Z5303,Z1483,Z1483⟩,⟨(R u43 Z2251 43),(R (R Z6256 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3195 126),(R (R Z7335 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4744,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R (R Z5465 u86 86) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3574,Z7434,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z7683,Z161⟩,⟨Z1154,(R Z4937 u86 86),Z1154,Z1154⟩,⟨(R Z2018 u47 47),Z5699,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u126 Z2774 126),(R Z6981 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z335,(R Z4254 u86 86),Z335,Z335⟩,⟨Z1385,(R Z5193 u86 86),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5818,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7236,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4540 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1583,(R (R Z5363 u93 93) u96 96),Z1583,Z1583⟩,⟨(R u45 Z2307 45),Z6312,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3319,(R (R Z7356 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z960,(R Z4788 u93 93),Z960,Z960⟩,⟨Z1847,(R Z5485 u86 86),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R Z6817 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,Z7483,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,Z7576,(R u65 Z31 65)⟩,⟨Z1009,(R Z4821 u87 87),Z1009,Z1009⟩,⟨Z1882,(R (R Z5539 u87 87) u93 93),Z1882,Z1882⟩,⟨Z2646,Z6902,Z2646,Z2646⟩⟩,⟨⟨Z188,(R Z3991 u86 86),(R Z7765 u64 64),Z188⟩,⟨Z1210,(R Z4972 u87 87),Z1210,Z1210⟩,⟨Z2055,(R Z5732 u93 93),Z2055,Z2055⟩,⟨Z2841,(R Z7036 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z380,(R (R Z4332 u86 86) u96 96),Z380,Z380⟩,⟨(R u26 Z1415 26),(R Z5232 u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),Z6070,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3078 u64 64),(R (R Z7297 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4612,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5412,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,Z6502,Z2435,Z2435⟩,⟨Z3397,(R (R Z7388 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7626 u64 64),(R u65 Z67 65)⟩,⟨Z1033,(R Z4860 u96 96),Z1033,Z1033⟩,⟨Z1939,(R (R Z5653 u93 93) u96 96),Z1939,Z1939⟩,⟨Z2673,(R (R Z6928 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),(R Z4064 u86 86),Z7835,(R u65 Z237 65)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z5009 u93 93),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2076,(R Z5762 u96 96),Z2076,Z2076⟩,⟨Z2883,(R (R Z7177 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u87 87) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1431,(R Z5273 u96 96),Z1431,Z1431⟩,⟨(R u107 Z2239 107),(R Z6230 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3103,(R (R Z7318 u16 16) u80 80),Z3103,Z3103⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4696,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1768,(R Z5449 u86 86),Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7419,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,Z7650,(R u65 Z125 65)⟩,⟨Z1098,Z4890,Z1098,Z1098⟩,⟨Z1982,Z5674,Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z6960,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z4206,Z308,Z308⟩,⟨(R u26 Z1311 26),Z5032,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2092,Z5792,Z2092,Z2092⟩,⟨Z2960,(R Z7214 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u78 Z503 78),Z4494,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1490 u30 30),(R (R Z5316 u86 86) u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2271 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7339 u16 16) u80 80),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z883,Z4748,Z883,Z883⟩,⟨(R u43 Z1802 43),(R (R Z5469 u86 86) u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7445,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3875,Z7693,Z165⟩,⟨Z1160,Z4947,Z1160,Z1160⟩,⟨Z2026,(R (R Z5710 u93 93) u96 96),Z2026,Z2026⟩,⟨(R u63 Z2795 63),(R Z6991 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z348,(R Z4272 u93 93),Z348,Z348⟩,⟨Z1390,Z5205,Z1390,Z1390⟩,⟨Z2175,Z5824,Z2175,Z2175⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7246,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z573,(R Z4558 u96 96),Z573,Z573⟩,⟨(R u63 Z1587 63),(R Z5369 u93 93),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2311 45),Z6336,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3335,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z985 u87 87),Z4795,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,(R Z5491 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6828 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3649,Z7491,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34592 ok34592)
