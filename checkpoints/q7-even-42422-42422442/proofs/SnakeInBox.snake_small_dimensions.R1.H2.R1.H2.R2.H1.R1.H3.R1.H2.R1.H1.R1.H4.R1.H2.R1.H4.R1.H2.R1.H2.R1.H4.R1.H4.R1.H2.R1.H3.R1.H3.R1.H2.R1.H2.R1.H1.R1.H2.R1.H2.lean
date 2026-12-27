import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 8560172060188781084734) (lf 57349)) (node (lf 88255274414891845003001860) (lf 138548129792016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1024059) (lf 9371783754641110941742) (lf 1024059) (lf 1024059)) (node (lf 7852597349) (lf 7231790286609372577804) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3162467) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915957384) (lf 9150449835259330035736) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4362543153) (lf 109964048269376) (lf 4362543153) (lf 4362543153)) (node (lf 15906717924) (lf 8781713105571002810380) (lf 15906717924) (lf 15906717924))) (node (node (lf 26939175854093) (lf 107214061027356) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651750) (lf 1135009369000722460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053955576127045770) (lf 950356289538883622) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104664330421) (lf 8781415881189735350308) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893319) (lf 16644595832) (lf 10268893319) (lf 10268893319)) (node (lf 134152566636692) (lf 9298059819944828796958) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368537) (lf 7674584199774221926408) (lf 14564368537) (lf 14564368537)) (node (lf 141304224653533) (lf 8707664936990316838954) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597579) (lf 3260711) (lf 9003083092232709718120) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1116976278524887064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 9150404814656219037748) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547845) (lf 6494001588452941152268) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 7315267627) (lf 9372080980121890029592) (lf 7315267627) (lf 7315267627)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (node (lf 131407143362735) (lf 1062927584633225230) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 97316510998665) (lf 139646432993308) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318457376912) (lf 17046683676) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436465225) (lf 1044951123838697520) (lf 5436465225) (lf 5436465225)) (node (lf 16577880247) (lf 1062939679261130788) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 756683904920027152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 7084333443002902364200) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 7231889363602151653384) (lf 1728715) (lf 1728715)) (node (lf 140204578889919) (lf 8781587021274110623786) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 7600815246673852039192) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672799) (lf 139650057355316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 792710503989641228) (lf 1908841) (lf 1908841))) (node (node (lf 9664831620) (lf 3416479) (lf 9664831620) (lf 9664831620)) (node (lf 892941) (lf 11274616860) (lf 892941) (lf 892941)) (node (lf 13893165191) (lf 950352988990685192) (lf 13893165191) (lf 13893165191)) (node (lf 7315726417) (lf 792714902036152340) (lf 7315726417) (lf 7315726417))) (node (node (lf 7748434236364146507923) (lf 1116988376039227438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 9371702681051725103134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 1099008065611399276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 9445795905419894161444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 9150296708473952649232) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 7379535391378320605224) (lf 66524816023577) (lf 66524816023577)) (node (lf 778271) (lf 1062924286098341896) (lf 778271) (lf 778271)) (node (lf 8658067521) (lf 8560226095687728234544) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (node (lf 57728186064937) (lf 98966247473176) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015911243935) (lf 138550679928886) (lf 105015911243935) (lf 105015911243935)) (node (lf 1117020815994978472) (lf 1098955282677432332) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 96217938911371) (lf 1144021517400522768) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 864790088797028380) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1071972719187050508) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224480056519836713138) (lf 6272640672762163413028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639461) (lf 7084369466302363254814) (lf 3825639461) (lf 3825639461)) (node (lf 1728711) (lf 6051171642093026263048) (lf 1728711) (lf 1728711)) (node (lf 16980598971) (lf 8707800042780114944038) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362330137) (lf 9297969740255699828752) (lf 4362330137) (lf 4362330137)) (node (lf 102816351084699) (lf 9150539916047970631720) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 9445777875628221857800) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 9003074055346641010738) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 9445831948510564352062) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9372062961325334003728) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389140533) (lf 9371810776238875213870) (lf 8389140533) (lf 8389140533)) (node (lf 7315693637) (lf 6125057699778824273932) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 90068884532267569981440010) (lf 113259898847256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1056833) (lf 136352327729216) (lf 1056833) (lf 1056833)) (node (lf 1957999) (lf 9445831921022773657612) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 102265520603164) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 927847081589604380) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 116009885696042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298276040563618382004) (lf 7674638258362913259556) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930791) (lf 139648580960286) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 6272640657369000624136) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910172) (lf 1044928579018096682) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1089541) (lf 3244331) (lf 9445804952201567518828) (lf 1089541)) (node (lf 127005338443943) (lf 6641539518842936737816) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956087) (lf 7379562419573154644020) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047274535) (lf 8781397853597086302220) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403045515) (lf 3277173) (lf 10403045515) (lf 10403045515)) (node (lf 352269) (lf 819741997224149020) (lf 352269) (lf 352269)) (node (lf 11953940565910645915652) (lf 116562057658446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1076488969238724782) (lf 8781713106670514438158) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 792713258540826760) (lf 1135014319085289502) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 1144050653250650140) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 1062965522482430002) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372063017957968363702) (lf 8560145024297365651492) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118757524668552) (lf 837748699420655632) (lf 118757524668552) (lf 118757524668552)) (node (lf 66524816023607) (lf 6715425583125804515368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 9002776794681489833992) (lf 1663131) (lf 1663131)) (node (lf 1153061709118554302) (lf 9445777894319919530026) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 9371702677753190219800) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405487) (lf 9150422830154240180278) (lf 106115691405487) (lf 106115691405487)) (node (lf 66527500509225) (lf 8560081960708442816524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060967) (lf 810743593928343580) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 950340894631034892) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657903697) (lf 8707664924895688933396) (lf 8657903697) (lf 8657903697))) (node (node (lf 46731190542357) (lf 837768497676632116) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 7379481342685233922078) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 5460866824533992112136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058410315284696) (lf 8707628905994274553894) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 87421577519247) (lf 6715371526736136437776) (lf 87421577519247) (lf 87421577519247)) (node (lf 94300641436780481776877592) (lf 7600923341861002149928) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 140752254075088) (lf 8560145008904202862600) (lf 140752254075088) (lf 140752254075088)) (node (lf 141304359002305) (lf 8781695110963702595632) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 6863008534118911098904) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833759) (lf 105565599039546) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040960235) (lf 8707718963693170966540) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 878301993096364056) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403519221927) (lf 1135006070465789980) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 1062965520066510862) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528305913909) (lf 7674593222366639472676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954846693886673028) (lf 12886237248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864357) (lf 9371765731446508404766) (lf 64325255864357) (lf 64325255864357)) (node (lf 1630359) (lf 8707502788712033533960) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 8781713119864653971494) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362313745) (lf 9371765723749927010320) (lf 4362313745) (lf 4362313745)) (node (lf 1126004372998078618) (lf 7084360467899201519662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 9445831918823750402056) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1071961172301299768) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8781713136357328388164) (lf 1335429)) (node (lf 8412526037914533249156) (lf 783709901133414424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 434205) (lf 116559910174766) (lf 434205) (lf 434205)) (node (lf 6778560549) (lf 738667308461096972) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3342697) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199679471754) (lf 139648178307096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 140750441922736) (lf 9150539929242110165056) (lf 140750441922736) (lf 140750441922736)) (node (lf 8523735087) (lf 738668407972724750) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473609) (lf 1335324) (lf 3288473609) (lf 3288473609)) (node (lf 401449) (lf 1144019866924613660) (lf 401449) (lf 401449)) (node (lf 131405666967695) (lf 1044951123436044330) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523817079) (lf 801730897383931940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910025) (lf 5829855753602429288464) (lf 1677910025) (lf 1677910025)) (node (lf 105015642841255) (lf 9150539910550412492830) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007699) (lf 7010510420318724866056) (lf 1007699) (lf 1007699)) (node (lf 70927023726655) (lf 7674701312056231444522) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 9371657641756916432920) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 9150449850652492824628) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257863) (lf 7010528436916257636364) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288637453) (lf 927828389891653660) (lf 3288637453) (lf 3288637453)) (node (lf 8412670170696942895236) (lf 138552693194836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8657952877) (lf 9002749779680795328532) (lf 8657952877) (lf 8657952877))) (node (node (lf 936845489248239752) (lf 900827139132686376) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031319406406334308386) (lf 6715371534432717832222) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 696403) (lf 1044951124778221630) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 8707800041680603316260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579275) (lf 927820693310242832) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542185) (lf 9150395800859894513704) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 8707655911099364409352) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841401) (lf 8707664940288851722288) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 95667712540696) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 105565330604086) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904835899561) (lf 9445525676248111906828) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810471) (lf 900815587817930780) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 950356287794053132) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380159482921353264) (lf 1098959680723943444) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 83417800140907063963435012) (lf 1144013272338382900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 6715425577628246376478) (lf 31339638579221) (lf 31339638579221)) (node (lf 974937) (lf 6493884492663606050824) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 8707664934791293583398) (lf 2056315) (lf 2056315))) (node (node (lf 104464276209814) (lf 9371702673355143708688) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341811) (lf 9150485872852442087464) (lf 4228341811) (lf 4228341811)) (node (lf 17181638864) (lf 8781532959386884407304) (lf 17181638864) (lf 17181638864)) (node (lf 17249050873) (lf 9445795912016963928112) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 7084387477402337886232) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371810785588751483038) (lf 9298023806540972556346) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040943787) (lf 8707745985290935238668) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 13087473688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904807) (lf 12214255644) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560226109437932765320) (lf 1062965520469164052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 112434676557187076642734132) (lf 9445480653445977653284) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954862087250813060) (lf 1135014321366990912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7852171285) (lf 9371783745845017919518) (lf 7852171285) (lf 7852171285)) (node (lf 5973385289) (lf 8707529810309797806088) (lf 5973385289) (lf 5973385289)) (node (lf 8658067573) (lf 792726996664057898) (lf 8658067573) (lf 8658067573))) (node (node (lf 319523) (lf 9150449830861283524624) (lf 319523) (lf 319523)) (node (lf 4362559541) (lf 6863008546213539004462) (lf 4362559541) (lf 4362559541)) (node (lf 1990891) (lf 6493893502061884063756) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1071984262045827128) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 8781713142954398154832) (lf 1335431)) (node (lf 30239724199943) (lf 864774695634042904) (lf 30239724199943) (lf 30239724199943)) (node (lf 11658900736126495391772) (lf 9150512897748741242926) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399558) (lf 3408241) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913991695749628042) (lf 9298113859841822457880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 17181450416) (lf 9372081002112122585152) (lf 17181450416) (lf 17181450416)) (node (lf 140203773485263) (lf 8560054940210190172174) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059469) (lf 116561319460892) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524493969) (lf 13825064988) (lf 97318524493969) (lf 97318524493969)) (node (lf 1071971074416656526) (lf 1153037514493132842) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114800375) (lf 9445534696641506197540) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410057) (lf 83572547584016) (lf 3825410057) (lf 3825410057)) (node (lf 855784546461073558) (lf 9372080983420424912926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 9445480638052814864392) (lf 1810643) (lf 1810643)) (node (lf 115457138711701987074490430) (lf 8560172049193664806954) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 6862945483724127797272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 9150485879449511854132) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911015) (lf 8707628891700623392780) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174300680324) (lf 3506553) (lf 79174300680324) (lf 79174300680324)) (node (lf 7315267597) (lf 810740295393411100) (lf 7315267597) (lf 7315267597)) (node (lf 13893181639) (lf 139654889193596) (lf 13893181639) (lf 13893181639)) (node (lf 7449944145) (lf 765693304271880212) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013707411) (lf 837765199141748782) (lf 12013707411) (lf 12013707411)) (node (lf 100617462112403) (lf 7600815249972386922526) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728659) (lf 1071984262045827155) (lf 1728659) (lf 1728659)) (node (lf 113643749955258445950812216) (lf 9003056033251550101540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 837756402512576650) (lf 6198817656675055681552) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279119913) (lf 9150404808059149271080) (lf 66524279119913) (lf 66524279119913)) (node (lf 2072797) (lf 7674647250169005228040) (lf 2072797) (lf 2072797)) (node (lf 70927023808577) (lf 1071953475719856176) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 9371729699350954491928) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117023) (lf 9371810780636921724982) (lf 140200686117023) (lf 140200686117023)) (node (lf 1117020816129425576) (lf 8781451896792614846476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 96216999387271) (lf 878304191582781456) (lf 96216999387271) (lf 96216999387271)) (node (lf 61027123585039) (lf 1135002771930857500) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485861384) (lf 1044912086343901196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577896691) (lf 8781713109969049321492) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 954870335600754742) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852171315) (lf 7822230222052832739358) (lf 7852171315) (lf 7852171315)) (node (lf 1777875) (lf 8707493781512778776584) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 1153012772662345766) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080612377) (lf 9297942718657935556624) (lf 2080612377) (lf 2080612377)) (node (lf 105015911276715) (lf 136350717116456) (lf 105015911276715) (lf 105015911276715)) (node (lf 942187) (lf 9002947931467330224136) (lf 942187) (lf 942187)) (node (lf 1157564759124410560) (lf 1098976173398360114) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 792726454291169416) (lf 9297996766251510611992) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4362592313) (lf 138550948364346) (lf 4362592313) (lf 4362592313)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 1135014318682636312) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746027) (lf 864793387331960860) (lf 131404458746027) (lf 131404458746027)) (node (lf 1663051) (lf 1044951123033391140) (lf 1663051) (lf 1663051)) (node (lf 139104933028021) (lf 7231889378995314442276) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691241495) (lf 1144024269602144328) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 9150449838557864919070) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901657) (lf 6567779555349635563528) (lf 8120901657) (lf 8120901657)) (node (lf 141304224768237) (lf 8707655929791062081578) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368227) (lf 9150485859658302554128) (lf 1368227) (lf 1368227)) (node (lf 483381) (lf 9297978763947629002798) (lf 483381) (lf 483381)) (node (lf 1990819) (lf 9445372553860781031436) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1099008059235991608) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 8560226103384309628990) (lf 155653)) (node (lf 99517145063557) (lf 139647641436176) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389091357) (lf 105564793733166) (lf 8389091357) (lf 8389091357)) (node (lf 7047258181) (lf 8559955859918876213260) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3195235) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915941000) (lf 9298023787849274884120) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 532537) (lf 9150485886046581620800) (lf 532537) (lf 532537)) (node (lf 16913375466) (lf 9003074034455920082956) (lf 16913375466) (lf 16913375466))) (node (node (lf 1140973577) (lf 98966985670684) (lf 1140973577) (lf 1140973577)) (node (lf 8781442908838841073806) (lf 1144016568389681180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 1062965521677123622) (lf 1695823) (lf 1695823)) (node (lf 134705544077493) (lf 9445498667844487168036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282175639) (lf 16913031292) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 116558836432926) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 8560027915313891016712) (lf 1777865) (lf 1777865)) (node (lf 139104664527069) (lf 9002812842170206535722) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3309863) (lf 9445804950002544263272) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1134990677302804504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956091) (lf 9297978767246163886132) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547813) (lf 747674507715854348) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 352293) (lf 756691601501437980) (lf 352293) (lf 352293)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (node (lf 140203773255855) (lf 8781505941087655018510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697043081) (lf 139651063988252) (lf 114908697043081) (lf 114908697043081)) (node (lf 105564995960976) (lf 1135020364117164060) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465169) (lf 1062965522348212272) (lf 5436465169) (lf 5436465169)) (node (lf 17114783975) (lf 1071946878650089508) (lf 17114783975) (lf 17114783975))) (node (node (lf 118757524684948) (lf 783705503086903312) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339772813353) (lf 7379481348182792060968) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 7674611221371986198536) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 8707908131370195288106) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216607263) (lf 9298276004821570879540) (lf 69823216607263) (lf 69823216607263)) (node (lf 8121032777) (lf 7010555458514021908492) (lf 8121032777) (lf 8121032777))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 11068532859376584917004) (lf 1116985074618007580) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 15503777927) (lf 950356287525617672) (lf 15503777927) (lf 15503777927)) (node (lf 7315726385) (lf 8560081965106489327636) (lf 7315726385) (lf 7315726385))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 8929061901273753084066) (lf 6715398556030482104350) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510330671253) (lf 1153051261139943532) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283625) (lf 9445804912619148918820) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080563215) (lf 9297870661063897497616) (lf 2080563215) (lf 2080563215)) (node (lf 66524279021593) (lf 9297996775047603634216) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832836817) (lf 1152996279987929096) (lf 14832836817) (lf 14832836817)) (node (lf 8658034753) (lf 8707800048277673082928) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 9150395792063801491480) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551866543) (lf 139650191573046) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925227) (lf 1152998479011184652) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 107212584484888) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221931) (lf 12080021532) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 1098994316951322636) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 6494001601647080685604) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 954870335869190202) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639445) (lf 100066161770526) (lf 3825639445) (lf 3825639445)) (node (lf 2023635) (lf 6272532570977943535624) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 8707908129171172032550) (lf 17114816755) (lf 17114816755))) (node (node (lf 4362330129) (lf 9371756716550672252944) (lf 4362330129) (lf 4362330129)) (node (lf 138001260109995) (lf 9298275998224501112872) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 8781713103371979554824) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9445795913116475555890) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 8707800059272789360708) (lf 1106053)) (node (lf 810740302977712260) (lf 9372080975723843518480) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 532509) (lf 109962840309806) (lf 532509) (lf 532509)) (node (lf 7315693605) (lf 6272631652368769122316) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3211625) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816082649227) (lf 116558433779736) (lf 102816082649227) (lf 102816082649227)) (node (lf 4362543153) (lf 138551351017536) (lf 4362543153) (lf 4362543153)) (node (lf 7449960527) (lf 6125057700878335901710) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 107214866432028) (lf 1140957193) (lf 1140957193)) (node (lf 401455) (lf 954868679756480540) (lf 401455) (lf 401455)) (node (lf 100948774286038799349235726) (lf 950363986388828202) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150688575524852891828) (lf 8560081973902582349860) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282224791) (lf 1144030866671910996) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 9150512888952648220702) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 6494001586253917896712) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 1062942977796014122) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3260715) (lf 9445831973799331790956) (lf 872488965)) (node (lf 100616656707719) (lf 7084261376612771282968) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356146207) (lf 105565196386356) (lf 35738356146207) (lf 35738356146207)) (node (lf 7449927719) (lf 9445480640251838119948) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3342709) (lf 11476787339) (lf 11476787339)) (node (lf 892971) (lf 864777994168942620) (lf 892971) (lf 892971)) (node (lf 1026937276696404162) (lf 138552290541646) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1144045712696787118) (lf 6567779561946705330196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 936828446616682632) (lf 783718705078321192) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 32439284441139) (lf 1144052852273938460) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 104459175182392) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 8707718976887310499876) (lf 2039929) (lf 2039929))) (node (node (lf 2080612379) (lf 864770297587531792) (lf 2080612379) (lf 2080612379)) (node (lf 31339772715033) (lf 7084360464600666636328) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056347) (lf 792708304966385672) (lf 2056347) (lf 2056347)) (node (lf 1153061708850118846) (lf 9003074050948594499626) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 6715398552731947221016) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405471) (lf 9297996782744185028662) (lf 106115691405471) (lf 106115691405471)) (node (lf 108807751456828358694338600) (lf 8707655913298387664908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603750411) (lf 3408255) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060943) (lf 819750793317302300) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 950349690724188172) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047094321) (lf 9002812830075578630164) (lf 7047094321) (lf 7047094321))) (node (node (lf 46730922074117) (lf 878304193998700596) (lf 46730922074117) (lf 46730922074117)) (node (lf 1482805) (lf 7600842271570151194654) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 6051162634893771505672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 792724797640802342) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014032031887) (lf 7084306408210998558736) (lf 105014032031887) (lf 105014032031887)) (node (lf 94300641405253634983526424) (lf 9150449844055423057960) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14765719760) (lf 8707718961494147710984) (lf 14765719760) (lf 14765719760)) (node (lf 17249067257) (lf 9003056039848619868208) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1122313) (lf 3440975) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 7084410014100092207262) (lf 7600923351756606799930) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16846266603) (lf 8781505939988143390732) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198697607) (lf 878304192119652376) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015240155279) (lf 1144013269854748700) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 950349691261059092) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727329169461) (lf 8560036937906308562980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813074) (lf 13087801408) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864341) (lf 7084387480700872769566) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023575) (lf 9445372551661757775880) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 9003074048749571244070) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362280977) (lf 9150422809263519252496) (lf 4362280977) (lf 4362280977)) (node (lf 1126004372998013082) (lf 9150395804158429397038) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 6051171644292049518604) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1153029265336860728) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 9445795923012080205892) (lf 1597573)) (node (lf 1026919682161262724) (lf 810731499300290584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1024053) (lf 136351119769646) (lf 1024053) (lf 1024053)) (node (lf 15906709733) (lf 7010501415318493364236) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064422562) (lf 7822347312344609701912) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 17181450430) (lf 9298113881832055013440) (lf 17181450430) (lf 17181450430)) (node (lf 7449731119) (lf 8560027918612425900046) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957257) (lf 1597468) (lf 5435957257) (lf 5435957257)) (node (lf 401425) (lf 13422362652) (lf 401425) (lf 401425)) (node (lf 131405532684431) (lf 1062965521945559082) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 8707664933691781955620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893641) (lf 6198790635077291409424) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841239) (lf 9298113863140357341214) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007691) (lf 7674593206973476683784) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747998) (lf 8707718980185845383210) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 6420223625954293252120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 9298023803242437673012) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257831) (lf 7231889365801174908940) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 7315267621) (lf 1116979577059786780) (lf 7315267621) (lf 7315267621)) (node (lf 1026937276495052932) (lf 139652204838996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976913) (lf 9445471637450629873684) (lf 7449976913) (lf 7449976913))) (node (node (lf 3422724115) (lf 1135014319756378152) (lf 3422724115) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 6862945487022662680606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 1062965523287736382) (lf 1745107) (lf 1745107)) (node (lf 70926621024313) (lf 8781587017975575740452) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550660251) (lf 1116971880478375952) (lf 12550660251) (lf 12550660251)) (node (lf 35737953542169) (lf 9297969753449839362088) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 8781442887394336833544) (lf 6241820701) (lf 6241820701)) (node (lf 8658083965) (lf 855780690384846896) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 7822203197156533583896) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200686117047) (lf 7600923349557583544374) (lf 140200686117047) (lf 140200686117047)) (node (lf 128108474212521) (lf 801717703244398604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387275) (lf 878285499884830736) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637770711055) (lf 11677319196) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874249) (lf 950357387305697292) (lf 57729796874249) (lf 57729796874249)) (node (lf 13577380159482652917808) (lf 1153002877057695764) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 83418980840614172431630340) (lf 878304194132918326) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 6862999530218191224862) (lf 64325255864371) (lf 64325255864371)) (node (lf 729111) (lf 630578718380752904) (lf 729111) (lf 729111)) (node (lf 8523849851) (lf 855775192826708006) (lf 8523849851) (lf 8523849851))) (node (node (lf 104464276209806) (lf 6715398548333900709904) (lf 104464276209806) (lf 104464276209806)) (node (lf 4228341803) (lf 9298059825442386935848) (lf 4228341803) (lf 4228341803)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877)) (node (lf 141304224751809) (lf 9003083061446384140336) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 7379535382582227583000) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371810785588483047582) (lf 9371810782835944980538) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16846250155) (lf 9445615748240659480588) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 927848735823216664) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 1116992771199516700) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 950352990869733412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905641320661) (lf 6494019616045590200356) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7379562407478526738462) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (node (lf 8658067565) (lf 7010555475006696325162) (lf 8658067565) (lf 8658067565))) (node (node (lf 352291) (lf 9298023783451228373008) (lf 352291) (lf 352291)) (node (lf 532539) (lf 7084369475098456277038) (lf 532539) (lf 532539)) (node (lf 1925315) (lf 8559928838321111941132) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 1099005860212703288) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 8781713156148537688168) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 900803493189877784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 8707601870102859120652) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399556) (lf 3441009) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288686629) (lf 9371900836136794882072) (lf 3288686629) (lf 3288686629)) (node (lf 565315) (lf 113263120072776) (lf 565315) (lf 565315)) (node (lf 140203773485231) (lf 8707628892800135020558) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316511015049) (lf 136352529055772) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 14227767324) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071971074416623758) (lf 950357389721616432) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130791) (lf 855774093315080228) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054252196339615170568) (lf 9297843639466133225488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220161190) (lf 6641611585233067819048) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 6494019600652427411464) (lf 1810635) (lf 1810635)) (node (lf 141304358985967) (lf 8707746001783609655338) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7084306412609045069848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 113261777895476) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577781927) (lf 8781415867995595816972) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174300680324) (lf 3187075) (lf 79174300680324) (lf 79174300680324)) (node (lf 303117) (lf 819747494782369820) (lf 303117) (lf 303117)) (node (lf 15503794375) (lf 9372081009808703979598) (lf 15503794375) (lf 15503794375)) (node (lf 7449944113) (lf 8707628896098669903892) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403111059) (lf 864786790463569966) (lf 10403111059) (lf 10403111059)) (node (lf 133602945179827) (lf 7822176178857304195102) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 1071984268823871592) (lf 1744981) (lf 1744981)) (node (lf 113643491687329514818043960) (lf 9445777891021384646692) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 237589) (lf 6420178585559972954128) (lf 237589) (lf 237589)) (node (lf 66524279119897) (lf 9297978760649094119464) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353237) (lf 855758700152291336) (lf 16980353237) (lf 16980353237)) (node (lf 8658083905) (lf 1098975073886732336) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 6862999526919656341528) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911309487) (lf 109963377180726) (lf 105015911309487) (lf 105015911309487)) (node (lf 1049465172316979368) (lf 1044912086343680012) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938927759) (lf 878307490117713936) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 1144009971319816220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 1044951121422778380) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846332147) (lf 9003074038853966594068) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235091) (lf 1135014320695902262) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 9150395795362336374814) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 8781280757807751200776) (lf 1777863) (lf 1777863)) (node (lf 17114833147) (lf 8707718977986822127654) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612369) (lf 9371729694952907980816) (lf 2080612369) (lf 2080612369)) (node (lf 105015911276699) (lf 138549740404776) (lf 105015911276699) (lf 105015911276699)) (node (lf 942147) (lf 9445669789237164769288) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 1153019369732112434) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001325703) (lf 3490139) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044931881915957412) (lf 9371783742546483036184) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 532543) (lf 9298086856935755857978) (lf 532543) (lf 532543)) (node (lf 1024109) (lf 8781695091172493295628) (lf 1024109) (lf 1024109))) (node (node (lf 1187857) (lf 1144021517937393688) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 12482723868) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772278987) (lf 1062965521542905892) (lf 15772278987) (lf 15772278987)) (node (lf 136905641205941) (lf 7674611236765148987428) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175943) (lf 13826023502) (lf 3691175943) (lf 3691175943)) (node (lf 99517749035156) (lf 9298023791147809767454) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777877) (lf 738665109437841416) (lf 1777877) (lf 1777877)) (node (lf 139105067245805) (lf 8781442906086034505770) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 3959857181) (lf 7084387489496965791790) (lf 3959857181) (lf 3959857181)) (node (lf 1597603) (lf 6272559594774731063308) (lf 1597603) (lf 1597603)) (node (lf 3244303) (lf 1153051255569743928) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 8707908142365311565886) (lf 90119)) (node (lf 125906229469349) (lf 9150512881256066826256) (lf 125906229469349) (lf 125906229469349)) (node (lf 532533) (lf 7600923345159537033262) (lf 532533) (lf 532533)) (node (lf 7047258149) (lf 8707529812508821061644) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3260771) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 8657575993) (lf 113262583201856) (lf 8657575993) (lf 8657575993)) (node (lf 138554371817700) (lf 9445795892225754628108) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175854089) (lf 100066497314844) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 900825483422728220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806735) (lf 950356289807319082) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298276040563618513108) (lf 792723698129174564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546515) (lf 17046986878) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930803) (lf 136350046027806) (lf 34638441930803) (lf 34638441930803)) (node (lf 2040025) (lf 8707601867903835865096) (lf 2040025) (lf 2040025)) (node (lf 1153060609606975724) (lf 855777391849963562) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3326247) (lf 9445831971600308535400) (lf 1597587)) (node (lf 100617059377319) (lf 1143997876691763224) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356211759) (lf 7084387492795500675124) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369543845) (lf 8560036924712169029644) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 2885984269) (lf 783713199668314140) (lf 2885984269) (lf 2885984269)) (node (lf 11953940559313576148996) (lf 9371873840927309676616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144045712696983758) (lf 8560226076996030562318) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114910844559501) (lf 810737553727979550) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446912512144) (lf 1144027563506122780) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5436416017) (lf 1071972721602969648) (lf 5436416017) (lf 5436416017)) (node (lf 17114783927) (lf 1098968476816965668) (lf 17114783927) (lf 17114783927))) (node (node (lf 972861642219094152) (lf 810727101253779472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 9297942731852075089960) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 8560054936911655288840) (lf 1728667) (lf 1728667)) (node (lf 1153061709118619886) (lf 8781695107665167712298) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 9150341748868272947224) (lf 57727112241189) (lf 57727112241189)) (node (lf 96111964126363120197550110) (lf 9372080995515052818484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032745) (lf 7231916387398939181068) (lf 8121032745) (lf 8121032745))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 1134999473395925020) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 950373879711924232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657936465) (lf 8707655917696434176020) (lf 8657936465) (lf 8657936465))) (node (node (lf 46730922074131) (lf 1144009973803499566) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929043885775664726162) (lf 6862972508620426952734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1153052355081388115) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 6494019617145101828134) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228112399) (lf 9371657637358869921808) (lf 4228112399) (lf 4228112399)) (node (lf 94298575369917379513745432) (lf 9371783751342576058408) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 17248788689) (lf 7231979435594699227144) (lf 17248788689) (lf 17248788689)) (node (lf 141304359002361) (lf 8781587024572645507120) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 9297969744653746339864) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551866527) (lf 9298276005921082507318) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449976939) (lf 7674701295563557027852) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198697611) (lf 878294296514854936) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155303) (lf 954862082686615580) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 950352989393338382) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867093) (lf 747687701855387684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283269) (lf 1135014320964337722) (lf 117110136283269) (lf 117110136283269)) (node (lf 7852204085) (lf 9150404802561591132190) (lf 7852204085) (lf 7852204085)) (node (lf 1728663) (lf 6493893499862860808200) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 8781695105466144456742) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946361873) (lf 9150404794865009737744) (lf 1946361873) (lf 1946361873)) (node (lf 855786745484361882) (lf 9372062974519473537064) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 882809985133166648) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 8707908145663846449220) (lf 1138821)) (node (lf 1026919682362613922) (lf 711652306021744664) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1024065) (lf 9150485876150976970798) (lf 1024065) (lf 1024065)) (node (lf 7852564549) (lf 6493992581253686394892) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3260777) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (node (lf 141300197744817) (lf 139650862661696) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960495) (lf 6272631653468280750094) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175837705) (lf 107215269134364) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477615) (lf 1116998268757737500) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300615) (lf 950367284923760682) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298262528114529304756) (lf 8707655926492527198244) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6715326495144419672198) (lf 1144052856904466556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 9298086841542593069086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 6567788562548890320904) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204256988) (lf 1098971775351849002) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 9445831974898843418734) (lf 1409359877)) (node (lf 127005875314855) (lf 9150296712871999160344) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956079) (lf 7600923348458071916596) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040927463) (lf 6494019602851450667020) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 7315218445) (lf 900806791724777500) (lf 7315218445) (lf 7315218445)) (node (lf 954873085387358340) (lf 139651802185806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144045712428351662) (lf 738671706507608084) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 936845489248256140) (lf 810740302842593320) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 63225878470707) (lf 6420223629252828135454) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027399313) (lf 127550328823864) (lf 14027399313) (lf 14027399313)) (node (lf 70926621122665) (lf 8707745998485074772004) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959676955) (lf 900799095143366672) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136297) (lf 7379508369780556333096) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867216195738) (lf 7674638242969750470664) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1148555360443678910) (lf 9445795908718429044778) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221666949) (lf 3309881) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 7084333434206809341976) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117051) (lf 9371783759039157452854) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904835915945) (lf 8781442889593360089100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743847) (lf 837765192095219740) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729796874309) (lf 950350790235832332) (lf 57729796874309) (lf 57729796874309)) (node (lf 13577380159482921549904) (lf 9445534687845413175316) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 46732801155093) (lf 1116991674574110772) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639475) (lf 9150368773764572102686) (lf 3825639475) (lf 3825639475)) (node (lf 9002984002601856041108) (lf 6124949611188743929864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315186392) (lf 8560081975002093977638) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 105014031999119) (lf 7379454313390888255504) (lf 105014031999119) (lf 105014031999119)) (node (lf 94300641436780481642561560) (lf 9371810772940340330536) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 17181671640) (lf 7674728314962298044424) (lf 17181671640) (lf 17181671640)) (node (lf 141304358969537) (lf 8781713125362212110384) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 7822239225953552613400) (lf 97318121824393) (lf 97318121824393)) (node (lf 9371810785588751548590) (lf 7822284280641524072506) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15906726091) (lf 7674728317161321299980) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198828687) (lf 878307490654584856) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458762415) (lf 837769590141796380) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769540) (lf 950352989795991572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 112434676557187077582389300) (lf 8707610890496253411364) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7822230218758660702340) (lf 927847081589628992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 7600896314765679738910) (lf 3557072917) (lf 3557072917)) (node (lf 1108004269683425430) (lf 6272559592575707807752) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9372081034555501134010) (lf 9445795906519405789222) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1297071878934036496) (lf 9297996761853464100880) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1126002723126591642) (lf 9297969756748374245422) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 6124958620587021942796) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1062963868517138488) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 8707908152260916215888) (lf 1138823)) (node (lf 1368103) (lf 819738698689249304) (lf 1368103) (lf 1368103)) (node (lf 8389042205) (lf 138550143057966) (lf 8389042205) (lf 8389042205)) (node (lf 16443580645) (lf 7231862344203410636812) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 9298086838244058185752) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 140750441922736) (lf 9298276011418640646208) (lf 140750441922736) (lf 140750441922736)) (node (lf 69826438094895) (lf 8707601871202370748430) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 113262784528412) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477585) (lf 1117002666804314140) (lf 4362477585) (lf 4362477585)) (node (lf 1071971074416656582) (lf 1071972721200316458) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523800631) (lf 8781451909986754379812) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 6420151563962208682000) (lf 3825410069) (lf 3825410069)) (node (lf 135802505322675) (lf 9298275992726942973982) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007643) (lf 8560036922513145774088) (lf 1007643) (lf 1007643)) (node (lf 115457138711704186634616894) (lf 8781505956480817807402) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 6641584554839210524696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216705591) (lf 9371810779537410097204) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577847527) (lf 7674611223571009454092) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946296333) (lf 3449251) (lf 1946296333) (lf 1946296333)) (node (lf 401421) (lf 1134993975837704220) (lf 401421) (lf 401421)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 7449976881) (lf 6494019607249497178132) (lf 7449976881) (lf 7449976881))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 7084306415907579953182) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728707) (lf 1062965523690389572) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943320) (lf 8707908128071660404772) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627475) (lf 1134986279256293392) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023605) (lf 100066832859176) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369885) (lf 9445525674049088651272) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841345) (lf 1044931877552980016) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3244351) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 9150368770466037219352) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691307167) (lf 9150449851752004452406) (lf 106115691307167) (lf 106115691307167)) (node (lf 136904835670185) (lf 8560090967907697573900) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113809185431691) (lf 107212047613968) (lf 113809185431691) (lf 113809185431691)) (node (lf 61027123585063) (lf 927837185984806940) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485877828) (lf 116007872430092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13577380158383141290032) (lf 8781695095570539806740) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 83418980840616371454885892) (lf 878307492667850806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3557187621) (lf 7084360459103108497438) (lf 3557187621) (lf 3557187621)) (node (lf 974919) (lf 7674476113383164837896) (lf 974919) (lf 974919)) (node (lf 8389615731) (lf 1044926379994841126) (lf 8389615731) (lf 8389615731))) (node (node (lf 104464276177038) (lf 7379481334988652527632) (lf 104464276177038) (lf 104464276177038)) (node (lf 3959840811) (lf 113260972589096) (lf 3959840811) (lf 3959840811)) (node (lf 876647) (lf 8707800026287440527368) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 1062947375842525234) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 102264782405656) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371806279240076607646) (lf 9298059835337991585850) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772246187) (lf 8560226075896518934540) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174410) (lf 954870333587488792) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971431) (lf 1135007169977434140) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 950356289404665892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905641320629) (lf 765702100364902436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2080579607) (lf 13423370312) (lf 2080579607) (lf 2080579607)) (node (lf 134702322573477) (lf 105563719991326) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 6272631650169745866760) (lf 5973385241) (lf 5973385241)) (node (lf 8389566573) (lf 7231916403891613597738) (lf 8389566573) (lf 8389566573))) (node (node (lf 417827) (lf 9371810759746200797200) (lf 417827) (lf 417827)) (node (lf 4362559517) (lf 100067235512366) (lf 4362559517) (lf 4362559517)) (node (lf 1925283) (lf 8707502790911056789516) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 1153049056546455608) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 9003074085033454960744) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 10200776728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244535) (lf 9298276001523035996206) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676933) (lf 8781388846397831544844) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 401451) (lf 9298275989428408090648) (lf 401451) (lf 401451)) (node (lf 1614019) (lf 116561655005256) (lf 1614019) (lf 1614019)) (node (lf 140203773452495) (lf 8707655914397899292686) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114908697059465) (lf 138551552344092) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 16643981340) (lf 106114751733905) (lf 106114751733905)) (node (lf 1071970524325265550) (lf 116010288349232) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130743) (lf 936838887815708708) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 9371630615761105649680) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 6715398561528040243240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 765686707202113544) (lf 2056413) (lf 2056413)) (node (lf 141304358985919) (lf 8560226092389193351210) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 7379454317788934766616) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 136351522422836) (lf 34638307647519) (lf 34638307647519)) (node (lf 15503777959) (lf 9445498654650347634700) (lf 15503777959) (lf 15503777959))) (node (node (lf 9664831626) (lf 3219847) (lf 9664831626) (lf 9664831626)) (node (lf 892965) (lf 864783491727163420) (lf 892965) (lf 892965)) (node (lf 13490512007) (lf 9372081032898448162936) (lf 13490512007) (lf 13490512007)) (node (lf 7449747505) (lf 9002776801278559600660) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013723795) (lf 900815593925050414) (lf 12013723795) (lf 12013723795)) (node (lf 102816485367955) (lf 9150341752166807830558) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 1153049056546455635) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 8781713118765142343716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 237581) (lf 6715326490739862650896) (lf 237581) (lf 237581)) (node (lf 35737953443865) (lf 9371765736944066543656) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 936823494652919816) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 8707718983484380266544) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 7084360455804573614104) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309471) (lf 113261912113206) (lf 105015911309471) (lf 105015911309471)) (node (lf 9150634525732254580904) (lf 1062926485121597452) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510375) (lf 819754091852234780) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 1044912086343999500) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662515) (lf 9445795896623801139220) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 1144021519950659638) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412517) (lf 9297969747952281223198) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 9002641686692668473352) (lf 2023641) (lf 2023641)) (node (lf 16980599027) (lf 8781505954281794551846) (lf 16980599027) (lf 16980599027))) (node (node (lf 4362330141) (lf 7379508356586416799760) (lf 4362330141) (lf 4362330141)) (node (lf 105015911211163) (lf 139649252048936) (lf 105015911211163) (lf 105015911211163)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8707718984583891894322) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 105563317338136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362592313) (lf 9298276008120105762874) (lf 4362592313) (lf 4362592313)) (node (lf 138554371817700) (lf 9003056020057410568204) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9346855575561) (lf 107212987154460) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458745999) (lf 954865381221548060) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197963) (lf 1071972720797663268) (lf 13893197963) (lf 13893197963)) (node (lf 136905641074869) (lf 8560054952304818077732) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10268893331) (lf 14228414548) (lf 10268893331) (lf 10268893331)) (node (lf 134152566751396) (lf 9371810767442782191646) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564368585) (lf 7010501413119470108680) (lf 14564368585) (lf 14564368585)) (node (lf 141304224719085) (lf 9445525692740786323498) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 8389091381) (lf 102266258800686) (lf 8389091381) (lf 8389091381)) (node (lf 8929278100447367282850) (lf 6493920523659648335884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293455) (lf 1153055653616320568) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 9445804926912800079934) (lf 155655)) (node (lf 125905424130181) (lf 9298275985030361579536) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362510365) (lf 9298023799943902789678) (lf 4362510365) (lf 4362510365)) (node (lf 7852630117) (lf 9445399575458545303564) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959808043) (lf 9150485864056349065240) (lf 3959808043) (lf 3959808043)) (node (lf 532529) (lf 116561118134336) (lf 532529) (lf 532529)) (node (lf 16913375460) (lf 9445804899425009385484) (lf 16913375460) (lf 16913375460))) (node (node (lf 3288473615) (lf 107214597963804) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 12885426204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 950357389318963242) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513076) (lf 7231916400593078714404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 17047249022) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 138549069316126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777817) (lf 9445471630853560107016) (lf 1777817) (lf 1777817)) (node (lf 1153060609606975708) (lf 882798990016839722) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 9003083094431732973676) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 6198817661073102192664) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356211743) (lf 9297996781644673400884) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449944167) (lf 8707610877302113878028) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3228021) (lf 13624254603) (lf 13624254603)) (node (lf 7315218469) (lf 810734797835190300) (lf 7315218469) (lf 7315218469)) (node (lf 97926681115941660810297348) (lf 9298276015816687157320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144045712696983726) (lf 8707908115977032499214) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114910844559497) (lf 13087522846) (lf 114910844559497) (lf 114910844559497)) (node (lf 105564995911824) (lf 1135043453861691420) (lf 105564995911824) (lf 105564995911824)) (node (lf 14027448521) (lf 1098994319367241776) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 1153011673150717988) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757524684936) (lf 819734300642738192) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279136309) (lf 9371729708147047514152) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 8707628889501600137224) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619838) (lf 9003056036550084984874) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 9297915701458217795608) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405495) (lf 7084387493895012302902) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047028777) (lf 7674638245168773726220) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 1144006672784883740) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 1062965519663857672) (lf 1646665) (lf 1646665)) (node (lf 7315529777) (lf 801722101290909716) (lf 7315529777) (lf 7315529777))) (node (node (lf 29139004497941) (lf 1144021519413788718) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061900174174208146) (lf 7084333437505344225310) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 5239505895649074839560) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410315284712) (lf 8560054953404329705510) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86441664369572064459407374) (lf 6641584550441164013584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641436780481776877608) (lf 105564391079976) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 17248755921) (lf 7674701293364533772296) (lf 17248755921) (lf 17248755921)) (node (lf 17249067261) (lf 8707908134668730171440) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 9371756720948718764056) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015642808479) (lf 9372080996614564446262) (lf 105015642808479) (lf 105015642808479)) (node (lf 7449960491) (lf 8560145011103226118156) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911367) (lf 810737553325326360) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 1116991671687872540) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 950356287928270862) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727597867061) (lf 7010510435711887654948) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810731505810817156) (lf 1144021520219095098) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 9297978755151535980574) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023623) (lf 7674485120582419595272) (lf 2023623) (lf 2023623)) (node (lf 17114816699) (lf 9445777892120896274470) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362313753) (lf 9297978747454954586128) (lf 4362313753) (lf 4362313753)) (node (lf 1126004372998078634) (lf 9372080988917983051816) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 9445795890026731372552) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1062953972912341048) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 8781695121958818873412) (lf 1204357)) (node (lf 1026913085091496068) (lf 756688302966538264) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8389140509) (lf 9298059828740921819182) (lf 8389140509) (lf 8389140509)) (node (lf 7852564517) (lf 6567779557548658819084) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167022219) (lf 138548666662936) (lf 129205167022219) (lf 129205167022219)) (node (lf 12953567408) (lf 9371873836529263165504) (lf 12953567408) (lf 12953567408)) (node (lf 8523735119) (lf 6567779558648170446862) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 109964249595932) (lf 3288473613) (lf 3288473613)) (node (lf 3288719377) (lf 1135012667535654940) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 950373881993625642) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298276040562678857908) (lf 9445525689442251440164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 684626310076760080) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9371873817837565493278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 747672308692598792) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 1153014971685601322) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 9297870665461944008728) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823350956063) (lf 7822284277342989189172) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577798375) (lf 765688906225369100) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 401445) (lf 10603446300) (lf 401445) (lf 401445)) (node (lf 1026930679425286276) (lf 136353669906516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976937) (lf 8707601874500905631764) (lf 7449976937) (lf 7449976937))) (node (node (lf 936845489248256136) (lf 878304193193394216) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92484965266054652776169490) (lf 6641584558137745408030) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912791167120) (lf 129756532932664) (lf 114912791167120) (lf 114912791167120)) (node (lf 70926621122617) (lf 8560226089090658467876) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10671579283) (lf 9663905808) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136281) (lf 98967321215016) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 8560081958509419560968) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 801737494453698608) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3326265) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 7379481339386699038744) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691372719) (lf 7379562420672666271798) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608430249) (lf 9002803818478277361676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 864786790262095900) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 950352989259120652) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577380159482921549872) (lf 1062930883168108564) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579237) (lf 9297942726354516951070) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 6272523563778688778248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410180968664) (lf 8707655927592038826022) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 87421510402190) (lf 9297915697060171284496) (lf 87421510402190) (lf 87421510402190)) (node (lf 1531963) (lf 109962437656616) (lf 1531963) (lf 1531963)) (node (lf 17181671632) (lf 8707745983091911983112) (lf 17181671632) (lf 17181671632)) (node (lf 17249067201) (lf 9003074054247129382960) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 9297978751853001097240) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751548574) (lf 9150449853951027707962) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906726059) (lf 8560172032700990390284) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 900827138058944536) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 864791188308672540) (lf 131403519221903) (lf 131403519221903)) (node (lf 7969930299079227113608) (lf 950356288330924052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 112434528969722038816768052) (lf 8781397866791225835556) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087049461892) (lf 954870336271843392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852171301) (lf 9297996769550045495326) (lf 7852171301) (lf 7852171301)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 9445804913718660546598) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 9224227823600260169882) (lf 9371756733043346669614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 6272532573176966791180) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1062977062656868408) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 8781695128555888640080) (lf 1204359)) (node (lf 30239724216359) (lf 837753097467166744) (lf 30239724216359) (lf 30239724216359)) (node (lf 1024029) (lf 139649654702126) (lf 1024029) (lf 1024029)) (node (lf 15638241477) (lf 7674584201973245181964) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578863022218) (lf 9150539907251877609496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 140750441922736) (lf 9372062987713613070400) (lf 140750441922736) (lf 140750441922736)) (node (lf 110621361574202983892762670) (lf 8707610878401625505806) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 97316511015053) (lf 116559171977244) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 1135017065582231580) (lf 106114751783081) (lf 106114751783081)) (node (lf 936862535504150670) (lf 1098994318964588586) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130803) (lf 9002812838871671652388) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 7084234350616960499728) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 9372062969021915398174) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 8707610875103090622472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186097745982) (lf 7674728333653995716650) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3195187) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 6715371531134182948888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576082975) (lf 109963242962996) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040911047) (lf 8560054939110678544396) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174300680324) (lf 3473785) (lf 79174300680324) (lf 79174300680324)) (node (lf 892977) (lf 1144001175226662940) (lf 892977) (lf 892977)) (node (lf 5302198343) (lf 139654620758136) (lf 5302198343) (lf 5302198343)) (node (lf 8657952873) (lf 6567806583544469602324) (lf 8657952873) (lf 8657952873))) (node (node (lf 10403094675) (lf 819750800632234030) (lf 10403094675) (lf 10403094675)) (node (lf 102816619602099) (lf 7379454321087469649950) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990867) (lf 1062977069569114216) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950943288) (lf 8781695104366632828964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 1143993478645252112) (lf 12550627467) (lf 12550627467)) (node (lf 31339638497305) (lf 7822239234749645635624) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810645) (lf 801715504221143048) (lf 1810645) (lf 1810645)) (node (lf 8658083961) (lf 1062946276330897456) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128485) (lf 9297942723055982067736) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117039) (lf 9298023804341949300790) (lf 140200686117039) (lf 140200686117039)) (node (lf 1117020816129425608) (lf 8707664920497642422284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 87420906365063) (lf 810737552788455440) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 1116988373152940060) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 950367282910494732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852679219) (lf 9445777882225291624468) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371656237060) (lf 13087719478) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3557187605) (lf 7379508364282998194206) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038938879508502) (lf 8559919828922833928200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615675) (lf 1062940778772758566) (lf 8389615675) (lf 8389615675))) (node (node (lf 855771350710796430) (lf 9150368766067990708240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576115755) (lf 116559507521576) (lf 34638576115755) (lf 34638576115755)) (node (lf 942183) (lf 8781587002582412951560) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 1071954575231483954) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289417) (lf 9150422813661565763608) (lf 128104984289417) (lf 128104984289417)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574581174406) (lf 1116999920173121560) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 1144014369366392860) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443753096) (lf 116009483042852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104664576181) (lf 7010528450110397169700) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691192343) (lf 1135017070347386952) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573461) (lf 7600923336363444011038) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 6493992579054663139336) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 8560081977201117233194) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 8389140539) (lf 9150404811357684154414) (lf 8389140539) (lf 8389140539)) (node (lf 1990851) (lf 8781289767206029213708) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1071986461069115448) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 9445795942803289505896) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 927825091356753944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 9372080992216517935150) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676901) (lf 9445471633052583362572) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 3288686605) (lf 9372062965723380514840) (lf 3288686605) (lf 3288686605)) (node (lf 1630403) (lf 136352864600136) (lf 1630403) (lf 1630403)) (node (lf 140203773452463) (lf 9445525677347623534606) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114910844559503) (lf 139646432731164) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995961000) (lf 16912449564) (lf 105564995961000) (lf 105564995961000)) (node (lf 1712209) (lf 950367285326413872) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 1044925280483213348) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122707067016) (lf 711647907975233552) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107986125593821334) (lf 6862972514117985091624) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 7010528434717234380808) (lf 1810587) (lf 1810587)) (node (lf 141304358887615) (lf 8707800044979138199594) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 138550545711156) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266164902) (lf 6567833600744187363340) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9463480452) (lf 3391869) (lf 9463480452) (lf 9463480452)) (node (lf 7315169293) (lf 900812289282998300) (lf 7315169293) (lf 7315169293)) (node (lf 15503843527) (lf 950336496316022792) (lf 15503843527) (lf 15503843527)) (node (lf 8657936489) (lf 6567833605142233874452) (lf 8657936489) (lf 8657936489))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 133603213615283) (lf 9297915704756752678942) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 1071986467847127148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955257345633878072) (lf 9003074047650059616292) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946329101) (lf 7084261372214724771856) (lf 1946329101) (lf 1946329101)) (node (lf 66524816023593) (lf 7084387486198430908456) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 1044909887320424456) (lf 1040479) (lf 1040479)) (node (lf 70926889590849) (lf 8707746005082144538672) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 7379508360984463310872) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200551866551) (lf 116560447045686) (lf 140200551866551) (lf 140200551866551)) (node (lf 1117020816129196200) (lf 1071933684510556172) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113811198713999) (lf 1135014318145765392) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155307) (lf 837768490630152220) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912455614601) (lf 1062965519932293132) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846315699) (lf 9445804903823055896596) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190661) (lf 878307492936286266) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412501) (lf 6863008537417445982238) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 9445363544462503018504) (lf 1777815) (lf 1777815)) (node (lf 16980599019) (lf 8560226090190170095654) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080579601) (lf 9150395787665754980368) (lf 2080579601) (lf 2080579601)) (node (lf 138001528610987) (lf 9371873823335123632168) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892581) (lf 8781695088973470040072) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8781505960878864318514) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044928033423917192) (lf 7822284261949826400280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362592305) (lf 9372080998813587701818) (lf 4362592305) (lf 4362592305)) (node (lf 138554371817700) (lf 9445777877827245113356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1140973581) (lf 107213658325020) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1116994970222805020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 950352991003951142) (lf 15772246155) (lf 15772246155)) (node (lf 139104664461493) (lf 8707628904894762926116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671562903) (lf 14228676692) (lf 10671562903) (lf 10671562903)) (node (lf 134152566751380) (lf 9150485867354883948574) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885013) (lf 7231862342004387381256) (lf 16711885013) (lf 16711885013)) (node (lf 141304224719069) (lf 801734195918815274) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 136349106503696) (lf 1351717) (lf 1351717)) (node (lf 483357) (lf 9297996778346138517550) (lf 483357) (lf 483357)) (node (lf 1876069) (lf 666609714423037964) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7674728344649111994430) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p27738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7dc02380a5041e084c11e827306ea374c6dc862902660cbc41b87e1103a087416282d5052a19c46eb45db9b7a00cc6e38d930712054c6ec862303e2181c6b781f7059a0f4c1548d55008e083c109823d04e60dd46e98db90c5204cc10e83cba0fa0cba019c3cb1baa00cc04ec2ab1b4500ce0a98dd90796188c6c981f10c0e35bc6de81f705be1e0c1078213047a09cc1ba8dd31b7204cc1c38827013a02ac0528d671aaa015c01984f7103a1f843ef88370012176c19948279ade36e4099862903e2331414a82910be619d433883cf07ba375c19788370fc2207410e84f705ae01446b38027028215a40e6851501f11e0e6ea8047058235521e5c1531bb2188c6c981f10c0e35bc6de81f7198a0f2c6d182a91aaa011c107821304e60dd46e98db90c5204cc1c383d5065e20dc3f0881d047a326c3c18d6708ee21623c1c1531bb207dc31182a91aaa011c10983751b720f546c981f11b7a0e1c3038d6f02660cbc41b87e1103a083c1398dd30c521e0c3998ddb091a2164833478382a637643118d9303e2181c6b78dbd03ee0aa46aa804704260dd46dc8133070e0f5419783c7106a22ec42343cb8cde0b7c33f8293052a1e0c3bd83dd166d054e6c981f702a60f2c6e982730c3242021e5cdbd0712371c0f88629049e0f2c3b787750ee237546ed861f091a19fc33186690cde375c6d182d110b2359c04f8c9b103a1f844138401051121661758323022e12a61548d54879736f439886010c0e35bc12786290796192c26388050de222a43f3885d109a12a46e6484d893a013c31284ae8953126c01c84a8900b14ec29e8dcd0fd71274027862509610f2e6de87310c02181c6b7888b0fc22294378853b0a7a37340aac49d009e189425941539b26181c6b78dbd02a608f41398dd30c021cc431481550a7614f46e6849d009e189425884c70c9622343f3884b079505566c9815304e6374c3148dbd0e62180411e86071ade1fac6e6849d009e189483b87310c0207c4444888b111a1f743f087e710362004452884b09ee1bc41e38001000e103c0aa47eb8c0e35bc01c84a30936054c1398dd30c5236f43988601047a07c43f587dd103608741e588490fc2216c45284a7100a1bc21e5c3cb1b7920163b788050eea3752402c61f0cfe19a43378b3c8fd7126c30087ea82a7181c6b78dbd20de373424d860d007214f48418dd30e62054c40d87dd0fd7216425441539b7a093c31481f1043a13dc16280071ade36f418f8477078e40dc42681530fd62012343c61f0ede1a1a842d0331aa9420e30c81f72103083c0238d5505820aa46ea8da320ff19bc3405033858237521e5d0370795181e6de81f70096181c6ea861f041e084c11e826704e60d2c1b983791b26374c6dc8dd903e218a41c386010dae40cc3b7867f0cd219bc6eb8da305a20f5410e833120fb20745f4c8bd106d181e0258dbd03ee0b046aa8be906960dcc1bc8db91bb21dd40fa86d70c0e40cc10785df0bc218646e987310dda228c3ee881b106a41f46c9907f06620f3c1ea8da3014a0a5a83fc383070a08d41728dc6a0fb07d4127838720f940ce36b81f520fe36f25f4c2c11aaa012c6de81f70426082c2f185ff0c32188c1338dd31bb2364c8198da317d20d4c6dc8139206205bc0b381830b02069a5f4c6291bb21cc411e9081210608f405b80fb063a045c6b3809f059e015c64d8ac917d2207c0ee87e50ff6033a841c629003a02846b38c9b10361f74451816f0cf614ec378508186320302819c1f70096084c30c8dd320660b046aa80a5052a0b8c3578dd6a0ff08f413382731b26374c1c387310dda228c3ee881b106a41f627b8007066541ee11b8015052941e62af83a0a0ef192c26384aea0eb16dc2a550738dba0d1a838c2df052119960258d6f008e3554014800f001a126c0fb85e10bc617fc30c861f0c4608246e98dd51bb214f425488590fba206c4408665055a368a332c295058a0b8c17082dd1bae359c6c986650c4e015c0f885dd04461b5c1c183451b7141be0fb804f0c4a083a836c675015e0a5a835c62320d31b741a3800f0425419e64d8d66a0cb359c6eb80ab0ce20a52831c3410686003c2f18212a04316dc2bd85ca8d071a0c2f08686993707cc02b82cf043d2026464880881ef18b432b40f581ea005407b4b7f8dba0dd438549f796fe14944fb4b7f93ee148c64d49fb93f62dfc80e86b1204927ee5bf902093ef27ec29089f6a05b0154314821e96ff2dfc35f86af20592dfe81386b720552cde05785ac916f1b7430a87048cc3198459b864516fd219645b889f10c937462c1852d0b952cf659e82d11bae13346e84b3d9b4613346d046618c8e190c59e465f8cc2177c32f50618ce21aa282fc673052941761f6905b8ed61da42fe5041a082075c82cc1b1004d13de314822089e313dc2ad84f0a0af12742a28621096541562c581a4a0a7162c0d35051918221ba827c1b10161413627e851ca097149c824c4b90a35411e25c85270a2d41163b387a8a0871d843c546ad9b1636ac1278dae8d5719c414c43e78d5a17a435541a98b1a069a0cfc1a90abe067a1f2c3e70b560f92820c185035e075a81fc6150cad40f60d981d086570cac1c6503b812213ca81cc579075e1ce281bcd6f032a36f281ac0a3014e16b2819c5f50bc2012c109503182720d12817c0450171) (ReplayFast.packedGroup 6 0x1c643e6844d0f4d20de2c28836907716143d3859d0b9920e60c181a2901b21fc40648378b721f442e6483583061c941ce482b82fe40f227fc1b709fe16b2414c57f0e91207e0d881d0903713f4823463d80e6206c45d87ee8c7718f431d856c8bb319c435345d58ece111639287a687af07e431e8858800700cc6c080031b590d7602280be8513029405b40c18c261962002c6130d01000e8358dc7058a03046dc80331b0207bc2228dd906ba183c36b800507ae368c17082dd05c6359c6c98dd700ae0e2c31582231036207445d88bd102220dc199800311520802002c0c11b7211146ec86d7006636041ae906b1b8e0b140f785d51b4600146c982e7103e359c04f8289105222b441c888c800b17546d180c11b7211146ec86d7006636041ae906b1b8e0b140f7838b066220ec4498821105617646b382ef1bae199c31580048bb3027c02b9069051117560608db9088a376436b80331b020d748358dc7058a07bc17082dd05c6359c6c98dd70716015c315833120fa088a222c0331b02175422285ff0c16375483f88348bab17546eb82e3106917560608db920d6371c1e882c5006636040f7881f1b2617540608db920d6371c1c586671b460b846b380570446207445e88370bb2215240fc2dd05d221446d14445a0d6371c0608db9088a221c8358dc7058a03046dc80331b0207bc42e8dd705c60ba41778da31b26359c1eb8057013e0a2441488ad103e22a410d485d8bae41ac6e382c5018236e40198d8103de18ac6c982dd05ce368c6b383d7013e0a2441488ad1072215642e8330888b11146ea8033057a3602259c117016d1116259906b1b8e0b140608db9006636040f783d106aa0a8c15d8da31aaa0b8416e8d671b26015c1c582231036207c45d88ad102221541009065088a08f4193400584460014144506b906a00cc6c082df1b5b0abc6d640c1818236b401982af1b01415e30d86849b9b02b42d64dbd85be19bc14940c183fa03046e64b9f814a41c2455c1fd1155030606083d9106b41ac6d140c183fa00cc6c090571aaa030416282bd054637546d1866f014a0a52060d0571aaa371c6de81fd006636041b08479057a0a8c6ea8da30cde029414a82dd017e364c022824107122e7c41a40bd817a0034060444588ee111283dc169031e0f32839c13902cd37360198dcd1b012e7e0f78847109622ec449881b102a087410d85d3000208025cec1fd20e518de31b85168c0f0b9c319826f0c0d2e6e5ce8b9b066e2e7a83bc1db143141ce09c837720e540de0559036a0d700cc1518d80a0d3175411150678c6213ba832c1171ace11ec222c1c50889418e81a80bea0af00cc15d8d80a06f0b8414a5033883220426edc2451b25373615d82a3057a35546d18dd51adf02943378296998b12f40134b3d893614f425345438a8605ba59bc1fd0bd217c411d8017069122ae00a801d047617ac1a444b38c3600cc6c08029007600dc6e68d6f093a151425948a9848236f2453c57d0ad922361988887870a36f242ec34f1b79216603382388fdb013482b474f8fda22aa3a3c7470aba1d3a429c1b7036a009a428c6671bad20d681b83c4904f06d41f4480583e20e1c19847e58c3e19fa0e6c1cd01dd00ce0198dad053a368c15a87dd1aa91f8633985ac8fbf15f42a547dd808e1f6e05280be8f1b22ec41a47858f0a16743c6478380ce15b2377c62d0cb51a1e24e84b28c0f018c11b45db83ee41aa254c1f720c5106645d881a879317743f6888682a719ac33685ac813b07dc31186dd0426003c1a240518dba1c1a019cdbd0c0e35bc1b180330cca368c133809d1b8e0b940fb8051041e011c254409d8066106404e40518c0e35bc3118dd90066099c837861909e220146de8dd30e6217fc2ef86651b460f246e68039093607dc11a823700a2018c6b3809f02a60f4c6e383911b7204cc36b80090dde176c3ed41538706181c6b786231bb200cc133906f0c3213c44028dbd1ba61cc42ff83c9013a371c1c881528ccb099c0fb82dd0cca083c2ef85e120f50f2613383c903ee07cc0fa8da31b720b74332820f0bbe178411a833707951996005800d046e17a414a441984ce07dc1e783d31b460b741e582910bc2003410743cb85ba0a4a1e4d06f1b9a07dc106866504150276303803304ce41bc6e683cb1bb236f40fb8419008e083c30c861f1ba63754398809d0791054e6dc86d702a61bbc41a85db9176228a1e4cd6f0a7a18346de84790eea1bc445287e1109240dc1e4409d8c3e37542ef803304ce07dc1c1823505ba027220ccd550c0e35bc019826720de37341e58dd90a7a18346de8479210a06fc30f86870832214c3f288a70de21cac3988dd30c6619621e5c03304ce07dc311820f001a011c6aa82c1055237546d1866f05ba0a520a9c133065d00ce0198dc702a6376431181f707960f3c1e88db906ea41a21e5c1f71b2600cc6e385db1b461f7c6de84790712054c6ec862303e2181c6b787831aaa06fc1e5882705c60b846eb8d670c56015c111881b0fba214420c82c10ede375427bc66f0cfd0f2e6c98dbd0066371c1c481531bb2188c0f886071ade07dc00680ab041e084c6b3823d04e60dd402b8dd31b7213dc09983ca8fcf1f9c41d482783ee0a5433790328fbf0b1416a82d320c91e0e6c98dbd0066371c1c481531bb2188c0f886071ade)) (q (ReplayFast.packedGroup 6 0xf8c2d647e38a6213d427884b509461f8c828853ea28700740b351418c2a40fc89fc5eb0e0944f601e80bb002a0252879c3af21e544ee2b485169037035440d51398b0a1f442e451378326370289ac137039d44ce0c28026a2631c443a98794a25f0754236c1cf036611b2387c621095d1c2638785e30e1144b62a7884d070144ae3ad87a8a2531d643ca510b8c2e12ba86fc225074142ee0278625042541de3ad87a4a05b0dcc135839e9b7b0cdc1cc48c9809a12ba460c691087e1e6245ec225073122ee32a84f0916b1c743a548b3807e010c2a448ad80be15b2452c04b0a9922562c0910a91271edc86f481f8316207a448c7b7217522160ef9076910707ec6de487f84a240b21e5c1f90795086e0f8821a866707d4199433183ea0cc219ac1f506690cbe0fa832e843f07c410f422383e2088a10ec1f10439129624d84a4894f126c253450b8b7a142a2a0c5310a8114fe298853e8f2b16fc3ca41c78b82071a3cbc5bf0f2d1e4e2df87928a1316f4284420183de08022cbc87f0b2d21d643f887490cf21fc4334009915a0022401c8ad10051fce45687f290ef22f443b4881917a229242dc8bd10b5200645e8800902722f44094557916a155a43ec8b5116520be460882e90632324418485790ae225243dc8571121217e42b885e8ffb21f43fe47f790fa1fda425c893109521e645d88788bbb22142ee48799102177243bc8830bb9165e43d85968aaf21dc2ab487590f2155a3f1c8750aad00263f18008a24f18a4110c1f1044144961ec82930be20a4400e8346a1fb05fc0e847998b7e1e6281cc7132071417e2c690fc813707f404d503783f640da5bfc62316fd176e1ba85da813b0dd404e4d8183f6417a355c1fb0d55084e0fb8212842307dc10844ab893a12aa258c49d09611b8629b86e0828314e40a0420d83ee0832107c1f7041d082e0fb820a847307e411c423b83f208ea148c1fb052108de0fc8236846b07e411a423383f208ca2a7c5330a9d152629985488a9b14cc2a6450189421402256c49d095912be24e84ae898b127c262429983f60a62149c1fb05250a5e0fd8296852b07ec14a4033806636021a3c1fd068d0d260fe8348868b07f41a2434383fa0d0a818c1fd2061448e0c181a8a19b114c86650878e3e421a6b7c1fb1add181e0fc8606a0db07ec83651218b06173288fc5850b9944766d68026a237036c88cc1b308c2074a88bd0b30e71445601e8092a227185438291118bd61962887c177071d44362b581a2a217068c0d3815b216d442629e8d26a187166c2e548c5811a05fc829487190e22312855c183034916d62bc86e50b6a42e439d40d181a2035c01345b58af216d486148b18ad213d2437c7110f6215cc37287391162230443790aaa197058c865509983ee4262883c5b91ba144163af875d0bf9440e2cf85ab0f15218e45a8862918f1cf445788c90b7e231c3ca51018df21d2287fc7590b7e10d438a8794a1fb1c743a650fb8df21d1a87cc12f039e01dc04081af20b143de3e390f0a1eb0eb4879c7130e79152e2c0854a888b11a422250f18b724392877c4b709ad43b60fb837ca1d31c643a4483586fa43a41bf47e9801221f43f4445f88be20d22a5c7010a9543ae1328d86a1d3012c10750e78ad20682438c87f10e143962c385cc90d3232443450e38ec21be43c350e18c5a1a9286fc5bf0e22437a6c9c1fb1b25437e34886d30f3243766b388968aa7154c2a8838e913f14c42b9814f0dd216cc2a0489d913e227241ac3371069436e38c87a68fbf14cc2dd87010fbd4366232882a8a9714cc2dd854aa1af05fc0e781a70346034486b46ad9e9a099435650d782b242da86ac217071d20ce467889f106522fe299854a87370e6c45f50d38af216d429881490dca1504868d0b90e71430e29881492185433e2dd878aa17716c485d439b918222c21ccc3990ad60e6a85dc7530e2214c42b986e52175433639290c6a197060c864c5810345431e3e490aea18b14c4861c6e50a81430632186d28bab117c2ea50bf8a2203d26ebc59f1bad42f60469052a17715044378871118221fc45888cb118a1cd43c986af0eed42e682888b0a16f020403b8026911b1d4c44650b5807a02ea420c8c910811a6e34d8722a167359c4574873919221cc2ab47238e3e1c8c2fe50b18b061722436c8cf113e21b2857c75b0f4d42b638085bb0f0d0cae38983a7065542ae2da85310dca06ec2a050a98ad60742853c7d521414296232903ca1471f1c850c5b90b99152e0b1854aa13f15dc321873ca13b40d4013509b8e3a1d2284cc6190419207e228881f00b2075240fc4511bb2207c0d78026a12f15ac84ac44b207941d62999074a12706c40e75091871a210e45a8842900f22d4403508f8ec21e1a846c4590f4e16ac0e8508b8eca1d8c2fe5089803a02fa843c5370ec61b82842c76708ca1eb2841c5330a95151e2998546868319a4002409b82720d0204cc0990016026a840c5b90f0d41f6309865aa0e31a6c34f85fca0d71bd437d85fca0d30cdc1f250658b1a068a6ecc4511baf062c0e84db98b1a20e26d6c1b101a2073a42ac85510dd364e33782949acf232446348a9866e0e72446c5bf0e2a11043ca485d8afe16dc42e4887897213d2430c8c1117d21763eb85cc90b321bc460886088bb11740c5903c90ab230446548518ece) (ReplayFast.packedGroup 6 0x205c3fb8070a57717a434052b984ee0c9a95bc1d912514ad6227848ea56718cc11c529da53a2df2958c43b188d4abe02e823898371a3c60d52ad80c608ca955c44318e54aa602e8236a54f017411952a580ba18cc11b529780a601ca819d033252d4a8e217842908462d7a5e6c43b17994a862118b40a53f110421a8b6aa5230154948529d886631ca94dc639046d4a6602a822081f3016407c529780ae0b5c9485295885e2f12949c19900e14a46315821e937f2df40ed8b10932f265c4df81d913554a3e2c6874c9afb35f412d82591b9135f679482651af9478e12b825d1b5506760ce91e2a51b02ac1798294a51719bc81b528985f60a52943c85f0ff13b1e9438ec706da3c42943c35706aa3ab2901c455240544063e99100a50b1f5c2e8812709314a0e4bf897d004d4a0638887b70f2549fe18d848ea33f17cc915919f0d4949f630a862d0ce240fc37985fc9e2749f41b383511e2549f6790835b1fa949ee334867ca2631ec489844e589ca185c02184b0a4f3184c30d8744a4ef04dc0548026a29b1d648a65275831611440ea52738dae2012938c66f24df187c340526d8c86243a39cc7110e7149ae1718294a4d3499c78f8eeb049a360a933d267048209646ca52679b7e090c7aa52658b761a1a91bc61d0c421e1255fc645157d2eb63218bac9b17362c12b824b04c635ca6c5d23704ba09146c55237a46e35da931cf0f05763942930d261053a0abc77e52619e160a8c7bb525f8ce246d292ed25d1c920abc70c525d85760ad4785525b85520a8c70b52599c6a0aec77d52578702495609c8348a4a707143305251a4a20aa415d8efea4a338e41518e1aa49f045c0928516a49b003400e8168a497002c00b8168a4933ea41518f3aa48f008400980bea48b49147c982a91cd1491615582c11c61490e30f820e984330843228ba8a483188c106523f808e082a7c3c53d1f0d48f6171923b8ce20a4a91cc08500f6009a91bc2511dc548d6138820aa18f431c2ae90a6a46700740b752318c3e0832917c04502dd45162db857b0b9944a60d983e907ca45140e940e98e2244a2071c0e901c6009a916c04b009e1522915c5ed0be61aa2914c5e10d51489e33d8c3ea44b07f40fd83e51291452634784b7229114262c98508a44721f484f52218c361c1a90fc57b0b6e151c841804d02cd48762ce859f07d508a6114863ea4371ec43a987398e7242cc3c9521989fa009a90bc5e90cad485602280490a91034619580d0a427064c75a40d181a2416619581d503a6062482c52118e461eaa06cc0d301b2009a03cc08300f2009a907c04723a11a6e3d3869b0f5148360d981d2a417157c2b484f2908b17c4385432b835e06140e841ad886605e419581ad108a20340e352098896074a903c7f7111d40263de9008a40b1b7c1a25133831244ca901c0db03a5480629585cea11b1f3c84651ff82ee05d455451fd8e261c4457b508da15217342ae855f211922e645c873ca3f7160c29684f4a3f31edc8fd50a98b3e167422c90a923f147ee3de8a0aa3f311643d351f788aa07522dac7130b6947d6296808f0b0613d2869c7bd21a547ce2c1852d0ba147c607681d2865705e419551ef8be21a028f6c5010b590cae219832aa3d71c4c8d951e98e261c4463351e78abe17328f2d1e5055e0a8c15d8e2ca3cb479470682a91de5479614e82b51c15478e09a818ca3c317ac38551df809647763118212a3b7476c221843916bd476e5a1843b17e1475e8eb843508822d128ecc6431125475e21e8431087e2dc28eac75d0f112d5e026868689cf05e40bb8a2c89bb139c26e856c94bf18c4317856c85fb145c17e851493bb277452f81df16ad46e630a91b8a3a70a8c1578f7ca3a3187c10951cb94c6472c5ad51cf83be280288bc753222e1e528e6c3e91b020f928e5c1df13bd47265ca81df140d46ce2b986e50b624342848c715212223320b8d1b309d905ae0b8800f02d5471e3728738a38b18cc11d51c3801a02528e0c585213546fe3488798a37b02ac01351bb80fe009a8dcc6130f091f9633787e4a36f1b7438551b5814a0a5288ac05d222946ce0218686a36312842d651af8c461c128d6c55b0a2946ae22b86a30f5546a6316908aa29b10e48a651a7a1161e92454c55f0aba111c45451a5808e084a8d1c22504f5193e32786530bf9468633485fca33f115c3d350e98f9a43a28cec6550e99466e34e86990bf9466630e84aea32f22cc0cf44c5898a15b28cac587034514fe29f90b90e69464e43588cd22914606431855709ae05cc8c048b990ea22e28c8c7150aae23328c7c615207e46362f58706a3171f2c87451898db61c1a8c3c3a70e7146163b387aca307159c27a518180d6069a8bfc631207d45f625c8514a2f7060c0d35179809212b28bbc1d722eb03840738026a2e7192487a51718116067a8b7c7190f4945b604581a6a1cf156c873516b8ca217f245bc37b116e0e028b4c56b034d459e0bf81a6a2cb19a4340516380ba09ea8b0c4a30dc6151a868d0d10a81457e02484ae90e321c43bb515d8b7e05dc38a887511a21e4a436c50910da1e4a8adc8b30505456605080baa2af160c2e55155808602528a9c72508d21eb28a5c7bd0ea61c448a5515188ca453e3b387a6a29b1a443cb514b8d1e1e4a8a4c5090b261e4a8a3c28b07d545163b59036a0a3))) (q (q (ReplayFast.packedGroup 6 0x17842f88704a70b1d5c3a98bc4a707188c96253819fde3c8412e8dc09ae306540cc8d70a6ff0e641d08187068d4df611783a09e273edc7f786bb1fed3abe31080490d0d0e567898ecf1d5e0d3c7644393872a0e4c2b648e191c244c29bdc5e30be219f289bd1371d9d4de63378292a6ef188c10853758c361c129b9c3af0e2621f44219039071a1b8c194837ea6e33df41578f02a6df130428e536d8eb61e229b5c0df0a3108ae1158026a6d303ac0135045889a411204ac0950505458e3848ed0a0f3157483c4095a2c602529b3c44d09254d3e9a78fa2a29f11348a74b578c3a2d5a8c3c713230d4d963118706a25b420c2be912c908b1784422536383ee0dea9b0c44f24fd4d7e22b90c6a6bb08141c0535b8c8646024e6c6430c8a2732951c427084231325b4d2a316d22dc29acc00b001a03ba9abc5830a4e221a8ddc5830a4e12e427684f5008646ea857c7c7215d4d5639a839b87361dda9a9c0a5004d4d462e5855b0a35324e78682a31ef130be64986e70dca30ba649cc330dd2324a7eecd231a6e1aec69f4e9b9d2a0a8c74d4f819f023e4c1ea8fdc9f030f4c1e88f80a69f3e2c3988faaa69b127c29a856ca697030430992baa6930ba417287aca68b0cf49a253478ab215940d04e4f9c9e14f46fe534582fa05029a1cf07057a3efa9a0c5590aca068a886c55d22193fae0c080689f6707f40fc839e890f120c23d84871f653b4e7fe8ed30a7a3faa99fc4bd00d12da62108b68a67b13d427786170d0d4cee01e8096922f245c48c8026920b241c4828026957f190c55f41c38e2221a40e1932a8e6f058c8b845dd8fce17722a8c7370aa21cfa99cc18322d915062b98540a66f0e041bd86dd0691479e230903c8a17074c0ea859f23cd070e0e1850aa66b160c29385caa66707540e9855f0b3e172a998c423083a2bda997c18b08ce0752996c0df0d46146a432d08325da1b8c251873f10ca1352995c5bf1ace21cc2c88794a57314ac2e5855b0abe145c2d481ce860317bc0fc81fb0bea1a941804a3d8c8a190c51e4b69883a108c5b4521b8e22486a94fc127257149ce214929ea3c7096c8f151db86a649ca460c715118106160c281cea3af476c3c791d6a1e715e4879488583c62212992c7b9264915163108544a22b09b488a419d80b60672935c67124d548d60209234a3831f5c8e0518b8b0a462a5cfc1fb173d22462df8890a65305fc84a52ed8af64bb2993c587214d477e1bc91dea27316e489c53258eb2108c3ca532383064652990c68f0a121e5a3cac7110f29486628d851909824862977c337040a080c97748a78a66229a98fc38106f61b74382531d8366073a98dc17f034e36b485b53198faa45128a5c7d321df1be43c25017a02e0d941b78f20a04b19ec4c150179ff20d8479f4d398116196a470c8cb10c21dda0c8c19126310c1622783048323238447290250f9e17b42f9930f0d4a17948cf86570b82260c4c08975130e25ec32187110aee148434784b7229634e480b88cd0b8e218c8c0855721de064447853118af616dc2a3530f894217cc24f85ed0a564c3c28b519f893a127c2f685e50b0614b427684ef011e1962812c5f70bda17948a291f30e0a195c4c18013004a008400d8981250625d43de86430dca4092470c7d70b0a17442e6859d11c21a248b793190a56261c347897a91c31f5c2c285cd0b3a1744470919f0a564c628cfc5f30bda467c35248e18fae17b42f288e1263247cc988865aa633244c0ed88dc91c31f5c2c285cd0b3a45bc98d931911ca004c010928f0ad6069c94288e101724c7c98e8e87037a244a98ec6bf0f664c74740531fa036408c73d8773263b06f448e531b91e20764489531991ca17cc2f2867ca62f12742fb85e50b0215242a381630e0d238649181db11c14c563b685ac8a831b942a0519f8bda1c643e6919ea62740547e086b5202d4c3e06f86a70a294c2e353851c922b09c410748f38b561e22472c7d50b7243942e789150a5623cc85385830aba20dc00985f30bda179400d865726164c4c3528499063a0c6c09388e5041e08dc98753138bda1d6c8cfd19f0f494c4618e8498a61723bc0ec930a91df23dc32188ee91cb23940ec88fea61f4c3c4a3c6930d1e251a987cddf1eca090c79b4915922a238c0ef88d4922b07640ed88d291e724540ec88f2a61b0c2c449530ba4da246a984cd83049a3c7a983c58b09e5496e9059052a4b3496c92c53058546353a981c1ff057a4942980c3dd0b594bfe3b08788a5fb1d842d652fb84e620d297cc273258d4bde2bf8548a5eb062c1d052f38b1246727ebc2730e8d3c5678a834d06aa3c8a78acf1506c23f5a978c0a5052d4bbe1cc822b045a214c82d83e881ab035427e851690e349ec33e866b0f4915062d888710a81362e6c5926725de3c7c12f8d82a5df499c78552ed8b6e15222a2c545096145ae326916aa5d719ec3685289815619c494452e9814a364c2248d6ea5cf002c00a80baa5cb0124971c61d0d0d4b8631982670c32083c0058236a5bf09cc10752dd85220a4c00692caa5b702946c9487f83e221fa88ac12122294b6602e8092a5af17a414a52d5824602da969c1fb052e17cc01352d1802202fa967c619041d4b360239242a597178410752c9814a0a42963c619258b011c10752c38c6608d2960c61904ea4afe020820ea57b) (ReplayFast.packedGroup 6 0x45260fe9362a1731ba48c3503b8b1640ea534c3c114d1089e1138fea9ebf3fec1558f8e85b70c3c06284430d220b6a072c0e526d1374e42d888a9a570c4c36a489f850e3dc22e0c72508a61eaa2a8c6e9113e42e42a8445f9ba63cbc1218f5e838734ac0e1845f0b82452494a8577190e16e42c390f70b9614c4646851f0a561c4464284b70d1e4d6c8c952958386117c2dc932aa13b15940c0909ca29334ac0e1845f0b76160494a9149265a314487b9021074e323428f852b08821354642886b119a12dc990514988be070c69592950b0216ec99c932d178e43dc81083b9191a147c295871109aa321443588cd22914cb622f81c30b764cae6e88c80a52b152c615473d8c920ee439e5169833e069c2b4933d009a13ba8a3c759118d43d64299147004d431632290f49fcb1a3c5844d2b838629f40ec81c3160d15f6841854f0afa213251dcd2b14760ee452e4d2b87760f0c5d541c383ba070a634c06b0501070e0e190c50aee117c74f90f71a560ed42dc85872672172c634852b15e205e4389909f115e2c8458c84b7265534ae0e18e9f0b0e4ce457193e108be16e474f8587218a070c87b933918d2190c04584c70e5607042a5917127b605640d384ad02e615940c08d2b08de11cc3b0831901a64edc48980269a5715dc2e08d2b1b763f9459084c90e2222e2865c587267115160268544884f109c9eb45938aba45a20e1c1dd03850efe210929483872b040ee932d218a432c22f85b90b0e172c28f852b077e19242bb8b210e2210bc463873d0b2622bc58c8577096e070a463c711118d4cb686590f708bd4a8e025820aa19707740f08a0f03c20774862845f0b72432c2bb8649077e2894388842f0e7a22bc6b387990d121a443478a11143e14ac06f9350a197431422f81dd0f8e131c395865f2546432c7fa52a3898e2afa867c3b5077e0f0451a50cb877e0f0450750c588be16e46e881dd1625034e0699035025106d60ac81b498d3109c2178af690cb10bc95148598e0241d2404c4632146157485747e384924a4239bc1fd03f60f9229fc701219d117e9e88c8b27e24f442e0873714fa321c2c385310dca15cc29f8c810c86117c62881790e261cd445788091ace21cc44684b5096e3234642852b265a172c601859b087a145c58380c30356071a22fc6430dca161c395818326722f1c3f185d10fb22c1c22f8c2b113e42e4862445f88be100c63447e38b0e147c2958859190914fe37285b10a7e4fdc628453f811a14b42b985310b0e17040bc87130fc62194320853e90cb023439a8641217a15a48fd4737a7e24f4453e8737185610545834737a04214b4640852b190a12dc2bb86430a3e16dc2bd87372196058c5e38c51075a21928cbc5b70af6058c8cb870ea7ef060c85e453f8a7e22bc2518873096a13ba86ac179087a43529fac61d0c36151a9f9c04502d14fc60ec93f0a6ab1d4c3889354a7e34f4458353ef8af20ebc38988b8a7db10dc60453eb82f2071a9f4c8cd27a721f439a50c587724f4a42ad13110aa43129f3c31d091d4f4620693d0a7cb016401351c78ae6471a9f1c081033d4f861d48af0a2e715dc8b953df82ea05e45375345805e08020dac1b526894f76186831513b14f6e04293d982be067a965c047014a4b2c14a53d788562fc29eac569034d018e03180eea18b16c486253d38c92154242cc5b1096e15dc0d181a7028601ac862885909ad4f460ee8b1ea56315dc32184b70a6222e274fc1e114392f3e3228643179d36d629690208aab161c2e54131814204c2203c4071601143e287856c89ab190c2bb887d09aa155484f4bc188824ac2419c6451781203e7288db501fa3a7a3f9c7f3101d1bfe37f86f70bf91cfe41982da82e312e4293858302e213b4310873f0f1514fe2b9853ea79f0fac280c6750a014f3632190f2a6af177c35450758af641d2986c5830972149c2774cc5893e33128b0c443261905c629384b90b0605c49ab473f8c3a184c27644d590fa218c39f916109a94f2e39287a490ff184c32b463d90fe015431e53c98702186c98f53c78ac60e7a9e2c5e70bf21c1a8c6c5df23194f0e1b68f24a78317942fb8706a77f482c0d04fb38bbe3eca9dec5ed0bee1ca49a653158bee17cc2509314a77717942f68656a773297c32b530b8bda127c2f984a126154ede2f385ef03f207dc32b827aa1a315cc86853b584e24e0a91bc05901dd1c861d083990e420d1a255d2370955308e1dd83af18454ece38887590876231a9d8c5e10bd219629d7c04b04214eb630d907ea75713ac32f53a9811e0a029d3c04b23a1495e92b837ca74b17842f1876ca74704e41a353a18bce17d4340510b8c86442a9cfc84d26214e7636c87070bbe1ca29cdc233046a019431d409589c2213404a470f8af641d438792ec9167138c45984ae9fe73fe47dd86c31fe54e664578d67118147be2f191eea72f0abc7a053958cde0a5a327c2830c9e2eda89bcd71226d4e4e3e4936c9f5f0d5c7d753918aba157c1cf4bb7850609e4319903e94db29b41e183af176d4d9e3e79366a2170c3c4494bad8c8a2eb2270c4e122154e3e09c83e8a70b4e142a0538d862e123a862c57321894e2e4e881df14913ece2f4867c94db290c1d68a6c8457157c2ae839f1f6608aa25ec4bd00fe13ca9c4c5e10be21c1a910d37b244123863a988e0a70f)) (q (ReplayFast.packedGroup 6 0x52368e682950be20d1287cc587034d06be0d7913521f1471613c91c505054a060de81bb1c05036606c83028a1312dc290868f0a124a02a08c7d52821522e1208fb488cf119c9ff541b885a506aa44c00d0425521e0b1854ca90b0bbc19148bf8dc622fa8b4cdb50b0e14b40469168a90703b488c5089808a42240b45481829222429abc66926ae45923c1d22d23b913163c184c4a8ff0b84a0a52df8302069a92ad25506920e0400792dea5f74bec1be53fb80624fea9d4c31d275151f600d8025031a4d32a19c4530741095e7aa82571e9546a638c943323521e9aa3dc59d27e1326e0108025037246ba411d23124821e123fec7af21c90b3e16780571936033c3fe8822a81b503407a5479824a02f28afc61722bd4a6e174929aa8ef00f40909158967b00e459e528782664a1aa3ac419114512ce05084b2a8e7217c3fc8074894b129403a546f85da41da48ac0411229266650e80b51331481e2f8870c9407192c903807493ff27fc05a8b1c930b2c844c281dd17112616a378b21140651cc65c85b90b0e172c4c38985035d51ce590876f081e32e2a38d06f0a9951be54881e71641280e0f48a02a8db0b9c031546b8f86070aa34c0db265d154e4218552a22f1b943889116a8cf347468d83871a0134ee7ee94670d6a1b0c69d54678eea349a415c461105541461f09050a1c716e487151518e324542a32c7d50b9d518e2c287d70ba1518638c87cb22a1447e3eb911ea8bf16ec2d651f782fe47daa2ec61514be196aa2dc5df0c5a1c343a254598a220f9a5e2cbc5086e10e45a04bc59666110c5e253ff82fe4ffa9d7c623275d515e1b9809a90771c6441d53fb8c064feaa2ac1b30ece11941f54f978bae0882774cf971dd2094422f4f9783fe097422f47998f721c443cc4da39f2e13446d154538b0a174236fd32120621b7c2d654518122414a832c17d02b24192a20c337088e36f4a2083e4a89f41b43378dcd052d51363ea849296b310945ac43ef83fa07ec1f7544b8a6e0d1a6d9c65f04ee067a603c17f039d2e4e1878c06972310945ad4b5996b22d725afce4d021636ca212c425172a1bac5c844258dce1ba45c944218be20d2220ec421083a2d7c20f8b42883b10742128b44a787040c07f8d5096b31b945ac49f98c8e27e264fc1811159109e5e78bd90c8e327a210c421084d0ab61568ef299234e1c82b4c2f985e325464886eb18614d1630793449acb35940858df088672fec5a3843317e542760be909ca6371754a00923b0f4944d60bf81a72636046c89a4f11801e0d22756c3d926f10dc6756837127850dbe1b78f1086b30d647ec544984e64262a23c1392062111c1a34dd3889a431a253c02d0c02134429e84a71ba6192aa22c17f2639510e0c1839ca8830df4a1fc665091d50f6223833707ca36f416e848ea1f71f4c87d543b875e427a874c18b089e43f424781d524ee0b9c2ae83a08d3f1f343d590e90f4e1d3434f8615211550e62ce90e4a8370c348ec53ff8b0e506c9ff406780ce08da317c7870e8e1d24317910480fb060403e9052a86f184c3a347938ea61ecc3c951478872451aa1ac29508920a5aa19c7190f5512c630b84b0a863161c2e8503389ba197a1ebc5e90cb501961eb823900ca15b2239d033040111b623684729e2f14742974ecb802a003404b435786ae0db41b783551d950d5ea18835706e23c5aa18ceab06b23ac2a17c015001a024a928d25105820aac705542d8c0a0802943c387250d50ae1208200a16314b485851f188aa47c2a14c459218d06be0bf81a7263604740d781ce81bb14ac06e54278302035c0e75425833e22cc8104ecd82660542759cecd1d660d5c78c4ecd86da0d5476654238042004c05d46218c42457aa10c4fb0a39507e5ed8bd917ae22445ee541d83ee07e413c5299850609ec02e823aa50f10643c692990bae0cca252d2870949506e0e89277834e068c02c803f24ed506602094178c320842a0ac0ab0521502629c853302dd43e60bf90f8a75f0de49d75407a812501a39dc6e50e7522fe2c088bea82719cc14b4fd9a8263c5c1b08fd8a8270d341aa8f24a8231144249540f8f9e4512a06c5150a32130407752f78e1a4bdc383421f80ae0b1c10f540b9e0a3c7c1258ee4a8130abc15e82bb1c95501ea0382b705823832a03cf0d056a386a262c63b098950163ad85b90f8e1e1aa01c715071d50063398292a57304dc0b350d58e260eb486a40dd81ba4ae42cd859f0a2e15a40e753ff82fe07529fec7670f494fee26884a4a7f30f6435552a58bd608ea756ced106de3ab26dcc58d0306448c6dc871d20be426c5ce8277254a0e7a86bd0d7035e4c6a9f8c5850f96173233ac67505294f864668794a7af0e7439393d6a30f461c1bf53d7834e123c02e826d046d31ce3e7849296d321b42c79180966f1a3c63948ab8032007c077486590ca2da20c2c1af03090a661c882f107b222ac59b8298a30315dc8c052ef83ee4bba93ec1fb24f94f461ba93bf8dba1c329b4c0c7018a3062350c6a10a39118e2319184a6c7188c386471b8e361d329add16b05054d4630c932d8096084a995d1df274e1e2a3b5c7690ed645ac82d871b0e954c8629c853706892f263478c1897432e840668bc8a52b18d43944289808e0a228d8c58b277d311e21b8c46a35f14d48d8519385523df28c3d1af06f5) (ReplayFast.packedGroup 6 0x23be9938c1291b31a943db88ee888b1114493819114b225aa469c4a10a6a16e497e444591f623dc4698115088a07a4485444591a611140f48a4a91a7045446c844511a6079c46a48fb91ee260446e88fd211a0454494892312ce079499488fa925304544bd868f12c2161485385e50be619f4a31852f0026008405c85ed211a1a943eb801b2652425c9798093204a3a040858de291fb243446d811512be11140f288ec91ef260447b88fd130e42344b548fd8b0a24dc41b811512f617cc2f6878f0d4a25ac4c1896112ae112c3eb868f0f66446c803843f127d23de4c088371306103c489482b84c2096c6bb47578366482239cc695087e3a8a222c0210036511441580f2822b28cc4c084451466045439c83cf0f7a1edc3ab891d17da248a3abc7b7079e1d5c5f689868eaf1edc3de88f9131a423495b47398f5e161c99390e512ea1ef44944115922625ec2228115146623f400985f3004a17b420189450d4a1ce44c4816913161f5434781bb1dbd1ce64a2840312f6111408a8a3311fa23dc2bc83cf093a14d4012802100364bb498885b718262e743719315131a1d5c0dc868f0e720ebc1e1895b126625e6228818b03aa0e6424793e705ce03ca4a2c403088a045451988fd11ee0f3c8468bed256d23f6993894512fd23de47a88e31826100c47c4115822a100c48941159226260c009853b004a23f40b4844514660f3c4bd85f30bda1f545f686a5022a23be9dd8979029223ec47788f692f33b5c76f86430d1e25e25f6c5b917f923f6222932711fa260a494c191125123f6222840317da248c4488143032246540bf88fc97db42345f64bfda8522ff2604c45921f925d62cf90a91bb2302a498c6430c8a24c2222ca33088a467c489896b03d2237247bc68f20451116519896b12f625d4604844511ee079c47848f787ee2472222c8f70f864eec1e785bd00260094010801b0b721d6c3e38c9b088a305c487926d11c6241425b8d3d02ee4fba60bc7c70f86079c47788e907523fd2609c49d0026009497693110e02059a47bc8f7123530261fb90f707ea24724baca33130225ac4bd8987264a1c4434788cd119e21f444e8c0912e9303e0f388fa981705fc9de4c098f86427c24585212181292e52588e291ef079c47b4bf597ea236a5fec75b193522e669688b897f31edc0e14bf7a5da477c9884bf591da07944864bef88ae12425e4d30324a129467ae83871fd10dbe7ec836f06ca3f62519ca5112d628cc2c287d721ca50c42cf8bc917db06444934bc98042006c87e817f22ce11540e7811d01e528ce478897b179229444b589d91466244c0f288dc94671f5c2c285bd00260094010801b223e429c8f9859f1306249c94189751bb242342988575096e255c4c387b314652f26528819111da07644864ba583c6235252cc1dd12251d5e3ac87571319294641b83f71305292e0f588d4946705dc8c890fe9233079c48c49d9893a004c01292ed26221bf40b349958ec206cc8d749458b6e4c5a49ec581290d09d613a9418926f1c740c5934c91e7167c47948bf991e1a4c60448b187720eec52448638b76151a3cace610e6639f239ac7350e5a1cbc7da8f1f0562396a39ac7350f2a1ccc79282b11cc11e5679c82b11cf91cd67e587331f7517262dc85c886d30da49a24697a0a6162c45846678c464f422b8c6670d2d1366025820e89471f4c24c409588aa02542c190a7126e305204ac09508aa302a08ac583214d025622a8459182e025422a87b3182a1e5404ac45108aa2fd452890ff119a21f438a8455012a50ec08a840315a5045608a8455094620dc60944a3831e24f44ec409594a243fc467889d119a21f438a84a30ae2025408a845508b2106c49b84d90e56190c39a86e310c605fc993919502862512431c64314ae26543ea87850a4a19e469544d989b2295441b8a5689b34c9c60a44a3812a1154608409594a2045422a84590af6429c04a89db183e128c52c81e515b5128e22a845902fe46540b183fd17dd02568a287af0af6429c42e85b714a2114422a841b0eb202545fc8c1d0e2a43fc2bb8643119a231c43e83a7075e1cd45f688bf14ad02565288759228a123442e811508a2115420d809508aa128c52a817f232a058c56b83fb17d5128e22a811513ae079456b4095a28a1ebc810851f0af6131c89885770e22190c46688c710fa218c39a86e3262241d4251804d09b201ac8b38095149601b44e94095875a0ebc04a8a3294a3112c22a8bfc928b305c6098c1110aa30524a0c7b1075e445a49ecad903ca295a49cc1632191045608a89378896115420b84011599045622a8459182e045422a8c150f2b115441b87b718250456225845517fa115408a88371829045606e8759022a114422a879508b211541f3845117ee307460c8bc9214e1f546a2856f0b06457425b8c0c8f2b106c38885790f2a233443e8843126e1f545fc8177075e43148799403213e2e9432082152752303a49bd1f317ea4f34605411588aa04545284835a1da20d2495c19510a90456495913502fe114422c8587277a0452495d13502fe42f4225845108aa11644a28937127224f44a087b721fe233443e858722e645b4495513582fe163494281a6835f1ec488b411582fe46542c3913502fe161c0d3808122da465499381af21ae0454341820b280d07c60f8862b0791)))) (q (q (q (ReplayFast.packedGroup 6 0x33b40c793f28563120c245404d807e5022021c81910f6205c3fb82410a6614e41598ccf006a010c0268cc100aa042c158807105a633b2026c5370a6613946888629009a343c19784c70c961b24360872b0e6234646898d170efa4dd2197c5330959013629984e30959010e021804d198233b402a810b05610ace40c887b102e1fdc120853300920cbc68782b31a2213942588cc1098e00bc02a819900e90cbe024853309c2344475784ad0c52345c26387310c950ace29992e50d82344a01bc5330b32156401b942b007600d46868ccf25ca344c1598d0528f2172a01bc533006d001e2998007006f18443058d0d1a264b94014c2bb199d001e00388211096207440985630aca08541d0832f1a160e2412085330a7250ac014803719da11f41e282d3831e05a2003c5630aca08541d0832f1a160e241208533000e1e3440882d3224e088468885d3285600ec0178d0d09ca3302169c2410a66000402a942b285a33043088d1109ca343210dc05705a6086a197c34b069e4c8468340079a160e242b18565042a0e8412085a50b4614dc29c836107d60d2468383d1065e0cc40038f9692bb00f429a853901424f924adc7331a31256615e82a31a250d9e677819719850ae62ac85ac8563090c0178367032e4af4a1542a1a50e1fba14fc29f05820aac716429f9c960aa47bc429b85360ac415c829f1dfd0a6e1508e1b053638e2150c2a10566382a4abc84d275e151a4aac98519190ef61de8bb092a7177c2f086a69297006c01080ee928f1eec3e08cbc928b02ac077436f802e0074077435986b20dba4a1c6150e150dc61b8836306c20d9475849418b7249ea49bc3df2601239613688e4926704e40b449319c9e391239dc4d11ba910ce20e8432859715cc39d411382260b2a497cdd317f9089e03d8226925311dca35491d8e4a4c6a48cc7d121c50da612c836890771f2c41d49178c1a2cf2483c2f927f12416985811492034c3c08a4501815e140233ac0af0ce9193e9ad864e91ff05dc9b941718b7205c239ec5770e7923863d888e091fb161494248fb8ae642e247cd0cf147523de2178bc091eb08c41d048eb807a029496a48e9832e01d2472c05d25351ab654e81e5164d095e7ea838b1fcd092612482570d5a098412f8d9484af09246c78f4b04c63d52124c25711ca09241258dbe91cb095c6d582511f69095e123824f049a36ba11fc257047e502c123824f1e15095e472825704a6096c7a648e59dca3b8c1308eea847f08fc122948a91bf16b42b281d091b3178490348d383f6003401080ab20b12256106820b0bc2003414b41d3a82a0a440d881d286b73ec4786835b1d891ff60209136859704440858e46858f0b1c7b482cb1d2d0b1e16482c71d511e6615c879905920b1c6fb47999c520b2c6f647219c42393416b8df08dc73d3c7e682d71d391a560c58720891706541e2447f8bc64442222c16f004e060444a41918ffa070a08ac115088a06440ee896a888b06444868445081a2472222c11508fe122c22288e51219111608a844511ca076c4b98bf911b5122e08a844503ba11dca358ba488ff24dc2f985ed1012428c3e386a908cb157483b419183220456222872b022a25ec00985f3004a17b449388fd08ca242c24589670d2a16e4609896302d211fc89088d888ff23f408a846511d6242c34a87d508fd1a562328115088a249c47e848b12ce242c47589650d2a52044b14695822a11944bd8445124e23f42458967121623ac20a894b0af2127498886e30d2a127408a846525da4c441bb88fd11d6249c222802100360f041d783c312be254c4bc892e8d2b1a3c90d448b921623ac846847f83ce257a232c92708ba25ec222892711fa1a542af81b311a61cac010801b08fe1194846844b241203cc245879911f2237c0f2891c8f3323c400980250042006c3cc895d120a52044ac47998af2004c012802100360ebc3cc8923122e1a3c372921a8f330ebc38990d312fd122e24e9311126624a2232c47f08ca23f45fa447f88ca25ec222892711fa1a542b5872b233e446c9159085128e25ac88d872b0026009422588fb02d2006c2f6823b0e564eec9f3847f126223fc4838901042e3d9223fc72b27764f9c49881bb1da9119622288fd0f32249c0d988d308ca23a423b872b0fb2127400985f7004a17948a2816908fe1c14769447f923223d2232c9270d2a15ac0d988d30be617b42f28465230a074c354867d05de409423f847d09163ef223fcfb708fe3f9a474c7bf0f72263234ac927214a1a523ccc3c1075223a234ac9270366234c47e84450e564ef42b7857b0d2a425481e88ed12e225544b789730836250234ac4450e56249c9de857b0b0615bc0d988d311fa25ec8f3903d08361a543df879912b223a44ae83c1222d1e6620d847711ee0ea43df8013004a008400d911711ea079c48b46958b7a23e44c4895b128647a44bb898d0a6205dc34a84b70aae23343cc48fd924e1114395817f126e25142c388fc928b249c86c8937822a2582435c86b119a14222a4c54706f2152247dc1b3240642542af844b093a17cc01088fb125225144ab89370a91255e1bb91cc928b12742f980210a8e24de14a921c9267127449b854906ee24cc1f24937a43a24ce170848e92531274009802502ce4f042a648fd88ba4ef247dc5bb132923de4b98c0f1245) (ReplayFast.packedGroup 6 0x4b8422792b280bb00d4660800719e600dc8ef8ced005a08f4133827319fe342468880550c52017468684d111d21fbc20c822107060e1c04e8d0680bb01540038cf323be33b401685330fd642ec263834b06ea23a41508d06806f00d40038cf30a66158c2ac8d1700ba00dc11e826704e633fc6848d110e96180439881551a2218a46608055000e33cc2b085591a1a13cc01884d10c96222444784190fee088403a83a5070e30e41b98d06806f001c679804b1a2e33042b085630ab241bc1078d0d1a121864688874b09e61cc4132803680bb342401a8cc119da00b40038cf30a6615942ac8197034a017411e826704e633fc68880550c52180439884a71a1a1fac2638a0280bb00d46608197000e33cc2d185a10a6615842b1906f1a1a14f4521824d04ca33fc68892e10c0e0ba49a48d150a3a2a6c3478a92806b34240038cf304e216942d185630b32156401a93af1a2e245491a92c10bbe187c1b98d110e961e2c6898d0707da1cc43ba8be318fa093c1f983d119fe3254685805d2552113c11c403599da34240038cf3008209c429985630ab22454960906f0c4634446868d170e9614f43988be1049e33fc9a08034838318a410f40a185921f8a014c62d0051001e0038d0880e3049c2e5403b8a6600ea01ac5350a7207e402e80270b4a168488a8093023602c2003c007066100a629b85350c264682003c361000e33fc0fc85370a6a00a468a863911ca33040178259006a11dc4ac86690bfa17fc309861b0402344468b88150e62212c0cc83cc806b120c0038cff005234544728cc10c7207e429b85350ac2158c2ac89590cd217f4309861b0c3a344468b874b1a1a13cc39884d1190500a6038800719fe028401a80290c0e34440e086b91a1d070608f8324805300d405080290d1201c40038cff0b421584672851d03de344431992a9198209640e041ef8ac21684344851d19ca00d4050802900e2096c0e0c483174100d6050807106c2001c67f823d04da09bc6608d11005e50b440b86b90fee343c0e08ce500a6066401a41c1823e0c8a050c1ef00520704344807106c2001c67f85a50b46158c2b28559091a342c3d683eb038a33943038d1104b608c4136831d1982069ca3681990142333c0de810b131d08c60e085630aca4ab45e28383073a2e9c21d8b9a83df08c468c40298d12001c67f85a10ac207bc28e86071a220b4c2b085a10d1207bc28e8515023e00a403885a30ac60ac43d6848d06450ac60038cff00e215842d0851d0a2a181c688825b056209b408f8323198216942d185a10aca16642ac848d034e237c0cc8a308563047c2d285a30ac64ab4192848d1bb21eb45a041ef805201c4159834f19820964196834f1982096401482b3065e1a24038800719fe168c2b187ad091a07bc68892c322a62cb43498b3883df0d3c6608259005e00a4038836103de1814a16881109060ac21a7c02905660cbc3448071000e33fc2d1856325524a9c3198d1104b60cb43d69153091a120c59a432f8d1201c40038cff0b46158c2ac8d190f4a0cbc95486331a221d3412d873317c90cbe34485a30ac61e940388cc104b20cb65ef8693174d0ace0038cff04de344415982d38d6e3462159c00719fe09bc688823d06c209b4660802f285a204430280290d1201c40f785a50b4616842b185650b3215640d3848303320ac424687ad11be28c2158c6270d12168c29b85390ac622fc3d682b3180a24ec5a3868b10f211a4a2a8bf306920ac45fd42b38d12158c2d187ad0a6e14e4346869312da2ddc43c846928aa314c1a48c6b05630cb4683402980521a24038800719fe16842b085650ab20ac428e8515023e0c94241826d1982069c0cc869114990ac601486910d1e01c42418c0484631ebc117c5990ab21732014c0291a1615642cc848d0b9900a634480710b4a168c2b2841b07d60744117843900521a3c5a54029800e33fc2d085610a3a145408f946d014200a2117c691168901c60038cff0b4a168c2d085610ac61594174934905ce0b9428e8ce51a16075c1f58071038a2db41588b7080e3001c67f82e505ce342c67281c5000e33fc29b85a50b460b941f585391a160f446838349046208bc03883170aca0b9c0eb85610b420ba428e8d150ac64d241598b39171e096c4ac84010f2234440608b8d0fa63462159c07106360c5c2b2800719fe0b9c2d282e503ae33941748d150ac6168c9a485051a1e0ac45a0825b04b20aec6888cc1199e13ac99d42b1800e33fc174868f1a2901c60038cff05ca342c23c85a50b46159417381d719ca15842d082e90a3a34542b19349038a2ddc3478b7c8087048c05e403b898e13448bc8d0c806f13445e84035820601c2003c361048214cc01b88170fee001c308860b0c1e18146868d131a2e344497284e5199e330401a8055021601cc03884c7032e15146764007806e205c3fb8007048215640218d0d00760aec66782b1070e341c0fe832f12ba330402a82b305a60bac4ac83230d06123485042d3806e205c3fb80431a1a00ec15d8ccf05620e1c68381fd065e2574660805505a60444682432f848200dc0218d0d007633942398d15000e0ac41c1832f06630abc682432f8aca16642ac85cd05da12343cf846c85a7090494942b381f6046403984cf1a1d0ac615d8ccf006e205442582410a6614e424182b1078a)) (q (ReplayFast.packedGroup 6 0x1f3c57381910eb62b741d7940f07e32b9437287090f7a3ff2198c18f0eb61d9c198816b0e120fc457f81ad15f90fc61fe81908663503c0c88231065f1d9c1fe8af885a7053458541ad877605343748ed0832306443ad81ad046231cc58741ad8eb606441978a230ece2c041188b0f05a616743ce845308ae116457a8ad9156a51ec59381ad03be03342e789b50a562c8a197c59d21ca1d6c0c882310f9e2c3a0c8c5ab0662064460482d304621d6c3b383f083230cc42ce90e506621d6c11883f5065e16743e58c950322076c4f943f58eb616745bd83a58f9e43921a7c6170c2a151a198c3f706621f3c2e083f5069e0b4c3ad859d27e2503c0b58709080e0eec1d28c64880f051c0ec84251da10fde1fa834f04621d6c0ec8b7a87eb0b4c118875b0ece42341f8c3fb18e10d3e169875b0ece0fec53c43318b3a1d6c3cd833121ca2a3a198c2310eb61d9c1988c71211a0cce0ec8b6e86630fec169c2310eb630cc169908d16b90b4e3ad8ae905a61d6c1188c33065f1f3ca1c42d383b22992118c23105a61d6c3b3832d984e0fd457442d38ece08c410042c98e3216148c586150e990ace85b81a08463102411842b18f964512118c7670eb6087e1f884068403103c1fb8ade83df14e4a2541c181160c6414141a588c245da0b6c2f72829054617994148143028469b40d999e2350429e8d34814335043988d2e80bb07ec29b85350cde187c2fe403b878e00de4258820806b158c2b282f505f20e82003c269255100060038cf3006e00041bc8d1706e6341c36b8d0900ba0d2c01a8d0503ee14cc06c823d02a205b49728d0d0c1a100401d895d258209a46728d1119fe0704398881d11021bb201dc1a501b205441ff800719e600dc0008d0906f2345c02e8cc10142344410f873100762c52050c00719e600dc00083791a2e0174299816d25ca3434306849b01b20dcc68386d703ea00d468281f704d600a467f8d150c56028440e88770cc649ba0d2c0d902a210040038cf3006e00041bc8d1700ba14cc0b692e51a1a183424d83731a0e1b5c0fa834b03ee14dc29a85630ab21cac3a5916b0dda09ac0148663114633fc68a862b10f105b601a82311a0905460a8800719e600dc00083791a2e0dcc68386d71a12168c2d283ed069600d468281f70ac615942cc816d258209ac8168cc119fe0e1c4028c4b0fce1e2c4108029014234520b6c23d006a34140038cf3006e0004684848106f2345c1b98d070dae0174023834b0a6614e468886010e621bb43a7884f20f505460038cf3006e000468483791a2e158c2ac841702a234443a58731000e33cc01b80010b4616941b983ed15fd05460038cf3006e00041bc8d1700ba14cc3ba8d1325ca3434306849b0c3e4b343b783731a0e1b5c0fa8d09069607dc135802919fe345433f88050c56198c2ee4001806a341415b8d1303de000206cc00719e6017401a8d05259a08c2000c0351a0a08c402e800719e64b340008037006a34142b185651a12120406c83751a0e054496082691a2233fc1cf838718ae1be43be895b18a90546676800719e600dc06c83751a0e04cc2d185a507da000402e80351a0a3424240853325ca343401c92cd047a0d2c2b28559198206940cb8a7115060ffc37c877d02a22a0468c87ff0e664a1c688826b19fd036601a8d051a12120402e853325ca34340038cf3259a000467685650ab2345c0b6853d0c1a29fc16481a4800333b40038cf300ba011c01b80351a0a07dc29a85330a72158c2b285591a1200041ba8d17040205b41588d0d0a7a183415992cd0592069454c9101152e1cc4688830b062609ac0148a5301b227f2164c23d00ba00dc1a580351a0a001c67981f712ba4b041348ce51a2233fc39881c128ea1bc2159cced000e33cc01b800106ea345c100816d0562343429e85a30a6616643c5934115310ac60038cf3054314cc0aa42019a2e1dd468981ef8ede1a0a000cced000205b60ca8d08800307bc11e816d19da341c0998d0908ee00dc1a5820119fe0e1c1e28847109210643c6880106663b342eb8001044108060f7816d00ba001c67985650ab209a41358cc1034a087c688803b143507be01b800719e60dfc31192c500b905b60dd8cec80bb00d468282b5199d00de0038cf30a6614e42b28559006e01742998539008205ba01bc5390a6e168c2d2803707da0d141f5844702da333c01a8d051a1212046768363037e2b820b6c0351a0a001c679920f1a2608040038cf3008e00d46828d09090214cc29c8cc1009a05b4676819706c62972026c5650ab2069a01bc5370a720d1c01b804d1a12333c683800719e6158c2b2834d073e07bc660804104d2082a026c00719e6158c2b28047073e01341359416806f00dc66780351a0a001c679920f04630adc689404d806a34140038cf3241e0134689421f8a6615842ac815509e5080613a804d8d86344201bc5370a720d1c683800719e600dc6608041041609a467f8d09070e0d340268ced037e2b7201bc5370a720d1c683803703df01ac0038cf30aca156468481ef19da06940df8197142507be29985390aca156402ec04b034e05b201bc34d1a1100d601a8cc1000e33cc2d285a30aca156401b91df0c4633b402e820f270649040058ccf06ea06fc68383ed1a1206940cb8a0f142e093413283f307a233fc6888a191a16) (ReplayFast.packedGroup 6 0x14ac299833104f608c426a813502cd1356262863b0e5108c62bd85b708121c3c29985e30be2129c8c48230866340846da857b0b6e0c7442e931912de102438781c10a5614cc42689570661070698c885d0af636d48cb896f038236d442e9319281e45143d790210a5601948cb857b188216fc28f8c3d187e2f3c61b8c3b0e221d4c435868f096e2da220ac58f10d9070618e933922da022c0e0818105060a049528330838336d442e931912de07044268bf6881348b48ad406589aa4084295851f228a1ebc6da80650e7a22c420a840907721c445e78bd50d1e151a204cdb50b6e0d2c20a88b10e7a217498c896f08122f3c7f7441591621cf426a86e71b6a217498c85b7069625bc20490210a56503c18e88b911621354032873d0dce4084295851f228a1ebc2bd8db507760e9c4af8643082a4ce462d495f8e22151c347841526723172458c67b09a910563888a89150a15dc32193d310d5019626a867b00ca13544b886e71b6a217498c85b7069625bc20490210a56503c2bd88b1082a4ce445c83bb152110566da857b0b6e408442e940f26320d2c204896f12e2019445884d50dce14ac45c83b9082a2b1a45ccff31e264e248c686a491630d2c18e8127024a15f48bd88b101a73c8415d8e5c80cb13544b886e71b6a217498c85b7069625bc2049021281e15ec29980d30afa22e403281270cf64e045ee4065917201947f948b987720e9c5de4065869646349ce8065047e2f72069c9711b6a217498c85b7069625bc4af940f1202408429591450f5e15ec299831d11722a448b6808b12c206041418281109a0cc498885eb0db6034a45cc579077632b46318ca30b7a1c4c0bb8643096e22e2069c0d3047525c642e940f196d25be2db857b231e0d3c253473d90ba135420a8b1c89ab4c6442e8cb5204214ac28f91450f5e503c98c85b70af636d465c8ca119561c44435887d09aa1cf41dd83a717b62a3c99c8c6092db2cac4b3cb9903b22a824b2c96319761a4c60f49638d22306a4abd3110be21b6c118457da45a255c9bb857c92c345b48b8817d02c211124afc5e7278a129a204c57b24424fd4253432d8896123a0d0c58703410b4e0fd81fd08920f9210fc409043d0806100832c828f051c1698a1887630ec41de495b825e00f409643b191f20ecc1d88a44877b23e453183bd1861256695692a7025124ee8e891dd0f0924ce0058015017d23ee6fe8d51032e3902474c59b0b3e02c2472ce4505523dd2464c29d056a38f2454d37123a60a7478748a3893e128428a811491232244451829d056e3bfa451cf0d05563bca448c2af057a324a447c88f1c820adc72e488f85820ad47db4827867a209a444c0a51ade504c3c44819814a2062440c0ab025921ee052943490f34de4a00878890ef498c15782b51c3d218e008802302d24522427c01f25a1212642788491d81213e7d7884986c60d3475f429f853e0a7415b82b51c711ffe00e87fe903300f405f48178a66517a408c6911f2920168ba90589003012c9f1435f8b020d7a3c1c5b90572429a152c2a5032606546ce42a59ada066475c429b85360a922a7c291282a02b40e7435f8b7642ec3c18862857f16ec2a742ad855a3ae47c6835f1efd0ab61568ebd06a23e0a156c36b06a63ada153c29305221784a4442a5854a0a9c15f82ac854f38341538e2c8fff003c05f425f84be3c823fbc00d24651f8e31191a48f5b0104105479f8b1a426a3cec5df227d08c611892b923d91e6e31992a90f35119623290a0866f22a40c18dbd066e4f5a3cdc1832246414c32f479382c6067a3c8c64317a51e365a08b3f11222cea3a7ca471122290a378d39911f51bb68a2816e8dc30f9490283ea8423012c9d185e304211b364e38ab903b62cba346cb4103b22922345d38b168118f652481e513a1185e4e781db158918463088617144d18463088617132518460ef86108c4f272451b81df1661185e30b81df03b2268230bc9b903ca2a8a308c1db141d183e19f86e08c17182c12c825f1e15182e7da82551e3d181e257854c8c0b0c742ff46018b0e459a2ffc7cf09311776005831d040647122ebc75b0f8a1e222e9d239033d06860bf81a08a8f1e4c86e86cc854b0a6c7868f79054a392a2a2c16b12660df229ac2950cea0a4c0db85ac8a0b4d7c6e9829289cb3a441278e8a88673bac7b182bf1c49107620e843309ca10c421e8b6a89cb311c5b044b19f1a3e3c3968f88895b45ac3a344a7a622232483a448b86ea4dda079c0ab01e51206288852e88f3177c95d44738ada166408f85ca88db00ac31e44598b724cd221bc61904e6196a0e6c56d00c20732212c61904e61962203d1ad0b95100e381908287fb14ac9b543f785e604a21fac7630eca41c490843578e1a0d5a1f8c37127460d620a7d14502d5051e0a7814714fd08c60069142844b265c0f281db145506461128191080608c2198d365273d0cbe0bf9427223908c60c8822504621d9c197841518490cbe1978767044a167484683a516a6076452d432f83221054112c32f0f9e16748728225142606443b383fd142d0cbe1188ae1065e0642112d47b032208c43b1875b0ece0cc456f8ae115ce1f3c8468aa707ea1c9422983f107864dfc55c8225159210dc8a2870915ca1b9480443f184620cc457087cf03221d6ca0783f115cd0fd6198823115c2))) (q (q (ReplayFast.packedGroup 6 0xc549988b0308522bb218acaf9162210d4577430f861e107c2168b02861f2b342118ada861b0c34567831513450c36187830d1355142e2c1850a938f271c347869115a9163e0bf858e9453070c5104a27818e26c406689a2818f03140638ad494072acc3218aac938f2b6c3498b2493731b940b24997960e078c4d7488583be28820f0c1e11556267c0f58a0c83c322144d581e1131d26364db86911345262e33d8b1e93132a3c0ec8b86930b2a340ec8b8492ff02d4500497d96de43fc5b3476d8ce61db24bdc8d3272925e6a34818b0a9d25de0e18a2a92eb31b463786e518e125ce976857b0b6e50924b8c16725724e3a436c1d910d925be2468db891eb1eb4105804b033d1c9e39388f492c3076c500495f8cf62a3a4abc66d22f9251e09c922e928319ec645486b881602d44f7486996f22ddc1a78b728da71a443478c04896f2cdc635434f8e221a3c36984b7069d1b4e38885bf0c8621ac25b91808caf102c64444dd88162dd210cc711237e42cc862417b843205ea1c7c4dd0cad05ee0bd838e8a131484321850887530ea453441f183e2209206bc32b01ad163e2c790e48a131a3c369889710d2359c284486d90da2e421d8c8a32431087e23b83b08403087c10048b98e4a50ca452c351114906be2b981ae89ab1f3426a44658f8e1192108c3730421183e3b4860e91670bbc08f90be916349541a1464fa83a193a39bc73721e91a7e38c869e914b093494345b5875e16d2167c09f059d224e8f7878490e301ac774486d8e562d621dac3b5078228a242eccc509e904060808d6a8d3742ec5fb449fa6d22d340648b8a834b44cc0d242b382fe36b415941c1893e12840e043f587ea1a6a1f7c7cb0e32161493c8940834b06cc23083ef0349207e02784f084af095c7ab4791a17622921fdc7bb0f5e2a7c878894687670fec4f541a196b60ecc51640d781ae05fc6d680dd022a42dc013815f034118ee178827880ef060403b81a680cf18ec033473d8d1e2902387c5c50b591c3633d8cb48a7714ec3b786eb22c51c0e30e84f088d31c9423492f48313062499f457d8bd615f2164c7cb05911b9e351811520e11a36845916e8b23466c07a458f8b3e073a2bec5f10d5115e637c918a8adf16e42e5413181ae01a2097c131025d15260939430810302049ec45478a56514a24bc7cf092d142e29385d0892f113424b44e588aa03b428544d58e3246aa262c719094f49e443844678b4e16a41f444518b36169c3c34433812a142a20ac7470e2e1c3219bd43d088e0cda207c451091d1026292910a83d31f5c24c41e7811a34e20eec6190c461d2a0e0c51d022905d6224927e82cb2c6c0b28417196105960f48b8303ba321c3ea8165151605d40f38cb30b7e16e40e089fd2402447c8588ca9214232bc64e868f0a4212dc2b787110f6e21ac2ab834f8b2210520f4c1e9069e059454583c1075e321ca088c5e869f079c65987b70e2216e40e0834f13f907060b28a8b03ca2c6a0b2d327190e05940f38cb3264e321c0e08c5f03ba2e0c87887d1195e0ea43d787150b720d3e06e8dd119523274911886a83cf43dc545834f190e079c58d434fa1ee2a2c8468b8303b22c6a0e0c34f151607040f4c837195d07060e089fd0f7216e42bc83c103c22e0ca348dd108ba304464e8c770c86451a0e0c1c103c62e0a0e0c1c103d10d3e1a781c192fa25fc2048c870b0e060c9ff8467083611a46088cb3038232c42dc88370b9632bc28f941b061a224c64e864528a22f5a204c58722f6207c01f9322869f2e0c0eec1dd163507a60f58a8a82cb05944fe41c1881e2c6a0b2c1e9163501e62dc946480cb36d42bd85b700f20194198857c80cb36d442e80790cbe503c4809021228a4c641a7831b091a047c09381250d06059403281f920b206740e08bcf17b10dde3c88be2853719ec5ed419d833a0af41608e188383197c33081c1057a0a6c74881c51e350a6e1328d7d038a35820e0d38104ca096c6c2419d9cf20aec79a40659b6a217498c940f00ca01e41a7831b228a4084093812502ca1a0c08f848d12022f240fd905908122ebc810834f024a16dc98c8683179236d442e831b02ca1c3c299819d06ee129c2f0829307c614d20cecdb510ba01e48a2834f091a408408f8127024a4c64341940f12020c6c0b28bc903f64164204852b07ce07041cc819d0535102632f84090cc210cc12d825d048a363a219c4e5038a35f478d44098866499c98441658d06408429585b71b6a14cc0068bc90a020a4414a8d810b5a17842f883e1094e1c1c0b2837a869f16dc2bd834f242a4c641cb434fa6321a0c44887db280d0a6e3468ac684f7140449b423191224b24a03419d80f221745ec8db50cbe0704810852b1b6a2f543478bcf147e2ed41d78ff080f316dca078901204214ac42e857b1b6a14cc18e93b704620cc420484c520ea129c0ae85df0bc2178c1a78283024601e40ce944123464c6434182930535067618e827b253213540ce81b124051316198870311662eda204cdb50af616dc118833110ba0c74810931926222edc09183978d06501a198c84d0a9108c61188db50af60c7442e931912de40842958533066209ec20484c5072e123a204c2311b6a217498c85b712de15ec18e84090e1e07040c38166846336d42bd85b7063a217498c896f08121c3c0e0940f2042) (ReplayFast.packedGroup 6 0x31ca2a9d1f917c2282210bca9d14ae2a841d68217118210fc10c855311992fb642a8b2097cb076c3de8a0097c72d3c10c8b6697332a945548219156d0b2e2b987b905962e643898af504322b62389c5730c8a1c4a165cb2b05960eb457b4be18f66281a53dc4410f6121be2ad93d48e271c4437293e9226119263db93b28b7b291c3d98a488b6b2f94324886f17c61c4c0bb85b518fe31d43db85bd17c2037463d486f94f621bc53c4be58ae647cc6e887af0b3e29d40a48be323d62f8463f920304322ffa5f1cc4d2902312a5f0c14923d60cca324c23d0c91299e3d98a6697bf076c5ae4bb18f662892566caff160206bc581494388622b2c21c8af68ee71dcc6f24431928610c421f8b0292872b3421a8ada88ff11fc4a14ab38a2e146425f85d8944f1edc4d949d395861edc56349bd8f6e289225dc4bb097e14ba0bccab302f22bca436c1490b661c4443690d093631edc46042cb96522b6c55b8af721aa210445791fd0c8a0b2a39cc99f134e268c4db89b1144e1ce2446c5e306891ec64e9844313790e6e38887530f621b941cd91c682f305e4220909111192e66221844115952dbe5b787bd0f6e2e62482c94b12092eb65d68bb10c8e30e2419c38110660dfa5ebc373109a1532419c37328e119263248832844f1be487d8381094609cc190403f82be00fc0cf40eb81d6089a01fc041007e0e025e9c449091d2f462b3907696f7057c5bd48a38bda17cc35388a2844f13041134097812e067a5e7c1fd21d9035e0bf80d703a92f361ff89ec927324e40cf8097002e4cdc95f85e30692461a5e2c455100927e66248c4b10aa31324e6c9cd13f1111600580170889025e0d1858b012e003c020933697831abc7e24bbf837606f47034bbd9abe398c1328e7e976f07f42f381f70bf21c141be4a518d2210fc5288fde8dc352343704bb58816105c1ff8c70975f398c3988e8896f7080c1c04b6d96da2dea542c23d15092cbe1d78b2e947704648ac47b588161ed2187c40b061d25e622e89788a131edc284454b84d228ea1afc54b06bd1bce38b86f2888b11140b3479b8f364b0a34fc4570d3d11b6128846c8c1f183c8b5874a974f03b408a9174843310fc10c4ba5882e0ffc63e45dd9f0a06646cf4083810617725a5c42316951b3e33d830b0d9d2e867628fbf0a7a3f3a3d4c0a50f512e7e2ef91e0973b07146fa4b83970628725cdc7b314012e5e296943096c3102c5b08b7493eb1ecc6454225881608923cfd0e50b3247cc2c2905f0f3e060c865945c91ef23dc4fa41018202357a5c8c7530eb22c025b9cb73163d2e3e3db89549503102c4f743fb87f62a025c6cb071d3e2aba5b6c7c316d92e2e0f28a9e97074c9c58f4b7b992e1ecc64a4b6d8f7a1edc64c4a9f96da2a743d98a9e96df2dbc5ca48f78f761f04505486590ca23da5b9c7c10f662c425b7c7b3172d2db63de87b715412da6175832296c3076453e4b5988162cde0f18aae90d321a45be49cb83b6272a58dcb3719112ab62058b1a92e725ac4b4c40b122524464b4840b1221137626e8aae88072dcc2058aac874f308c1d341ad95d606b451241638b0e16dc0b1840312e52d4e2d88164874f29941d38a6e954f07645b343bb96f20eec5aa497783be2a9a442c9b3110a2aca29dc53b164d10ee5948aff08762aca088cb27140e076c5ca410f92ee2a02083c10727863592083c111020e043c6a34b4b887610e45a348bf8bc2485a369c6d3117d2d0659a8bcd177d2cf633d91369677049419148f791ee4a7462c48f791ee2cf2516cb3b145906b60b581ac8a772ba40d68a22829b2b9c5938a21029a14ea2dec5bd256120161958804967b49cc5b04b3b953e10ec53b4b398292059259bc40b16392cbe389910e95df102c57789b2965b161c8bd4b258d1e287a591c40b1362078c5584b1b96362ada4cbc997155d2c6e0f189b69617102c4d74afd88162c7a56ac50915a92bbe0f18ab295cb146c28c855b21851f7e58a806f1441019e2b480668edb0b743b6907e806f00dc1e2415d82ba1f7a56ec66f15464de2567c01523852b26223844f05252ad605290b495471d8429a4a9b83b2291a31cc61b286d0bd631c82f50bb11db62ef85e10eda08da54cc593251d22b602d88ac805701540154a97922a4b0454b46378cea0f9c2ec92890c6d1e9e38c916f05da1e9a54bc6230e8d2a4e16f8492952318cc2124a8d8c321d1a545c71914d11ea65199045173e1ea2544d23704fd1ea682287a88687495c1a14a8591f2087c1db8a80950708d411985df0016083a53fc233046a005496b4a698f4a4ff4a004a598ace50823d4d4130f511efe338862d0c32296435447b9963a2c843d88b1e8f6b1ee43df87b516511ee659387b916552966351811503f60be48d448298c5a1762379c6f31051294e3db8ada949b45143854a4b8c5a18d43a64a4389c64552520c5eb28b527d64fa87b313e5075e89981d68edb005414a465d8c5a186432e46db8db60f7c3b64a3b80824b6209ecaa5018e268a039c13d069100ae01580728fc3156c2ae863f234d05462c2874c80c30184078406382a24a3403181b30fc1018e17980628ecf19a417193790a6a1d843b389530cfd28ce171925e9463055485690ba9457187c48a49ab8cf63282214cad31632033455743b58712449a0d0c3b50341107e7f28b10862b)) (q (ReplayFast.packedGroup 6 0x6540cc8d48859f0b3c1b583511fc10b3e76d8ec906a63b3a08ac629059d03be33d8c60818b3ddc15a8e36817302e45e4401980322442011c1fb03ee479200cc5f903ee008c00885e703fa006406280ef228a1bb41ab40ef818a00642fc81f70bce07f43eb870706b10316062801903ee07f4077848d06b217e42f38837149903be0fd81f727422242062c1fb03fa0f9400c80c508222422062c3f9003307ec0fc8019018a489407790c7022a0c6c18080df05fd04564a885f503f617bc49a86a7050e10e440840ef818a48942fa81fb0bce07f44a7867f0cf63e02062c0190bea07ec0fb85e7018a253c33f8891179212340928c0b0f7a518c4a640c581de254422680c481df03bc3ea878f003217d40fd81f703f217bc454831b063a24d4353892d022a1a447a182411edd03be3db88371299006600c893505a6031624e89488033006424e89490896489200cc2c511ae007c00c892501de031425085f503f607dc2f3894f0cfe19ec74d44a191ae24940ef932711cd12761ff890288b3327c0d344458bbe48a2216c01303f646f2211d2310416011c14f4403846624cc4ac41d18ec2500200ac31d22e2022c00a81d1238a08ec2ef932c85030aec77e42278b724c9c41b858721ee43942e58dd10f5e147c295840303d7102c57140158026005422241d185024d4413c415f882e0ffc3ea8c26822b3c9c1518f8e812f495c41a8f11041d009600987850c7216e42c2862e804304945e4401b801605fc99493db02be020404b40138026006c4b940138be617943429247002612745fb8b44803723bc009c969004a260c08a81d10bee006c2f280250e0a004c2f981eb120225ac33e88dd00420c4c33d942309aa3f3a0f5c1d10bee006c2f280250e0a17cc4b5867d0f9e19ec81541d180361ef44c040218bca00942f9867d0bee006c3828013004219ec14a8fab05523a0c81580bb0f9e240208ac01b1372260205bc7311f9d009648980250f86240446e402583b6249c0f587c3044e006c08a80130be6009401085e50b721f549939201214e108c2e784e502d202dc2af851f127e10b434088f303a2106c5df8923123647644874423822a004c25080250bf6149c451904683d704542dc89950f861164285811501ba1f3400d892312362434485890f03d6108c20488e3127e161c0bf80ed265e4ef23e1c9130a1616e4497450b881625aa113c50b0f6e089c2dc892f130d142e00d8980844f006c4c087c312d5006e00d81150a5624043e594528037006c285822711da102c47148c9899a3722113c01b044e1f32451cba711451f3646a840b11b5089e0f2801b03d624320e0c2bd1e1d006e28589d90036142c00980250bca05a40e08213044e179400981c10a1600940b4801b0be6008414a80b70cfe0a7c48a9025226e23c20e0c5f30042004c05b85e5106e19fc5a2401b8026008408a80250036070407684550f9a483496947cd8be617943e688370cfd1f360098021016e179414f84d5862e1f320e0c4d50026008405b85e50382241414f88c90f9924162f985e50d01070601085f30bca50d40e08a99120a19fc3e984949533008400985f3286a17949c6820e920b004c01080b716891f361078b4489ab1c6428584d5285243342c2947c89ab0084428811509aa0a443e68719002602dc2f985e50cfe0a7c5a2832104e60542464c317120917b646491931ca1142ea118973022a17cc2f685e50fae07a441b86850a162d1454b843715312d162f980211792501c0e08294885f303c7be82ab1fa110b6185893e859f0714167442b88562d14600842f17f510ae216842b255510b65b8842d16d52cbe0de8e7291ff0494a184215a70e493414a419b91fe2cbc8798143042a1904634819a9823115c63941a58516069222fc30908be1b2a607c29d056e3eb2605cc0b1e820aac7814c0b85460af47d64b3588162c624e5c9cb1669100e6148c35185a0d3c61841e383c6100a5e0c41107f2101457c487190e23f047e386b31f9121c643886c10d723f32438cbc11f851b2e98986bd0d8e406a22fc6bb0d964062019c87108be376c0194c099abe387c12e8e7e845b08b49c84c0585563a325ffcbff1bd60b0474a4bff857a0aec6fa4bfd9bf614f47194bed9c1638bc12d8e368e7f0c2c3488287229a10e439f4bd785823f425ccc2e106412d961548f7296a30a9415591368dd71b943758ae695db104c2008ade95370dd45eb40f78c3203da0e0c2e305c207024a1c2bb1cfd10c64a1843115d926f60d593ea842f2a6c0ec821692972fb458f42cba3fa21548d983af15ed04f62b982cb17310326763836106c60d3475540c7827a031c0648ab0915716e403c880fa24214ba21fc9bd144110f621f843c8b2322ac4a58590821b191c653410582aa496a080c80f020204140868df894f73d646cc82591de106be49581ae874729ec1dc83a316c929ee5a883ad16b5276e0ca8a1c938b2bb457f83af1599026e1ac809b06e11c6e326871a882b10543a649bb8dca23820d6c1ad16511ec603d92de887f29ec4dd843f0f6110f64f489c5087a276a0ebc1d70ad2130482041d7a09a14742d481d697eb2fd412682591ece10947784bf59b32378412084251b0d085e10b8a6e97e710f42208c1e97d710f41d18bea97c309046c34bb19e763fd412c8de094132ec451148c188a6) (ReplayFast.packedGroup 6 0xc6c11e80d101021e4c033865f0f36162c85e8569047e4b3c06b823d03f209641268e0905824d2c77641f9847a07e415d82c1269636120fccd4b0482353206bc23d0b7607e406b8d52847f049499e41f9847a16ec06b8e110486388a06bc2bb26963c82033c007048e12340688301063608f411f8261066e0e2c128825d1e363b940fc80d700ce38442dd82a927021db477a4067822e019c9298e90871735ec15182bb057a36746a992db27010cde130823f000e091c24680d1060208f46be826504b6093c6b981f901ae0cdc6c2876d1aea0aa46a58117024a358434b9252866f0c04003831b047a0b041558d4b1aea4b2419b8a7e84c308fc0038247091a0c04068819f0b26020418d823d03ee41bc107837304c2035c92d861f073219840f38587214e31cc1c58265049e36346cb8d91070a03ba1c5c399085209446e08dbb1b6e0e2c07744299ea63d5c20b8bf301dd08fe06880810602001c18d823d047e49a410785e10c3e0e8c1ed824d1fde0b041558e5b236a3e221edcddd05820aac6ab91b51b490e8e7b182c1055638948da8f46847f001c18d823d074608fc11943a386022cb21cec39d1e6a0a8c7d1439d857a0aac77e426186e6510c541424781a202041808007063608f4130820f0bbe187c30c8247203e3fd41558bf50cca3ea2123c23d000e0c6c068830104c241bc040820f0c32496c21340d1800e0e8c092839d06021a5c1ce824701a10e8e1ce80d10602001c21483a3091a091c180819f000e0c6c11e93f724b642f446287ed07b6089c6108683244e19149c08b5b17d635f2214c23d20de4a8c8739307048d0e8e11e8c0908720d4c15d8d871e0609443b68ef0873b08f48b4865e81a30c04003831b047a10a4068839d247e3cea1cec1ff057a492496d901e81a30c04003831b047a23d406882a3057a0e7412c938125b63e221cecddd25b63692068c0130032001c2468301033e0114068823d11ea164c08b8f1f1e523a4c0e283a3030645ec1ce8581128d10a611e88f5033a17e415482bb1dfa360c78f876d049a3baa180c00702360234090831b047a0c042468429145617d434184790fa64aa42fd82bb048917ee11e85fb049e3a2c7048ee7038a0aa43308ee1265225ea2fdce11037a079a122c25b048a388a2faca2b0be917e611e8e191cb60a8c1208bed0eda38922fac23d0d0611e43e9878101824aa42858e191cb60904712450b85520aec77e8cf915b910a60038301091a046c046812702420c6c11e858711fa31cc2e593330cbe166c2fa819d122a254c28c84290a1608f432f82c10d6639ea214ce791d4e06f421445f591fa08f404684268a9340547b0824f1fd9142e1608e748603152400342f186020af41608e1684c308f4285879b1762098412d825d1b8509868758f268493092415782bd1f8d092679a82b71e15091e11e8bad0822079e11e8abf0c8e2c52003c23d091e079c47a8081041e178430f8619000e0bc412485f510f6091c125826107230aac7bb426185563dc41278f4484973edc1c88fc6848f0984123824b056e3fba130c2b71ec609847ab45f58bea0a7a124c24902460a7c44782f90bf209841238f630d6a3d922fcc403049e3d3c1608e2088073f1c1608e488723093c7a742f180260e440f3823d11ea02041078619000e092430f81f7091e12642c390a70f9e435c4a9847505e21714091852b053e0f6413d83111fba519c07742f1847a079c47a8081041e12643e7861912a6187c178439183ce08f447a8081041e186400382490c3e178424784531592254c14f812305e30c44438400783ce08f447a8081041e177c1788007165a2a0a178c1e7047a23d4040820f091e177c2278239047f161c03b41e7891e08f41c88891280e0294a1a85e10bd2079c32c823f05e208d4223823083cf029411e858d00ee100c11f81e709470d740cf440385e208da1c8c683091e12643be83910892113c201809b044d100e2478391089e112424c877d23de495a1c8c4990f021df43bc84a3091e17e4113808106fa2f3c7568013091e08f48f2909d217a197c11f8391080517e624c877d091e0d2c1ac837123de511a2fbc41715d917d644094348be71ed45b643db87b60dc41a58359206217cc449937a8be70dc41a5835920620f6c3ea937a87c30f6424743db8696026c1ac837107b601145e483e10bea1b7c2dc85f28beb0d2c04d859b208617ce80b841113150f6e1a5837106b204e41ed81668b770af41608e108a872f24935940687b70f6c9888013069600641b88359027206043fb802687b7004c1a5801906e20d6409c8181004e026c818876907b616ec2a180130aca16b484e80af179116ee1b8834b06b240c45ab85bb26f50f6e009801907b6214c0c089708b770d2c04d837106b240c42dd91ef208517be5a593ed16f9087e47c821f179517962c6874a85d3347c8848cee8393483446f81c92079019e092812109e241bc09281211e3e33dc78e858300ce0ba435c8f2280cf019c27a450b94f6142c1268be08a17370c1218f2689ab004c7d9867f0bea19a4346436b891a0daa250c2df0d062f2224ecf01057638ea1b5c36b08730a8c1548e1e86a70d4c70f82c11e810d4e15e835286d712341abce3d05763c0a1a9c2bb1d090d4617f895f03b2262a180cf31057639da17fc67b170d0b4e0c98dfe832b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c06180e90d221edc3ef8dde81d31a4481140c395ae294c06140cb802a0c6c1f3809501162c8418e8309000e262c34180cb28c61f5c0938ad30d2240a46f187b3141201bc58b40cb87ce197c0f387b920361a44061cad115aa2b5a04ac015063a2b02045cb21002a0c740328165000e47cc6e887d50fae16bc4c58ac1143a2c7c58e83c30735020e55c8413158901de322810c802b01940b2801500ee105c04584990faa07a4003808317ce319c65e83ad12ce0cb41ff85b48107022c24c87d503d2123c00380cb0106291c0ec8b3f065a0ffc5e1408b891e12643ea80070129020e24784990faa001c04184550892022a041c573062212643ea87af03d2001c10b8be3065a037404183e712c60f0c7dc4077802a123c20d84990faa1ebc0f4806502ca001c03b80e90186288c5628b27165615d432283c3118e2e442258449088e04f2074d387192203a40968623041e4b140069435053d04b6119940681d349348ef94351121030e003806502ca07a424c87d5091e106c00a80770f5e03a406181432496215456183110cf604b4025820f0bbe187c30c824b046e4d8411c412d89321f5403280070a8a01141cb40c386fe0ca406140e9944a2b1c59483110dca0f0c7dd40c38836030c50787131441030e20d867b02962b0c2008aff0896111c0bc83ab15e501de0b58709035a14ec2d886eb0cf623845618ae714420edc0a64015891e106c24c87d503d201940b28007002a05ac3848077035a14ec2d886eb0cf6238458e40778f5e104420b815f14ca310c622844b088e0e9c4364015891e12643ea8007002a01dc04ac40f088e105c045c08307fe0cca041c3ff14f101de00a84990faa07a4247800700ee105c65e8c6715420ebc4b6832d01ba025422a8c7f12ca0c2c143808a80ef01940b280150b66123c20d84990faa1ebc0f48531000e105c0658573010602540618077089207645a740778ae62a9c03b81d9119a25f2061c0950e2216fc20d800714de295c517844903564f7c53c80e90eb2233446885970aae203427c84b5137a141c54a852b05f9020e0328165000e123c0f484990f5e1f5400a8417019615cc38885bf083614c416283ff237e020c46688d1101a04bc5378a79089628bc9ef89bd0aae030c06684b5152a14ac06a80bf025904be20d8711237e23341ff85730292076403b89f908962d9a065ca9d07fe076463e844b17290056247841b09321f543d781e900ca0594003812f0196051400a8a23144219ec0a54015812a106c2ba91ff02ea2c9c56c8af5089200545c893e082eb106c33d814b15ae112420089c4829716c44dd4145858a001c0328165091e07a424c87af0faa04bc065841b06161a440a2832d01ba05d41f38f7b050e271450b4145891e106c24c87d50f5e07a40328165000e05145118b2715ea15d48ff89b1002a23320a2c691061616fc03281650a62001c2d887530cf61e5c46588cf11a2218444e877725d61b3c372864115e6139c51087150aea21d425a84cb23ea2c52065c34b083628944908b2b123e2ca457b85750b6219ec16586e523fa0ebc0bb8145029640e400a88af0802202c461884116061ddc1c6844b089216543aa8335156e2b6c0e3883d02f6032c3f4412f89321f542478447025e2cac2008b02825f123c9b0806502ca12643ea841b000e04bc5088ad9035e2b5a097c48f088e4d84032816509321f5420d830b0d2205d4097889f159905d69bc92c924763f341608e4c825f1a44185848f088e01940b284990faa106c003812f1ef60a1c50b8b0112562bfa097d361000e0f9c29589db091e106c24c87d5088e01940b2812f1602215457f412f8616019424c87af000e1cfc14380c31d6a4224096408b9f7248ec7b8407782ee0056421880710fa0ebc0cd4007800e0c7400a848f00ee04bc302808b047d04be865800680ef4c9c003831d091e106c8b8814308ae01940f4816500ee252c58e4077a64e00541ff8076802b4c9c09781750026001c04581a902fa16343d891230b260c74a0e9171002a020c8e2820510a6009c1b991df0ed6183c14783ec825f004c9948007011601348b88143063a50740c7858722d2019430290cb0932123c0ba87b122da05943d78015010647140be885306e6009c097851f0a56171413d83ed0ea2090c4c58b1d0a822e0a121c417196a32845c38cb90c86458460a4007a64e001a11fc60108e9001e0038ac1082e2f6a119c38127924e1c43d8890816f3f1c05b8fb680ef105c63c40679aea3b841268ef4800f0c04033858d00ee067c003831b224608f411981a702fa164c06b8081264e1a0a040c1dd0102011406881f985823c84776824d1b09077615e81dd1b8209046cb41dd84b2090c7ab4081802607e4040824d1e4216ec15581dd1de902060098eed05820aac04081dd1dc107e60098d8505820aac0408d7503bb07ec9a940d783ba1362068c081057a356412c8e5c8103352c704824d1c21019e1808007063608f403387af010201349938b2d0b0e2e5ca18939b0d06197c092926903ce06f412286bf1c3502064008081047a41bc03387af0602001c18d820f0bc2187c92d8b2d150623fc06880d703f23fbc1608e5a83f31afc1288dc081af3d5435f8f5681a30344132824d074503461ed81e7049e06f46a64081800e08f4a2486190102083a033c301000e) (ReplayFast.packedGroup 6 0xcd63ea868286232eac3228c31106e1a0a040c42301020c441cb869b0fca42ec92092a306010c4621185b9062248c4920904311290c4604081eb0cfe0c440de833515c10c466a58e111c1a066418886588cff0abc15d8d511c8209640cc865997564c9c51a4081810220dc21181eb0cb219f417082df10124834a26832718622d545fc8c348cfb0c7c1909367002919662dc8659063e1f5443c465985be51341f940818102108c10e85f903b307642fb9367002a0c845cc89a505be48344bb41d9882e07640f28b5d13c2423400a45f994ca105c509421d83d60872040c22703d6020410ec21d15c10206211800706420b742c381a7030205f447a8601033e196404086cc8847108c2fc88f5179219663418227a64e089c19345f9884619645e486830b7220dc2fc8bad0cc337442c190a7064d17e632c8bc90d0620dc2118479018217e433e866085030a0471b467d83d605ac98c8baa8cc34a0455c4659a4624a8c5a88a608bf32f242fc82bb05523bf2327c66f286918e6105820d001e223231ac25b1dda0aac770462f8c5e0aac1518f2a8c5f3bdc15e8f928c5b4cb42f1903083f34de411840d181a207740fc460f83a21e22211c42323c917de2fb8ae88c0f4bfc44494068c0b4c146a545fd8f9645ba0f8c1f1044500963e880248bf715fc303401383f6004a1f8c34b07e1031e07d80c681370d2c04d45f5847a27322f7c29311210ed612783b4873716c41cd444f888e113a0d2c1fb0349125e24b80148ba7011c51d45bf90c600620fec1fd0dba0252031c0ab00c50d3e3db834e8b6b18d452045b3979e4bea227c44f12dd127e0978788819b127c50289c1019a275a2d7c001053a0aac691421d8816105c2088c32807700ec10e459780d2009a2cac373274d0d661b8835902d604e490f458b976e00622c0ceb91f0e3e322bac5751dea0af47c5457585460aac790445b88b641a22abc5570ee637a22abc7710eea379a2a8caab16f205942a88b548a8328a45064225844a3f0a1ded269077a077412882651dc90ef60ee92691af6093c6b9421f843e0ef2298c531056e0af46bb45319b620abc6c24225857a3c220f0c22503c1141e0a483ec89f3102c56944e7997e16b2265cd210b59069631681a4895748ec545442b8df20e021f9cbc109560ffc1f98ae0843f0d2c542821e84a7094c6d742638bde10aa12ec60b04c60974782426384c6182a231c0e908c5056e0ad8026895b19dc04a44ab95be102c612445f8c3251248d2829e86530ca47de829d1f250ca615b8328826306bc098802687b72ed41ed4429835e073a207c87108be1b0c36543f58c7e02521edc3db15f2100458743db881a0fcc58043b78afe1bf4419837f0702195454d43a7a89e0c1a1d1c44720d106b622d81ab08b64df200dc1ad003608fa1c8d093004d0e36000829d054633d21c5c12121690dde15b8e7886af3a0c73c872d1d090d4653b840115390cde51a864514c50cd615d81c7056a33d4059940723ca12643c0877915ba2f4ca27433386660cb619682b5053a353a199c333056a0aa4909433391f60a7471781971bf50cbe72482a91eed0cb66a882a91b350ca61558f7286170c2c1c88fc686170a7415b8fa286030594165c2cb056a0adc17ece711d0614f470242cb97420b0449842b38c22501400a427ba3be188c95f819e838f07dc3ea85b9214e447c03c8823092612642ac855b0aba157c819827b08aa112417682e50c7e0acc3c287890ebe071a159c82303ee187c107812f001a003c3c381b902a6071a13dc5b90faa0c8400a920108ca4d5c9c94261873241e41b988388497111c834943f1b79091e52d840114c9069633880948027004c0d2424580261a7a072c01301c9075e00981d68487004c19740e38026038a11fc013178908e60098804846f004c3f0423380261a32115c0130565086600984ac842f004c2e941e980260fd20f3c01327fd071e00986fe835f004c89941ad802643a20d5c0130e6d06a600992768337004c327417b802608aa0bcc013237505de00992ee82eb004c8b5414d802649f20a4c01310a505160099058827b004c8cd412f80264412096c01320d503a600987228197004c82d40c38026417204ac0130bf9009e0098026811710e41ab401581d2005418d80c307ce022c18e8065000e032c41b80790b721f540928127012a20dc32f8427037a39ea04ac65f012a04b435b81bd1aad04b60de8d5e812b12ac09686b7165e134404a86910d263292096c65f025a06f40cc8e5a825b197c51f83ff037a4a0453a908f25fe477c2fc407780ee0dda065c0cb011603a400a80c30612105c65c8cb51942142465540cb8116032c07480150636030c1f3831d28c60494093841712ca32845ed806f037a356a065c00701962a3a086ca3d150e191c52240e9811647cc3ea80e9082e32e2074c00700ca005418d831d0116030c8f98dd10faa1f5c24687af01d2105c0b2857502921a0c1f38965021a507c65a8c15043231846eb8350821b3b6484481bd1d0103a60038417151d030e295807901ba022c00380c28197105c04540c3882e262204acba30c8a3032045c015063a0c6c590808b012a030c29580dd28c601e432f81e70f72262c341901f091a4014557844315a5030e04a808b1642005418e831b0612001c1f380cb106e01e43ea865f03ce)) (q (ReplayFast.packedGroup 6 0x7743608067049a0aac77646c38d860aac15e8efa8d873e7c1518f308d8335d41558d848d73301474d443b9bba3a9c7f78103038a06644c84427891a0cd43ea87cf0fae10ec17382dd062e0c6c2a58bc9248a41bc54884272416496c0ea8611029a142c32289ff173a2e12213c4270a151ad6086850a8d3f39dc1548f9e8a970c6c05e443b85ce0b7418b831b0c9a41bc2a588f5257e4b045fb91f70bbe02f4957924504964c8c0a1850b08761914a0f443b974a10ea26cc61f09b1142e2858e3705823e8a285c2ab055239e224bcf8905520a8c72d92cd1e3d10e60af84390faa1f3c3418015017a034a21cc43902c6057c0f687a906d615d221cc15f01a6058c395868308f216e41b580150872448443f436b8d06142c863428185020aa41b54439892e057c21c84959dea0aec717443982be125c21c81630d064c9c34f86b70c1e45944a9831709291a7e1548e5a8c1f0aa472f443988723e3a24bc6830b72058c945866f275a14148478015247a4e5485388ab0ab6413224ac7b70e561914307416382c617fc05e8015092e125422b82310d0616e4232920126ad1a5e30d91648bff1f3c0f6c0150179057e0af81ed017a09062ff801483db057c0b1c023280e4794341847923de19bc3ea809510ee184c30d873482bf1cac0f687d50f9e1a0c00a868d062e02f45e482dd05c61a5c34f86b50d7219141dc83c304820674043899902c6059488986e502bd1ae620b8ac08d6b02f458f8bdb12fe090670d82411c4d1a7e341867b0d5e1acc65c819d05e21a3c32f85c5266a32aa34bc0bd0d06108c4c5867b12fe2f6c71482411c391a360f687cf002a1f54246802b0d0602f45e481fb09c217dc1f384230c7b259420b89c68bef19d429384b90c6e1452270c98b0cf628040ed81e505fe079c4af415f9e7e0aec741414d85fe19ec8e7895e805707b40af872b117e1f3c00a832104ee1f5434180bd179219d481b8295001a0e8455985c709c205349888829209a15a42b0886f277215149ae8371005505368a0917f029a14721d0c52f0bed057e0f687cf002a0c843ea8683091a1cac0af80bd179206743218731135609b41d09289206e19cc03185b70b8a4e1c17886b9204d018e05586750392018c54443a18e561d5c5ff83a11cd20714501841717010e860de80ff135909b666f82bb19f5057e0f687cf002a1f54341815f247a19320afc1ed0f9e005419087d50d061234395863d0cea51fc14992c90522074c2f8819d0c8619fc9c3868d07e2057c92b8b2d030609b41d085630ace00bc28e85c50bef27dc178415f82be17da346d24d06e20e044ee467f8a6616dc017463d83da09be3e780150faa1a0c32641ed8e5607b48f9801506360c7424993670cbe09bc341850b8cfe1192137c26f259218f2228cdef054637aa1b5c2a31c310856341866d06d507b610a80bd0d0616e423c872b0926448485388ab0cfe21fc2ad81ed0a3a50841b5c4510c361a020f6c5b905d64a2c1b587330a16386415181ec8cff1a0c8b282ed0c3650144a9463d873a1ccc6054215842a02f45498bc88c1f18f44e942158e560c8432680bd04de0d4c13b860f0cfe085430090e50b2616741239367247a1e92123c5530f72076c5b742158c1e0c8405e826f04ee0d4c346860f0e5624749b3940f05260a4410a924d0bc217c480b88b106f644dc123468d8e561a1654f855303ca1ee2307c5b90c1d19fe32680bd06a61cbc137872b228a124c33f90a113161a144af82150332155c4bf8d5c8d0b262c3008be505fd19fe05e83530ab219842e186c505e1198633a8937005d193605e8bc88b7735641268e2688ff03fc0858d68879b0f3473e8e5b0e5e39fa1e6cbaf0e5a1e521e2c23305820aa49a743698bda0cbe1b482b505520cbc3998f7086d30da4720829d1c5d0da60f6873306230a7472442158e12085445b426f86a6067439980d38b76034a119c2331c5e0aac72e423383da0aac73c87331d0907b671b87331c79023671782a31c21014621c8e3c805f19d4a008dcd052100ae3418087011a042418e847704de09cc13b823d0056463c913802f057606f46c2810b134900be23b8d591c3639747138e8303324d1440a884b078a0f341c4872f1cd212341a9402b810e08f42638653244e00ac6ac8e1b1cba389c017819900aa01d43f887f51026212c1b483c51d060e1c0288e5680570aec0de8f211b0a3bb40cc810b00561fcc0f6408d810e09cc328864d011a0422113c1eb15c104260f58c2a811b021c00c87d7062e1a0c1a98bc9011a042410ecae90f662baa084c417187d02363eb9367247608ca043c0810f5a0c44043821f011a042494f81270fae0c8425084928213518c10e408d8622021c10f80810f5a4eac32f93b12042160c002847f0ba2489c5e482f1206e07ac04687cf002a2b8c20b8bff02122782046c327186230bc04688f91ff1087e41b86610cbd021e18880810f5a021c41b82270cc22eb404c812700f2087c78f82bb1cb519862dc8660810f0c4404087ad0d062f240ce8087064e0c7c09382e305e2196635c86c108473cf415d8e80810f02043d68bc90622021c3eb88fd0926076616f8320810f02043d68bc9062200645d681d9011a021c190823f0d9a191419bcc43082e2b9a0ecc1d9066d0c4604087ad23ca501c33781eb000a497418883978932) (ReplayFast.packedGroup 6 0xc84039827104e60a249388665050a07fc18487af010e1a24944926b0ce200343ea87cf0fae18dc1f386a712a6147c2e385c50bee084c198879d03161b4444c882f058606f423f89ae83171c344d586430315056673c87311d05031e7f78dc11cba3d5c7f38ff70c86042c16a846c810f02d4246805b0cca49c4144832100e609c43e787d702b2021c6e08e5d018e3f9a0accf5b1b2e389c063c10b0879021e14480c7037a27fc04385f715a626bc5788b2116260e2420440c79d0239a416a8389087a2b2c0ed8b42816b12340fb87d509c101ce0fb81d30656234c0d980730105021e07a8739018e11fc6fa4083a07a234c0d7407384061b8202dc05b0a3e0c6c2468073010e020c049c7d51402148c655408781da47c40ea85a92275020e3b7807300b6147c2138317063612343d787cf0fae408433d81650b16079c04180b517b226844c9948113a1020e039848d0fae016c28f902102ca16c499980ed0cf61f3c18b87af0a462f5420b81dc80e7016c28f87af0faa1f3c3eb80730106024c043902102ca2d4c1048b8902b22e12104d02116a605940ed81dd963a2c840acc6450ae61b949aa408781061f5404340938cf6021e5c381df03b62e0a041c7d50636020c33d8a00810701cc3eb87cf0faa016c28f8427063612343d780b5140e270c0418087075a0ee44cd89e701262782041c7d70faa0c6c3d7848d084e016c28f87cf016a281c505902113fa15cc322864913da10e4341808304963f9c22089e6816b40844fe80b502b20e6c20b89b6816b02d40acc417136502d681089fd0b6219142b986e5075a0ee41e1935513c626744f4809384c210e2039c3170fae2f6402d851f20421f3c3ea833508720a6c5ed816517ba02d41cd406785c248344bd405b866a0c5c03381f7038e01cc041805b04f6006c01f820f0c32152c049805b00ce01cc041854b062e09ec01f820f0c3207dc00d8427091a09840e3831b05c60b840ac818b0582077412786af1c5107763578e5e83170b0472d8e251cce39f46f983890eea07145b34159831605648028fef1ec63a9c0de8389038a2aa20acc1bd03ba093c7f381591d4107767ad8e9702b303fc0e2899e8127109c0ac818b0a160aa4049418b9cf239741278e2682b30c6c33d8b1f12c20bfa04ccd2f049e340a049cf49049e3e2a043c3c32391016e18b8067038e0c6c02d867b12be2c7c0f28a0080b70c6c18b842700ce01cc041848d00b602f4043405b862e0c6ca17805a810f021c0de80930552042c23f8b991b4d024e4c7913706e60e644d383ab04ad021e2dd8e5c80bf10ec802405b80ce01cc041831720de109c18d848d00824afc96080990126016c02c805f0bbe17842f186230a9213a43e787d717ee149c0b2924b0d4a0364183856d052e092c3944083862e4a8c91f924111ea071c83787d717ee021c2088165082614ea039c31700ce071c03992a303ba10440414073816a0c5c0e3906f03ee109c18d848d00e61f3c3eb8bf717b20564308823f001a0104023818b07320dfc8949387052e2d449228a49047228da0c5c1f7062e0c6c0398611047e011c020800d091a0cac8378bf702ca109c0e380b50f9e1f5c5ec815906ea062c1058209069217c414b8b51248a292411cc4351471082688c948305de2e642c08b510c1e1cf4524415983ee050c025837304720e64313868b0f1a095c3a781df0cf6273a039c7d7062e2f6413d803f041e178c2ef831b03ee109c2468261059e41bc49e801b016a071c3e785870e5205641b9819f268201cc456833d004e02f414d828b030339741548f8a82b30dfc12b81430cf6185c3c640b5862e02d40ac88f4816b02d412d8317038e109c3e787d717b20e0c83783af148e29245fb867b14da052c1c483851ea1056605a825b07060c5c0e3906f03ee0c6c24687af04f6006c49e803f06fe20d40a181590bbe178c30c81650f9e1f5c2c38bd90e521e340c086170cf64e120c0c27b03ee0f941458027053606040508458816b096c1c18317038e07dc213831b091a18e404e8373016a067c886803f257e4b042f285e317b201cc19e91950302009c145829b017a49141c48f630e623daa039c073127102d618b81f70636123405a8047041102d612d8383062e02740e3906f06361f5c5fb8bd914da0ebc4c98a47141e19ec37280b51d05096e18b81c7084e0c6c246825b04170c5c18d84eb031623d4105820d001e178c1a3845d0c21062e213848d062e07dc18d82610676062c104c2390c21062e0fb83170636082430892751bb2062c1778b990b5216ac39384ac89d7071c0fb863917760dcc33d82cf0c4e28dc3fe823e859f272400d84ea84b707dc1cc89c9177619ec12d82cf009608e4275cb3103b62aea167c2cf06fe2ea212dd3af0c4609ec48a8d71146d077647a87ad146a2cf45d9415f8aca158429c859680cf0c5c3eb806708722f62033c31b00ce02f41784067884e0c6c18b80670fae07741de82e302be23ac0ce41dda75602f4068415f8c820ef40af88eb01a5057e127825b1dda1abc7774067884e0c5c2468bc90aea1b0c31787d50fae13ac0af806728ee4eac0ee91f7073a0714322824f04b62e5433d8eec82bf1f5c2ba831702bd13ae3eb8575084e0c5c18d84eb02bf057c5ec44eb8aea019c04c84eb073a093c31a41dd9d360af435c40678aea))) (q (q (ReplayFast.packedGroup 6 0x3ec14d823d011e0464661929719cd0a6e2b0855909de4b04276428b84721f74130c29d000108e629981650ab2158413084f30c320a6c11c85590ac20984279861905150a6e671828b849641fc154800084c3092c515824f05d2098415a8ce284c30ba415a8238837f337c0df8cf084b71dd4671424b849e036412582c119c5093e2998164849703641608239999214f466b41df8a6608e412581df049e01048ee91d10601095e0e7823e849f15642b084f30c32077c12582390a6e14cc84c82090caa000438592710601092e2b08559246a5124279423f8a5a078211cc5610ab208e42798619234908e62b0855904ea010e02184ec84370824000420b8ac615941cf8ce319aa33446698ccd19b60e1c398831313c90826154829d19a1079e139874c83bf012ca04408d811a0aa424a41d58546332a0bdc1d51dee0aec0bd40c5855203120eec45105763a320eac2a902f5074e15a88e481c7038c5b241c991ca0a74719418f862238da0c5c0e31c8505ee71882a31c2505664bf8b1e827f33441578cca821b0b8c2ec40f585763c22028c68300a20cd424c928b042a19bc28280792142170c00a88ab0ab2156c3b3851c80bf0abc70a405181ea1a0c23c8159106e16e419a912121ca21fc24c836b002a017c21c8281110a27fc02886b7030e459401b861b062e0acc08681e50be9017e341833501ea12641b58015115611e441b85b9224221fc2e6855b0ab24514872815923de4e8430f81c7145602548b2812f04ce0c5c0a9942121020dbc9ac80a90e160dd48ef817b031604fc73f8e2b1c7a3a1c168805e831704fc0c586b71cb64a040ca843e8317397c7148e59032a0e1c535413f85520a944cc4137827e04dc1bf4187893a0aa40c34159872e056400280f50d02187c140802b0d0650a441b8015115610e44ff84e500a200dc35b849d030f0a8c70e41598d0616e40ac4167821626320acc3970056124c334866b042a1a0ca1485cd002a1e0c455855b0396147208acb25144903d605e82410d0651e403c40f38f464a52071c2b5053a38c2069c2651055031e05d81530d0102ee3c086828057021c05e83350055024e20b8bcc80bf017c32189d7110a079452a408389de09dc276405b810a09fa01bc95322c900be79582bb1cd100ae01d803701062f24069805b091a1f543e787d70b8a018c346802b0e1a03d42fb802e80572ffc346802b20960332031c67503a6234c6c081c8805f020c2e287d700762f2402d8321091a09b40178093206e19cc45f80628127016c01d80830b8a2f24136802f006e12343ea87d701a64834015c02b13fe1c347348df50846071416c8b4c806f00ec5e481fb01a6016c190823d091a11dc944926b0faa1f3c3eb83e705ea20a42fb827f033a00ac56784e113fe063c70d8e271cd237d41b08057006d020e01d8bc90106016c3e78636810700ec178805b179219d424680830a3202ec33d80928177016c01d8bc90cea1234041851908461f543e7863c810719d40fd941501565034041903d001615a428a80f2816b134c2678e6e813b13449fd803128e501ce6ee82ab1b49017e4ea8a4f03be2d2201bc389006e0ed201dc335016a099c1388273063a08f4039848d00be2d448ef804b00760aac16085dd013a02f4717409d88ee06646d48da51a9e36241b2873122b20e241e38d63108e106410d403b8176027401d81991bc902ee7f381991b9500ee23b809d033200ec6d382cd1b2d02767ab8f8b1b823fbc1548e5d22b20454750403b83320d946ee8d970e620e24314803a80bf02d4138831d00e612340b3819f00be02ec04e81d50952031a04ec05f016a09c40b3819f063a01cc04e40bb80be02d41388167033e0c7403980bb013b0274063c48d0faa266405e83e512be3e0470281bb142d02ee05a820300be09c40b3819f04ce09cc18e807303ee12341bf80bd133202ec90e9043225a257c0aa82fd02c902ee05e805b091a02ec195814501c60d242be81dc81771f5c05d405f816a09c40b3819f04ce09cc18e807303ee12341cc805f04060e8c19c8375091a41e445a805b017a02ec234814501c6079a05dc999017a062c72e87d502b20d4202fc0b504ce123483c827102ce067c139831d00e6016c10488b503aa017c00e800f0656061c05d8213117249144a98a2d031626640634209a17602d4133848d073201cc31186dd0bb648743ea92f680bf42ec05a8267091a41e41cc827102ce067c139831d047a01cc02d854d03aa1a541a385e3234a084c9229359031626640b28df500be3a0c6ac8bfd1c4e0456081811483ab487482180bd1332257c72e85f906ca3a0a0b3c0b504ce09c4246804b03aa0e6483c8373027245ec0b341d580e612340ea83e506e618b20ffc5e3265907563e7848d00b602d4133804b23be09c4139831d03ee0754195814501c645640f3c3e703bb12343ea87d703ce26644af8351018f056406341d5891a01cc02d80b528ae0c740ea91d7087a1f5421881db05fe3e045b841d5891a01cc05a831d017a49120d7c373274502d602d8321010f1f3c00a407380b601cc18e867d25b901ce02d832104e20a249388665050a07fc246830900e60e6483c917b010e02d40d7913713320b0c702882d03761f3c4188a11131e283416d8a24835f012c1b9907283171f540a6408788ba074a039c48d00b6) (ReplayFast.packedGroup 6 0x2848c581ad02be16dc333859d0b3e0a241f6816f176a080458340a1835a057c9f8859d0bfa16dc2c287cb0b6a436c0b780d72316501c44880a1014a3abc85a902f25ce241c17c85ef20c245442ea930d047603bc30a82790ddd03be6c5827d03de03bc0ef8bb283df07bc4e58abc83df07ac3e08eb283bf3acc1ad86bf1d860db478541bf897618fa0d6d3f10b3a0fbc2fe413f827e0ad415d8cf482df1f2c38c8585106e129c3e588510042161412284ab01ae036605e829e81af03641588241106e035ca3083da81af16143e58837098a03640b780d711224fc42ce90db05f217f206bc7cb02de462c010862303d206b417c80d6835b462c31187cb02de161441b84c501b2008414f81ad0dea1b9c06b41ad8fc6462a0b7c16f0f96151a0b7c83b0b0a1f2c41b84c501b2462c010871902de1e7c872846b0b3e4ff42be84450e9a292c0d288910cce030a0b7cb61171903663e5858501b220dc262415f8b72175a06cc7cb28a61f2c38c8585024a14b429593f10b3a17f43d3857d088a1d3452581a5086e2f2206bd47b0bf9028633886691121008600c81fb03ee1f2c2c28579004213144484021803215e40fd81f70f96161405085d1098a0082050c0190af216143e581fb03ee004400f84c50171026620089a880f71f243ad85b900a21e22034c4930056123a02bc0570f1e01a441b88f680d3015c3dd87b713e1015e5cd80510f5e015c8a58a270b724bfc3db83ff13d5015e3d78057134a16e497f83f91351015e3d787b7106e277c2dc92ff0765013603d80268077093c01d804d00ae187c01485a10ac204942e991651e2d015e2cc85590b9501362cc804d0076187c29980290fd615642e6907f0d0600043be82a919ae0264664404d8076012c51585330a7201340b4403b8a6614e401d8057007614cc01487eb01420dd4125806903ee011c15580010cca029406b891502be045c14440d7814a199402381f70bc240dc1c5815e814301a401d85a30a6e14e42b1856503de0d140508047035a46942f082ab236a0002050c53300521fac2cc824b0b4600ec33387890c4614dc3e8870a813314f46714069807614cc01487eb0a6e34bc03480d90c46199c1ba870b0fc633c42d185990f120d8c3e981bf044d01a6299853900af012c1b9816e807701a46948d2f0076158c2b282c3000219941cf8d03070e015c0df8af080af199468180991a5e0e1c0fa853300521fac69a849b23be077c30686d701420f3c8ed883f0fce20841e480570cc640dc67440998a6e18ac3148d3f1a6e18640d240579a06015c01485630ab2088c11082d7047a026469f80d70cba34da050c6d7070e48f4a3f8d3f19d218ac16b8057044607c440e866317d20a4c8ed82df07a234ca034c03b047208242b18565073e166401d85a300d2028412b91df070e1e2c160825b18c1082601d826104e2082431192be84c300ec9a385630aca0e7c2d285a30b42166403480a104ae0e1c53582c11992065c273425785823352050c2c119a501a61608ccc807700ec02381f70b4a168c29c85610aca0fb412b8665014a17840138915096601a201dc261000209ac8ef82ab0ac6156497c874b0b4616643c58261000214cc69480a11a820f5463e840d0ee225d401d8d4284d7098400092f90a6600a43f5826b268e0aac69a8d2f19e234a469b8cc709a2065c1ea8a7284d74ed41bf923484c3011c0fb8665014a4bc4a3f85e1122a057a12bc5a50b460fb41f482df2369082629980290fd6092a0efcce305823502077d3dd172627ca014c2a1005100e66718cd319b600e4666404395fa322a01cc3870e623192014c1df00720dcc1bc85610ab2010c11784f3145603bc16081df00720de41b98043045e00a4104823985861994000422f8c3216ca104c1df007234bc1b98d291a060e1c2b18565073e0de42b0855909e61d2c0508d3704e202645dc40ef83be00e41bc85a30b321e2c021802906e6158c2b28cd319aa337c16180010cca0e7c666838701dd010e014803900861364047c11919be0adc66840438ac615640ef803906f2010c3a5856109e600a4104800106e60814047826904160464130805c82330ad41608d22808700e402585330a72159430c820f28a205a2014c039009607dc2b0855900520a2c2d78289014a0a6c08c812302be13cc13592c6805300e42b0855909b200a41398a2b09e500a62b085590052010c2794029807213640ef837303ee16942d185610ac615942ac92c1205a00a413584ef24e2174c00083ed06060a7468d8d251a02519c67383d505ae2fc201cc1df0b4a168c2b085630aca156401c862306ea08e415984f320aa08bc3ee92f9258a00041f685af1a3a346c135865500a20d9c1ea839f14ee0ea4538422f847208bc6688209058200049388d22845f16942b282b320aa15642b084ef09e6158c139822f064e11cc12b42c385560aa466f422f805608ba159c1df00720dd411c82b31456346c31181f70b4a15842b18565257e4b041348d01073e519c8b28d250c7e0174061800104120f54168895d06062fc2159c2390072188c48a8d230b5e0b043ee8cd084c3459431f4239856a09843ee9271056e337a01cc2b3007208e43ee8001053a349a159c239051715842ac92f909e6048405e403984721f74263828b19de347c48b803910be1fe42d780bd259a)) (q (ReplayFast.packedGroup 6 0x7e675d829d1d8906be20b840115f5026620b89a3089202620c7c02b00a217fc14f40c5818a063a0c5c1f90056123c223818b06e607fc0d7418b82ca07e40aa87d716fe014401580bd0595038e071818a84a30d2400e939483f300ac0fc825123ca501c337877d20ad09460158251091e4ba413742518056123c0158891014a07e436e83d9053205b448392c9060a1ffc1a441f980a200ac44883e100562244a0381f925e217c495a8342849f01048e840658c060192125c5610a6e0fd2122cdbf23c635ea120c2dd07ed05869508b32800f1f3c003415b82c2056a11cc1b1004d00b601680311c0108de15a82b71d0908d626e85550b96173c0f085850f5e070c58d401383661184413801307d508ce069825c84631b1c35e82af1e790896352840e80cb134431480650c9503a630d877d03d203a4a3742238b1a1c6a104c22108160822110c837040d08264fa8c8c840f2e3c32b8b8f040e1eec5944207971e2c32100d4790b9d07d6422870b0d0247520f8c1f703f622420f7d3cf0b59077e7358e670d5e39a20e9c9410816262a0e6c225056e0abc79840f581ea391a0e4c66901d10396072936f004d06b60da87b127b606aa0cac7c726d906460e981c88303010440f417590d62c1a0b7c619041e012c855415f8f1205463b09412829f1b0415e82a31b4d04f66ac82bd1a95042615e8e1c81e71c740a840d982fe073c17590fc81af06c407081ce819b07ec14684628173130c7f5409b9ff60b0473140818aea4b1403b402f805e0b0415e8e1280f73cec77882511b0d01de0c082c1055638ba032c88b10b64fea00fc09104fd001e0288c11000e02f4010801f0e3e01949b38077281e01ea03bc5b9272501969b38c1100ca001c00f8567211a0084118864d20da50543d4923d0a3a2ffc21c80cc80cb4d9c6089405003e157400380bd0e4a1c7c2b3908d0042451424c80690b9a17440aa80f30b360c84139827109e6164c297851d26b251fc1b7816901b1001e00f855d0e4a1c7c846802123e609040038065063a0c6c9b390a10ba2197c0289479024e01dc03d808125ba04f40a78bd88103495c1f8808080f74e1c38282930c462f2203bc241003e15742e894790b9a166c392871f004201a407987a100a247cc18e865f26ce026c18d843925ba19dc1e2862301d1007e010801f0bc201ec08491f304820c7432f805102be10e431181c70172035c33d807682bf007c2ef810904820c6c18e88c1046a01448f980210cbe178403d815f0c462f2409083bd17b1057ea02801f0bbe0424120831b063a01448f980210cbe001c2f0807b211a2f640b787a50d524804295859b0ba2156c28b811b02bd05be120831d00a22f648f9865f000e16742e7812702bf04f40a7c9850fbd04260848c72827b155c03b80728213007c2f0807b00a2193424c845308ae014400f85e100f6453c8468021017a042419086190c460f1410282710952472c0a78b51055a29541438a76821300ec22b85e70bc2177c8468587074a50c42ce87a50d5222cc190850f11d20814103817d0dda085a077cea705563a6205cc0d7055612c47d3872f1f5101ee8a780ef17de0a4a00fc07b003e00440fb81fb0136014405c409b800e01942df407b80f6026a07ec19505a6354a04dc09b093103de926918681af02847af8ff90e5a3fba050c0a120561cc480f40a18e661cbc80e409b81fa15642ad855f0b06161c2bd80a118e6014421c809b01de2f24010845708a6035c2e780bd2112166c9278121263e2d442be8a630e160d6206bc1250a5e4b9c89e83210d3a08ec1c7827e813703bc5e4914f211a00843d285c10b3a1d8c2e78705024a026c92b91ca814303bc06b80a081df453c91e87ab08ae29a206bd2c5063a02f2050c0fd0af6453c01080a10f4a17043b187050322025c1398267046d028601080fd0b0603dc0288109078a24542c3914f014201448468069118203bc22b80d70b21028648a8021063a083c02580a08213245407e85870b0601448a7802123be03645a8831d0d6903f6028914f211a00848a285cd0ba201a4460859d08ae1e9491e88b328f22f24077831d0a5608342be8705012d03be91e805117922454034845711824234010832104e603648ef83c501ae27fc09e80cd1be637e435f8df481b3067c5a8899904660d4206bcbc900420f148439457033e02865a883508043161438c87cb0042035c05080d910a2091441b83210956079c16484d50c9903663e594530e321f2c2c2802101ae02840b7832501de17f40af82c9027a1bcc8c586990d3a04b40fe81e701b2144408480c90fee40bc07e81ad06aa35ec70881751e4d06b67298db71fb605d6085848913dd03f61a683611af23c647078e8f01fa12144f7416f81421f2ca3d87a682bf1f2c06b80a1064a1c642c285d1233a14ba077c7190ec61d940ba874c81b309dc3a640a181ae462c01087cb0e3216140d693f10b3a436c2fe80a10dea1bec09e80ef0e9a1efc06c40efa80e22440528907205e0dea050c5850e321f2c05081ef27e216dc0d6815f0b3a17f42da90db0b3205bc06b80ef053e0be483081cd03be041c54041ef84ea1d320efc1ad02be4fc42ce85fd0b6e1f2c077829f21b60be406b80a102de462c18681df22a2265a0e6c2f90a2602ac0e641df844e0a7c33386ab0fee2122077d3f101ae) (ReplayFast.packedGroup 6 0x7ec28a83b1098210b2005c02100161e1407c81d3012e3eb2005cbc9053e09cc1938585063e1864107845f258200ac22d911b0276003c005803b007e37440c68a5f086d04ee2e2921d05d604aa043c09701033eb41608e3c8057052c09d909906fe186401580871162470430c813b041e00340a5802b086e17a414b909906fe021c45886310b0a020204bc2a905563a12040c619010200ec960839302de49145a8847d14f900ae0a5813b213218640fb8589005600941ed402b8056426c3a48717012d052e09d9099076e41bc180413b8caa09cc09d86190afe17ec1db879082771fac180411d84ba0912050cde72026407c7b680a100c90446132901e81f308245b940d98aba460a064c2bd1e65000e6ee80030d66377a02bc05714150066003801501f2005c8a280190b0a20dc88f8051017a167c06c940706a62f24064811100d2105416f8829224a1ac478a4111800e005400c8837223e167c06c80c9017a01445e49407002e451407c8069202e044416f88d90fee0a52088c371277e0e52064c0bd00a2032206cc01900a220dc2c28017228a03e4996813b08be1052064c017280e0d4c5e4811d043a07940ed841702222d74994817f01b2153a00cc01900a2005c0b187848033005c8a281650032001c00a83370192105c4f083ff184e01a42258bde81932ba4575867b0296106c03440198826104400c80c9264e10e459340c98032005c8a280f902d60d648db80c8803310441fc8017228a03e40038019265a084c10691a5001a003c020814102ca04ec57d821700d20c5c223818b054a0aa407e418b887e28545088a210de228920b1c017228a03e400c87090e1617ac09a4141802e126209dc0f9041a050409d80f9041a084c006936311b21c2436c94350b0a079c248415f8b72057a0a0c00701f20834109800d234a42ec0b2801502c6512418b926b1b2627ec7eb814082c7124432782ca827716e407c801900a21e1409a81f50b0a1c6a09ac5b9093d03e600b80f90d3604ec02586ed093204d491a90f902d504ee003813b01f2188c30f861921761a6c2ef801502ca02f40b1414182ca1e140c586e90281062e05e8165244e0cdc372815906ad058e3c28163187a0f340ac841715c5058e165878502821ba41e2810d13f505062088413164d04ee07c8623151903e6028801701f1047602b89e28223299c53240f9822203e42f08007002a02f4a038bc9206e0474328832105be01a208ed1b90233001c00a85530f72091c0f2858f153d04460038015017a0d4a07cc5df016e0d4c0ce80f79792501c003810d0d6e1afc21140b7800e07b203dc2bb00f5024e1f381870da6102c4e3408f8d3e0b041558e34810f178c2f5865a80b300e46e38fff09a2400a01cc0391b8a134c8004039899e232200bc18f0126021c55a802b091e014401594070126005c95f85e10bbe071c9608087031e50d405780ab1d9600a401c85e1286a02b40578661126e16b422b93a4807300ac00385c5208e089200bc087031e058c144802b091e063c01c82f908921154049816325820144447818b0806005c0d780932582014401587d70faa02dc08840178056024c0b192c100a2123c0c7803905f21124836845708aa477c04787d70faa1b6c20785c50b5a02b40dc9435002e04ec1199195148500e6049816304d24b04015848f031e014401c91df0232113402c925f011e18dc015848f031e0f7c1ee86750e1d01660c7802b091e024c0b192c104d200e402091dd23be04641ee844b06ea19d402881f101ee02ac02c923701f2009c08e81410ad2145207bc09302c64b0402880f704c2062e15b820a81ef00ac247809302c64b041348039008247748ef8119088e063c1ba805104b6223c07b818b1c7e38846fe838703762b2a0c5c2c11e9e3ec40de8387159504660c7867500a200ac964829124765054a00808f015a03dc0c5820b1c9616b40d781bd0231082e15a8e810d7639e20c5c2b7005603dc160802b1bfa06bc0dd85ad02331dfc56c40f781ee1e64160872081ef0b1c3714039831e024c0b1826900824b04015848f00a2096c01c82912476505415380ad01ee301c20780070cfe171423a818b0cc2060c9e340f7831e0a4c2f885e128020a44015848f00a2046410587d7000e19fc23a818b01ed082e3c592650a7e08ea08cc18f052202b4a00923b0056014433a854f0aca1c3c20740398056123c226818f07b20144049816304b609a496080390c6e00ac3eb80870b8a198408c820a807300ac2478447031e0f64028809302c6096c44782692582103c3eb87d50b8a198408c8d3b007108ee9268300816f1cc405b86af1fa5058e015818f00a2501c04980a5010e42d2049c08702c601440158093280e0954141848f04f21124223863325ce08ea12ac16300a200ac0499407031e4b2431d848e84671f54976938682db119c83641638fae063c028802b0126501c298848f10f64ec4124823302c62f6204cc09904aa097a04ccfb704b23c32049c087031e0a240158093020e1f544d784171401024e0c780930cea00ac247805101564a240b6844b281a023c2e2866081271f54015848f031e0bdc137810708920b140498099136909fe15a8d5884eb0adc1608d5084df0a240c7426b8bc24b12130c18f04b7021c1444257856e0aac75a41ff853a369a0c5c0870315)))) (q (q (q (ReplayFast.packedGroup 6 0xb941268e24801307ac83780b51be60a142858a2b1aae014c26c802d1c0648c41a5809f03e639bc24d8803001204cc72a83751cfa125c29e81972502055a05ac11f023639d42788d57016a02da126c24d1cb509f672d824d00d109ee08582a91b4909e641b87790f5e16e409ac0f71ba202dc32181c308f221fc140925d04aa25e4337903704f2446c09a85650a6909e63378293289e220c033822d1a6109be26880b684db479409f8adc83832c2c0e0426b8fa203da132c643016d098e8b28957000906fe0df840b156107260ca94050c361f1c85781c92255030e50e840b018509862c184ec814322440908bc8800f001c0504081800e0202070c00701c104ee003813a84bf001c2f94221800e0882005c007001503e600380f88127001c0494235800e08d20e9c00703a5010e003804282eb001c0ba4207800e081a11fc007047d089e003822684bb001c2a8425b800e150212cc007137d095e00383f284ab001c26e4247800e0f6a122c007167508ee0038b688467001c20f422f800e0fea087c007021d08b6003886482c3001c0b04225800e21a2111c0070da508760038314842f001c25b4147800e051a109c0070839083600389548417001ca4241c3800e070a104c007253d07ae003832683d3001c18f41e7800e0c8a0f0c007190907660038c2a839f001c5ba41c7800e31420e0c00713dd06fe0038b76835f001c50c4191800e29720c6c00708e1060e0038c0282ff001c555417d800e2d1a0b3c00708d5057e003846e82b7362c13e806882b30cfc283414d865a13440c84045808a15120a0c36901ed04d6003912e825b001c432846f065104662cd85a70f110436a0281950f8e186c0f440f7800e2c6a079c40503d5030e0038a7c8173001c58340b7816e02e2012c6f9004902e60038c80816f102c58940978f8e1722034c007031a2b0202bc03d0082501a028d40725e2224200dc00703c100660c1817d0689005e66482bb19d500560de81bb199214d2003c017000e005200bc01700a2006c00c93270b721e2497f875f00ae07440af860711120f2c162831705c250bc06884330c21015e028801b016e2f2200cc05100361934028801b017a501c02b806909420064225817f0a9d006600d80bd00a2501c02b80690942161c1a981fb000e0064190824727b61ec48328223089e025c013847506fa0a3c09640578036014405e8353280e001c00c80b900d2451419086850b0a1c6c07b810d033a09dc32a83a10186053407983d906f6492c4a28bff00ae1ecc20b8b2080af02f402b40f3817a001c00d9415035e2ffc02bc15900ae040c6ac40c38896153c14994150ad2508205cc01b017a501c250806880ef17841eb4065973e02e40ad403183824e5a015c1c11fa1006e02880070032019405e80170062071c14f80870186006c54b806900ee00ac8ef827b16a22664190895f05ca16ec2de401b80ca02f400b80870062001c0e3824700ca02f400b8087053e001c00c8031038e07dc07991f906421ee400d8b8a81e7030c03280bd002e021c14f8007003200c40e381f70642154c00d81af0d59030e03280bd053e00c40348449064101e6160847e80cb00c403481d9028100c605e8141002e45140aa800704ce09c41398209047a014403c80c3050a00c407980650d6e1afc3998ff681e7083473c901b1bba06f40b340c380ee021c285873300c901e60288141000e09cc104801700f218dc1054079828209cc0348007002e4514104805100f20554138803b28b204d40618285247a17642258a4b048e00c2061c0690282005c0fb82090076006403c800728b204d42e6859f00a20814139808702323f5c0f38a4b01e60dd42b580c3039d04d602880170b0a170c3308119010d01e600c820500d2099c13980070412005c0fb85b9214e01e4890855d0abe014409a878511e64bfc0df85db090208b40e7c1cf08e9084611b8e50841b1ac41608e7a80cb1afc35b8de3202201947b4420b810e023c364850a84130c5c0a041ff841207fc6d8420985560adc6cd41f984ae07e20fec2751b6100ae7eb8747045e084401541f584d64bc20f6c1ed05560a747db41c1856e07020f7c0a5071507b67b882b71f15078e7ce82a31e5d077622882a903b907560d9846107d506860d08f9b05463cb20d0c2bd05563be20b0cb41077e0582040c1e101022c445868b09069e2c120ccc0010552075209dc1c303420eec08741118eb61f1c09d846481c30c3c13140a1989e3154629850918b10276810855527e5026e0c282eb0655020620581e115de2c8c2c385550a3e2ab41a781e3135901d650d8a1f0a12289202ac1b308c24464a4191e701c215940f74031813a00c433280808063026c0188bbd058204446f34031833207b41608de72026407c7b680a10062134402a9241275e01d41ba8edd0fde22947f1409d847a09cc1338051013606640f682c11bce404c80f8f6d00aa02720f6ce731d0a39fc6af8e2b0c1213440188055094906660f682c10332357a0f6cde70142065c8ef8edc83733ea41548e7e836b00ec30f8add09ed01360da804c832b16e40ca418f802e1f620c6c40b178d062e30a81fc82df21340aa80d9114d05ae9608163903222420a5c049017d04ee2dc90810d2e065207ac0f5055e0ad470b409787b21084149403f84da0af41608cca8043) (ReplayFast.packedGroup 6 0x1a8c086940520ee08ec52c80e881cb00e40728119816e20dc01840e5807616e430f868102a619b400c803900164e8405b81eb106e03dc2bb801d017a09cc13880eb0c3e45948e88267233219e411e82c50a060c2408c8cd919ba38dc7378d571c4a39ec264862b2522209442b85710e221edc36a81b9112e226c3be85c710e604dc8c0817301ca035c00d411983d609c4139827b038103ae73a82a91f39002e05b801d063201a4323800b08f241f40599243050102cea3c92cd03c5002e00e80dd01660494361800b000503765e4800b0a1500e600c801d0072037c294881b02de02fc04740398032007405e80390a4e496201cc527023900660fd82e305be0b840eb80390b42169c08c906d09fa13ec0b680dd209600742dc90630f1604e417886dd05be03ac0f581350b8e062c52f801b035a006209cc37523b904d6095819c81d702dc18c802100d2122c323819c81bb00e408c82e105c60374825812a81bb0b8c16e82e124e202d406e851b01d6049c18c818e81d70b8417180dd0a3600e408c91ef05be05b483685a703f6075c0f5801b0b8e06b40758019035604e40d1412b816e046e3e8803081bb00e405a92710b72169c2d090630a1a12e405b801d014202c6321913901ed028679782bb1ce900e617082df05ba0b8c0fd85b900721474a3c855b0ace158426084b9016e028493893ad20fe184c029875b0ef21d1407b82070c86250c79d405380a616b2050c03903f60b8417182df03ae02841fe9479005e147425c85670ad216e40f581c90162410c86f822c816302dc41b80f722fe190c0ce40a185c60b8428e84bf007207ec16f81d701c214ac0f5809723be439c00d40978b721e2c821812f040a095a029c149074d007609a80b7003a14940e0403985c60b8428c401d803a04d405b851f0b7200e4290861b033644e4a0280dd01ee081c02940398d0219b48b2851f0a42101c0cd401d826a02dc28f85b9003a02840fb884d012e002c01c81210236245402086230f16440c2d380b1085208d2005d2c72892186432f820f0df2012c00540a1816e2f24050814f099e134c1ce915f0341025e1398271007305f40398183099e0aac7cc401d8b72025c01d801d247a19c41718aa2803b025c09a851f0b7200740a8878b0c4624543ee803905c204aa01cc5b9012e04d400e81510f16188c48a80210cca00ec42680b70a3e07a414a8675052217c404f9139032a2fdc33085ad20a21c2c106803902ee06cc528844316c5025e09a80b70b72025c09080a5146605443c586210042071a04bc51f0b72050c2a1923d05c602b405787610c6e0ae404b4143832204d400e8161004316e40a1401d816e148428f800d003a02bc010819b966a07820c8c1350a3e16e43c5904303a248f418c91390cbe05820a1c1510f121d0c32f88bf0285063e9348068810715642b08082831b1a04002870282df12e4824916506821874130416385c20b8c824411d897207ac08e827104e605bc2af8886826b147c09a40498a46012420581e082c319640ce4119842a04620acc403056a0dda0a5c1fd04ea09fa08ec1eb04e209cc27840f9890606ba070c12704e207aa069ce6d1aaa39d4278826e819b106c070822d117a0582065c2b505763c1a04ccadd01c206340714095812a032c0ac406b83222ce411340498a462c62022c28300d20474069860b04a6360a015d4070056058c29840318c8603da015c891280e02940a5802b280e4c440188045070100c60358891280e0294251402b9122501c052802b06ba4bb2015d407017a01ac0fa8031009203e49868891280e029429680bf03a600ac45d809900d100ae0e680490c2a091c4489407014a4e1c14a80cd21c208c401540cd819a0bec4ad40f9844613c2018c0b709a2092402482471122501c052835d00620f8c1bd40319122185402491410dea1d043a181a50f4a03e40e980311fa101260359407031e02dc02481f509a2092410986f70df222fc0cd865e84272244a0380a50425088ea03852d0179084e1ae8380831f501c88380bc8057097c0c7802a83eb4d0c15b9343055e3cb20f9c73b2015071e0e384d3099a35fc15e8dce838f060c15e86b31e6d060e6ee84cf201905f626984cd1b9e0aac6d040c981924062042c47b038a05f203dc07b18110136042804c82cf187c8b24165a8f21b0a0abc2730cbe1094296858320cd050e18c829480df271c205822280db01b403781c1063201a209ac5b922ad016618981c08093012442680588267084c0b380e28253187434040fb8f5e171434192710ef21f1c3e88134817704a405d40cf84820bcc05dc107038102d6309907e813f13e40c140598fb62242029c1c304a900b63ed80bf01761a0c1c68779206900260c28390800707ac8378009024a048496684f1016e000c01684cf201a0aac7cc8a330d66403a016d06f03d60024090812509e202dc08b92cd202a3a941558f9d259607d416f911b00b2071423d81ce800707ac0048121024a4b3403992cb1466000a004d06f03d6002471b8665005a355c48a8a2b024e48d43118e791cfa1dd473e8e251cde014c70183731caa396c1c384830086071c9c8856e80a7050c0dd853d163e0afc0b2402d801238dc332827d1c49002600487fb03d641bc05a8df3050a142c5158d5700a6027c07d81e9058a01a406781c51cce)) (q (ReplayFast.packedGroup 6 0x2c00e80b7002214bc5fb883722e211940a980f70c86081c0d981c302760972001c5b9000a00ec9d084790c3e04bc00b916514560054005801d003e003c0278203009607ac0f48069004202dc83e86470022000c15481bd08ca20dc6d28fa5040e03dc03681b9038604542e3822b04a90086002801f040607ac0278a2b0a5a00bc278401f800a187c340803b0b72054c9d08479025e005c3369165145619e400a801d041e08f41338273003e160c01992e3146221640ae87c70b2a008406c84f510ba15a427f81b1073e03340af8f9105523992010c00500664b8c1af93a10c3e083c1398267145614b40f380210036039c0c440338b06001430f820f04e64e8451584f1097a14b40f380218032006c04d8238803f083c41b80f704e6099c00a800b003a0c2405b84af0aee2fdc008852f0632047c3218465040e070c36a825511420614300904f0262219c0b484b509ae4a044e380751fe2065c76a401986be041200bc04720c5001600b877d0ef24e8423c8015001600742dc87c70fa200640e081eb03ce02f492c81990b8e14bc00f827706820014046818702a6120c0ba82330c0a0ffc081821703ba075427f801b00c206a200fc1e703d600840ee820b04760b9c0c3817b08f608cc1ff821703aa007c00d402183d6070408180ff0c0a022427180912622151411f838103aa095a00cc0f700420c6403480c10032191429681e2804303dc04982451ba202dc43f864303c5005e00a800b0b72080400b81110125005e00a85b9003a11e4010801703d5008618c90b1003301a405b907d0c8e02cc1404017802a002c00e85b9063202f44079258802b002c2dc8033007e14bc890803f0066002c2978583002e41fc30e93ad0a0251e40fd801505be043401b81eb03820b8416e80190b721de4033802116b205d2010c021097a13cc2b0805300b637dc0818d5a80b7016c119825903b61a3c0df405b81e62dec11f403f802e41fc0fd801505be20dc07b8037006607ac00b866f05c20b7400c800b003a16e430f861d017a14040508643016e06342c184bd010602242e4877900a500de05a8016806700cc01f91388067005418c801d05ba01a401b803f01ee191410f80a103de00ca01fc037002a0c64034801705be0b740fd8125024e20dc08680fb043e081c03d4037a4e2005a017d13902ad005e00b87dd002e005417082df003207ec005801d005e07ac1388273106e043410381c10b7201e40ef847b006e00fc00d858724b602040ed8224807f48340a280398406095a01bc04f02aa05141af801a805f005c00a831900d20b8416f81fb043e20dc08680f7040e19140e1800304aa0b04a34911b028a401410e804b2501005e00a82dd003a005c178802f0632049c0688068805f007400b82f1002a0b8416f81fb038207ac41b80f717fe03fc081813d041206741328021811202440a2823e802f02f4052838b002a0b7400e8319024a01a410f8032802b0064005801d03ce005409292db002e0324232806e802f1f7400ac5b9004206d42dc81d1004200bc33a8d93015a0ae400693790cde4a2c0f38019001614d440b8565263a005c0d3924d002a10ac20580f7125206fc552869319c20aec67e401583a216e4926842b01ee00540bf81c3006304441034017a81203cc9a38017028e01aa017c6751b2602b415c807103cd00860f481e7003a0084093827105e100862dc81d10f16007400c81e7005e477c0f48273004245c42dc81d10f121ebc330806300620b0489b81bd106e096a018c1df01fa11ec41b810e805f0084178811f0cc22ffc031802f010a071423d82d902fe108c0de8108804300ec01f40198b7228cc91e867105c61d8429a803b007e0b8c005844520fd002e00581e70a56002c00c81d10cea16e40109289080d008633a8ab30a2e146434c85610a69006600581e70032049449981170b721ffc42780210076011c01383b120c603543af875b097e1a9a010c019001607a40f38117024a0484010801d0b72078c361803922ca00dc334861b0eb606343c380b70f8a00c201cc125022e2b92010c01d04e61b0c00283410cda146200cc00b03ce07a400e801904e614ac92c40198016079c295800b03ce07a400e925904e2006425c91fa803303ac05880b6802303ac06982a91b45002e00e8011063201a4005852b227203dc3228019004200e432f80ea803314ac06f82e315c9002e008831900d2002c006801d02420494023805b05ba058c00c803280b7002c0238011024a0c64034801d0d8611e401c907d016e191c059403981be14a40b74021803a023c29480b70c8e037200cc1510b7201dc00280210f1500460f5800b001e0044006801d106e03dc00c803905ba0b84032808b24e24e54a41805b0035022e05e81eb03820674138820301e605d46ab81031be5019600e800b106e0034008800f03d603dc00c803905c60b84825815105ba16e413b88bf000a0a5c3c5903f2906006c9ed80651b6500e605e81eb001e0044006803902f2149c3298263011d00e605e81eb007209cc45f8005179100e605e81eb0502080c02580f302ea380c72d836303b10066320817904c9002e00c8039016e002c0f580bd01162f2413988370062142a045c0190072002c05e80b708f2039441b808b10fe046c140408b803200e400580bd01ca20dc9d0808b040e) (ReplayFast.packedGroup 5 0x2a400d807d01e1007600c8015000649c419680010226070200cc1950b720054001829f003202ac0a8878b23be4a240a58001038201640858e4d1bfa083434786910376066c04f80b901da2cda00cc015000207040018106801700040058289001600040e080030b7249c43c4936d02a20034055893b020243bc103400b800600542f6800b009e2fdc025829f0c3e16e434091650ebe1e1c41b8845000a0ccc101858326960cbc8d884f317a208ba005c003002a0a7c0fb85b9127600948908005800a002a00bc207085d005600080bc802305240a98094801f032c02f8e44800b02dc42692710299000600780050002000c0088891008e02fc3ff85af0b7237440889063016e21343b0811b17ee005400b816b0615005e0fc81ff0376064c0cf80f903d900560518891008e07c4926809d0486161c091917b0259003e00880010006003c21740118002001400187dd005603cc0ec8411017100060028001007a048c2dc80bf0fb6028c008861f0b9e172c2ac80c68023000c2dc838d206a1de42e74001800a213c00087dd0cde000c3408613008900060078001220e001400180bf08f2011c45480b7000620dc08d887f24c1003e41b80308003001400185b9001a00041c6802d206a22a43ad82208003001423c80030146029c88380b70b72187c937812f02a60ae4000829d0b9a20dc08d88bf0995001600280030b72003c14f8dd1106e044405b80f7040e070c3218159117e4b0405d888f0156120c14a80db039d003e00280030b72374441b80b701ee190c005c61f24e21a0445f80c48013033c0ad40058006501c41b8111040e09e443b4003803a0054001800f02ca002c00e8015000600140088017001e002405b8019024221340f9400b803a005400180050022005c00480b7001616e415580190c8e190c357806901ee3e8418c85d707cd006605e800e802f3e7415590148023003c02384b3000a002405b8003002a049407081c1106e03dc3218073020603ba007c005000600542858009016e065441b811b040e021a002c0090006005400e8641000a51e45e4827301b900260018015220e07ac00482730c99002688381e703d6000c00a800f00222f240fb827104ce160c00c823f0136005c31290bb009e136c3438ba7028a1c040c4800905da025c2b58228802f07dc90584bd01ae479c01c8026802351e4007d1070006005400e80bd011d001604792f90d85000e0028003289242ec51585b9274211e430f812f2656003c8d891d10302095c01d86810b7214b40a981b30035003e0028003246216e49d084790c3e04bc99590bb1456095c07994490076005c3409165002a))) (q (q (ReplayFast.packedGroup 4 0x9a00cc15324dd003e00780048027004c00a800323ca001412780090b721e1c1b486f901ed004e00a800323ca187c0028041041e002401180128023005400191e50c3e0014020820f0012008c00880138ebe1d743bc877b04320502008c0150006479430f80050082083c134821b001616e48b2926f02a602a40d88303013204cc3e393ca801700240018015000a16e43b0800b0c3e0044009821b09fe1a02009c1b70c3e01041078269004619bc05785ad0ac6059c1254011800a002c12780410ec2000c00a80230c3e083c0268013000a002c127861f0082083c0048003002a008c2dc821b018a246407b8369023602dc03f84790021004e6c980130002006a007c07f0255002e3b080090006005400081c123ca4974337800b01ea1a0430e861b001e4c4426680b702e20122005c7610b72005400191e50cde1a0430d87870252002492e826d000a00043e8811b00aa03dc05b801b0c8a137c81d8068801300540018005258202d48f24005800202f40018005280e479433786810c2616e4004826c800b002c3e38019002a000c938821b0b72187c3408153003a007c0d9800103820c4c196916500161f4400280bb16be149c0e5810b01c638b41e9847b042d007e00c8015000649c410d85b90c3e1a040a9800b00021f4400280bb0a4e) (ReplayFast.packedGroup 3 0x501c311800b040a01a40038003002a0014a0392c102b20024322826a8017001c2dc904304ad00260028003000e015c2dc878926da1e143af876100a2477487780091112005a004c007000a000c02b87850b721e243af876100a2477487792c102b2223c07b8733042208dc5eb4007801e002c3378297015600349bc906d001200540028001000616e400887790f8e1f44a2785630ac214dc09f805d0d42187c1078269005208a417c8035090e094402c9467000d00462dc8001000a002c007866f052e17342c18587159d003e00a800323ca187c0028041041e093c00480c50436008c2dc801100261df400c8137001e)) (q (ReplayFast.packedGroup 1 0xc0038015280e002402b80010382002c107888f001a02443e880f701860f040f280b8801b000c0038015280e0014960811902b1002e0038003002a) (ReplayFast.packedGroup 0 0x18001081a010a001c0b90002105c0214001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27738 : (runProg 6 (evenMask 217) (s27738,get4 s27738 0) p27738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 51] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h38 h56 h78 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7798,(R u1 Z3 1)⟩,⟨Z907,(R (R Z4881 u38 38) u102 102),Z907,Z907⟩,⟨(R u30 (R u22 Z1528 22) 30),Z5541,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u49 Z2524 49),Z6910,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3765,Z178,Z178⟩,⟨(R Z1040 u92 92),Z5018,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u30 Z1636 30),(R (R Z5753 u38 38) u102 102),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),Z7031,(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z356,(R Z4136 u78 78),Z356,Z356⟩,⟨Z1196,(R Z5146 u78 78),Z1196,Z1196⟩,⟨(R Z1939 u102 102),Z6354,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2991,Z7420,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4640 u38 38) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5283,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2272 107),Z6787,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3198,Z7584,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z7846,(R u65 Z30 65)⟩,⟨Z960,(R Z4918 u78 78),Z960,Z960⟩,⟨Z1575,Z5595,Z1575,Z1575⟩,⟨(R u113 Z2556 113),Z6947,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1099 22),Z5056,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5794 u38 38) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2832,(R Z7133 u92 92),Z2832,Z2832⟩⟩,⟨⟨Z391,(R Z4187 u78 78),Z391,Z391⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (R Z5171 u38 38) u78 78) u102 102),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u56 Z2055 56),Z6474,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3041 107),(R Z7449 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4752 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1411 u92 92),Z5330,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z6811,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3250,Z7620,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z4945,Z991,Z991⟩,⟨Z1591,(R (R Z5631 u38 38) u102 102),Z1591,Z1591⟩,⟨Z2628,(R Z6972 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3875,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R (R (R Z5080 u38 38) u78 78) u102 102),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u107 Z1828 107),Z5978,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2852 56),(R Z7228 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z455,Z4410,Z455,Z455⟩,⟨Z1301,Z5207,Z1301,Z1301⟩,⟨Z2178,Z6694,Z2178,Z2178⟩,⟨Z3080,Z7485,Z3080,Z3080⟩⟩,⟨⟨Z724,Z4781,Z724,Z724⟩,⟨Z1432,Z5364,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6844 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u56 Z3279 56),Z7673,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1007,(R (R Z4983 u38 38) u102 102),Z1007,Z1007⟩,⟨Z1612,(R (R Z5685 u38 38) u102 102),Z1612,Z1612⟩,⟨(R Z2680 u120 120),(R Z6999 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z340,Z4048,Z340,Z340⟩,⟨Z1177,(R Z5117 u78 78),Z1177,Z1177⟩,⟨Z1875,Z6090,Z1875,Z1875⟩,⟨Z2942,Z7398,Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R Z4524 u38 38) u102 102),Z500,Z500⟩,⟨(R u30 Z1318 30),Z5248,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2232 107),Z6733,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3141 109),Z7553,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z783 16),Z4836,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1509,Z5405,Z1509,Z1509⟩,⟨(R u113 Z2507 113),Z6877,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7728,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7817,(R u1 Z18 1)⟩,⟨Z929,Z4902,Z929,Z929⟩,⟨(R u30 Z1532 30),Z5550,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u49 Z2528 49),Z6932,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3793,Z183,Z183⟩,⟨Z1068,(R (R Z5029 u38 38) u102 102),Z1068,Z1068⟩,⟨(R u30 (R u16 Z1641 16) 30),(R (R Z5765 u38 38) u102 102),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2787,Z7036,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z362 16),(R Z4146 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1201,(R Z5150 u78 78),Z1201,Z1201⟩,⟨Z2017,(R Z6410 u92 92),Z2017,Z2017⟩,⟨Z2995,Z7428,Z2995,Z2995⟩⟩,⟨⟨(R u107 Z556 107),Z4688,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1365,(R (R Z5291 u38 38) u102 102),Z1365,Z1365⟩,⟨(R u107 Z2276 107),Z6793,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3208 u94 94),(R Z7592 u92 92),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7850,Z35⟩,⟨Z969,Z4924,Z969,Z969⟩,⟨Z1579,Z5608,Z1579,Z1579⟩,⟨(R u49 Z2579 49),Z6956,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5061 u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R Z1756 u38 38),(R (R Z5817 u38 38) u102 102),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2836 u120 120),Z7167,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4248,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,(R Z5191 u78 78),Z1254,Z1254⟩,⟨Z2082,Z6518,Z2082,Z2082⟩,⟨Z3047,Z7463,Z3047,Z3047⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4757 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1420,Z5340,Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z6816,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u111 111),Z7626,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,Z4951,Z995,Z995⟩,⟨Z1600,Z5660,Z1600,Z1600⟩,⟨Z2648,Z6977,Z2648,Z2648⟩⟩,⟨⟨Z310,Z3881,Z310,Z310⟩,⟨Z1155,(R Z5102 u78 78),Z1155,Z1155⟩,⟨Z1841,Z6034,Z1841,Z1841⟩,⟨(R u56 Z2857 56),Z7244,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨Z1306,Z5226,Z1306,Z1306⟩,⟨Z2203,Z6714,Z2203,Z2203⟩,⟨(R Z3101 u92 92),Z7497,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z761,Z4787,Z761,Z761⟩,⟨Z1436,Z5375,Z1436,Z1436⟩,⟨(R u112 (R Z2482 u111 111) 112),Z6858,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,⟨Z3294,Z7679,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨Z1018,Z4991,Z1018,Z1018⟩,⟨Z1617,(R (R Z5709 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2708 113),Z7012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,⟨Z1181,(R Z5125 u78 78),Z1181,Z1181⟩,⟨Z1881,Z6154,Z1881,Z1881⟩,⟨Z2962,Z7405,Z2962,Z2962⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4558 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1322,Z5257,Z1322,Z1322⟩,⟨(R u107 Z2239 107),Z6744,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),Z7561,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z791 16),Z4848,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1515 u94 94),Z5511,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2511 113),Z6883,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7745 u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7827,(R u65 Z22 65)⟩,⟨Z933,(R Z4907 u78 78),Z933,Z933⟩,⟨(R u30 (R u22 Z1536 22) 30),(R (R Z5560 u38 38) u102 102),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u49 Z2532 49),(R Z6936 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3800,Z187,Z187⟩,⟨(R Z1089 u86 86),(R (R Z5035 u38 38) u102 102),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5776,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u56 Z2796 56),(R Z7072 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 (R u22 Z1214 22) 56),(R Z5156 u78 78),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨(R u43 Z3005 43),(R Z7434 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z570 16),Z4734,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1397,Z5300,Z1397,Z1397⟩,⟨(R u45 Z2307 45),Z6798,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3220,Z7606,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z4936,Z980,Z980⟩,⟨Z1583,Z5614,Z1583,Z1583⟩,⟨(R u113 Z2604 113),Z6963,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨(R u22 Z1107 22),(R Z5066 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1781,(R (R Z5826 u38 38) u102 102),Z1781,Z1781⟩,⟨(R u56 Z2842 56),Z7200,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4280,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1276,Z5196,Z1276,Z1276⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6610,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,Z7475,Z3067,Z3067⟩⟩,⟨⟨(R u109 Z659 109),(R Z4761 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1424,Z5349,Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z6825,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3265,Z7639,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨Z999,(R (R Z4971 u38 38) u102 102),Z999,Z999⟩,⟨Z1604,(R (R Z5664 u38 38) u102 102),Z1604,Z1604⟩,⟨Z2669,Z6981,Z2669,Z2669⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨Z1161,(R Z5106 u78 78),Z1161,Z1161⟩,⟨Z1853,Z6054,Z1853,Z1853⟩,⟨(R u56 Z2864 56),(R Z7255 u92 92),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z480,Z4466,Z480,Z480⟩,⟨Z1310,Z5235,Z1310,Z1310⟩,⟨(R u43 Z2213 43),Z6719,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,Z7518,Z3105,Z3105⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4798,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u30 Z1467 30),Z5387,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6866,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨(R u112 Z3302 112),Z7684,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,⟨Z1027,Z5002,Z1027,Z1027⟩,⟨Z1622,Z5715,Z1622,Z1622⟩,⟨(R u113 Z2720 113),Z7018,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,(R (R Z4092 u38 38) u102 102),Z348,Z348⟩,⟨Z1185,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1185,Z1185⟩,⟨Z1886,Z6218,Z1886,Z1886⟩,⟨Z2972,Z7410,Z2972,Z2972⟩⟩,⟨⟨(R Z511 u78 78),Z4584,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1326 30),Z5267,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2244 43),Z6760,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u30 Z3171 30),(R Z7568 u92 92),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4865,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1520 30),Z5521,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2515 113),Z6889,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,(R Z7760 u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7837,(R u65 Z26 65)⟩,⟨Z953,(R Z4911 u78 78),Z953,Z953⟩,⟨(R u30 Z1542 30),Z5569,(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u113 Z2552 113),Z6941,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z192,Z3827,Z192,Z192⟩,⟨Z1094,Z5045,Z1094,Z1094⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5788,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2827,Z7102,Z2827,Z2827⟩⟩,⟨⟨Z383,(R Z4168 u78 78),Z383,Z383⟩,⟨Z1233,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1233,Z1233⟩,⟨(R Z2046 u111 111),Z6446,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3031 107),Z7443,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4743 u38 38) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1407 u92 92),Z5312,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),Z6805,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3236,Z7613,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z4941,Z986,Z986⟩,⟨Z1587,Z5622,Z1587,Z1587⟩,⟨(R u113 Z2614 113),Z6967,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3863,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u22 Z1111 22),(R Z5075 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u107 Z1815 107),(R (R Z5837 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2846 56),(R Z7217 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1283,Z5201,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6677,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3075,Z7481,Z3075,Z3075⟩⟩,⟨⟨(R Z665 u78 78),Z4768,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1428,Z5360,Z1428,Z1428⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6833,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3271,(R Z7649 u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,Z4978,Z1003,Z1003⟩,⟨Z1608,Z5671,Z1608,Z1608⟩,⟨(R Z2676 u120 120),Z6989,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z332,Z4008,Z332,Z332⟩,⟨Z1168,(R Z5113 u78 78),Z1168,Z1168⟩,⟨Z1863,Z6081,Z1863,Z1863⟩,⟨(R u113 Z2921 113),Z7287,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4492,Z488,Z488⟩,⟨(R u30 Z1314 30),Z5241,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2226 107),Z6727,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R Z7530 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z778 16),Z4824,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1503,(R (R Z5394 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2499 49),Z6872,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3312 u120 120),(R Z7695 u92 92),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R Z1036 u92 92),Z5010,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u30 Z1626 30),(R (R Z5730 u38 38) u102 102),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2734,Z7027,Z2734,Z2734⟩⟩,⟨⟨Z352,Z4116,Z352,Z352⟩,⟨Z1189,(R Z5138 u78 78),Z1189,Z1189⟩,⟨Z1890,Z6330,Z1890,Z1890⟩,⟨Z2985,Z7416,Z2985,Z2985⟩⟩,⟨⟨(R u43 Z531 43),Z4620,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1353,Z5274,Z1353,Z1353⟩,⟨(R u43 Z2252 43),Z6782,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3186,Z7574,Z3186,Z3186⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4873,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5530,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u113 Z2519 113),Z6900,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7764 u92 92),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7803,(R u1 Z5 1)⟩,⟨Z923,(R (R Z4882 u38 38) u102 102),Z923,Z923⟩,⟨(R u30 Z1529 30),(R (R Z5543 u38 38) u102 102),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u49 Z2525 49),Z6912,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z3767,Z179,Z179⟩,⟨(R Z1041 u92 92),Z5019,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u30 (R u16 Z1637 16) 30),Z5758,(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u120 120),Z7032,(R (R (R Z2784 u86 86) u102 102) u120 120),(R (R (R Z2784 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4138 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1197,(R Z5147 u78 78),Z1197,Z1197⟩,⟨Z1996,Z6386,Z1996,Z1996⟩,⟨Z2992,Z7422,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4644 u38 38) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,(R (R Z5286 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6788,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3201,Z7586,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7847,(R u65 Z31 65)⟩,⟨Z962,(R Z4919 u78 78),Z962,Z962⟩,⟨Z1576,Z5596,Z1576,Z1576⟩,⟨(R u113 Z2557 113),(R Z6949 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5057 u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1731,(R (R Z5795 u38 38) u102 102),Z1731,Z1731⟩,⟨Z2833,Z7149,Z2833,Z2833⟩⟩,⟨⟨Z392,(R Z4188 u78 78),Z392,Z392⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5176 u78 78),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2059 56),Z6478,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3042 107),(R Z7450 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4754 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,Z5331,Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,Z7623,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨Z1592,Z5650,Z1592,Z1592⟩,⟨(R u56 Z2645 56),Z6974,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u22 Z1118 22),(R Z5085 u78 78),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u107 Z1830 107),Z5982,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2853 56),Z7233,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨Z1302,Z5223,Z1302,Z1302⟩,⟨Z2199,Z6698,Z2199,Z2199⟩,⟨Z3089,Z7487,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z729 16),Z4782,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1433,Z5371,Z1433,Z1433⟩,⟨(R u112 Z2472 112),(R Z6847 u92 92),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u56 Z3282 56),Z7674,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,Z4988,Z1008,Z1008⟩,⟨Z1613,(R (R Z5686 u38 38) u102 102),Z1613,Z1613⟩,⟨Z2681,(R Z7000 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z341,(R Z4052 u78 78),Z341,Z341⟩,⟨Z1178,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1178,Z1178⟩,⟨Z1876,Z6094,Z1876,Z1876⟩,⟨Z2946,Z7399,Z2946,Z2946⟩⟩,⟨⟨Z501,Z4532,Z501,Z501⟩,⟨(R u30 Z1319 30),(R (R Z5250 u38 38) u102 102),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2233 107),Z6735,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),Z7557,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z785 16),Z4837,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1510,Z5415,Z1510,Z1510⟩,⟨(R u113 Z2508 113),Z6878,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7729,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7819,(R u65 Z19 65)⟩,⟨(R Z930 u86 86),Z4903,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R (R Z5551 u38 38) u102 102),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u49 Z2529 49),Z6933,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3794,Z184,Z184⟩,⟨Z1082,(R (R Z5030 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u16 Z1642 16),(R (R Z5766 u38 38) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2790 56),Z7068,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4148 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 (R u22 Z1205 22) 56),(R Z5151 u78 78),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2018,Z6418,Z2018,Z2018⟩,⟨Z2996,Z7429,Z2996,Z2996⟩⟩,⟨⟨(R u107 Z557 107),Z4692,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1371,Z5295,Z1371,Z1371⟩,⟨(R u107 Z2277 107),Z6794,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3209 u94 94),(R Z7593 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,Z7851,(R u1 Z36 1)⟩,⟨Z970,Z4927,Z970,Z970⟩,⟨Z1580,(R (R Z5609 u38 38) u102 102),Z1580,Z1580⟩,⟨(R u49 Z2588 49),Z6958,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5063 u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R Z1778 u102 102),(R (R Z5821 u38 38) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2837 u120 120),Z7191,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4258,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1255,(R Z5192 u78 78),Z1255,Z1255⟩,⟨(R u112 Z2084 112),(R Z6537 u92 92),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3052,Z7464,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z622 45),(R Z4758 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1421,Z5342,Z1421,Z1421⟩,⟨(R u109 Z2327 109),(R Z6819 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3262 u111 111),Z7628,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,Z4967,Z996,Z996⟩,⟨Z1601,Z5661,Z1601,Z1601⟩,⟨Z2652,Z6978,Z2652,Z2652⟩⟩,⟨⟨Z314,Z3882,Z314,Z314⟩,⟨Z1158,(R Z5103 u78 78),Z1158,Z1158⟩,⟨Z1843,Z6042,Z1843,Z1843⟩,⟨(R u56 Z2859 56),Z7246,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z474,Z4428,Z474,Z474⟩,⟨Z1307,Z5228,Z1307,Z1307⟩,⟨Z2204,Z6716,Z2204,Z2204⟩,⟨(R Z3102 u92 92),(R Z7502 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z764,Z4789,Z764,Z764⟩,⟨Z1437,Z5379,Z1437,Z1437⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z6859,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨(R u112 Z3296 112),Z7680,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z141,Z141⟩,⟨Z1019,(R (R Z4994 u38 38) u102 102),Z1019,Z1019⟩,⟨Z1619,Z5710,Z1619,Z1619⟩,⟨(R u113 Z2712 113),Z7013,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z345,Z4080,Z345,Z345⟩,⟨Z1182,(R Z5126 u78 78),Z1182,Z1182⟩,⟨Z1882,Z6174,Z1882,Z1882⟩,⟨Z2965,Z7406,Z2965,Z2965⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4560 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1323,Z5258,Z1323,Z1323⟩,⟨(R u107 Z2240 107),Z6747,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),Z7562,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z794 16),Z4856,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1516 u94 94),Z5518,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2512 113),Z6886,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,(R Z7753 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7829,(R u65 Z23 65)⟩,⟨(R Z934 u86 86),(R Z4908 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R (R Z5563 u38 38) u102 102),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u113 Z2549 113),Z6938,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,⟨(R Z1090 u86 86),Z5036,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5777,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2797 56),Z7077,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2041,Z6434,Z2041,Z2041⟩,⟨(R u43 Z3009 43),Z7440,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z576 16),Z4735,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1398,Z5301,Z1398,Z1398⟩,⟨(R u45 Z2309 45),Z6800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3232,Z7608,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,Z4938,Z983,Z983⟩,⟨Z1584,Z5615,Z1584,Z1584⟩,⟨(R u113 Z2605 113),Z6964,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R u22 Z1108 22),(R Z5070 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1782 u102 102),(R (R Z5827 u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2843 56),Z7201,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1278,Z5197,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6614,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3070,Z7476,Z3070,Z3070⟩⟩,⟨⟨(R u109 Z660 109),(R Z4765 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1425,Z5350,Z1425,Z1425⟩,⟨(R u45 Z2336 45),Z6826,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u56 Z3266 56),(R Z7644 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,Z4973,Z1000,Z1000⟩,⟨Z1605,Z5665,Z1605,Z1605⟩,⟨Z2670,(R Z6982 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z329,Z3976,Z329,Z329⟩,⟨Z1165,(R (R (R Z5107 u38 38) u78 78) u102 102),Z1165,Z1165⟩,⟨Z1856,Z6058,Z1856,Z1856⟩,⟨(R u56 Z2865 56),(R Z7256 u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z483,Z4472,Z483,Z483⟩,⟨Z1311,Z5236,Z1311,Z1311⟩,⟨(R u43 Z2214 43),(R Z6721 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3108 45),(R Z7523 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4814,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u30 Z1468 30),Z5388,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3303,Z7685,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨Z1028,Z5003,Z1028,Z1028⟩,⟨Z1623,Z5716,Z1623,Z1623⟩,⟨(R u113 Z2725 113),Z7021,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z349,Z4096,Z349,Z349⟩,⟨Z1186,(R Z5135 u78 78),Z1186,Z1186⟩,⟨Z1887,Z6298,Z1887,Z1887⟩,⟨Z2975,Z7411,Z2975,Z2975⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨(R u43 Z2245 43),Z6779,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u30 Z3173 30),Z7570,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4866,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5522,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u113 Z2516 113),Z6896,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,(R Z7761 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7843,(R u65 Z27 65)⟩,⟨Z957,(R Z4912 u78 78),Z957,Z957⟩,⟨Z1572,Z5570,Z1572,Z1572⟩,⟨(R u113 Z2553 113),Z6942,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z193,Z3828,Z193,Z193⟩,⟨(R u22 Z1096 22),Z5046,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5789 u38 38) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2828,Z7103,Z2828,Z2828⟩⟩,⟨⟨Z385,(R Z4180 u78 78),Z385,Z385⟩,⟨Z1235,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1235,Z1235⟩,⟨(R Z2047 u111 111),Z6450,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3033 107),(R Z7445 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z589,Z4749,Z589,Z589⟩,⟨(R Z1408 u92 92),Z5327,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),Z6806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3239,Z7614,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z4942,Z988,Z988⟩,⟨Z1588,(R (R Z5625 u38 38) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2616 113),Z6968,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3866,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5076 u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u107 Z1818 107),Z5852,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2847 56),Z7223,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4383,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1284,Z5202,Z1284,Z1284⟩,⟨Z2155,Z6678,Z2155,Z2155⟩,⟨Z3076,Z7482,Z3076,Z3076⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),Z4770,(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨Z1429,Z5361,Z1429,Z1429⟩,⟨(R u109 Z2361 109),(R Z6840 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u56 Z3273 56),(R Z7650 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z4980,Z1004,Z1004⟩,⟨Z1609,(R (R Z5672 u38 38) u102 102),Z1609,Z1609⟩,⟨(R Z2677 u120 120),(R Z6996 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,⟨Z1172,(R Z5114 u78 78),Z1172,Z1172⟩,⟨Z1864,Z6082,Z1864,Z1864⟩,⟨(R u113 Z2924 113),Z7288,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z489,Z4508,Z489,Z489⟩,⟨Z1315,Z5244,Z1315,Z1315⟩,⟨(R u107 Z2228 107),Z6728,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3134 109),Z7542,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z779 16),Z4825,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1504,(R (R Z5395 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2502 49),Z6873,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3317,(R Z7696 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z175,Z3739,Z175,Z175⟩,⟨(R Z1037 u92 92),Z5011,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u30 (R u16 Z1628 16) 30),Z5736,(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨(R u56 (R u22 Z2749 22) 56),Z7028,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,⟨Z1190,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1190,Z1190⟩,⟨(R u109 Z1930 109),Z6334,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2987,Z7417,Z2987,Z2987⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4624 u38 38) u102 102),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5275,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6783 u92 92),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3189,Z7575,Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4876 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1525 30),Z5532,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2520 113),Z6904,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3385,(R Z7765 u92 92),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7808,(R u1 Z8 1)⟩,⟨Z924,Z4886,Z924,Z924⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5544,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u49 Z2526 49),Z6913,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3771,Z181,Z181⟩,⟨Z1042,(R (R Z5021 u38 38) u102 102),Z1042,Z1042⟩,⟨(R u30 Z1638 30),(R (R Z5761 u38 38) u102 102),(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨(R (R Z2785 u86 86) u102 102),Z7033,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z359,(R Z4142 u78 78),Z359,Z359⟩,⟨Z1199,(R Z5148 u78 78),Z1199,Z1199⟩,⟨Z2006,Z6402,Z2006,Z2006⟩,⟨Z2993,(R Z7424 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4646 u38 38) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1361,(R (R Z5289 u38 38) u102 102),Z1361,Z1361⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6789,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R Z3206 u94 94),(R Z7589 u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z7848,(R u65 Z32 65)⟩,⟨Z967,(R Z4920 u78 78),Z967,Z967⟩,⟨Z1577,Z5598,Z1577,Z1577⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1101 22),(R Z5059 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1754 u38 38),Z5801,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2834 u120 120),Z7158,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z395,Z4202,Z395,Z395⟩,⟨(R Z1252 u120 120),(R Z5177 u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2068 56),Z6482,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3044 107),(R Z7451 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4755 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,Z5338,Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z6813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u111 111),Z7624,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z4949,Z993,Z993⟩,⟨Z1593,Z5652,Z1593,Z1593⟩,⟨(R u56 Z2646 56),Z6975,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨Z1148,(R Z5086 u78 78),Z1148,Z1148⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨(R u56 Z2854 56),Z7234,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z463,Z4418,Z463,Z463⟩,⟨Z1304,Z5224,Z1304,Z1304⟩,⟨Z2201,Z6705,Z2201,Z2201⟩,⟨Z3099,Z7489,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z732 16),Z4783,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1434,Z5372,Z1434,Z1434⟩,⟨(R u112 Z2475 112),Z6856,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3291,Z7675,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,Z4989,Z1009,Z1009⟩,⟨Z1614,Z5705,Z1614,Z1614⟩,⟨(R u49 Z2682 49),Z7010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z342,Z4060,Z342,Z342⟩,⟨Z1179,(R Z5121 u78 78),Z1179,Z1179⟩,⟨Z1879,Z6118,Z1879,Z1879⟩,⟨Z2958,(R Z7401 u92 92),Z2958,Z2958⟩⟩,⟨⟨Z505,Z4548,Z505,Z505⟩,⟨(R u30 Z1320 30),Z5255,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2234 107),Z6736,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),Z7558,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z788 16),Z4846,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1513 u94 94),Z5416,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2509 113),Z6879,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,(R Z7741 u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7823,(R u65 Z20 65)⟩,⟨(R Z931 u86 86),(R Z4904 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u30 (R u22 Z1534 22) 30),Z5556,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u49 Z2530 49),Z6934,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3797,Z185,Z185⟩,⟨Z1083,(R (R Z5033 u38 38) u102 102),Z1083,Z1083⟩,⟨Z1660,(R (R Z5767 u38 38) u102 102),Z1660,Z1660⟩,⟨(R u56 Z2791 56),Z7069,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z365,(R Z4152 u78 78),Z365,Z365⟩,⟨(R u56 Z1210 56),(R Z5154 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2023,Z6422,Z2023,Z2023⟩,⟨Z2997,Z7430,Z2997,Z2997⟩⟩,⟨⟨Z559,Z4732,Z559,Z559⟩,⟨Z1383,Z5296,Z1383,Z1383⟩,⟨(R u107 Z2278 107),Z6795,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3210 u94 94),(R Z7595 u92 92),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z7852,(R u1 Z37 1)⟩,⟨Z971,Z4934,Z971,Z971⟩,⟨Z1581,Z5610,Z1581,Z1581⟩,⟨(R u113 Z2602 113),Z6959,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1105 22),(R Z5064 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1779 u102 102),(R (R Z5822 u38 38) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2838 u120 120),(R Z7192 u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4262,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1267,Z5194,Z1267,Z1267⟩,⟨(R u112 Z2093 112),(R Z6549 u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3063,Z7470,Z3063,Z3063⟩⟩,⟨⟨(R u45 Z634 45),(R Z4759 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1422,Z5343,Z1422,Z1422⟩,⟨(R (R u109 Z2328 109) u111 111),Z6823,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3263 u111 111),Z7629,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z4969,Z997,Z997⟩,⟨Z1602,Z5662,Z1602,Z1602⟩,⟨Z2663,Z6979,Z2663,Z2663⟩⟩,⟨⟨Z320,Z3883,Z320,Z320⟩,⟨Z1159,(R Z5104 u78 78),Z1159,Z1159⟩,⟨Z1849,Z6046,Z1849,Z1849⟩,⟨(R u56 Z2861 56),Z7247,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z475,Z4458,Z475,Z475⟩,⟨(R u30 Z1308 30),Z5232,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2205,Z6717,Z2205,Z2205⟩,⟨(R Z3103 u92 92),Z7507,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z767,Z4790,Z767,Z767⟩,⟨Z1439,Z5381,Z1439,Z1439⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z6863,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,⟨Z3297,Z7682,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨Z1021,Z4996,Z1021,Z1021⟩,⟨Z1620,Z5711,Z1620,Z1620⟩,⟨(R u113 Z2713 113),Z7016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z346,Z4084,Z346,Z346⟩,⟨Z1183,(R Z5127 u78 78),Z1183,Z1183⟩,⟨Z1884,Z6182,Z1884,Z1884⟩,⟨Z2968,Z7407,Z2968,Z2968⟩⟩,⟨⟨Z509,Z4563,Z509,Z509⟩,⟨(R u30 Z1324 30),Z5261,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6751,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3153,Z7563,Z3153,Z3153⟩⟩,⟨⟨(R (R u16 Z803 16) u48 48),Z4857,(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨(R Z1517 u94 94),Z5519,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7755 u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7833,(R u65 Z24 65)⟩,⟨Z936,(R Z4909 u78 78),Z936,Z936⟩,⟨(R u30 Z1538 30),(R (R Z5564 u38 38) u102 102),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u113 Z2550 113),Z6939,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3825,Z189,Z189⟩,⟨(R Z1091 u86 86),Z5040,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5786,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2807,Z7078,Z2807,Z2807⟩⟩,⟨⟨Z380,(R Z4164 u78 78),Z380,Z380⟩,⟨(R u56 Z1221 56),(R Z5162 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2043 u111 111),Z6438,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u43 Z3018 43),Z7441,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z577 16),Z4737,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1399,Z5310,Z1399,Z1399⟩,⟨(R u45 Z2311 45),Z6801,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3234,Z7609,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,Z4939,Z984,Z984⟩,⟨Z1585,Z5616,Z1585,Z1585⟩,⟨(R u113 Z2612 113),Z6965,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3861,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5071 u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1784,(R (R Z5835 u38 38) u102 102),Z1784,Z1784⟩,⟨(R u56 Z2844 56),Z7215,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1279,Z5198,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6638,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3073,Z7479,Z3073,Z3073⟩⟩,⟨⟨(R u109 Z663 109),(R Z4766 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1426,(R (R Z5355 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u45 Z2339 45),Z6828,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3268,(R Z7647 u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3609,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z4976,Z1001,Z1001⟩,⟨Z1606,Z5669,Z1606,Z1606⟩,⟨Z2674,Z6987,Z2674,Z2674⟩⟩,⟨⟨Z330,(R Z3980 u78 78),Z330,Z330⟩,⟨Z1166,(R Z5108 u78 78),Z1166,Z1166⟩,⟨Z1858,(R Z6062 u92 92),Z1858,Z1858⟩,⟨(R u56 Z2866 56),Z7284,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z484,Z4476,Z484,Z484⟩,⟨(R u30 Z1312 30),Z5237,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2222 43),Z6725,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3111 45),(R Z7526 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4817,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u30 Z1471 30),(R (R Z5390 u38 38) u102 102),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u49 Z2495 49),Z6870,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u112 Z3306 112),(R Z7693 u92 92),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨Z165,Z3718,Z165,Z165⟩,⟨Z1031,(R (R Z5004 u38 38) u102 102),Z1031,Z1031⟩,⟨Z1624,Z5723,Z1624,Z1624⟩,⟨(R u113 Z2726 113),Z7022,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z350,Z4100,Z350,Z350⟩,⟨Z1187,(R Z5136 u78 78),Z1187,Z1187⟩,⟨Z1888,Z6302,Z1888,Z1888⟩,⟨Z2976,(R Z7413 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4592 u38 38) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1342,(R (R Z5269 u38 38) u102 102),Z1342,Z1342⟩,⟨(R u43 Z2246 43),Z6780,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u30 Z3176 30),Z7571,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4867,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1522 30),(R (R Z5524 u38 38) u102 102),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2517 113),Z6897,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3355,(R Z7762 u92 92),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7844,(R u65 Z28 65)⟩,⟨Z958,(R (R (R Z4913 u38 38) u78 78) u102 102),Z958,Z958⟩,⟨Z1573,Z5584,Z1573,Z1573⟩,⟨(R u113 Z2554 113),Z6943,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨(R u30 (R u22 Z1097 22) 30),Z5054,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5790 u38 38) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2830,Z7114,Z2830,Z2830⟩⟩,⟨⟨Z386,(R Z4184 u78 78),Z386,Z386⟩,⟨Z1244,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1244,Z1244⟩,⟨(R Z2048 u111 111),(R Z6454 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3035 107),(R Z7447 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z593,Z4750,Z593,Z593⟩,⟨(R Z1409 u92 92),Z5328,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6808 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3241,Z7618,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z4943,Z989,Z989⟩,⟨Z1589,(R (R Z5629 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2617 113),Z6970,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3868,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z5078 u78 78),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u107 Z1819 107),Z5872,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2850 56),Z7225,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4386,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1286,Z5205,Z1286,Z1286⟩,⟨Z2175,Z6685,Z2175,Z2175⟩,⟨Z3077,Z7483,Z3077,Z3077⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),Z4772,(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1430,Z5362,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6842 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u56 Z3275 56),Z7663,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z4981,Z1005,Z1005⟩,⟨Z1610,(R (R Z5680 u38 38) u102 102),Z1610,Z1610⟩,⟨Z2678,(R Z6997 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z335,(R (R Z4020 u38 38) u102 102),Z335,Z335⟩,⟨Z1175,(R Z5115 u78 78),Z1175,Z1175⟩,⟨Z1869,Z6083,Z1869,Z1869⟩,⟨(R u113 Z2928 113),Z7289,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4512,Z495,Z495⟩,⟨Z1316,Z5245,Z1316,Z1316⟩,⟨(R u107 Z2229 107),Z6729,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3137 109),Z7543,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z780 16),Z4829,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1506,(R (R Z5396 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2505 49),Z6874,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,Z7708,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z1038,(R (R Z5013 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u16 Z1631 16),Z5750,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7029,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z354,(R Z4124 u78 78),Z354,Z354⟩,⟨Z1194,(R Z5142 u78 78),Z1194,Z1194⟩,⟨(R u109 Z1931 109),Z6338,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2988,Z7418,Z2988,Z2988⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4626 u38 38) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5276,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2270 107),Z6785,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3195,Z7577,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4877 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1526 30),(R (R Z5534 u38 38) u102 102),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2521 113),Z6905,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3388,(R Z7768 u92 92),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z7816,(R u1 Z9 1)⟩,⟨Z925,Z4901,Z925,Z925⟩,⟨(R u30 Z1531 30),Z5549,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u49 Z2527 49),Z6916,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3774,Z182,Z182⟩,⟨(R u22 Z1044 22),Z5026,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u30 (R u16 Z1639 16) 30),(R (R Z5762 u38 38) u102 102),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u120 120),Z7035,(R (R (R Z2786 u86 86) u102 102) u120 120),(R (R (R Z2786 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4144 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1200,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1200,Z1200⟩,⟨Z2009,Z6406,Z2009,Z2009⟩,⟨Z2994,Z7427,Z2994,Z2994⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4648 u38 38) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1362,(R (R Z5290 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6792,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R Z3207 u94 94),(R Z7590 u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,Z7849,(R u65 Z34 65)⟩,⟨Z968,Z4921,Z968,Z968⟩,⟨Z1578,Z5606,Z1578,Z1578⟩,⟨(R u49 Z2576 49),Z6955,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3845,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1102 22),(R Z5060 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1755,Z5814,Z1755,Z1755⟩,⟨(R Z2835 u120 120),Z7163,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z398,(R (R Z4224 u38 38) u102 102),Z398,Z398⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5190 u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u112 Z2080 112),Z6486,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3045 107),(R Z7452 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4756 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,Z5339,Z1417,Z1417⟩,⟨(R u109 Z2325 109),Z6814,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u111 111),Z7625,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,Z4950,Z994,Z994⟩,⟨Z1599,Z5653,Z1599,Z1599⟩,⟨(R u56 Z2647 56),Z6976,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,⟨Z1154,(R Z5087 u78 78),Z1154,Z1154⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u56 Z2856 56),(R Z7238 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z471,Z4420,Z471,Z471⟩,⟨Z1305,Z5225,Z1305,Z1305⟩,⟨Z2202,Z6713,Z2202,Z2202⟩,⟨(R Z3100 u92 92),Z7496,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z750,Z4786,Z750,Z750⟩,⟨Z1435,(R (R Z5374 u38 38) u102 102),Z1435,Z1435⟩,⟨(R u112 Z2478 112),Z6857,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 Z3293 112),Z7678,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z4990,Z1016,Z1016⟩,⟨Z1615,Z5707,Z1615,Z1615⟩,⟨(R u49 Z2694 49),Z7011,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,⟨Z1180,(R Z5124 u78 78),Z1180,Z1180⟩,⟨Z1880,Z6122,Z1880,Z1880⟩,⟨Z2959,Z7403,Z2959,Z2959⟩⟩,⟨⟨(R Z506 u78 78),Z4552,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,Z5256,Z1321,Z1321⟩,⟨(R u107 Z2238 107),Z6742,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3147 109),Z7560,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z789 16),Z4847,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1514 u94 94),Z5417,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2510 113),Z6880,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,(R Z7744 u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7824,(R u65 Z21 65)⟩,⟨(R Z932 u86 86),(R Z4905 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u30 Z1535 30),Z5557,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u49 Z2531 49),Z6935,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3799,Z186,Z186⟩,⟨Z1088,(R (R Z5034 u38 38) u102 102),Z1088,Z1088⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5773,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u56 Z2795 56),Z7071,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4156 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1211 56),(R Z5155 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2028,Z6426,Z2028,Z2028⟩,⟨Z2998,Z7433,Z2998,Z2998⟩⟩,⟨⟨Z565,(R Z4733 u78 78),Z565,Z565⟩,⟨Z1385,Z5297,Z1385,Z1385⟩,⟨(R u45 Z2306 45),(R Z6796 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R Z7596 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,Z4935,Z979,Z979⟩,⟨Z1582,Z5611,Z1582,Z1582⟩,⟨(R u113 Z2603 113),(R Z6961 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R Z1780 u102 102),(R (R Z5825 u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 Z2841 56),Z7198,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4272,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1275,Z5195,Z1275,Z1275⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z6554 u92 92),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3065,Z7474,Z3065,Z3065⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1423,(R (R Z5344 u38 38) u102 102),Z1423,Z1423⟩,⟨Z2329,Z6824,Z2329,Z2329⟩,⟨Z3264,(R Z7633 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3587,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z4970,Z998,Z998⟩,⟨Z1603,Z5663,Z1603,Z1603⟩,⟨Z2664,Z6980,Z2664,Z2664⟩⟩,⟨⟨Z321,Z3884,Z321,Z321⟩,⟨Z1160,(R Z5105 u78 78),Z1160,Z1160⟩,⟨Z1850,Z6050,Z1850,Z1850⟩,⟨(R u56 Z2862 56),(R Z7253 u92 92),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨Z1309,Z5233,Z1309,Z1309⟩,⟨Z2206,Z6718,Z2206,Z2206⟩,⟨(R Z3104 u92 92),Z7508,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4797,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1466,(R (R Z5382 u38 38) u102 102),Z1466,Z1466⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z6865,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,⟨(R u112 Z3300 112),Z7683,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨Z1022,Z5000,Z1022,Z1022⟩,⟨Z1621,Z5714,Z1621,Z1621⟩,⟨(R u113 Z2714 113),Z7017,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4088,Z347,Z347⟩,⟨Z1184,(R Z5128 u78 78),Z1184,Z1184⟩,⟨Z1885,Z6186,Z1885,Z1885⟩,⟨Z2970,Z7408,Z2970,Z2970⟩⟩,⟨⟨(R Z510 u78 78),Z4568,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1325 30),Z5266,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨Z3158,Z7565,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4860 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,Z5520,Z1518,Z1518⟩,⟨(R u113 Z2514 113),Z6888,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,(R Z7759 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7834,(R u65 Z25 65)⟩,⟨Z941,(R Z4910 u78 78),Z941,Z941⟩,⟨(R u30 (R u22 Z1539 22) 30),(R (R Z5565 u38 38) u102 102),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u113 Z2551 113),Z6940,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3826,Z190,Z190⟩,⟨(R Z1093 u86 86),Z5044,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5787,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2813,Z7091,Z2813,Z2813⟩⟩,⟨⟨Z382,(R Z4166 u78 78),Z382,Z382⟩,⟨Z1232,(R Z5163 u78 78),Z1232,Z1232⟩,⟨(R Z2044 u111 111),Z6442,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3028 107),Z7442,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z579,Z4741,Z579,Z579⟩,⟨Z1404,Z5311,Z1404,Z1404⟩,⟨(R u45 Z2312 45),Z6802,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,Z7612,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4940,Z985,Z985⟩,⟨Z1586,(R (R Z5617 u38 38) u102 102),Z1586,Z1586⟩,⟨(R u113 Z2613 113),Z6966,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3862,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5072 u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u43 Z1789 43),(R (R Z5836 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2845 56),Z7216,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4374,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1281,Z5199,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6674,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3074,Z7480,Z3074,Z3074⟩⟩,⟨⟨(R u109 Z664 109),(R Z4767 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1427,Z5357,Z1427,Z1427⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z6829 u92 92),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨(R u56 Z3269 56),(R Z7648 u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1002,Z4977,Z1002,Z1002⟩,⟨Z1607,Z5670,Z1607,Z1607⟩,⟨(R Z2675 u120 120),Z6988,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z331,Z3998,Z331,Z331⟩,⟨Z1167,(R Z5112 u78 78),Z1167,Z1167⟩,⟨Z1862,Z6074,Z1862,Z1862⟩,⟨(R u49 Z2902 49),Z7286,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z485,(R (R Z4484 u38 38) u102 102),Z485,Z485⟩,⟨(R u30 Z1313 30),Z5238,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2225 43),Z6726,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3115 45),(R Z7527 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z776 u111 111),Z4823,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1477,(R (R Z5391 u38 38) u102 102),Z1477,Z1477⟩,⟨(R u49 Z2496 49),Z6871,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u112 Z3309 112),(R Z7694 u92 92),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨Z172,Z3719,Z172,Z172⟩,⟨Z1034,Z5009,Z1034,Z1034⟩,⟨Z1625,(R (R Z5726 u38 38) u102 102),Z1625,Z1625⟩,⟨Z2731,Z7023,Z2731,Z2731⟩⟩,⟨⟨Z351,Z4112,Z351,Z351⟩,⟨Z1188,(R Z5137 u78 78),Z1188,Z1188⟩,⟨Z1889,(R Z6310 u92 92),Z1889,Z1889⟩,⟨Z2979,Z7415,Z2979,Z2979⟩⟩,⟨⟨(R u43 Z522 43),Z4616,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1343,Z5270,Z1343,Z1343⟩,⟨(R u43 Z2250 43),Z6781,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3179,Z7573,Z3179,Z3179⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4868 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1523 30),Z5529,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2518 113),Z6898,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z7763 u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,Z7845,(R u65 Z29 65)⟩,⟨Z959,(R Z4914 u78 78),Z959,Z959⟩,⟨Z1574,Z5586,Z1574,Z1574⟩,⟨(R u113 Z2555 113),Z6945,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1098 22),Z5055,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5793 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2831,Z7117,Z2831,Z2831⟩⟩,⟨⟨Z389,(R Z4185 u78 78),Z389,Z389⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R (R Z5170 u38 38) u78 78) u102 102),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2049,Z6466,Z2049,Z2049⟩,⟨(R u107 Z3037 107),(R Z7448 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4751 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),Z5329,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),Z6810,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3246,Z7619,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R (R Z4944 u38 38) u102 102),Z990,Z990⟩,⟨Z1590,(R (R Z5630 u38 38) u102 102),Z1590,Z1590⟩,⟨Z2626,Z6971,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3874,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u22 Z1114 22),(R Z5079 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z1827 107),Z5954,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2851 56),Z7227,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4392 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,Z5206,Z1287,Z1287⟩,⟨Z2176,Z6690,Z2176,Z2176⟩,⟨Z3078,Z7484,Z3078,Z3078⟩⟩,⟨⟨(R u30 Z688 30),Z4774,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1431,Z5363,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6843 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3277,Z7669,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z4982,Z1006,Z1006⟩,⟨Z1611,(R (R Z5681 u38 38) u102 102),Z1611,Z1611⟩,⟨(R Z2679 u120 120),(R Z6998 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,⟨Z1176,(R Z5116 u78 78),Z1176,Z1176⟩,⟨Z1870,Z6086,Z1870,Z1870⟩,⟨(R u113 Z2937 113),Z7291,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z499,Z4516,Z499,Z499⟩,⟨Z1317,Z5247,Z1317,Z1317⟩,⟨(R u107 Z2230 107),Z6730,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3139 109),Z7552,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z782 16),Z4835,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨(R u113 Z2506 113),Z6875,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z7709,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z177,Z3763,Z177,Z177⟩,⟨(R Z1039 u92 92),Z5015,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u16 Z1633 16),Z5752,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2782 u86 86) u120 120),Z7030,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4128 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1195,(R Z5145 u78 78),Z1195,Z1195⟩,⟨(R u109 Z1936 109),Z6350,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2990,Z7419,Z2990,Z2990⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4628 u38 38) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5282,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2271 107),Z6786,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3196,(R Z7578 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z883,(R (R Z4880 u38 38) u102 102),Z883,Z883⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5540,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨Z2522,(R Z6907 u92 92),Z2522,Z2522⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27738 ok27738)
