import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33705 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17346912865) (lf 6697974670850104) (lf 3589)) (node (lf 89647) (lf 13217510218776) (lf 89647) (lf 89647)) (node (lf 5840188786643076100) (lf 33338486856) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30726757) (lf 6204150064894984) (lf 30726757) (lf 30726757))) (node (node (lf 11286027) (lf 203051) (lf 11286027) (lf 11286027)) (node (lf 32262677166) (lf 62971928) (lf 32262677166) (lf 32262677166)) (node (lf 54893259) (lf 15346492262414) (lf 54893259) (lf 54893259)) (node (lf 16806894187) (lf 6626088460504078) (lf 16806894187) (lf 16806894187))) (node (node (lf 14433815) (lf 200045) (lf 14433815) (lf 14433815)) (node (lf 17068599) (lf 33864349726) (lf 17068599) (lf 17068599)) (node (lf 109141) (lf 14525355555882) (lf 109141) (lf 109141)) (node (lf 17343750705) (lf 8316178236731428) (lf 17343750705) (lf 17343750705))) (node (node (lf 5299825684776764422) (lf 51207214) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695583) (lf 25817546806) (lf 8740695583) (lf 8740695583)) (node (lf 104091) (lf 16385215355964) (lf 104091) (lf 104091)) (node (lf 64874167) (lf 9019454172193834) (lf 64874167) (lf 64874167)))) (node (node (node (lf 75403) (lf 34557248193) (lf 8601229312710712) (lf 75403)) (node (lf 14910510607) (lf 15417615608856) (lf 14910510607) (lf 14910510607)) (node (lf 102985) (lf 30118821966) (lf 102985) (lf 102985)) (node (lf 8601235784829092) (lf 8385993467518984) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 12336655) (lf 209815) (lf 12336655) (lf 12336655)) (node (lf 48588437) (lf 7893277768440862) (lf 48588437) (lf 48588437)) (node (lf 32132931271) (lf 15348104454164) (lf 32132931271) (lf 32132931271)) (node (lf 34019330765) (lf 6909075267811342) (lf 34019330765) (lf 34019330765))) (node (node (lf 79499) (lf 202101) (lf 79499) (lf 79499)) (node (lf 8471737899) (lf 17074687635568) (lf 8471737899) (lf 8471737899)) (node (lf 114393) (lf 15349185540144) (lf 114393) (lf 114393)) (node (lf 32408720049) (lf 9021514951204900) (lf 32408720049) (lf 32408720049))) (node (node (lf 27550247) (lf 17343120734272) (lf 27550247) (lf 27550247)) (node (lf 25684696735) (lf 8879680902955066) (lf 25684696735) (lf 25684696735)) (node (lf 66435789) (lf 17622171189328) (lf 66435789) (lf 66435789)) (node (lf 33485083321) (lf 8317828309491754) (lf 33485083321) (lf 33485083321)))) (node (node (node (lf 76421) (lf 218023) (lf 9021518172430396) (lf 76421)) (node (lf 23533014671) (lf 16518473613336) (lf 23533014671) (lf 23533014671)) (node (lf 29180138181) (lf 8883536441438320) (lf 29180138181) (lf 29180138181)) (node (lf 16270021193) (lf 6697968228399112) (lf 16270021193) (lf 16270021193))) (node (node (lf 14179607584390) (lf 216397) (lf 14179607584390) (lf 14179607584390)) (node (lf 64322197) (lf 8457052359783454) (lf 64322197) (lf 64322197)) (node (lf 25469519) (lf 15971281588260) (lf 25469519) (lf 25469519)) (node (lf 32409245391) (lf 6626089265810452) (lf 32409245391) (lf 32409245391))) (node (node (lf 25677346447) (lf 215421) (lf 25677346447) (lf 25677346447)) (node (lf 8809175004828826) (lf 7261198164197422) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 23374409) (lf 14524552343602) (lf 23374409) (lf 23374409)) (node (lf 64875251) (lf 9019316196368422) (lf 64875251) (lf 64875251))) (node (node (lf 10488934797427722) (lf 58820192) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 17071665) (lf 8880506341988416) (lf 17071665) (lf 17071665)) (node (lf 17622443342040) (lf 6202225919532040) (lf 17622443342040) (lf 17622443342040)) (node (lf 32831035) (lf 8175717235849264) (lf 32831035) (lf 32831035)))) (node (node (node (lf 43855495) (lf 210207) (lf 8389849006002238) (lf 43855495)) (node (lf 17064495) (lf 53516312) (lf 17064495) (lf 17064495)) (node (lf 20748875) (lf 12662662262792) (lf 20748875) (lf 20748875)) (node (lf 17074703681736) (lf 8598474091169800) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 47000211) (lf 210267) (lf 47000211) (lf 47000211)) (node (lf 25684176535) (lf 7895339352758302) (lf 25684176535) (lf 25684176535)) (node (lf 32401366729) (lf 14527770435622) (lf 32401366729) (lf 32401366729)) (node (lf 15195757105) (lf 9018628733160484) (lf 15195757105) (lf 15195757105))) (node (node (lf 49729) (lf 33865660440) (lf 49729) (lf 49729)) (node (lf 66419387) (lf 8740316192483374) (lf 66419387) (lf 66419387)) (node (lf 47691) (lf 15972897443896) (lf 47691) (lf 47691)) (node (lf 66448115) (lf 9020140830095398) (lf 66448115) (lf 66448115))) (node (node (lf 23801976485) (lf 15414394371096) (lf 23801976485) (lf 23801976485)) (node (lf 34544647865) (lf 32262643776) (lf 34544647865) (lf 34544647865)) (node (lf 120551) (lf 6625950216243208) (lf 120551) (lf 120551)) (node (lf 6849983639568037948) (lf 9023165829271600) (lf 6849983639568037948) (lf 6849983639568037948))))) (node (node (node (node (lf 5639) (lf 17345864257) (lf 8597930777802808) (lf 5639)) (node (lf 14911036971) (lf 14591904996376) (lf 14911036971) (lf 14911036971)) (node (lf 30789702341) (lf 27702369356) (lf 30789702341) (lf 30789702341)) (node (lf 30722597) (lf 6907837511914504) (lf 30722597) (lf 30722597))) (node (node (lf 87691) (lf 197939) (lf 87691) (lf 87691)) (node (lf 10774259678340642) (lf 12530071661598) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 62235341) (lf 15348102881294) (lf 62235341) (lf 62235341)) (node (lf 12815647313021004) (lf 6626775655276558) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 48053911) (lf 197999) (lf 48053911) (lf 48053911)) (node (lf 16255315481) (lf 47798326) (lf 16255315481) (lf 16255315481)) (node (lf 6128983214411523092) (lf 15971283161130) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246441) (lf 6697971986495524) (lf 32409246441) (lf 32409246441))) (node (node (lf 31052353159) (lf 13426116558906) (lf 31052353159) (lf 31052353159)) (node (lf 8471207455) (lf 8880504999811126) (lf 8471207455) (lf 8471207455)) (node (lf 25475661) (lf 15350799829054) (lf 25475661) (lf 25475661)) (node (lf 17345866345) (lf 6697972791801898) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 6836920372497540) (lf 17694791418048) (lf 8175856285416508) (lf 6836920372497540)) (node (lf 14914706959) (lf 13768878748696) (lf 14914706959) (lf 14914706959)) (node (lf 14112033289) (lf 33876932686) (lf 14112033289) (lf 14112033289)) (node (lf 29150759) (lf 6626912288924680) (lf 29150759) (lf 29150759))) (node (node (lf 4866635143709463558) (lf 200005) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 64322227) (lf 6767927609027614) (lf 64322227) (lf 64322227)) (node (lf 32132402831) (lf 15347303339044) (lf 32132402831) (lf 32132402831)) (node (lf 8882986311862476) (lf 8386818906552334) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 49102491) (lf 203659) (lf 49102491) (lf 49102491)) (node (lf 8471209515) (lf 66148476) (lf 8471209515) (lf 8471209515)) (node (lf 108231) (lf 14526162438192) (lf 108231) (lf 108231)) (node (lf 34557252305) (lf 6204154091426854) (lf 34557252305) (lf 34557252305))) (node (node (lf 14967333) (lf 16519569137736) (lf 14967333) (lf 14967333)) (node (lf 13219823971486) (lf 8741142436823098) (lf 13219823971486) (lf 13219823971486)) (node (lf 48719) (lf 16386432490600) (lf 48719) (lf 48719)) (node (lf 33484559033) (lf 6626917657633840) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 51718789) (lf 213265) (lf 9023167439884348) (lf 51718789)) (node (lf 32123999887) (lf 14183076237336) (lf 32123999887) (lf 32123999887)) (node (lf 29178038921) (lf 15343537888264) (lf 29178038921) (lf 29178038921)) (node (lf 6489413298765219912) (lf 8316449356544008) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 21241353) (lf 215375) (lf 21241353) (lf 21241353)) (node (lf 16792833582228) (lf 7050089782607902) (lf 16792833582228) (lf 16792833582228)) (node (lf 15192072781) (lf 16797525927972) (lf 15192072781) (lf 15192072781)) (node (lf 32409231023) (lf 9019863536267284) (lf 32409231023) (lf 32409231023))) (node (node (lf 15281266963598) (lf 211867) (lf 15281266963598) (lf 15281266963598)) (node (lf 21732014455354) (lf 8738941802938414) (lf 21732014455354) (lf 21732014455354)) (node (lf 31769177) (lf 14527773581362) (lf 31769177) (lf 31769177)) (node (lf 65922739) (lf 7331016079339558) (lf 65922739) (lf 65922739))) (node (node (lf 5372024291182003210) (lf 65111672) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17331157561) (lf 27699223616) (lf 17331157561) (lf 17331157561)) (node (lf 54885) (lf 7328125834763272) (lf 54885) (lf 54885)) (node (lf 65922747) (lf 9020142172272688) (lf 65922747) (lf 65922747)))) (node (node (node (lf 12809) (lf 199973) (lf 9023168513626180) (lf 12809)) (node (lf 29647407) (lf 54041624) (lf 29647407) (lf 29647407)) (node (lf 8247326714725514) (lf 15349980363784) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 8388192490790920) (lf 29152811) (lf 29152811))) (node (node (lf 76309) (lf 211297) (lf 76309) (lf 76309)) (node (lf 25683650215) (lf 7895889108576286) (lf 25683650215) (lf 25683650215)) (node (lf 32405562061) (lf 16247770634278) (lf 32405562061) (lf 32405562061)) (node (lf 17343766097) (lf 6486041118662692) (lf 17343766097) (lf 17343766097))) (node (node (lf 26147) (lf 13426109218846) (lf 26147) (lf 26147)) (node (lf 50690733) (lf 8881878315614254) (lf 50690733) (lf 50690733)) (node (lf 114397) (lf 16385214307384) (lf 114397) (lf 114397)) (node (lf 66450165) (lf 9020278269049894) (lf 66450165) (lf 66450165))) (node (node (lf 45438629) (lf 41434136) (lf 45438629) (lf 45438629)) (node (lf 34544644785) (lf 7262026287585352) (lf 34544644785) (lf 34544644785)) (node (lf 124651) (lf 8385168833792008) (lf 124651) (lf 124651)) (node (lf 34560404205) (lf 9023578146135088) (lf 34560404205) (lf 34560404205))))) (node (node (node (node (lf 71301) (lf 34560406241) (lf 8598480533620792) (lf 71301)) (node (lf 8468585999) (lf 17340694551576) (lf 8468585999) (lf 8468585999)) (node (lf 8036632260609156) (lf 30118297676) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196997) (lf 9018899852973064) (lf 61196997) (lf 61196997))) (node (node (lf 53302923) (lf 210231) (lf 53302923) (lf 53302923)) (node (lf 48064147) (lf 14591655979038) (lf 48064147) (lf 48064147)) (node (lf 8318658068976836) (lf 15349981936654) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34019333837) (lf 8385994272825358) (lf 34019333837) (lf 34019333837))) (node (node (lf 14955029) (lf 209263) (lf 14955029) (lf 14955029)) (node (lf 10985779033828376) (lf 15420588343372) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 7755433910044820) (lf 16383600024618) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255401) (lf 8316453114640420) (lf 34557255401) (lf 34557255401))) (node (node (lf 15829951136902) (lf 14044585826368) (lf 15829951136902) (lf 15829951136902)) (node (lf 25954186935) (lf 28501911606) (lf 25954186935) (lf 25954186935)) (node (lf 32815693) (lf 16246166313022) (lf 32815693) (lf 32815693)) (node (lf 6777925770117435448) (lf 8386822664648746) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 18092549) (lf 199555) (lf 9020281221839932) (lf 18092549)) (node (lf 32124526251) (lf 15418152481816) (lf 32124526251) (lf 32124526251)) (node (lf 5912387943877872648) (lf 8883532683341908) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197991) (lf 6697693350490120) (lf 61197991) (lf 61197991))) (node (node (lf 23529856647) (lf 209221) (lf 23529856647) (lf 23529856647)) (node (lf 49640101) (lf 8738252460682270) (lf 49640101) (lf 49640101)) (node (lf 8389164252630158) (lf 14524548673572) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882779749193900) (lf 8177087061991438) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 96923) (lf 215971) (lf 96923) (lf 96923)) (node (lf 25684698795) (lf 7893829671742510) (lf 25684698795) (lf 25684698795)) (node (lf 126687) (lf 15972895346736) (lf 126687) (lf 126687)) (node (lf 9023792654438608) (lf 6486041387098150) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 27554341) (lf 15421668114516) (lf 27554341) (lf 27554341)) (node (lf 98881) (lf 33871689786) (lf 98881) (lf 98881)) (node (lf 114335) (lf 17623383081064) (lf 114335) (lf 114335)) (node (lf 33481405113) (lf 7331017421516848) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 10231303) (lf 205077) (lf 9023992073611324) (lf 10231303)) (node (lf 32128196239) (lf 17069305270296) (lf 32128196239) (lf 32128196239)) (node (lf 31327621769) (lf 14522662278152) (lf 31327621769) (lf 31327621769)) (node (lf 33483510501) (lf 6909211901459464) (lf 33483510501) (lf 33483510501))) (node (node (lf 25097) (lf 211285) (lf 25097) (lf 25097)) (node (lf 8470687283) (lf 7894514719031326) (lf 8470687283) (lf 8470687283)) (node (lf 25469513) (lf 15347303863334) (lf 25469513) (lf 25469513)) (node (lf 8460704723606702) (lf 5992772710976548) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 17055257) (lf 26222821400) (lf 17055257) (lf 17055257)) (node (lf 25953662637) (lf 8739491558756398) (lf 25953662637) (lf 25953662637)) (node (lf 31765017) (lf 16247773780018) (lf 31765017) (lf 31765017)) (node (lf 13097123769017444) (lf 9019865952186406) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 25144153739) (lf 11978407427096) (lf 25144153739) (lf 25144153739)) (node (lf 17068593) (lf 8881056097806400) (lf 17068593) (lf 17068593)) (node (lf 58987) (lf 9016975707610120) (lf 58987) (lf 58987)) (node (lf 16809515581) (lf 8386960908909616) (lf 16809515581) (lf 16809515581)))) (node (node (node (lf 35982468) (lf 208165) (lf 8390126299830352) (lf 35982468)) (node (lf 25950510765) (lf 17345794844696) (lf 25950510765) (lf 25950510765)) (node (lf 14654151237) (lf 15972884860936) (lf 14654151237) (lf 14654151237)) (node (lf 62248619) (lf 8389841758244872) (lf 62248619) (lf 62248619))) (node (node (lf 76435) (lf 218465) (lf 76435) (lf 76435)) (node (lf 33199842983) (lf 8741138678726686) (lf 33199842983) (lf 33199842983)) (node (lf 16522794081484) (lf 17622160179238) (lf 16522794081484) (lf 16522794081484)) (node (lf 15195230801) (lf 7330466055086116) (lf 15195230801) (lf 15195230801))) (node (node (lf 91811) (lf 30115977312) (lf 91811) (lf 91811)) (node (lf 66419373) (lf 8883527583068206) (lf 66419373) (lf 66419373)) (node (lf 113307) (lf 15349993995324) (lf 113307) (lf 113307)) (node (lf 66448101) (lf 8389845784776742) (lf 66448101) (lf 66448101))) (node (node (lf 46488229) (lf 27425544216) (lf 46488229) (lf 46488229)) (node (lf 17618139969712) (lf 27432884296) (lf 17618139969712) (lf 17618139969712)) (node (lf 124579) (lf 6485350165793800) (lf 124579) (lf 124579)) (node (lf 9024618900863164) (lf 8175717504284722) (lf 9024618900863164) (lf 9024618900863164))))) (node (node (node (node (lf 71303) (lf 34560393921) (lf 8319479455993912) (lf 71303)) (node (lf 6319525391) (lf 13768341875736) (lf 6319525391) (lf 6319525391)) (node (lf 60658375) (lf 33339535436) (lf 60658375) (lf 60658375)) (node (lf 62245541) (lf 6908249828777992) (lf 62245541) (lf 62245541))) (node (node (lf 105133) (lf 203069) (lf 105133) (lf 105133)) (node (lf 32664022707) (lf 45169694) (lf 32664022707) (lf 32664022707)) (node (lf 6020685853485732878) (lf 16797520160782) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408717997) (lf 6627325411094542) (lf 32408717997) (lf 32408717997))) (node (node (lf 79387) (lf 218023) (lf 79387) (lf 79387)) (node (lf 65372857) (lf 16521173721172) (lf 65372857) (lf 65372857)) (node (lf 60999) (lf 17622161227818) (lf 60999) (lf 60999)) (node (lf 34557255345) (lf 8175853064191012) (lf 34557255345) (lf 34557255345))) (node (node (lf 10242569) (lf 15419385626688) (lf 10242569) (lf 10242569)) (node (lf 25954184863) (lf 33333768246) (lf 25954184863) (lf 25954184863)) (node (lf 115421) (lf 16797532743742) (lf 115421) (lf 115421)) (node (lf 33485089513) (lf 8316591358901290) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 70277) (lf 205711) (lf 9020693538703420) (lf 70277)) (node (lf 25682075279) (lf 14044563013656) (lf 25682075279) (lf 25682075279)) (node (lf 27030030985) (lf 32271032416) (lf 27030030985) (lf 27030030985)) (node (lf 64868007) (lf 8316174478635016) (lf 64868007) (lf 64868007))) (node (node (lf 11978432910470) (lf 216393) (lf 11978432910470) (lf 11978432910470)) (node (lf 64320165) (lf 7049677465744414) (lf 64320165) (lf 64320165)) (node (lf 13040393805) (lf 15349987703844) (lf 13040393805) (lf 13040393805)) (node (lf 12885191691914286) (lf 8390117441460238) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 29577262228) (lf 199555) (lf 29577262228) (lf 29577262228)) (node (lf 33737762475) (lf 7260785847333934) (lf 33737762475) (lf 33737762475)) (node (lf 126615) (lf 16385212210224) (lf 126615) (lf 126615)) (node (lf 9023792653377712) (lf 7330466323521574) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 27550217) (lf 17072546181216) (lf 27550217) (lf 27550217)) (node (lf 17331158589) (lf 8880231464079424) (lf 17331158589) (lf 17331158589)) (node (lf 34553051857) (lf 17623919951980) (lf 34553051857) (lf 34553051857)) (node (lf 8777846451450040) (lf 9019867294363696) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 52236935) (lf 213273) (lf 8317830993846334) (lf 52236935)) (node (lf 8386960926004366) (lf 15420568410136) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8177095005538440) (lf 14523736024072) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17074703682788) (lf 9020274242518024) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 18702447680520) (lf 218453) (lf 18702447680520) (lf 18702447680520)) (node (lf 5588619561984085014) (lf 25811255326) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 28105874121) (lf 15349182918694) (lf 28105874121) (lf 28105874121)) (node (lf 123505) (lf 6696460157996068) (lf 123505) (lf 123505))) (node (node (lf 25461279) (lf 28505319448) (lf 25461279) (lf 25461279)) (node (lf 96955) (lf 27426068526) (lf 96955) (lf 96955)) (node (lf 59093705) (lf 15349992946744) (lf 59093705) (lf 59093705)) (node (lf 34022484723) (lf 8175715893671974) (lf 34022484723) (lf 34022484723))) (node (node (lf 8245948290520738) (lf 13765120637976) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5769115597764849712) (lf 8881880731533376) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 120549) (lf 5851894024521736) (lf 120549) (lf 120549)) (node (lf 16807942717) (lf 8388197859500080) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 52499078) (lf 204071) (lf 9023448223373416) (lf 52499078)) (node (lf 25816292524) (lf 17347405463576) (lf 25816292524) (lf 25816292524)) (node (lf 11688645606021706) (lf 16795907975176) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 65918635) (lf 9023985094289416) (lf 65918635) (lf 65918635))) (node (node (lf 109205) (lf 199017) (lf 109205) (lf 109205)) (node (lf 8668024526163094) (lf 8882975679766558) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 109267) (lf 14524550246442) (lf 109267) (lf 109267)) (node (lf 15195218481) (lf 6627328363884580) (lf 15195218481) (lf 15195218481))) (node (node (lf 60119717) (lf 14042169907246) (lf 60119717) (lf 60119717)) (node (lf 8740697655) (lf 8738530559816758) (lf 8740697655) (lf 8740697655)) (node (lf 108235) (lf 15971287879740) (lf 108235) (lf 108235)) (node (lf 31780407) (lf 7330466860392490) (lf 31780407) (lf 31780407))) (node (node (lf 62218925) (lf 32257400856) (lf 62218925) (lf 62218925)) (node (lf 102083) (lf 8881881805275208) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 8174200038640648) (lf 28627557) (lf 28627557)) (node (lf 131713) (lf 8175854943239218) (lf 131713) (lf 131713)))))) (node (node (node (node (node (lf 5637) (lf 17346912833) (lf 7331293373167672) (lf 5637)) (node (lf 6589011495) (lf 13767268129816) (lf 6589011495) (lf 6589011495)) (node (lf 5840189336398889988) (lf 33875359816) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625477) (lf 6485625043702792) (lf 28625477) (lf 28625477))) (node (node (lf 19682827) (lf 204075) (lf 19682827) (lf 19682827)) (node (lf 32262677164) (lf 17350626701336) (lf 32262677164) (lf 32262677164)) (node (lf 62233291) (lf 15346760698894) (lf 62233291) (lf 62233291)) (node (lf 16806894157) (lf 7329775907523598) (lf 16806894157) (lf 16806894157))) (node (node (lf 41758355) (lf 203117) (lf 41758355) (lf 41758355)) (node (lf 16257413687) (lf 14179611221038) (lf 16257413687) (lf 16257413687)) (node (lf 15725791765) (lf 15349989276714) (lf 15725791765) (lf 15725791765)) (node (lf 6633810031209914416) (lf 8386546981433380) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 24607805063) (lf 13426115510326) (lf 24607805063) (lf 24607805063)) (node (lf 8740691487) (lf 8880230121902134) (lf 8740691487) (lf 8740691487)) (node (lf 128667) (lf 16797532219452) (lf 128667) (lf 128667)) (node (lf 64868023) (lf 6627329169190954) (lf 64868023) (lf 64868023)))) (node (node (node (lf 83595) (lf 17694793523424) (lf 9023441780922424) (lf 83595)) (node (lf 8468057615) (lf 17066889341976) (lf 8468057615) (lf 8468057615)) (node (lf 9816541705) (lf 32266313806) (lf 9816541705) (lf 9816541705)) (node (lf 118375) (lf 8597099701624840) (lf 118375) (lf 118375))) (node (node (lf 20725263) (lf 220481) (lf 20725263) (lf 20725263)) (node (lf 64320179) (lf 8878440194268190) (lf 64320179) (lf 64320179)) (node (lf 28105870991) (lf 15349983509524) (lf 28105870991) (lf 28105870991)) (node (lf 34019330733) (lf 7331287736023054) (lf 34019330733) (lf 34019330733))) (node (node (lf 95899) (lf 205173) (lf 95899) (lf 95899)) (node (lf 8202774059) (lf 17349565544560) (lf 8202774059) (lf 8202774059)) (node (lf 111303) (lf 14525088692272) (lf 111303) (lf 111303)) (node (lf 34557254353) (lf 8319476771639332) (lf 34557254353) (lf 34557254353))) (node (node (lf 14962185) (lf 17343530989632) (lf 14962185) (lf 14962185)) (node (lf 25683648159) (lf 25818595386) (lf 25683648159) (lf 25683648159)) (node (lf 113357) (lf 16248990390376) (lf 113357) (lf 113357)) (node (lf 34559355625) (lf 8388197054193706) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 84613) (lf 220075) (lf 8319479992864828) (lf 84613)) (node (lf 32123999911) (lf 17068231524376) (lf 32123999911) (lf 32123999911)) (node (lf 31327621829) (lf 33348972656) (lf 31327621829) (lf 31327621829)) (node (lf 31777385) (lf 6909074462504968) (lf 31777385) (lf 31777385))) (node (node (lf 7259959083209862) (lf 218445) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 64309909) (lf 8738527338591262) (lf 64309909) (lf 64309909)) (node (lf 29663823) (lf 15972892200996) (lf 29663823) (lf 29663823)) (node (lf 32409245359) (lf 6626776460582932) (lf 32409245359) (lf 32409245359))) (node (node (lf 25677344399) (lf 217469) (lf 25677344399) (lf 25677344399)) (node (lf 8809037429298330) (lf 7472304398303278) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 31765077) (lf 15349186064434) (lf 31765077) (lf 31765077)) (node (lf 65923827) (lf 6626916315456550) (lf 65923827) (lf 65923827))) (node (node (lf 10492234943714850) (lf 62998128) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 17331158577) (lf 27430787136) (lf 17331158577) (lf 17331158577)) (node (lf 17622443342032) (lf 6483700898339848) (lf 17622443342032) (lf 17622443342032)) (node (lf 66451187) (lf 8316454725253168) (lf 66451187) (lf 66451187)))) (node (node (node (lf 52252295) (lf 215327) (lf 8390123883911230) (lf 52252295)) (node (lf 25135) (lf 14596199980056) (lf 25135) (lf 25135)) (node (lf 54368971) (lf 15349175054344) (lf 54368971) (lf 54368971)) (node (lf 120427) (lf 9020686559381512) (lf 120427) (lf 120427))) (node (node (lf 47001235) (lf 212315) (lf 47001235) (lf 47001235)) (node (lf 33201943223) (lf 8458289310373918) (lf 33201943223) (lf 33201943223)) (node (lf 32405562063) (lf 15352404156454) (lf 32405562063) (lf 32405562063)) (node (lf 17343766121) (lf 6626366291203108) (lf 17343766121) (lf 17343766121))) (node (node (lf 18979) (lf 33874049048) (lf 18979) (lf 18979)) (node (lf 50690733) (lf 28499814446) (lf 50690733) (lf 50690733)) (node (lf 42571) (lf 16246164740152) (lf 42571) (lf 42571)) (node (lf 64349909) (lf 8175853332626470) (lf 64349909) (lf 64349909))) (node (node (lf 25413638827) (lf 16513910193176) (lf 25413638827) (lf 25413638827)) (node (lf 34544647857) (lf 8883529998987328) (lf 34544647857) (lf 34544647857)) (node (lf 124647) (lf 6696318960945160) (lf 124647) (lf 124647)) (node (lf 34560407285) (lf 8390122004863024) (lf 34560407285) (lf 34560407285))))) (node (node (node (node (lf 9739) (lf 17345856065) (lf 9020143246014520) (lf 9739)) (node (lf 8468586023) (lf 15416541862936) (lf 8468586023) (lf 8468586023)) (node (lf 8036632798268098) (lf 28507678796) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 26511909) (lf 7330049980126216) (lf 26511909) (lf 26511909))) (node (node (lf 104075) (lf 199987) (lf 104075) (lf 104075)) (node (lf 10774259140674578) (lf 13767022252062) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 58038981) (lf 15349176627214) (lf 58038981) (lf 58038981)) (node (lf 12815647716460620) (lf 6697144399978510) (lf 12815647716460620) (lf 12815647716460620))) (node (node (lf 48049799) (lf 201071) (lf 48049799) (lf 48049799)) (node (lf 17068569) (lf 48846906) (lf 17068569) (lf 17068569)) (node (lf 32940337861) (lf 15972893773866) (lf 32940337861) (lf 32940337861)) (node (lf 34557255405) (lf 6909078220601380) (lf 34557255405) (lf 34557255405))) (node (node (lf 12530342511750) (lf 15419384053818) (lf 12530342511750) (lf 12530342511750)) (node (lf 8470158879) (lf 27428165686) (lf 8470158879) (lf 8470158879)) (node (lf 32817757) (lf 15352410447934) (lf 32817757) (lf 32817757)) (node (lf 16271069753) (lf 7331291494119466) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 68101) (lf 17694254547136) (lf 8316593774820412) (lf 68101)) (node (lf 23802500775) (lf 14043757704216) (lf 23802500775) (lf 23802500775)) (node (lf 14114132489) (lf 8741145926484052) (lf 14114132489) (lf 14114132489)) (node (lf 62771943) (lf 6697281033626632) (lf 62771943) (lf 62771943))) (node (node (lf 23529856651) (lf 202053) (lf 23529856651) (lf 23529856651)) (node (lf 47008405) (lf 7190140077239326) (lf 47008405) (lf 47008405)) (node (lf 8389164252632262) (lf 14523474927652) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8882986311862444) (lf 8597925140658190) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 49100435) (lf 211321) (lf 49100435) (lf 49100435)) (node (lf 25685227187) (lf 6556823522405422) (lf 25685227187) (lf 25685227187)) (node (lf 126675) (lf 15350796159024) (lf 126675) (lf 126675)) (node (lf 34557252273) (lf 6626366559638566) (lf 34557252273) (lf 34557252273))) (node (node (lf 12864009) (lf 53560908) (lf 12864009) (lf 12864009)) (node (lf 13219823967390) (lf 30113579066) (lf 13219823967390) (lf 13219823967390)) (node (lf 48671) (lf 16798746208360) (lf 48671) (lf 48671)) (node (lf 33484550841) (lf 9019454977500208) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 51726981) (lf 216337) (lf 8390123615475772) (lf 51726981)) (node (lf 25681546895) (lf 14595394670616) (lf 25681546895) (lf 25681546895)) (node (lf 31325522569) (lf 14521856968712) (lf 31325522569) (lf 31325522569)) (node (lf 33483510503) (lf 8386818101245960) (lf 33483510503) (lf 33483510503))) (node (node (lf 25103) (lf 216399) (lf 25103) (lf 25103)) (node (lf 16792832002196) (lf 7190827272011806) (lf 16792832002196) (lf 16792832002196)) (node (lf 25469517) (lf 17620549042212) (lf 25469517) (lf 25469517)) (node (lf 32138698415) (lf 6909076073117716) (lf 32138698415) (lf 32138698415))) (node (node (lf 15281266961550) (lf 26220194840) (lf 15281266961550) (lf 15281266961550)) (node (lf 42445339194) (lf 8879679292342318) (lf 42445339194) (lf 42445339194)) (node (lf 25473561) (lf 15971285258290) (lf 25473561) (lf 25473561)) (node (lf 8813030826419378) (lf 8175441015762982) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25144679083) (lf 66143868) (lf 25144679083) (lf 25144679083)) (node (lf 17070641) (lf 7895893671979072) (lf 17070641) (lf 17070641)) (node (lf 58981) (lf 8313288260590600) (lf 58981) (lf 58981)) (node (lf 65918651) (lf 7331429738380336) (lf 65918651) (lf 65918651)))) (node (node (node (lf 19149321) (lf 202021) (lf 8319482677219408) (lf 19149321)) (node (lf 33329) (lf 15421642156056) (lf 33329) (lf 33329)) (node (lf 105037) (lf 14527762571272) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 8599298724896776) (lf 62773995) (lf 62773995))) (node (node (lf 18969802318852) (lf 213345) (lf 18969802318852) (lf 18969802318852)) (node (lf 25683650199) (lf 8458839066191902) (lf 25683650199) (lf 25683650199)) (node (lf 32405562057) (lf 16385209588774) (lf 32405562057) (lf 32405562057)) (node (lf 17343766065) (lf 6626778608066596) (lf 17343766065) (lf 17343766065))) (node (node (lf 84643) (lf 15419376713758) (lf 84643) (lf 84643)) (node (lf 34007775917) (lf 30110433326) (lf 34007775917) (lf 34007775917)) (node (lf 113363) (lf 16795920558136) (lf 113363) (lf 113363)) (node (lf 65399525) (lf 8177090283216934) (lf 65399525) (lf 65399525))) (node (node (lf 31855040165) (lf 24472742936) (lf 31855040165) (lf 31855040165)) (node (lf 13288409755824) (lf 7895344989902920) (lf 13288409755824) (lf 13288409755824)) (node (lf 120515) (lf 9018487536109576) (lf 120515) (lf 120515)) (node (lf 34021432029) (lf 9023990462998576) (lf 34021432029) (lf 34021432029))))) (node (node (node (node (lf 75397) (lf 34560406209) (lf 8177092699136056) (lf 75397)) (node (lf 14914708015) (lf 45636632) (lf 14914708015) (lf 14914708015)) (node (lf 8036632797480068) (lf 8742244364378188) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196965) (lf 6486037360566280) (lf 61196965) (lf 61196965))) (node (node (lf 88715) (lf 219447) (lf 88715) (lf 88715)) (node (lf 63794867) (lf 15416289706014) (lf 63794867) (lf 63794867)) (node (lf 106063) (lf 15972886433806) (lf 106063) (lf 106063)) (node (lf 34019333805) (lf 8597100506931214) (lf 34019333805) (lf 34019333805))) (node (node (lf 7656974857) (lf 213361) (lf 7656974857) (lf 7656974857)) (node (lf 50688695) (lf 53565516) (lf 50688695) (lf 50688695)) (node (lf 8600134121530516) (lf 16385210637354) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409244369) (lf 8386821859342372) (lf 32409244369) (lf 32409244369))) (node (node (lf 8104935922943110) (lf 14044996081728) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25954186927) (lf 8741141899952182) (lf 25954186927) (lf 25954186927)) (node (lf 59095765) (lf 16247776925758) (lf 59095765) (lf 59095765)) (node (lf 6777925770117427256) (lf 9020141366966314) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 9710085) (lf 199939) (lf 7331843665856572) (lf 9710085)) (node (lf 25682075303) (lf 17067426214936) (lf 25682075303) (lf 25682075303)) (node (lf 5912387943877871624) (lf 33341632596) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64872167) (lf 6908799584595976) (lf 64872167) (lf 64872167))) (node (node (lf 27824823943) (lf 211273) (lf 27824823943) (lf 27824823943)) (node (lf 49640085) (lf 8878989950086174) (lf 49640085) (lf 49640085)) (node (lf 8389164117101710) (lf 15349182394404) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8882986310277292) (lf 8317824551395342) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 96917) (lf 217465) (lf 96917) (lf 96917)) (node (lf 33738815155) (lf 8738254608165934) (lf 33738815155) (lf 33738815155)) (node (lf 114327) (lf 16246162642992) (lf 114327) (lf 114327)) (node (lf 9023792654438576) (lf 6626778876502054) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 27544073) (lf 55674452) (lf 27544073) (lf 27544073)) (node (lf 8740698681) (lf 7895069038252096) (lf 8740698681) (lf 8740698681)) (node (lf 115297) (lf 16386966215788) (lf 115297) (lf 115297)) (node (lf 9024343486091480) (lf 8175442357940272) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 37556871) (lf 206101) (lf 7331843934292030) (lf 37556871)) (node (lf 6697148857535630) (lf 17344184225816) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31329718921) (lf 15347295998984) (lf 31329718921) (lf 31329718921)) (node (lf 32407669449) (lf 7331424369671176) (lf 32407669449) (lf 32407669449))) (node (node (lf 41481) (lf 212309) (lf 41481) (lf 41481)) (node (lf 7664854567) (lf 8457464676646942) (lf 7664854567) (lf 7664854567)) (node (lf 29663817) (lf 14523475451942) (lf 29663817) (lf 29663817)) (node (lf 16524813900974) (lf 6203878945082404) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 25443865) (lf 27423184920) (lf 25443865) (lf 25443865)) (node (lf 50690747) (lf 26889195566) (lf 50690747) (lf 50690747)) (node (lf 59093717) (lf 17622163324978) (lf 59093717) (lf 59093717)) (node (lf 13096848487663700) (lf 6697972254930982) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 31590275755) (lf 12528165338136) (lf 31590275755) (lf 31590275755)) (node (lf 17331155505) (lf 28504533056) (lf 17331155505) (lf 17331155505)) (node (lf 54851) (lf 6484113215203336) (lf 54851) (lf 54851)) (node (lf 17346914925) (lf 9020691928090672) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 26879528068) (lf 197927) (lf 9023445002147920) (lf 26879528068)) (node (lf 32392961709) (lf 55617560) (lf 32392961709) (lf 32392961709)) (node (lf 5984586550283113540) (lf 16246152157192) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65920747) (lf 9023160460562440) (lf 65920747) (lf 65920747))) (node (node (lf 55913107) (lf 220075) (lf 55913107) (lf 55913107)) (node (lf 6697699689188502) (lf 8881876168130590) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 16522794081480) (lf 14523476500522) (lf 16522794081480) (lf 16522794081480)) (node (lf 15195230769) (lf 8174890991509540) (lf 15195230769) (lf 15195230769))) (node (node (lf 84517) (lf 32263460976) (lf 84517) (lf 84517)) (node (lf 129725) (lf 33331671086) (lf 129725) (lf 129725)) (node (lf 114379) (lf 14526165583932) (lf 114379) (lf 114379)) (node (lf 66448085) (lf 9023164487094310) (lf 66448085) (lf 66448085))) (node (node (lf 31856089765) (lf 27693980696) (lf 31856089765) (lf 31856089765)) (node (lf 17618139443376) (lf 8458432386473032) (lf 17618139443376) (lf 17618139443376)) (node (lf 100003) (lf 6626087655197704) (lf 100003) (lf 100003)) (node (lf 9024618898766012) (lf 8316454993688626) (lf 9024618898766012) (lf 9024618898766012))))) (node (node (node (node (lf 75399) (lf 34559353569) (lf 8389848200695864) (lf 75399)) (node (lf 14910510631) (lf 14043220831256) (lf 14910510631) (lf 14910510631)) (node (lf 52792967) (lf 33876408396) (lf 52792967) (lf 52792967)) (node (lf 64342725) (lf 7330462296989704) (lf 64342725) (lf 64342725))) (node (node (lf 27425576068) (lf 205117) (lf 27425576068) (lf 27425576068)) (node (lf 8527424342803602) (lf 6415534129699870) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6020685853485730830) (lf 17622153887758) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383437) (lf 6697694155796494) (lf 34020383437) (lf 34020383437))) (node (node (lf 15482395) (lf 219505) (lf 15482395) (lf 15482395)) (node (lf 33336423094) (lf 55662676) (lf 33336423094) (lf 33336423094)) (node (lf 36375) (lf 14523746509872) (lf 36375) (lf 36375)) (node (lf 32409232049) (lf 9020278000614436) (lf 32409232049) (lf 32409232049))) (node (node (lf 27545125) (lf 16518487007296) (lf 27545125) (lf 27545125)) (node (lf 25954180767) (lf 33870641206) (lf 25954180767) (lf 25954180767)) (node (lf 58043085) (lf 17622166470718) (lf 58043085) (lf 58043085)) (node (lf 33485089465) (lf 9020278805920810) (lf 33485089465) (lf 33485089465)))) (node (node (node (lf 39129733) (lf 207763) (lf 8177093236006972) (lf 39129733)) (node (lf 32128197295) (lf 14182002491416) (lf 32128197295) (lf 32128197295)) (node (lf 31327621831) (lf 8883534293954656) (lf 31327621831) (lf 31327621831)) (node (lf 60657319) (lf 8386543223336968) (lf 60657319) (lf 60657319))) (node (node (lf 14177456166022) (lf 211277) (lf 14177456166022) (lf 14177456166022)) (node (lf 64320149) (lf 7190414955148318) (lf 64320149) (lf 64320149)) (node (lf 15187877453) (lf 15350793013284) (lf 15187877453) (lf 15187877453)) (node (lf 6597218146260130862) (lf 8601223675566094) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 81439) (lf 201607) (lf 81439) (lf 81439)) (node (lf 6697975103968410) (lf 8738529486074926) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 8670640303869078) (lf 16795918460976) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9023792384942256) (lf 8174891259944998) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 27554313) (lf 17347424090208) (lf 27554313) (lf 27554313)) (node (lf 8740696625) (lf 26893914176) (lf 8740696625) (lf 8740696625)) (node (lf 34553049809) (lf 17624188387438) (lf 34553049809) (lf 34553049809)) (node (lf 9024343482937528) (lf 6697973597108272) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 39657095) (lf 214297) (lf 8388199738548286) (lf 39657095)) (node (lf 8386960926002318) (lf 16520084232216) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8177644761352328) (lf 15348369744904) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16524007557320) (lf 7331836686534664) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 75283) (lf 210263) (lf 75283) (lf 75283)) (node (lf 25684176563) (lf 8458014432464926) (lf 25684176563) (lf 25684176563)) (node (lf 30253883085) (lf 14525086070822) (lf 30253883085) (lf 30253883085)) (node (lf 15195757161) (lf 7329778860313636) (lf 15195757161) (lf 15195757161))) (node (node (lf 33305) (lf 30107549720) (lf 33305) (lf 33305)) (node (lf 66419387) (lf 7473266470984750) (lf 66419387) (lf 66419387)) (node (lf 65389273) (lf 14526164535352) (lf 65389273) (lf 65389273)) (node (lf 33484564181) (lf 8316453383075878) (lf 33484564181) (lf 33484564181))) (node (node (lf 8245123388097674) (lf 14039999593496) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25954187961) (lf 30115151936) (lf 25954187961) (lf 25954187961)) (node (lf 124645) (lf 5992631513925640) (lf 124645) (lf 124645)) (node (lf 16805837373) (lf 9021516561817648) (lf 16805837373) (lf 16805837373)))) (node (node (node (lf 52499076) (lf 220457) (lf 9023585662327912) (lf 52499076)) (node (lf 16518490709164) (lf 58769432) (lf 16518490709164) (lf 16518490709164)) (node (lf 11688645605233732) (lf 16797518587912) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 61707947) (lf 6624851509913614) (lf 61707947) (lf 61707947))) (node (node (lf 55913093) (lf 201065) (lf 55913093) (lf 55913093)) (node (lf 8668436978551958) (lf 32253730846) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 108227) (lf 15349183967274) (lf 108227) (lf 108227)) (node (lf 17343763025) (lf 6697697108586532) (lf 17343763025) (lf 17343763025))) (node (node (lf 15691169481860) (lf 14179608861742) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697647) (lf 25012237366) (lf 8740697647) (lf 8740697647)) (node (lf 128723) (lf 15972898492476) (lf 128723) (lf 128723)) (node (lf 65400563) (lf 9019316733239338) (lf 65400563) (lf 65400563))) (node (node (lf 49633957) (lf 33331146776) (lf 49633957) (lf 49633957)) (node (lf 104131) (lf 30117249096) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 8385306272746504) (lf 30724709) (lf 30724709)) (node (lf 17346916977) (lf 8316592432643122) (lf 17346916977) (lf 17346916977)))))) (node (node (node (node (node (lf 9733) (lf 17346904641) (lf 8175718309591096) (lf 9733)) (node (lf 8468586027) (lf 14042147085336) (lf 8468586027) (lf 8468586027)) (node (lf 5840189336935760900) (lf 7895482965728332) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625445) (lf 6626362533106696) (lf 28625445) (lf 28625445))) (node (node (lf 73355) (lf 207147) (lf 73355) (lf 73355)) (node (lf 91699) (lf 65073176) (lf 91699) (lf 91699)) (node (lf 31864494789) (lf 14522663851022) (lf 31864494789) (lf 31864494789)) (node (lf 12815647716463716) (lf 8385307078052878) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 48049811) (lf 204141) (lf 48049811) (lf 48049811)) (node (lf 14970393) (lf 45701166) (lf 14970393) (lf 14970393)) (node (lf 6128983214411523140) (lf 14526160865322) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6633810031208865840) (lf 8597653215539236) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 31052357287) (lf 15419383005238) (lf 31052357287) (lf 31052357287)) (node (lf 8471211567) (lf 26891292726) (lf 8471211567) (lf 8471211567)) (node (lf 8811378329097370) (lf 17620555333692) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17075645566134) (lf 6697697913892906) (lf 17075645566134) (lf 17075645566134)))) (node (node (node (lf 99979) (lf 17694793523392) (lf 6909218880781372) (lf 99979)) (node (lf 14914706983) (lf 17341768297496) (lf 14914706983) (lf 14914706983)) (node (lf 14114132549) (lf 8883531878035534) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 9019312169836552) (lf 29151847) (lf 29151847))) (node (node (lf 20733455) (lf 222127) (lf 20733455) (lf 20733455)) (node (lf 49637029) (lf 23395327006) (lf 49637029) (lf 49637029)) (node (lf 32132931215) (lf 15346766466084) (lf 32132931215) (lf 32132931215)) (node (lf 31869737645) (lf 8175712672446478) (lf 31869737645) (lf 31869737645))) (node (node (lf 41760403) (lf 207221) (lf 41760403) (lf 41760403)) (node (lf 8202769947) (lf 63002736) (lf 8202769947) (lf 8202769947)) (node (lf 126681) (lf 15349722413104) (lf 126681) (lf 126681)) (node (lf 34557254321) (lf 8389845516341284) (lf 34557254321) (lf 34557254321))) (node (node (lf 27554343) (lf 50415168) (lf 27554343) (lf 27554343)) (node (lf 6768549873409182) (lf 26892341306) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 129757) (lf 16248993536104) (lf 129757) (lf 129757)) (node (lf 34559355577) (lf 9021515756511274) (lf 34559355577) (lf 34559355577)))) (node (node (node (lf 100997) (lf 206095) (lf 8389848737566780) (lf 100997)) (node (lf 25681548943) (lf 17343110479896) (lf 25681548943) (lf 25681548943)) (node (lf 28104297097) (lf 33885845616) (lf 28104297097) (lf 28104297097)) (node (lf 29676105) (lf 7331286930716680) (lf 29676105) (lf 29676105))) (node (node (lf 7689) (lf 210255) (lf 7689) (lf 7689)) (node (lf 12944004434068) (lf 8879264827995166) (lf 12944004434068) (lf 12944004434068)) (node (lf 15187876425) (lf 16247770109988) (lf 15187876425) (lf 15187876425)) (node (lf 32409243343) (lf 6627326216400916) (lf 32409243343) (lf 32409243343))) (node (node (lf 15277104901262) (lf 219517) (lf 15277104901262) (lf 15277104901262)) (node (lf 16794286651) (lf 7894516866514990) (lf 16794286651) (lf 16794286651)) (node (lf 23374361) (lf 15349991373874) (lf 23374361) (lf 23374361)) (node (lf 64349875) (lf 6627328632320038) (lf 64349875) (lf 64349875))) (node (node (lf 10492233332311050) (lf 63014512) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8740172337) (lf 7895481355115584) (lf 8740172337) (lf 8740172337)) (node (lf 17622443339984) (lf 6624438387743752) (lf 17622443339984) (lf 17622443339984)) (node (lf 66451179) (lf 8386823469955120) (lf 66451179) (lf 66451179)))) (node (node (node (lf 6977933276680327) (lf 217375) (lf 8601230118017086) (lf 6977933276680327)) (node (lf 29647407) (lf 17070110579736) (lf 29647407) (lf 29647407)) (node (lf 61710027) (lf 14525078206472) (lf 61710027) (lf 61710027)) (node (lf 29153899) (lf 8177086256685064) (lf 29153899) (lf 29153899))) (node (node (lf 47003283) (lf 217435) (lf 47003283) (lf 47003283)) (node (lf 24878337687) (lf 27421874206) (lf 24878337687) (lf 24878337687)) (node (lf 30253882057) (lf 15972892725286) (lf 30253882057) (lf 30253882057)) (node (lf 15195755089) (lf 7330053738222628) (lf 15195755089) (lf 15195755089))) (node (node (lf 20003) (lf 83480) (lf 20003) (lf 20003)) (node (lf 99005) (lf 8459665847402542) (lf 99005) (lf 99005)) (node (lf 63051) (lf 16247775352888) (lf 63051) (lf 63051)) (node (lf 34022484709) (lf 8316590822030374) (lf 34022484709) (lf 34022484709))) (node (node (lf 46488235) (lf 17063668104216) (lf 46488235) (lf 46488235)) (node (lf 25953661617) (lf 33336389696) (lf 25953661617) (lf 25953661617)) (node (lf 118467) (lf 7329637663262728) (lf 118467) (lf 118467)) (node (lf 34560407277) (lf 8601228238968880) (lf 34560407277) (lf 34560407277))))) (node (node (node (node (lf 4650039322884967428) (lf 17343758913) (lf 7331430812122168) (lf 4650039322884967428)) (node (lf 6589009423) (lf 16516057685016) (lf 6589009423) (lf 6589009423)) (node (lf 7473132551373956) (lf 8459669873934412) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62247653) (lf 8174474916549640) (lf 62247653) (lf 62247653))) (node (node (lf 44899979) (lf 202035) (lf 44899979) (lf 44899979)) (node (lf 10774259677545490) (lf 14041900161054) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 62233285) (lf 14525079779342) (lf 62233285) (lf 62233285)) (node (lf 34020383467) (lf 7330463102296078) (lf 34020383467) (lf 34020383467))) (node (node (lf 12528190825606) (lf 204143) (lf 12528190825606) (lf 12528190825606)) (node (lf 31752761) (lf 50419776) (lf 31752761) (lf 31752761)) (node (lf 32939281045) (lf 16246161070122) (lf 32939281045) (lf 32939281045)) (node (lf 32409246417) (lf 7331290688813092) (lf 32409246417) (lf 32409246417))) (node (node (lf 15829952974498) (lf 51213370) (lf 15829952974498) (lf 15829952974498)) (node (lf 5730834862954798110) (lf 27696602166) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 24422989) (lf 15971288404030) (lf 24422989) (lf 24422989)) (node (lf 17345860153) (lf 8175716430542890) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 5509637) (lf 9059734283993280) (lf 8386962519522364) (lf 5509637)) (node (lf 25682075307) (lf 14181197181976) (lf 25682075307) (lf 25682075307)) (node (lf 5912387943877872708) (lf 30120394836) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64869095) (lf 7330599735944200) (lf 64869095) (lf 64869095))) (node (node (lf 27824823947) (lf 204101) (lf 27824823947) (lf 27824823947)) (node (lf 64317093) (lf 7471615056047134) (lf 64317093) (lf 64317093)) (node (lf 7825252091006094) (lf 15348108648484) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8460567284127916) (lf 9020137608869902) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 49100427) (lf 213369) (lf 49100427) (lf 49100427)) (node (lf 25416263339) (lf 6767929756511278) (lf 25416263339) (lf 25416263339)) (node (lf 108183) (lf 15352406777904) (lf 108183) (lf 108183)) (node (lf 32407659185) (lf 8174478943081510) (lf 32407659185) (lf 32407659185))) (node (node (lf 27550245) (lf 15420854419534) (lf 27550245) (lf 27550245)) (node (lf 13219822918814) (lf 32261070906) (lf 13219822918814) (lf 13219822918814)) (node (lf 115423) (lf 16798749354088) (lf 115423) (lf 115423)) (node (lf 34559349433) (lf 6627329974497328) (lf 34559349433) (lf 34559349433)))) (node (node (node (lf 69127) (lf 198933) (lf 9023442317793340) (lf 69127)) (node (lf 32128196263) (lf 15420031537176) (lf 32128196263) (lf 32128196263)) (node (lf 31329723081) (lf 15346490689544) (lf 31329723081) (lf 31329723081)) (node (lf 32407670473) (lf 8597924335351816) (lf 32407670473) (lf 32407670473))) (node (node (lf 41487) (lf 218447) (lf 41487) (lf 41487)) (node (lf 16792833575060) (lf 7261196016713758) (lf 16792833575060) (lf 16792833575060)) (node (lf 29663821) (lf 17622159654948) (lf 29663821) (lf 29663821)) (node (lf 16524813913294) (lf 8175713477752852) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 7824008685366414) (lf 26221245464) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 42445340733) (lf 25815449646) (lf 42445340733) (lf 42445340733)) (node (lf 31765065) (lf 15972895871026) (lf 31765065) (lf 31765065)) (node (lf 125557) (lf 8316178505166886) (lf 125557) (lf 125557))) (node (node (lf 23533541003) (lf 66160252) (lf 23533541003) (lf 23533541003)) (node (lf 17331157553) (lf 8458843629594688) (lf 17331157553) (lf 17331157553)) (node (lf 54887) (lf 8383657005292552) (lf 54887) (lf 54887)) (node (lf 17351060346042) (lf 8175854674803760) (lf 17351060346042) (lf 17351060346042)))) (node (node (node (lf 37385) (lf 204069) (lf 8389851421921360) (lf 37385)) (node (lf 57905) (lf 16521157978136) (lf 57905) (lf 57905)) (node (lf 14649955909) (lf 15352396292104) (lf 14649955909) (lf 14649955909)) (node (lf 65919723) (lf 9021511193108488) (lf 65919723) (lf 65919723))) (node (node (lf 9716662359303172) (lf 215393) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 33201942195) (lf 28495620126) (lf 33201942195) (lf 33201942195)) (node (lf 15421268400328) (lf 16795915839526) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195742769) (lf 6697147352768548) (lf 15195742769) (lf 15195742769))) (node (node (lf 85667) (lf 51199006) (lf 85667) (lf 85667)) (node (lf 66421437) (lf 8742240337846318) (lf 66421437) (lf 66421437)) (node (lf 113355) (lf 16797531170872) (lf 113355) (lf 113355)) (node (lf 65399509) (lf 9021515219640358) (lf 65399509) (lf 65399509))) (node (node (lf 49633963) (lf 25009615896) (lf 49633963) (lf 49633963)) (node (lf 9020487664496816) (lf 8458294947518536) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 120483) (lf 5992768952880136) (lf 120483) (lf 120483)) (node (lf 34021431997) (lf 6697698987634738) (lf 34021431997) (lf 34021431997))))) (node (node (node (node (lf 83589) (lf 34560402145) (lf 8388198933241912) (lf 83589)) (node (lf 14911036943) (lf 12806265531416) (lf 14911036943) (lf 14911036943)) (node (lf 20746823) (lf 32265789516) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 6626774849970184) (lf 64346853) (lf 64346853))) (node (node (lf 105099) (lf 201017) (lf 105099) (lf 105099)) (node (lf 49112723) (lf 16515801341982) (lf 49112723) (lf 49112723)) (node (lf 14919441935) (lf 16247764342798) (lf 14919441935) (lf 14919441935)) (node (lf 31871310509) (lf 9019312975142926) (lf 31871310509) (lf 31871310509))) (node (node (lf 14955017) (lf 215409) (lf 14955017) (lf 14955017)) (node (lf 65368759) (lf 17070124232782) (lf 65368759) (lf 65368759)) (node (lf 8600133718083732) (lf 16795916888106) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244337) (lf 8597928093448228) (lf 32409244337) (lf 32409244337))) (node (node (lf 12865061) (lf 14594751899712) (lf 12865061) (lf 12865061)) (node (lf 25954186911) (lf 30112530486) (lf 25954186911) (lf 25954186911)) (node (lf 59095757) (lf 16383605267518) (lf 59095757) (lf 59095757)) (node (lf 6777925770114281528) (lf 6909216464862250) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 18098693) (lf 201607) (lf 8176268602279996) (lf 18098693)) (node (lf 23802498703) (lf 48788504) (lf 23802498703) (lf 23802498703)) (node (lf 28104298181) (lf 33878505556) (lf 28104298181) (lf 28104298181)) (node (lf 62770887) (lf 7331012052807688) (lf 62770887) (lf 62770887))) (node (node (lf 27829018247) (lf 213321) (lf 27829018247) (lf 27829018247)) (node (lf 64322233) (lf 24469072926) (lf 64322233) (lf 64322233)) (node (lf 107089) (lf 14525085546532) (lf 107089) (lf 107089)) (node (lf 122479) (lf 8388193296097294) (lf 122479) (lf 122479))) (node (node (lf 113301) (lf 219513) (lf 113301) (lf 113301)) (node (lf 25684694683) (lf 24473267246) (lf 25684694683) (lf 25684694683)) (node (lf 126663) (lf 16247773255728) (lf 126663) (lf 126663)) (node (lf 8495820645179568) (lf 6697147621204006) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 14967305) (lf 16522781974624) (lf 14967305) (lf 14967305)) (node (lf 8740698673) (lf 8458018995867712) (lf 8740698673) (lf 8740698673)) (node (lf 33866321) (lf 16799283079276) (lf 33866321) (lf 33866321)) (node (lf 9024343486091448) (lf 8316179847344176) (lf 9024343486091448) (lf 9024343486091448)))) (node (node (node (lf 39654023) (lf 208149) (lf 8176268870715454) (lf 39654023)) (node (lf 8386960926004390) (lf 52465688) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8177645701663940) (lf 14523467587592) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33483510473) (lf 8175849306094600) (lf 33483510473) (lf 33483510473))) (node (node (lf 21258761) (lf 214357) (lf 21258761) (lf 21258761)) (node (lf 8470687271) (lf 8738939655454750) (lf 8470687271) (lf 8470687271)) (node (lf 29672017) (lf 15348109172774) (lf 29672017) (lf 29672017)) (node (lf 16524812852398) (lf 6485353923890212) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 33311) (lf 27431573528) (lf 33311) (lf 33311)) (node (lf 34007775931) (lf 7895341500241966) (lf 34007775931) (lf 34007775931)) (node (lf 56994505) (lf 14525090789432) (lf 56994505) (lf 56994505)) (node (lf 13097123365570644) (lf 6909078489036838) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 31590276779) (lf 12803044293656) (lf 31590276779) (lf 31590276779)) (node (lf 33849913) (lf 8459668263321664) (lf 33849913) (lf 33849913)) (node (lf 6381115388755739682) (lf 6624850704607240) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17346914877) (lf 8177091625394224) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 26879528068) (lf 200999) (lf 9023582441102416) (lf 26879528068)) (node (lf 32397157039) (lf 16522768597016) (lf 32397157039) (lf 32397157039)) (node (lf 11687544482993220) (lf 16247762769928) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62772939) (lf 8601222870259720) (lf 62772939) (lf 62772939))) (node (node (lf 76421) (lf 197987) (lf 76421) (lf 76421)) (node (lf 8668436978558118) (lf 30106239006) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 16522794080456) (lf 15348110221354) (lf 16522794080456) (lf 16522794080456)) (node (lf 17343765073) (lf 8315628480913444) (lf 17343765073) (lf 17343765073))) (node (node (lf 20079518696452) (lf 33874073724) (lf 20079518696452) (lf 20079518696452)) (node (lf 66419373) (lf 33868544046) (lf 66419373) (lf 66419373)) (node (lf 128735) (lf 14527776202812) (lf 128735) (lf 128735)) (node (lf 64342741) (lf 6626779413372970) (lf 64342741) (lf 64342741))) (node (node (lf 49636013) (lf 28499290136) (lf 49636013) (lf 49636013)) (node (lf 35395) (lf 28506630216) (lf 35395) (lf 35395)) (node (lf 8530729332999330) (lf 6696456399899656) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 8918858818762940) (lf 9020142440708146) (lf 8918858818762940) (lf 8918858818762940))))) (node (node (node (node (lf 83591) (lf 34559353537) (lf 9023166903013432) (lf 83591)) (node (lf 8468059663) (lf 14180660309016) (lf 8468059663) (lf 8468059663)) (node (lf 60661447) (lf 28508203086) (lf 60661447) (lf 60661447)) (node (lf 64342693) (lf 8174887233413128) (lf 64342693) (lf 64342693))) (node (node (lf 73231) (lf 208189) (lf 73231) (lf 73231)) (node (lf 49640115) (lf 6556271619103774) (lf 49640115) (lf 49640115)) (node (lf 32132931275) (lf 15346762271764) (lf 32132931275) (lf 32132931275)) (node (lf 34020383405) (lf 9019862730960910) (lf 34020383405) (lf 34020383405))) (node (node (lf 81563) (lf 199029) (lf 81563) (lf 81563)) (node (lf 95803) (lf 16522784333920) (lf 95803) (lf 95803)) (node (lf 6165082517612825622) (lf 15348380230704) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557254377) (lf 8177090014781476) (lf 34557254377) (lf 34557254377))) (node (node (lf 14967335) (lf 16518897262656) (lf 14967335) (lf 14967335)) (node (lf 25684700847) (lf 7472306008916026) (lf 25684700847) (lf 25684700847)) (node (lf 66435797) (lf 15971293122640) (lf 66435797) (lf 66435797)) (node (lf 34559356649) (lf 7331841249937450) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 43324037) (lf 208131) (lf 8317830725410876) (lf 43324037)) (node (lf 32124526223) (lf 14594320924696) (lf 32124526223) (lf 32124526223)) (node (lf 28104298121) (lf 33344778336) (lf 28104298121) (lf 28104298121)) (node (lf 8671741968485542) (lf 8597649457442824) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14179603649670) (lf 212301) (lf 14179603649670) (lf 14179603649670)) (node (lf 49629845) (lf 7471889933956126) (lf 49629845) (lf 49629845)) (node (lf 21274189) (lf 14527769911332) (lf 21274189) (lf 21274189)) (node (lf 12885191691901998) (lf 9023985899595790) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 16530959) (lf 212349) (lf 16530959) (lf 16530959)) (node (lf 8809175004832938) (lf 8879266975478830) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 111193) (lf 16797529073712) (lf 111193) (lf 111193)) (node (lf 124531) (lf 8315628749348902) (lf 124531) (lf 124531))) (node (node (lf 10421728492669960) (lf 58803808) (lf 10421728492669960) (lf 10421728492669960)) (node (lf 17071673) (lf 7895343916161088) (lf 17071673) (lf 17071673)) (node (lf 9022690991124688) (lf 17624993693812) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 9024343214502072) (lf 6909079831214128) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 43851399) (lf 217369) (lf 9021518440865854) (lf 43851399)) (node (lf 8386960790473870) (lf 17069842143256) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 8177645701663880) (lf 12662659117064) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17073763371208) (lf 8176261622958088) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 13380115) (lf 214359) (lf 13380115) (lf 13380115)) (node (lf 24878343847) (lf 8739489411272734) (lf 24878343847) (lf 24878343847)) (node (lf 32401366733) (lf 15349719791654) (lf 32401366733) (lf 32401366733)) (node (lf 17343766125) (lf 8174203796737060) (lf 17343766125) (lf 17343766125))) (node (node (lf 49689) (lf 30115938328) (lf 49689) (lf 49689)) (node (lf 49641133) (lf 8739903875619886) (lf 49641133) (lf 49641133)) (node (lf 65385161) (lf 15350798256184) (lf 65385161) (lf 65385161)) (node (lf 65399539) (lf 8386822127777830) (lf 65399539) (lf 65399539))) (node (node (lf 8245948021818506) (lf 14177439071256) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34544647869) (lf 8742242753765440) (lf 34544647869) (lf 34544647869)) (node (lf 117443) (lf 6203737748031496) (lf 117443) (lf 117443)) (node (lf 6849983639570143324) (lf 8319478382252080) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 71179) (lf 197931) (lf 9023586199198828) (lf 71179)) (node (lf 32258743468) (lf 17074673999896) (lf 32258743468) (lf 32258743468)) (node (lf 11688645606021700) (lf 17620541702152) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 8812479994762410) (lf 6625951021549582) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 77335) (lf 202089) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 8883525435584542) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 124627) (lf 14525087119402) (lf 124627) (lf 124627)) (node (lf 17343762993) (lf 7331015810904100) (lf 17343762993) (lf 17343762993))) (node (node (lf 85543) (lf 14591925725230) (lf 85543) (lf 85543)) (node (lf 8740697631) (lf 7894517940256822) (lf 8740697631) (lf 8740697631)) (node (lf 108187) (lf 16246165788732) (lf 108187) (lf 108187)) (node (lf 65400551) (lf 8175029235770410) (lf 65400551) (lf 65400551))) (node (node (lf 62216869) (lf 88088) (lf 62216869) (lf 62216869)) (node (lf 100933) (lf 8882981316911176) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 8596412506852360) (lf 27576901) (lf 27576901)) (node (lf 17346916961) (lf 9020279879662642) (lf 17346916961) (lf 17346916961)))))) (node (node (node (node (node (lf 34309) (lf 17345864289) (lf 8316455798995000) (lf 34309)) (node (lf 6589011471) (lf 14179586563096) (lf 6589011471) (lf 6589011471)) (node (lf 28642218693) (lf 8458432923343948) (lf 28642218693) (lf 28642218693)) (node (lf 30722629) (lf 6696731277808648) (lf 30722629) (lf 30722629))) (node (node (lf 79499) (lf 208171) (lf 79499) (lf 79499)) (node (lf 10770410849977362) (lf 66123800) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 54893253) (lf 15347297571854) (lf 54893253) (lf 54893253)) (node (lf 12814822679300172) (lf 6626363338413070) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 41758343) (lf 209261) (lf 41758343) (lf 41758343)) (node (lf 31748663) (lf 13218612281398) (lf 31748663) (lf 31748663)) (node (lf 6128138514200037396) (lf 14527771484202) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6633810030940430384) (lf 9019865683750948) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 31050256007) (lf 51211318) (lf 31050256007) (lf 31050256007)) (node (lf 8471211551) (lf 7895342573983798) (lf 8471211551) (lf 8471211551)) (node (lf 25475669) (lf 17622165946428) (lf 25475669) (lf 25475669)) (node (lf 127609) (lf 8316179042037802) (lf 127609) (lf 127609)))) (node (node (node (lf 99987) (lf 17694793515200) (lf 7331431348993084) (lf 99987)) (node (lf 14910508559) (lf 47737880) (lf 14910508559) (lf 14910508559)) (node (lf 10890807817) (lf 33340059726) (lf 10890807817) (lf 10890807817)) (node (lf 27577895) (lf 6486174799520776) (lf 27577895) (lf 27577895))) (node (node (lf 10615537167) (lf 198981) (lf 10615537167) (lf 10615537167)) (node (lf 49637013) (lf 6556821374921758) (lf 49637013) (lf 49637013)) (node (lf 32132404879) (lf 14522669618212) (lf 32132404879) (lf 32132404879)) (node (lf 34019318445) (lf 8316450161850382) (lf 34019318445) (lf 34019318445))) (node (node (lf 41760395) (lf 209269) (lf 41760395) (lf 41760395)) (node (lf 16524801579) (lf 65099896) (lf 16524801579) (lf 16524801579)) (node (lf 111255) (lf 15349990849584) (lf 111255) (lf 111255)) (node (lf 32408707761) (lf 9023164218658852) (lf 32408707761) (lf 32408707761))) (node (node (lf 27545097) (lf 51216448) (lf 27545097) (lf 27545097)) (node (lf 13219823971502) (lf 8880642975636538) (lf 13219823971502) (lf 13219823971502)) (node (lf 49759) (lf 16386429344872) (lf 49759) (lf 49759)) (node (lf 33484559065) (lf 8319477576945706) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 43330181) (lf 211217) (lf 8600954971672636) (lf 43330181)) (node (lf 32128196267) (lf 50364440) (lf 32128196267) (lf 32128196267)) (node (lf 31329718981) (lf 33887942776) (lf 31329718981) (lf 31329718981)) (node (lf 31773257) (lf 8175711867140104) (lf 31773257) (lf 31773257))) (node (node (lf 12852745) (lf 213327) (lf 12852745) (lf 12852745)) (node (lf 16792833582244) (lf 25005945886) (lf 16792833582244) (lf 16792833582244)) (node (lf 21273161) (lf 16385209064484) (lf 21273161) (lf 21273161)) (node (lf 32409243311) (lf 8316176089247764) (lf 32409243311) (lf 32409243311))) (node (node (lf 15281266963606) (lf 221565) (lf 15281266963606) (lf 15281266963606)) (node (lf 42429610554) (lf 8457466824130606) (lf 42429610554) (lf 42429610554)) (node (lf 25473609) (lf 14526162962482) (lf 25473609) (lf 25473609)) (node (lf 64874163) (lf 6697697377021990) (lf 64874163) (lf 64874163))) (node (node (lf 10492234942923786) (lf 65095288) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 17070649) (lf 8739906291539008) (lf 17070649) (lf 17070649)) (node (lf 52837) (lf 6694807132445704) (lf 52837) (lf 52837)) (node (lf 66451131) (lf 8597929704060976) (lf 66451131) (lf 66451131)))) (node (node (node (lf 70153) (lf 198949) (lf 9021519246172228) (lf 70153)) (node (lf 15183667759) (lf 17344989535256) (lf 15183667759) (lf 15183667759)) (node (lf 54367883) (lf 15349711927304) (lf 54367883) (lf 54367883)) (node (lf 28628523) (lf 8317823746088968) (lf 28628523) (lf 28628523))) (node (node (lf 7400970914441363) (lf 207763) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33200369319) (lf 27690310686) (lf 33200369319) (lf 33200369319)) (node (lf 32401365705) (lf 16246160021542) (lf 32401365705) (lf 32401365705)) (node (lf 15195755057) (lf 8174478674646052) (lf 15195755057) (lf 15195755057))) (node (node (lf 22051) (lf 99864) (lf 22051) (lf 22051)) (node (lf 66421437) (lf 8741140826210350) (lf 66421437) (lf 66421437)) (node (lf 6237280849675981850) (lf 16383603694648) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34022484693) (lf 8598065800838182) (lf 34022484693) (lf 34022484693))) (node (node (lf 31856089771) (lf 17338547059736) (lf 31856089771) (lf 31856089771)) (node (lf 34544646833) (lf 33873262656) (lf 34544646833) (lf 34544646833)) (node (lf 118435) (lf 8174062599686152) (lf 118435) (lf 118435)) (node (lf 34023009005) (lf 9023440707180592) (lf 34023009005) (lf 34023009005))))) (node (node (node (node (lf 69253) (lf 34560406257) (lf 8175855748545592) (lf 69253)) (node (lf 14911036967) (lf 17065815596056) (lf 14911036967) (lf 14911036967)) (node (lf 8036082504795268) (lf 8881882342146124) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64344805) (lf 8385581150655496) (lf 64344805) (lf 64344805))) (node (node (lf 53288587) (lf 205107) (lf 53288587) (lf 53288587)) (node (lf 49114803) (lf 14179339115550) (lf 49114803) (lf 49114803)) (node (lf 62241485) (lf 15349713500174) (lf 62241485) (lf 62241485)) (node (lf 32408721069) (lf 8315625528123406) (lf 32408721069) (lf 32408721069))) (node (node (lf 6564361) (lf 205711) (lf 6564361) (lf 6564361)) (node (lf 31748633) (lf 52516936) (lf 31748633) (lf 31748633)) (node (lf 8600134121530564) (lf 16247771682858) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246385) (lf 8175715625236516) (lf 32409246385) (lf 32409246385))) (node (node (lf 15828877395078) (lf 13770118172736) (lf 15828877395078) (lf 15828877395078)) (node (lf 11193036841708590) (lf 8881054755629110) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 32815701) (lf 15972899016766) (lf 32815701) (lf 32815701)) (node (lf 6777925770117435480) (lf 8316453919946794) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 9703941) (lf 197891) (lf 8598068753628220) (lf 9703941)) (node (lf 23802500751) (lf 14593515615256) (lf 23802500751) (lf 23802500751)) (node (lf 5911824443228325896) (lf 32267886676) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61198023) (lf 6627324605788168) (lf 61198023) (lf 61198023))) (node (node (lf 27829018251) (lf 206149) (lf 27829018251) (lf 27829018251)) (node (lf 64317077) (lf 7893827524258846) (lf 64317077) (lf 64317077)) (node (lf 8389164252632206) (lf 15348377084964) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8882986311850156) (lf 8386956345506830) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 79509) (lf 214393) (lf 79509) (lf 79509)) (node (lf 33738290867) (lf 7471617203530798) (lf 33738290867) (lf 33738290867)) (node (lf 114375) (lf 15971284734000) (lf 114375) (lf 114375)) (node (lf 34557239985) (lf 6274935152992294) (lf 34557239985) (lf 34557239985))) (node (node (lf 14961161) (lf 54101582) (lf 14961161) (lf 14961161)) (node (lf 13150432353438) (lf 8883529193680954) (lf 13150432353438) (lf 13150432353438)) (node (lf 114383) (lf 17623379935336) (lf 114383) (lf 114383)) (node (lf 34559341241) (lf 6697698719199280) (lf 34559341241) (lf 34559341241)))) (node (node (node (lf 3936775) (lf 202005) (lf 9023579756747836) (lf 3936775)) (node (lf 32123997839) (lf 16519547359256) (lf 32123997839) (lf 32123997839)) (node (lf 29180138121) (lf 15346759126024) (lf 29180138121) (lf 29180138121)) (node (lf 33481412297) (lf 9020136803563528) (lf 33481412297) (lf 33481412297))) (node (node (lf 21258767) (lf 201041) (lf 21258767) (lf 21258767)) (node (lf 93751) (lf 7472302250819614) (lf 93751) (lf 93751)) (node (lf 15192072777) (lf 14522670142502) (lf 15192072777) (lf 15192072777)) (node (lf 16524813913262) (lf 9020138414176276) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 15897) (lf 25812566040) (lf 15897) (lf 15897)) (node (lf 50690747) (lf 7472854154121262) (lf 50690747) (lf 50690747)) (node (lf 23368217) (lf 16246163167282) (lf 23368217) (lf 23368217)) (node (lf 16808995413) (lf 8386547249868838) (lf 16808995413) (lf 16808995413))) (node (node (lf 31587130027) (lf 23126883352) (lf 31587130027) (lf 31587130027)) (node (lf 33849917) (lf 8740318608402496) (lf 33849917) (lf 33849917)) (node (lf 58983) (lf 8594763239398408) (lf 58983) (lf 58983)) (node (lf 129661) (lf 8316592164207664) (lf 129661) (lf 129661)))) (node (node (node (lf 19149321) (lf 207141) (lf 9023170124238928) (lf 19149321)) (node (lf 29655601) (lf 17070915889176) (lf 29655601) (lf 29655601)) (node (lf 14651005509) (lf 15971274248200) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 8319473013542920) (lf 62248651) (lf 62248651))) (node (node (lf 18977855382532) (lf 217441) (lf 18977855382532) (lf 18977855382532)) (node (lf 24608853655) (lf 8459663699918878) (lf 24608853655) (lf 24608853655)) (node (lf 16520780028104) (lf 16797526452262) (lf 16520780028104) (lf 16520780028104)) (node (lf 17343765097) (lf 6908253586874404) (lf 17343765097) (lf 17343765097))) (node (node (lf 87715) (lf 27431622732) (lf 87715) (lf 87715)) (node (lf 96941) (lf 32257925166) (lf 96941) (lf 96941)) (node (lf 128733) (lf 17622164897848) (lf 128733) (lf 128733)) (node (lf 34021427925) (lf 8319477040074790) (lf 34021427925) (lf 34021427925))) (node (node (lf 62216875) (lf 25814925336) (lf 62216875) (lf 62216875)) (node (lf 17618139969720) (lf 8739769926326344) (lf 17618139969720) (lf 17618139969720)) (node (lf 124611) (lf 6203875186985992) (lf 124611) (lf 124611)) (node (lf 9024618900871356) (lf 8316180115779634) (lf 9024618900871356) (lf 9024618900871356))))) (node (node (node (node (lf 99973) (lf 34560402113) (lf 9021517635559480) (lf 99973)) (node (lf 8468059687) (lf 13218583964696) (lf 8468059687) (lf 8468059687)) (node (lf 54366919) (lf 8883531609600076) (lf 54366919) (lf 54366919)) (node (lf 62245573) (lf 6697143594672136) (lf 62245573) (lf 62245573))) (node (node (lf 88709) (lf 198973) (lf 88709) (lf 88709)) (node (lf 63796915) (lf 17065557159966) (lf 63796915) (lf 63796915)) (node (lf 6020121941324106766) (lf 16385203297294) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34020383461) (lf 6626913094231054) (lf 34020383461) (lf 34020383461))) (node (node (lf 5047131659050690568) (lf 216433) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33470902967) (lf 54089806) (lf 33470902967) (lf 33470902967)) (node (lf 61017) (lf 17620550615082) (lf 61017) (lf 61017)) (node (lf 34557255377) (lf 9020140561659940) (lf 34557255377) (lf 34557255377))) (node (node (lf 14962213) (lf 15418975371328) (lf 14962213) (lf 14962213)) (node (lf 25954184879) (lf 32260022326) (lf 25954184879) (lf 25954184879)) (node (lf 66437853) (lf 16385215880254) (lf 66437853) (lf 66437853)) (node (lf 6777925769845846072) (lf 8175853869497386) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 18106885) (lf 203659) (lf 8317006091683900) (lf 18106885)) (node (lf 32124526247) (lf 13769684058136) (lf 32124526247) (lf 32124526247)) (node (lf 31325523653) (lf 8882984538136672) (lf 31325523653) (lf 31325523653)) (node (lf 62770855) (lf 8175436989231112) (lf 62770855) (lf 62770855))) (node (node (lf 27829026447) (lf 214345) (lf 27829026447) (lf 27829026447)) (node (lf 48581269) (lf 6768202486936606) (lf 48581269) (lf 48581269)) (node (lf 10892384841) (lf 15349719267364) (lf 10892384841) (lf 10892384841)) (node (lf 15195741743) (lf 8319473818849294) (lf 15195741743) (lf 15195741743))) (node (node (lf 113341) (lf 221561) (lf 113341) (lf 113341)) (node (lf 33738815147) (lf 6768204634420270) (lf 33738815147) (lf 33738815147)) (node (lf 102039) (lf 16383601597488) (lf 102039) (lf 102039)) (node (lf 9023792654426288) (lf 6908253855309862) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 27554353) (lf 17072537792608) (lf 27554353) (lf 27554353)) (node (lf 17071677) (lf 8739493974675520) (lf 17071677) (lf 17071677)) (node (lf 6345578553394901072) (lf 16799286225004) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 9024343486083256) (lf 8386548592046128) (lf 9024343486083256) (lf 9024343486083256)))) (node (node (node (lf 43848327) (lf 211225) (lf 8177093504442430) (lf 43848327)) (node (lf 8385998717799566) (lf 14183613110296) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 7614145052117128) (lf 15348101308424) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8742248285587656) (lf 8386955540200456) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 41521) (lf 217429) (lf 41521) (lf 41521)) (node (lf 8470160935) (lf 8879677144858654) (lf 8470160935) (lf 8470160935)) (node (lf 6056785156821784648) (lf 14524549197862) (lf 6056785156821784648) (lf 6056785156821784648)) (node (lf 16455422287022) (lf 6626091413294116) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 49695) (lf 28496930840) (lf 49695) (lf 49695)) (node (lf 49641133) (lf 8458291457857582) (lf 49641133) (lf 49641133)) (node (lf 65385173) (lf 15349724510264) (lf 65385173) (lf 65385173)) (node (lf 13097123769010260) (lf 7331290957248550) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 6556273527833738) (lf 13215362726936) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 33849905) (lf 8741143242129472) (lf 33849905) (lf 33849905)) (node (lf 118501) (lf 7328538151626760) (lf 118501) (lf 118501)) (node (lf 17346910781) (lf 8317829114798128) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 26879528068) (lf 202023) (lf 8390129521055848) (lf 26879528068)) (node (lf 32397157037) (lf 17072526508056) (lf 32397157037) (lf 32397157037)) (node (lf 11688643994620996) (lf 16385201724424) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 62772907) (lf 9023435338471432) (lf 62772907) (lf 62772907))) (node (node (lf 55913093) (lf 202083) (lf 55913093) (lf 55913093)) (node (lf 8668436978558102) (lf 8742238190362654) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 43603) (lf 14523744937002) (lf 43603) (lf 43603)) (node (lf 17343765041) (lf 9019315927932964) (lf 17343765041) (lf 17343765041))) (node (node (lf 45435525) (lf 13767291998254) (lf 45435525) (lf 45435525)) (node (lf 97855) (lf 6768205708162102) (lf 97855) (lf 97855)) (node (lf 114331) (lf 15352409923644) (lf 114331) (lf 114331)) (node (lf 8883537143515348) (lf 6697148158074922) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 31859237549) (lf 30109909016) (lf 31859237549) (lf 31859237549)) (node (lf 101059) (lf 8459669337063496) (lf 101059) (lf 101059)) (node (lf 117349) (lf 7329775102217224) (lf 117349) (lf 117349)) (node (lf 9024618093459644) (lf 6909217538604082) (lf 9024618093459644) (lf 9024618093459644))))) (node (node (node (node (lf 99975) (lf 34559345345) (lf 8390123078604856) (lf 99975)) (node (lf 14914706987) (lf 14592978742296) (lf 14914706987) (lf 14914706987)) (node (lf 54365831) (lf 8459670142369870) (lf 54365831) (lf 54365831)) (node (lf 60132005) (lf 8315624722817032) (lf 60132005) (lf 60132005))) (node (node (lf 12328459) (lf 201023) (lf 12328459) (lf 12328459)) (node (lf 48588453) (lf 6767377853209630) (lf 48588453) (lf 48588453)) (node (lf 28105873039) (lf 14522665423892) (lf 28105873039) (lf 28105873039)) (node (lf 32408705709) (lf 6697969033705486) (lf 32408705709) (lf 32408705709))) (node (node (lf 79507) (lf 200053) (lf 79507) (lf 79507)) (node (lf 8471737907) (lf 58808416) (lf 8471737907) (lf 8471737907)) (node (lf 111315) (lf 14524551819312) (lf 111315) (lf 111315)) (node (lf 32408720081) (lf 8388196248887332) (lf 32408720081) (lf 32408720081))) (node (node (lf 12865033) (lf 17068242825280) (lf 12865033) (lf 12865033)) (node (lf 25684700831) (lf 8738943413551162) (lf 25684700831) (lf 25684700831)) (node (lf 113365) (lf 17620560576592) (lf 113365) (lf 113365)) (node (lf 34559356601) (lf 8177090820087850) (lf 34559356601) (lf 34559356601)))) (node (node (node (lf 51712645) (lf 209815) (lf 8388199470112828) (lf 51712645)) (node (lf 25681548967) (lf 15418957791256) (lf 25681548967) (lf 25681548967)) (node (lf 31325523593) (lf 33881651296) (lf 31325523593) (lf 31325523593)) (node (lf 119401) (lf 9019861925654536) (lf 119401) (lf 119401))) (node (node (lf 14179607584394) (lf 215373) (lf 14179607584394) (lf 14179607584394)) (node (lf 64322213) (lf 7894102402167838) (lf 64322213) (lf 64322213)) (node (lf 21274185) (lf 15352403632164) (lf 21274185) (lf 21274185)) (node (lf 12885191690853422) (lf 6625951826855956) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 5155429569463331854) (lf 213919) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832922) (lf 25010140206) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 25473621) (lf 17622162800688) (lf 25473621) (lf 25473621)) (node (lf 30729779) (lf 8597103728156710) (lf 30729779) (lf 30729779))) (node (node (lf 87595) (lf 58769475) (lf 87595) (lf 87595)) (node (lf 17331158585) (lf 8739768852584512) (lf 17331158585) (lf 17331158585)) (node (lf 15491736383696) (lf 5991119685426184) (lf 15491736383696) (lf 15491736383696)) (node (lf 128635) (lf 7331292299425840) (lf 128635) (lf 128635)))) (node (node (node (lf 52240007) (lf 218393) (lf 8319480261300286) (lf 52240007)) (node (lf 90673) (lf 17344721098776) (lf 90673) (lf 90673)) (node (lf 8177645701662856) (lf 14524541333512) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17074703682760) (lf 8387367857063944) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 39660179) (lf 217431) (lf 39660179) (lf 39660179)) (node (lf 25684176551) (lf 26885001246) (lf 25684176551) (lf 25684176551)) (node (lf 30253883081) (lf 15349988228134) (lf 30253883081) (lf 30253883081)) (node (lf 15195757137) (lf 8385310030842916) (lf 15195757137) (lf 15195757137))) (node (node (lf 25461273) (lf 33328787480) (lf 25461273) (lf 25461273)) (node (lf 34006726317) (lf 27694505006) (lf 34006726317) (lf 34006726317)) (node (lf 17072551995592) (lf 15352408875064) (lf 17072551995592) (lf 17072551995592)) (node (lf 34021435093) (lf 8597928361883686) (lf 34021435093) (lf 34021435093))) (node (node (lf 8245948290253962) (lf 14589757504536) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25954185905) (lf 8882980243169344) (lf 25954185905) (lf 25954185905)) (node (lf 117411) (lf 6485212726839304) (lf 117411) (lf 117411)) (node (lf 6849983639570135100) (lf 8389847126954032) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 11279883) (lf 199979) (lf 9023998516062316) (lf 11279883)) (node (lf 16518490709164) (lf 17349552955416) (lf 16518490709164) (lf 16518490709164)) (node (lf 31864494795) (lf 17622152314888) (lf 31864494795) (lf 31864494795)) (node (lf 121453) (lf 7329638468569102) (lf 121453) (lf 121453))) (node (node (lf 14430743) (lf 199021) (lf 14430743) (lf 14430743)) (node (lf 94777) (lf 33327476766) (lf 94777) (lf 94777)) (node (lf 108179) (lf 15349720840234) (lf 108179) (lf 108179)) (node (lf 15194169905) (lf 8175440747327524) (lf 15194169905) (lf 15194169905))) (node (node (lf 14442023) (lf 45696558) (lf 14442023) (lf 14442023)) (node (lf 8740695599) (lf 8738942876680246) (lf 8740695599) (lf 8740695599)) (node (lf 128715) (lf 16247776401468) (lf 128715) (lf 128715)) (node (lf 65400503) (lf 8315766725174314) (lf 65400503) (lf 65400503))) (node (node (lf 8316454742348964) (lf 12805191785496) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 11428729413) (lf 8883531072729160) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 9018624975064072) (lf 27576869) (lf 27576869)) (node (lf 17346916929) (lf 8319478650687538) (lf 17346916929) (lf 17346916929)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec81da6eb85567168646417a2121a441db0ec9c368809c8a1e2808687e83fa57b9cd67338fb20bc8c020f49c1633381da2808a0672d87ee20988d63448eaf482907244d8699076c3b270da202722808687e83fa57b9cd67338fb20bc8c020f49c1633382ce48f836e0ce9cca6fba20634291fe481906241b90fa42792420e28eae001801618781d9881cc6257b9cd68809c8a7338fb23008cce0b383b20b58db28418cb23c38eae48e906243e905e0e2864203f9ca66e4849a87c61fb0ec9c360b5a1f9880c3b270d82d61589c6a02183f687ec2f6309836e73255ef57b83d288161f302e831d879c3160c680322f083bd875cc6273255ef30e82d6879923e70582ce0ec9c3615f9c8a57b905e43e85724189c6a44b878a1a355ef7058646880523f70583b270d95ee103923e02e9b9148fdc160ec9c360b5840257b84120c78c6e734512b41f920d43bd27243950a741b90ed426ccce0e1506b3548cda3378b09417c38633383fa733462343a854b49d90fd0ecc3e242983b272984660b5862287943b342983b248f8549188e1d66eb8c3a73583e2429a1be30988b287e909a71a9cca3c58bee2eba1ce70583b272d806a1fa82d60c6831e02680ba6e480fe44a862272985d271681ba39f801a3a9906a417512b167a1d66eb8c3a73583e2429a1be30988b287e909a71a9cca3c58bee0ec854a72985d244a61cf0b5845684282f62eb8bb287343b30f882d60b382d27059c5a115a10a0bd8bae2ec831a14783b1842c01e008831e2f083b548fc3e20b5863a1889c1611583b20eb8bb200882f5188c64219486210ecc4560ec462387c9c59152e1d66eb83e286f9cb68829cd62818c0e4269c6a0b580860bd8c2630c9cca7338f168858622722854a44adc5a39fa21e3a9911241ad27248e46236eb8a063039c6a1d98fb23ab923e41a912a8428621885cc327338bae8829cd642983e24269c6a0b5859e16883220c69c5a02e8402115854a6e49c1672280fe1d98fb28858691887c1ba14357e710b97e6705621b41c911d5f9c40211284465f9620730ea205885c382884e1e244b620f0b582f5882cc3a0f8a2070b5a1e5880c55a71661ff1fb809630f881d87eca022819cb687dc7ee0258c3e20850a74299bed87cc54a72250a70f8909a71aa1ee0d29cc941dd07642961ef0f8a1eb0b58c26879c0860bd61e349c90f9875c3e20b5808e8759cce30c82f5877d0ea876d27644561d702383e24269c6a0b5857a15585867229c5a7358fb20b48e7e30082f62eb8bb23099cca3c58ea248e9062444834a6fba1d6144863a1919c1604483b9875c59e168831a1199ca5874c26672261cf0c780320ed61cb2aaa1c72cf8a25870d252455509b0b5a1be72da1c200880560239bae14f85721589c5a7359c8a0b481ba39f8a06077909a4189112146863a191863e7059ca611683ad870e1be72d82d60bd856e14f85721588bb22fb8c326eb9c5a7359c8a73381ba28182d239f8fb23aa923a4189112146863a191863e7059ca611683b186fc2d60258c3e0bd61bb481a04f49490d580bcc0a01982e96e3ccf604883b95f9db92734811a33b83b5430d0fa49c91fd359cb262a98b7d357cd5e2ec8d65060d292430417f05f803206057d36e397d25f6897a5f957d326689865f4542f183861e50b5c1f707a01a801877280b5c1f707a0821d9a0b9707c77e1e4a04d700dc8a736879271a5b9b3fd8ffe5f05b8f269898e25f980d620cf126205b831fa806e20288026e0884a2819bad6e0dcd62129cc1620cdde3e998816dfce8a3078eed56ed5ba6df9c0e1039b8d6dfc4221029b7d56edc2e6e0843a70051730468ce20ef508742191726e6843a7075173114843e6df50877039b8e1109cad420cc6e3358dad330ccc256e8c8656d4a37499926a420908645c90be2188a3608b61b748c917157bdbee70d84067054cc33228c8e57b4cbf3308bae32f61b32d689f22a98a7586bc3420ca9bcd86acb5a2ad90362e061a72d689b62318959868c23a0a2619f2d7a151866c88e21b8a75865ccee36861936959a5229d618f33c83b5862c75a65c618785d8d99860c68685fcf963e48be984de1360a688bf093805122cc8be29188b185ec7ee2868c362096173100814285c617733a8ce62c261734e8814a4ee616f08f8242014616b475a16749f91a5858d27e475615f23088e9856c8ce259519b4219199855cb5e20b88c626c8959854c82e258614f20b8b5a26f8959852cb5a2728b2a2de61473e38fe9850dbde709834a70e4dab33b83bd369cdaa2f08da5467c3ae0ed824633c8cf62c2467b4549276467467719e8b0619d613f3338d0984ecc4a3348d7584dc206092829984cc49e0c9612f3078cad350cd223508be984acd263518be9849c2520a361232a886123c9611f3728dbe821611b84695aa5eb82a6521611b843a11757882a253b611308e828d843c2be0ac93c9842dbae0889c69841dcd27338dc270d410f04381162c261030b3843e1908385) (ReplayFast.packedGroup 6 0x13fc1da6f2a28a0159cce0769bca1519cd6304802618e82c60ba90d6494913213f9c1619686627229ca63ec876e1a444ff435925248190ce49c90fa0159cce0769bca1519cd6304802618ea2560b882c642684021999ca61ef865672284fe3ec8db284f465f87890cd015c0261978246015466710e842e4179b9202e9bed197c02689581da6f282c6336865e19c8f8e1999c8a7059ca615085466eb9cd60198c120ba90ce437927247390fa457a1027348e1e0fc81da6f29cd63048d563578c2e30688d672d9b82732405763598da5f98055493d1ce457482711783b5015e2560fc82e20158ce220981120ed4827338a2560769bca1159bee4938d5a3068825493c1da6f28e42209c33673240578a080560079c16009863a89582e214e86821ef882649390ce49c90fa13f81da6f282c6100847688b8385493c1da6f282c64939cca3068d5a2f08cb23d49cd630482e9209c1da6f282c63908e1e7329cd24938cd2433927243e83861008436209628304d80fa705802618ea2560769bca0b1a2823578e423879cca7348cd20e3910249490d6493a28b01985426eb524f076924e6f262870b182e98a0c13663598da2d2810d89fc54209c627b0ba9b8f435925244c86955f9c9062478b09491c3366fb505f100842e209c3166fb404f8788389009c1da6f285467358c121509bae019853a722a2560b882c60ba90ce49c90e643e9246009853616785b616e9ca66fb804e70583ca044a26a0eb97e633b845e7349b9231481cb0288301013c42e19083860e08b9a0048301009c1da6f282c630480660ba90da48790a20b881b60728522077804e009804263598da2808a0672d88264179c15209c3ca89a9b8e2ec8cf220989162c2505f2819cb60769bca0b18c1201982ea435925244c92064178c2230b9cca7338fb21a5869a89686421d89cd272984761d3505f2819cb6280804e00981da6f28c12209905e2359cce3eca2773338d1189bcc5a2fa626b0f283b9896cdb6896524789585426eb853a7228546735a26e3c385260769bca0b18c1201982ea435925248190da487924689a9cca3c49cda1f4863589cc836014626f39e8bd22ed81da6f282c630480660ba90da48792463a88ea63e78faa3ec8a067369cce72d8e4a2468d5189ace7a2f18bb60769bca304a26a32c8f0e3d68ea23ea9cd989ac1da6f28c1236c8e2a3909cd27338fb289662570b881da6f282c663598da70d832a0d69bee73285ba318832200d80c6030a25614d85421518bb63a39bae7358a760198c120ba8f624378cba4738842866915e72d88071fa8a06201625770d81da6f2832a6fb85ba0b8835a7328c620c880ba6e4803e0c684020b1863a14b85421519bae7358066304a26670582ea0ea90ce4358bea49c925230690fa44ca25673362670b180fe0e0910249490d60ba62630b88bc22f48326897c03614d6103334a101142cc2a0769bca015806e0199cb66eb87ee2868509841dcce734a106896ccca342625718e81da6f282c64269c16198865a7299c8a1da8fb21a46253435a24f49491321a3624b36c8d51891caaa29d62433d49c6988fe19a32d623b3848cb588dcc620b681da6f282c663598da0ba8bee3028c123059cce7359cb63a287ee2fa8d1e32c8cb63cca19a17780c20c8524f0b18bfe0ba51fb031832141fc09285e4f7b41f924d3dacf6a2928f79096d25247e4257096825601442670999bad418d0fa418912e1a662332d08fe188bccd2734622b18e869e1a39c89880c63a1a361fb3a29cd5591cc3235555ef4949131492cb4a3fa42870a1817109bc1121ac826e0989b8e0ee923f33c8b09444d252481505f2808a0672d8fef1fb850b24688250ecc7ea3038a0620241db02181d90bdd27244441db0769c6a8809c8a57b9cd60ec9c360b58fee6eb905e7338fb21429cda3f78dee14f9c5a0b48e7e06e923e4189112146864670582f630982f239d9645142d5ee73581da71a850a39f9249142c1da71a850a492c53e716450b41795ee735a2027229cce3ec8c023fb9bae0769c6a0ec9c360b4850a06e923e4189112146851618e864618f859e7059ca61f0924a3098c3e7329cb637987ea88a9cd2123874d492e2027228fee6eb81ba0b4850a48f9062444851a1919c160b582f70f482f541dceaa0779076492523f57b9cd68809c8a4179cce3ec8c023fb9bae47f923a3aa8a022819cb61fb8c3e20988d687e8d123339c15417cfee6eb81da71aa20272295ee73582d630c82f60f5853e705923e71682ce1918e7e06e851a417911a494910188accca3128d0a2ea91fe49c91e93fbc1da15b9c693f7cfde2b78fed889d0fa418a22344b868d885c0be29d62071fb882587ec7ee57b9cd68809c8a7338fb230083b270d82d663598da3448d163318db2379a1067328c562fa8cb232d8ef621b8e962bf8d9e3668492256515b3158cb5427cc5632c5073456906f4879245076c3b270da202722878a57b9cd6021a1fa0f483fa705923e73382ce)) (q (ReplayFast.packedGroup 6 0x16b80fa734846211e9c166e4865202880fe0c090ea49d90fe0e040fb0099c5a0039ca60999bee16b8b9a2e98cc610081da6f282c63348cca7059cce0b7845e0f3850a6e480a20c090ea49d90660f1863a18f83ba72280fa00681ba1609bad0f1c4020769bca0b182666fb8b9a0099c5a0039ca616b8cd2705845e6e480a20c090ea49d91162e88511099c45611ba22e70540030039ca6100802671681da6f282c6000826616b85a26fb9c6a115846e11a9c167349b921948c4a03f9cca0e48f52440a2924949cce435a105099cc460769bca0999cd211b9bee3139cca3078e2a0cba24232c42672e7800e72984020099c5a0769bca0b18c526fb845611a9c166e4865203f83924409252098d11a14440030989cce099800273442670039ca6100802671681da6f282c6118846e11e9c166fb9b9209985ae02891024298301000c262733800e72984020099c5a0769bca63598da000927643490fe445826670582de1df863e72283c609b477f0099c5a0039ca61159bee16b81da6f2871f0b1850e0fbc00a0ba42670b1865242641cb0039ca6100802671685a2417877e70586521c740030989cce10092160009cda36e8d71000d0ea0769bca0999cca3078e563d1800271a832e8a29bed000cf463958c1e0039ca6100802671681da6f282c632c8c626fb85ae0c08002072856a72242670769bca0999c6a15a9c8a072806615d9bad099c1da0d89bc9098c1da6f2850a0989cca0729c8a0d8a179098c50a0159c8a072c02671681da6f2800e729863e10082c60ba90ce49c90e643e83860999c166fb845e16b81ca6e440570fb8e4230a8fda3558cda35798d663682625f940130c080120e4400f015800e70540570769bca116847e70d832a6fb400f0769bca0b1800e49491021f39c360ca9bee126849687e400f0099c5a0769bca0b190d647b8056483846611d9bee734832e3348c5271a800e735a10688a9ccd003c2c639f800e0ba61070769bca0b1a25d483c05644690d60769bca0b19c360d4832a71a9bee12684967349b926e0910e450920e8749cce841a256735a25f15da02e6eb62570769bca0b18fb280b9c8a1599bad874c02671681da6f282c68959cd639f82ea00280661469bae191a1d1895c1da6f282c688ac50a0ba4057446802671681da6f282c62e58c1273580566eb81ba1468646722a22a70d835285e622b0769bca1199bee0cba17b15a9c69015c1da6f28c127358c0a7338c1672d8092246a179003c00e2ea40270769bca0099c6a015835270d560f020805157bcce204483de0ee53df318a2951f3c47688b81da6f282c610084720e280fe6e4465b0078135015c0560099c6a0769bca0cb83626fba256732455331b8e1e367454f30a8fe1099c40211586667054057099851e01544ff57b90d5015c056099863a0099c6a0b881da6f2832e0d89bee7328c620c6845670593de43e927244b876288a405772980560099c6a13f855215387cd154c1da6f2805672984fe1549cd6304826618e80260b19bae166806619682ea70590ce49c90fa4f7c02671a82e20769bca0b1832e0d89bee7328c62875831a6e4840203f8381154c02671a85521f3dc8a1d9960e18293dd13fc51e099dca6015802671a82e20769bca0b1832e0d8a2826fb9cca705a1d66e4843a03f8266722876619093da0e0860a43f927644f84fd099c02671a81da6f2832e6fb83627328c6289780560999cce8a48e423068cb62ae85523db87ce141625f0b88e8e178a25e0c86283015802671a82e20769bca0cb83626fb9cca318a2818a5c0ba0c96293390a28f306a28b3188cb1099c1da6f280560099c6a0b882c60cb9bee318a1d66e4a2827058cce03f843a0e2910249490d680b82658a0c4560eb80320c762570b885d231884660c661fb7349b926e0ccd211080fe0e240578a09bee015846a02e9b81875c46a318a1f16e0c02671a82e20769bca0d8a1d60c740578a09bee0f29c166e4805610e84426e09ca5015c3ca70580fe0155b837348c6e89540570099c6a0769bca0fa9c8a8a09bee01583ca70582e20b183627328c628959ca61d986420e0910243e925249c90d644b9b821a4806e0fc9cb673387ee3088fb287e8be98a0c02671a81da0cb9bc989ec17202d8a7544dd21e44d62373158d9d015c02671a81da6f2a236015626303f84320e262370099c6a0769bca0fa9c8a0fc9cce3028cc62f083ca70582c688d82ea001a2567298766190a2260e362570b88466174831988dc3ea7228cc60769bca0b190ce49c90fa895838e18ea235895cbc20b880fe6e480ba11a831d88dccc60769bca0b1838e0e286421009ca6174a2616e0c02671a81da6f282c60ba8bfe0cb9cca88d9bed457cb26289505f0769bca11580570cb9bed009c0261478055209c11a209471b2d28fe1199c1da6f282c6840838273480fe11e9b91195cb9a0c044ff09e8719015c05673381da6f285467358c12009863a89582c613f83ea7228fb289e81da8a29bc9) (ReplayFast.packedGroup 6 0x25749572d78955258cb5e25849672d789656f2c1da6f245370b885350a5cb620a5428b2d882890a3cb620a351572ac915557bc2de57b61d70b6a1d5873c3c2873614b2aca1498a6c98e8a662f32cc8b832d68ab22e062ef3fc8bed8bacb5a2ad8b818b9cb322d68ab22758b7d8b8c0a6038802205d62df08e82121d1829b2d88299844cb628444a272ab8b3e27c81f228962db20c8a758b5c7fe2174a273b68a250a4cb620a462d301c80e18b3cc1e3bba2cb2f18cb18aec1fe16c61fb2cf89f207ca1f94a2cb5e20b8a75479c87e29d51572d6a2b9444d11245551874a291e646151b346c9289203c82a857885e20391798b1cc2632d62c30bf9ec18afcb3621662bb2ca89ca2df62b73b48f6d8accf8a3e18be98abcb063fa516f498916d8aacd2e8aa624f2cba24d8aacd1a2fa6153364a151494cb5a2cb902a2e0511b49491198a9cefe3b4862a3db62a3183a29f3bc8f298a6cc8e03687fe21951674629165854cb6205ba151283c9ee28362972d68b818a2c82a218522b383925e49892298a0cc1a2fa625f0dd9bd542ee1b642e51b347991b1895dce26f483366fd518b4a49189894cf8e1ad8ed23f8505f0b7905d893d02a73542eb27c82e9890cc8e2a680da20a897e218522f48c922d88ecefa3258f6588bc3327095ddb3b88fe970bdc2e79a833277661272d8a125850de760dda141874c9c2867560f8748f2547bc1e258341f707d91ed17ac59a16e8595179c5e629c85e9486d21a3c7622b27b8e9e28461fb3b98a251dfcb621df61df252817d874e16649661cb1b28271871c9f2872619b27b87fe282617b01c8135448d29244861630919c5946dd29246d8a39841c9f28715cd72d689d62ac8b79451d14a4515ccf0748271716cb4a1b98271465d2324655baf40c8b2e2e05b932a68c823ca43ab85f83a9636c7221a987d5635c23a42c4a8f2a3899e2db527b27e8b090eac73a19f868214c83a949acc6232d52433e18fe12fbcb5a2ad8bed486ca3221851ab1aa91a947ecb6247e520f2988a7247ec72a849515f27c915d42dd26242d4ef73be8ef62fa51ef0798051478cb4a3e386c23f851ab3e38fe1469d252490513f3068cb5447c4427e2511727c8a2543fcc1a3554a1f27c8a1d03dc20e20d8a7503cc0f200780f543ecc56306a23943cceba3b58be9439c51e19d4fbf3e0868a3ef50d718c87dd434cb4a3f950bf147867d42ccb621cc82120a350672ae8caa3dd4b972d68ab62e5505f33883b540fc51e17b4fdb147862a17b43ab0ea8be9359c0e222d45af2d685ad2fbcb322e04ba720b88b92e7d27e49e4b972cc903e2e04b8f2198b37469880f49f91691f3d26246a477f1cf82128494667469927e42c45af2ad85ad195e16249e46233ac8eca2fa45af2cb90222e0450b47891e649a43ef2d68d650f1caae3db42eb2cd880e288426f31d8c7229d402733b8d9d004c2da31d91f9003cbda2f080ae0c740030009c360769bca003835a732400f0769bca0b1850a0038bee30882ea01b9cb5003c50a0fb9c6a00483c66eb800e0099c5a0769bca0b185ae146800a0ba8c1209b45af0099c5a39f826f15d9cd5003c00270d800e729826e722876a004858389391190f1c00270d850a13683c66fb83ee71a8c6200484020099c5a0769bca0b1806606ea02e0ba9cce2e38b922e58c121469cd64478f524878cb24868e1235c9cd1142c00e729800270d826e722876a004a2510fbc00270d81da0d49bc90f6d1e642f426f0009c360769bca09b835271a426f004802671681da6f282c615a9cd63048e7e1599bae01981ba09b43c70009c36076832a6f2426f0ba851a099c2f643342633068cb1072cc1e32c40fb308a19a32e40573068d59004c00e7298026716865270582de18f9c8a0f698d6636826d000c00e72984020099c5a0769bca0b180027358e7e004865218f9c16722845e11584626e49bee73480a216b8c520c090ea49d911614581ba6eb832e1599c69004c02671680027358e7e0769bca30484020b1805670580126fb846a0999b9203f83924409252435911a0fb8519004c056705802671680027358e7e0769bca0039ca610082c616b8512447921e43c910603e9b9211e9cd23348c5200440fb03f80a21958391015c02671680027358e7e0769bca0039ca610082c611784561189b926fb9cd216b80a231485128778301000c1da6f280fa0008bee3058c0a2ff9cb67339cca39080560f38ce22468d59015c0fa000800e729802671681da6f29c1619481ca6e4846a6fb805616b91024948261015c00e729802671686520769bca03e80022ff9cca3029cce10086660159c89098cb960b18261072c00e72980267169c1619483c60769bca03e80022ff9cca3029cce10082c604e80fe12e83928a490fe3d48f4649d9c6a736913e07243c703e80022e3800e72984020099c5a0769bca0b1846211b847a7059bee6e4865216b80a203f8302188839103ec00e72984020099c5a0769bca0b18b9a0999bee))) (q (q (ReplayFast.packedGroup 6 0x27690cb39d894a39950c72cf8a1d41ecb3e9284ac743291964318b56051882a41e8ac624b64ff84a8fe593ecade2b8868193dc8ce01464f333788d193bcaaa22e639f020a39d22fe4d60a5829208388bd93ac10a05e63eb266a3e9939c23a2d18271938c72a1f864172d2a4163f864df0948291936c2ae4ea64d709282060a361af092a1ad934c20647e64cf2d286da932c23a09c64c725289e124cc8c224c64c334e8fe592fc39619d64bb3e3867d8a6c20e8a664b72a18a9a525641b2caa419218cb5220a88613f0cf823418fc192ccab22758b8992bc16e0a464ab2f48d59929c23e2348b09928c2461a98271927c2ba4f3649b3bc960d925cef25cd6493293a295923d7623fe9755742c4221098416742648b06f8219921d4f6920c29e57a647f51982a656164732a4a47191ecd3a0ff6477024a20591cca862a894d521dc89a21d8a7591bcc5e3168a75615c98a2e34a975378a96615646b53a829e577646754082a657d63f3307a3f1918d00e57d44ff13f8699917cd3634e8135916d4420a7955d915d57e0a79461914cb621d75b736dc8fb26de644f1ff8a0d912c29e53964473c9850b1428b4d910cef2513643f3bc972990ee43a4f282ae53b643b0aea4370a795e1863c67e863867590cc29e580642f0a795e58e9c7fe8e9642b2718b85417c3de41764271c9a4230e58681907c3a62fa560f2a18e9e2c7960d906c9d22e164172c18271904ca462de640f8f688a9902cee23f763cf18b8efe8f364073a78f25900c02203963ff1cb87d9006d16200663fb04680518fdced23da63f33068fdd8fbc16e25963eb34188f18f9cbaa453564733896458f8c1120ed50af44890ad8f7c0ae8b463db01fa2058f5c7f62c263d330e8eed8f3d03a41963cb1ffa0658f1c306014437b1878c8613680d20de503f2938a4a1c8903d8f0ccd62fa45e7179858e8738675368c46e36863bf0d59f718eee28645890e18edcff28eb63b330b881d093c24e05682898ebcb328a563ab051a3098e9cb1a857a2f628263a33e091bd8e7c08a288639b29a88b98e5c82e2556343341a342239639302288198e3c29a055c15605880518abcb4a8ab4b6f02e8b6d8abdc5a1b9a2ad8e2e16e09c46b73e386b63fa638730fa2058e0cad609c637f22ba37b22ea377308a373022a2058dbc82e278636b2a9a1f98d9c6e63f94b8f1ff8b1a2e38a0d583d60e284636307c8a218d7c08a20751b346c8fb98d6c166868635704281358d4c9c28c4634f2ac8b7d8d2c212868634723ca3432b28fb98cfc57615a82718cec07e039633309186c23e3a3318cdc0a603963333f98fe22c28c2a3378d598cbccfe23e632b3c085263a54a3b0438135218ca3a86d886149fcaa649f63272fa88ca36089558c8cf96209631f09482998c6cbc63bb62632198b372cd8a09082c20a898631701c813600c80e5253e17625388d18a7c6128a7631320b89598c3e2b23f8630b20a892d8c1c07e206521b32092198c0cab640d8b8949dc21649d62ff2ad90362de62fb2ad90222de62f746091ad8afca0e85991d62d352372c687fe8af8a0d466d19a48d629b081805189acd063816267293a1a1898c522073625b30d881d887c8c625561e72ad91b72cc8b7d211cef22a289ee3a78b1e848925649691b68598846282616b2c38ffa3a78b4e85a8a1186bc206073618b28aa1fe1664517099851584dcc22207610b8428f1d84ccc82219610b28c885980bc07601f8a2150bc0b229d52932b78a1d49fcb262de5277082805149cc40e8994a372a78a35498cb6284d519f0b7919d497ca828a652332d8a18903dcb6203d52230b7a1e5487cbf289652130b7a2690b2c2ca8985203186942d47ac33e86b42d30b4a21d426c2ce42651cf0b7a109452c2c680b4b6f0b6a131145c2d214545130b48511146c2d2146450f0b4850d0c0c2ca0c0438b0b383890e0c2ce0e0438f0b3838d0e1c2ce0e143930b38391200c7ea200480b1fa880924bcb5224b4a1327b8a11282c9ee2824b4f2d38b6d09fcb5609f49372d4893524ccb5224c50f745290f5454d27645451cb49d9201460d232460509748c909541ed26241e51c7498925d46ed27e46e517b49f917946fd29246f51434509221458d142458508b4739089428d21e4284bab49c8ba9470d2724844bab47a8ba92b3d1ca2b351bf4708acd46ed1c62b34a3b46f8a3941ed1ba28e401b41e8019013ccce0b38fae84f804e47f4a8f2d38a8d848cef28486153270a1516ebcb5a6eb43b301a83b14f7c2da4f75b830b39b81209c2de20961f30b6a1f1868cb6286851730b79171863c2de863615b2d7a15936ac2de36a48171fb8815208c7ee2084e9727e8e95073c9fe07343230b683210c9c2da0c943af0b783ad2e1cb5a2e14b7f2d68b7d2decb5a2de431f0b6831d0c6c2da0c643170b6831528ac9f228a4a2327c8a21234c7f6234481b1fb8819207c7ee207495b2d789592e2cb5a2e243bf0b783bd0eec2de0ee43b70b783b5257cb5e) (ReplayFast.packedGroup 6 0x17ca6020e9a6fe96f67079c183760d799859c1d8e20d898999c0d0025ed66ff0b78f9e2ba8a622d68a420bca6ba161904e8caa6d63dc65bf0f29b71687da1e1f087c696f9aae6dca5c616183fa9bcdada3ec9ac996fda1e1f087c696f833a9bca6c266e66f368787c61f09b729bca6fb161a5c59bce5be0db836a0ce9a1e1f187c26dc82f29bca6f7155a5c59bcc2d62ba8a623a583fa6d6a6e29b5800e63a8fb263d66e36748fb267766d7318a66d9b1cb5e3888da56d6db4a3ec9b5996fda1e1f187c26dc9a4a971858669e8fb20fe9a696dce5aa6dca5be690832e0d7a6c56dce5aa9b89959687da1e9b59b7212fa5aa96fa6e3659833a0da994a9af989996fc32a0d4835666ca6be6315b739b59a1e9b89b729bca5be0fc99599bcc3f269065bf0cb835e0fca6c562dcb5a2d885d2162a6f263398b696f98a59b1e5aa66aa6be62b5b736dca6c69bae6ea66666c70cb835e9ab85d2162a6c69bcc0ae01d80e19b1e6c663366ef02b831d9b8e6f20fca6ee666a6e26b766f396a995a6908c7e0cb835e9b999a99bbe6ea9b89b736dc9aad9b8c3620cb835e9bb66d72bb8b622b486261d7a6d68cfa6e19bbe6e69ab66eb65b8fae66266e70c6831631880ae63866e30f79b059b7d99a0ca835667898fe9b6c0ae0c566d72bb8aea9b4c6869b3c5429715a1f2bb8aea2d8a6ba687862614fa6cb1a1875d687da1e6ab83e2692a6c26a9c33a66e5a1f0fe9a1d6a8da7e6b7836a0db833a63f9b629af99e1687e6ba2bb8aea2d68b626c1855a1a19a1e3eb9a3296f9aa5687cb5a2d89aa268766bb0f583c29aea6ae6c185729b0a6b66dc836a0dba6c602b831e3189b4a3eb9b619b1d8ea3eb98fd9b0da4a6ab836a0db98ce6bda6bf02b9b6f318831d6c1db6e6c19b0e3e99afd9aee6ba6929b0e6bf833a3e99aae15c9b059aee6b60ce9b6e15c9b736b28fae6b75b6f6dc8fae3ea9b6d9adda7e3eb9a699ace6a269266af66e99e23eb99d19aae6aa0ffa5ea97ca6a59aacb5e98390829a9e6a69aa994a0d699c99aac3420ca99859a9d95a698833666a66a369f8faa69e669f2ba8ad2930669b652841e663669710f843a64b65a710ba5a642099a99a4cad2290855615691151ddc76e1e09a491d9c7766928766690668f2d886621d5668b9a2a65b9968426997665b9969a4d9a2d92e6cb842269c668769387966b866833048e7e3a8667f2d8a67e5bd86fa55a667f2d886f21c0958d99ed54a1c0966999dcaee2ba8b621d4875a99cc3961a1666f0c7a66b00f8be9999c31217c65af120a5ad998c70e5d1665f1008452112991296b99a9996c40210a841e648a5ae66f66571c495b1994c0ae993cc6e0c7664b10e80fe0e26647406900661f66432d887061bd958d98fcb5a98ed0163ff987d98ddae21e69b3598ccaea2d68ad241490563b48fe98b8cb5e2d8a2e1061cb5e2d880a606147771da87766ab662f2d78b6205f662b0298179989c0ba0428185988cb5a4118632414661f3eb9b35980cb629808759986c78e69066171c3967d984c4ee411660f3158b5e3358e12366660b0659901981cb5a1e2879a659999a3d68e3a41543eb6548b5e2d8817e640a5ee103843a656997248c83ea980e5d61d565ef2d78b6297b56732d78b6254e814659c4d2b34a8be997fcd3a41565fb042817597dc84227665f32d78cee31b8dad97bd54a05196bd97acb5e33b8c5636b65e718985f5978ce2e36965df0468da9975caee2baa5d5976ca622908f763db8c9643c65d71478685974c55a17b65cf0298175972c3d20f899e9971caee2b486de09c65c32bb8aea2d68b622b4827215586869155aa36a8a5bf191a45596ec58609c65b731ba1f196bcb5e2d8a5ad96cc4022d78b621028422689992e96bc11a02e818596ae5aa6b09a420d6996596ae5aa698836265665ab0d4836e66165a769399ea10f9a71968e5a20d8835e72a65a378c83766f1659f69f8f12698659b0d6836670940ef2ae80ed965c58e2868589964c0c602e8959209cce20f388258add0268ad42b30a982b251e658f3358d51962cd8a20e8955961c896308807e20865833068c2a3d9657f04483bd95ec07e30888962076467919987195dc2ae4e9657313b84e2367656f11883b595ac53616565679599dfe76e83466f36567959832e0d79bf1959dc6e0cc9e95958cb3a2d0a205957c84232b655b30b8c363f76523948835a0d083726ec652394883660cd9bdd948e5226ee655733ba3e1954c59a953c1c214d654b30c8fdd951c3360d09dd5950ce12098653f24489e194ecc32883400b2ff800994ddea610e9d01002c6461a4800a44c912e813a1e28a180060e365330b6832200fa129002cba22e486461a49132813911a8a1800a146652f44ca04e8a16457915a4db0aea4d994ae3f232c65271428f29948c34e7694b6f31b8b6d947cb262a9a295946cc5a3c2651726589aa52d6323094867e19da3220a465131b687e1943cb122d3650b2c489922d36507059815a0146503)) (q (ReplayFast.packedGroup 6 0xd1a7210bacf9e290a62218ca6b29ad8cbe30785760988bc22f18d520ba8eed62dcb5e687992a36990820b498b69899aa2742a1da96ba6ba8b8993196be5ae0ce841e6b465af67599b2104836a668989e061c11a06161db74282d242098b6989a1da96b99b20daa2e262765af0ce833e8b898c5876daa262d9a1e64a8f9e988862618ca6ba876a6dd742daa20b4908262da626641833a0ca99169ae99016a8c2d24209a1e62da6262d7992a3698aee2ba9aa2979a5ae6419d0a0ce832a9859916640853e19f65e76a88b5e3698f9e66f9b2e9ab841e98886328769b3596bc2d24209a1e62da6262d7992a369a74662d82d2420a6266a88aee2ba8ad2985867e1a0811a0619932155a4a16a8ca62299a5e562dcb5e687992a3698f9e2d690525a098b69c7a70e6dd9b3668c843e1da9699687d0820b4991e6929aa69cfa70e6b8a5ae6a89a1d6a9da4a9b09aa66ab673f4209a4a0b4991e189a5ae9aea7129cdc0ba0c565af2bb8aea6b89aa2985867e1a083a214fa5ae06199316a8c41610299ba96b99fd64ad0820b48aee2ba992a989a7366a899060ce832a6459902189853e9ae992219f84169855aa39cd82d2420992a9898aee2ba9aa29a9a2e29ba862614fa6ba19fa72a9858416627837267266bb14f86262bb8aea2d887c21d7a6ba1a166cb2ba8a622d8a32a3a5852e1d75aa38b8a7360b4908264aa62664ca73e6a88e3a9b2a7429b88fb20cf98e99b2d9324208a62299855a17c83d29b26747105842667566cb2bb8aea1a1a4521f55aa30b490829898aee2ba8a622998b629ae9aa21f68faa9d0855a17ca6c99d0dada0ce99dd9cfc2d2420992a989a73664ca73b15ba5c59cdc2d2420992a989991266aa72e9cd98ae0cc83466569a4215ca6b269e8e3a3ec9a699cdd0820b4a2e2644673315c87e59cbd9aa698834e9c8e2e262b66272d78b629c8a62664467239c8a72e6498c620c6831e18980ae645836a624672f0db83726459892189a6d99c8cb5e2d8a6259bae7229ba98e19cad8d20dc9b1d9c9c76a10596999c8c3720da9ac1997caee2ba8682668a65e66f671f96998b63e78b5a96b811a06199329ae83d6413a71e9b8989e3d2836a66c671f0ce833e0d098c63d698e1969d8b69c390823e78b5a969904e9c6a5ae04699aa06198ae0d383466988f5a690671b6938aee2ba99ea1a0a65f190a6435d187679908765969d08262da70e6938b5e69fa6b61dc969a997a5a667a665f420a6ba997a6aa69c670f4208f9e2988b5a2998b621d68756980a68e0e8a5ae06185f218a904e9aea70364c99aa62b8332656593364c832a0cf989964cd89e0d5994962dd0820b498b564ad0820b48b5e2d8817e62dd9121e582d24208b622d7817e64484c62d6a605420c2d23e78b5e2988b5a2998b6242084ee05f991e62d992a3ec8fae64c99364138e563d2992664583760d8834a624990264180ae0f0855a0c5a60217b58b72d88b5e05f991e13b83ce387a60264399229a5876e5a650830b48b5e2d88da6420850205f991e64ba70264d8fae64a83e60f39902643843e10d992264187be64583620d7a6e697598b59c0cf9e2d687c61f4904664899169a5990e0f083ce640992a0d88fb26498f4664c56832d696825f0a61f40298715a0cb5a401a701420cb625528b5a0ab96d50b4c2d297b442305196810b4c2d29c39ae21088b5e0f29a0611084326cb99be369908238ca61e6c967173328d0d9c3c4220b48b5e97b845210ea6fe13b8da60f29a259bfcb629bf95b299086fe42f95699bfcb5e1c1814e5e4668b0f286811d9d67e2d886fa55244230b48aee2ba8a62299a68a1a084221d99a4e9859a1e6dca5d39bd85ed1d9c2d29a284222bb8aea1a0a5d29859a1e1d987d65a65a1f3e78b5a189862a4139a1d985cb62552a61659a65d30b48f9e6b8a5d266f833a0ca83426ac99726c785726cc8faa3ec9b366c98e3a98865d30b4a68a6819ae21088f9e2d6a5d26cb9b82440910e44691429bf9b323ea8fb26cd9b269c3905298887d59c3cdb238e8e466c79b1684ec92a84e66ff9bf9b7265c8576151835a0d599466a2a6e606e8646167850d9bfca62299857215685ee9ab65d36b88b5e2988a669aa908231b9b260c68fb26cc857297444239bf84221039a059bfda4e10e99e99a2c2d204ea5ee9a2a5f29bf99be10899a99bfc4461069a4d9bac36e0dc98c59abda4e6ac833a0da836e98de6e666f61db2d696d63fe96e5687c62642f9a1e8769a4e69f9a4a1dc969942fcaee2ba90bd876cb5a2d8a1da981d53e5a282a650061db1a2a6361e19b0d687cb6259b953a0a893fd0b4cf9e2d68b62687875a1d5a602167863a147a6fe18a85be413a6ba9aba5ea9c3a7120b499aa67899d61e6842a5a642d30b4832a106a6ea98196990b4c0a268e9a729ac844e31485760c0994243aa1da0b4671365b9a4a0ca99b99c3da1e9c2c3ca98066af9a983ce9aba6ea0cd9b626bd8fae6d266ff687a5c62d8875a1d5851e2998a62) (ReplayFast.packedGroup 6 0x1383ea12f81861e59aa5061c3ea061814e01384be2bb8aea14f85be19f87669a143eb0fa8186167814e0bc82ee0b5804e12f82d22d89aa642f8756980a68e18e83a20e9869244c911a48c831299ba6ca3b097cd48cc31e2f28c6201481b61439a860db9a9942fca6229990be17b87661499ab20db836a6c798d2003a6d50fae73a0534187053a73a2988a6617d85f29a3a601053c04e12f9b729aa814e9c483ea18981860caa69a1e58b5a2d8a605061c04e12f9b720fa862605399329c4a6aa67581861e596990fac04e12f814e9c4a6aa6dc82d22d892320ca99d60fa875a66f876a59e43eb013814e64c92320ca84be9aa99d6061a7126dc82d21d883ea59e418710a84126418186668567b2bb8aea66f8426985863a19f8692151854244c99de64ea04e30480668a15233013814e12fa7129aa9b720b48aee2ba8ad29a6998e65292320fa997298596ea19f868215183de3fa52339c992310fac4be6dc87c29b796ea375a69e59e414f053831a0c58c6202b83ea66190630dc98990fac35a0d5a6e5053c4be6dc862616f90be1d999720d68356418404f053804e62da6020fa83ca69043eb05398b698083ea2998a62013a68e17ca5f20b78b621d583a60e8863a0b4990e0bb82f20f083d668e9a7269a991e99ba6fa9b2591f1678bca31883120149a6206d921e143911a481590f643814e62da6020fa8a66298804e9a385f297c82de2d887560e983a218e859e0b49b72162858e657998e0f3998a64799222f28c620c4a7066618076487805247f81b60bd850d648c31e99b80ae307a705647cb5a3b08eba4139672666590f013814e62da6020b9a5bd640c50e099a28562dc3ea013814e2988a6642f98b617d87666ac99720d8835e418db1e9af98d10fac04e0538aee2ba8b621d683ea62d90626ac99720cb83620d7a63562dc3e20fac04e0539a4a6dc83d29c6404f0538aee2ba8b620139a4a0fa875a693a71a1d9867e14fa6aa69ca65a99e96990fac14e01382d22ba8b5a2b4862a0fa90564138db234e8fea69a857215da6aa656994269c8c0a4528cca5ecd0e244a8d090fac62a053804e0b48aee2ba8ad269f96728cf8fe1013c2d22d78aea2d88ad20138da63878e2a38c8e363f983ea1d6a60218a85be0f096726d899e20cd999959cd7ce98f988d0facb5a0fa90be1d996710facb622d7817e2bb8aea42097b21d983ea19f9926641853e0cd99015eccb5a59cdae26cd9b161e78b6a5ec43eb9bf96e9013cb5e2d8817e013992e0fa9b2e9bfa5ed0fac04e59c83ea3959b522d8875a98085be0f099d60cd998d0facb622d7817e013992e6dda70a6c09b2e1dca6fe5a6404f2d88b5e59c817e36c8aee2ba98b60f883ca0fc83ea98086821d99ae26cd9b26681992230280fe110804d62dcb622d7967205f8db20b48e4a39583ca2bb8aea98086821d99b266819b1e6488bf2629e13e430d0c26e056732bb8aea2d6a70a59ca63241583e60f3862a3d686821d99ae265c9b1e0cd8366997a6da63456732ba8ad259c98930fc8fe55d3e2121a5567359c82d25d396ea5f3988a2d78b5a35b901a610574f9c28aee2ba90626cd56739c28aee2ba9b2e418e68a1d9cb621d9a6420bae6565a6414f2d78aee2ba8b6205382ea418974e13b87be05f8da66cb992e0f29a261a086429a596715d3d06205382ea18982d22d78aee2ba9a72369a6aa14f9a3a42099aa5d387c240b9a4e19f863e5d8574f9a797360bf96e9420cc6e0c65063053862618c9062420567b2d68b6291950832d78b6205f991297b844e66a831602b818a62b50632d78b5a2d884ee1ef87d205f906264da43a921900e919506397b845211083ca68142eb2d78b6269284ee1ef817e3699ae26479b02114a5ed053cb5e98b814e6479a4a13b8da66c083ca62d99fd053e62e1d882d20ba90626449b72690814e69c967a698837662b80ae0c5908267a83d63ab9a6959ed0620539a726dca62e64482ea1d882d2318831a97290836e0910644d8692190864669385d268e414f4189a4298b99120ba82d22d78b62369a5f231b99ea0c6831e97580ae62b8376698a6c69a787da1749a3a191974e59e814e56250630baa62e2d784ee369989241883e26634eaf3ab921d418c2d21d8a62e0ba83ca62483e2654906242058930b483ca2d784ee36987620b9908262498a6643836262d9a15643d9f6418d0626e058a72d784ee3699892318831e02b98a60d798b667d58a762998b7110a5ed624dad20d8835e6d4a6be63b508364599020d8835e649a6be62442eb98b82ea2d784ee369908297b9916641832e0f89901420c3ca420992e67584326895083420844e10d990d420d90611099a10bae62e6449a4266a834a69882ea113843269ca5ea67a42eb69099aa0d29a620ba9a729b187e50bae62e64499aa0289a426dc87620b48c520ba9b8216ac3d267a42eb440910642991360c0869216785aa18ea45269342d30b49082687992a62d9912969a62666aa72e0ba9a42)))) (q (q (q (ReplayFast.packedGroup 6 0x10281ce15686de14890be2ba8aee01383ea9098b5a2d8a45690e82ee6a1864667d42ef2d68b62187860e95da459073cd161fb8922102855a2998aee16181ce0bb82d6013839a11f84864b48051345c6de0fa82f22488a5e29087e68f7a6ea3188cb232e8e5222b49231b782f20fa804e1a499fe0f4a2e212b8c5632c8e221f946931a4833a0cf98c51a4d9b20da989d102c6de14890be0bc82d60fa804e2ba8a622b48a422488a029a48a1e3a587ee1a4840a3aa8d1635cdaca0ce99d1102caea2b48fea42f8aee9098ae62d687da4118d722fa839e1024eab2ba8ae611f849a33ea3de2fa8c629ba4d1767fa7425648c023de9a8666c8e7e0cf8eaa631906e225a57a4828cbe2358db23454f7b0da833a627889603c46932908ad228787ee2988aea3a5911628086de3fa90be2bb804e0faa4261d884026909a7a69a9a3a3ec8c0239f92723aa9a4e48e8f7a43b913a1a4864667a839e0e6847e2fa81f666a8c4602685a60c049232ba8ad21b78fea14890be01383ea2b98b5a1f587e64118db24c49a4269e9a6a3ec8c025d899aa0d1834a62b9a629618e52695892269688de5c4860e60b576311f849612699ea64498a669c53132d690464c498b664397625648fb211f83226b6991e0da98f5643c49a38899fd62ddaca0da833a63a82d267453134c497632d697620ab987d5d8cb62580575f923975d564e7429b88fb20ce9ac94b4c0ba0f484b135ccdb21008c463638d724b492724c4d3123ec9aca0db833a6d68c6267453136b6a7420db8c626d6527349c97614b4dab2677833a31899bd49ccb625cd870e5804d7369e9a6a69c8fb23008cca34291fe4708d7142fda4a6ab836e0da833a6bd98ce0e299b9148c6de01383ea105c72e1f5440b3618cf90fac6de013852265d840a64883ea6938416649a6fa6498b621d49a4a2d6a5aa1098c1e0c2847e1748cb267a83fe68e8e3a34e864669fa48e5cf441765d8b6214883ea69387521b79a4a102992201392d2109847e17499ea68e86465d143eb102997614883ea10592d24c44417105852265d840a0fa86de648804e2d6959296a84260c2847e12585d20ff858a163826238f8d3e38e8d3a41f90be49c999a65f96726898b6a5eb5593148997610283ea1b799220138b5a62d83069718586564904e16182d61b781e264383fa6c19345105c52265d840a0fa8a6229985ee9bd84150facb621d483ea67752d31b7840a6488a6229998b64b4a5d162dc40a681a5c54b4c2f20b5804e2ba8a622d68b62290830a11f849a9be8f6e8ca98b64cc92d20a992a162dcaea2b98b5a2fa8cfa347a12a41453131b7840a6489976148804e96a84260fa82da105847e125849a17483fe1638c2a3d18eda4c4858a0208fee49c90bd4c4c6de65b995e666998e6548dd619197c24c48d1e97652730d48c1601b9aae67d99166a1864649c44176ac835265c440b65d85221b78b62685a5c615b8576105862a1d4840a65c44172d6959241398b610596725f29a272d69a1f3fe97b5105cb626cd999a1d485be10558b72d6904e1dd98b5685d97614886de2d89a4e1d4862a59e99275649925681ca62299842615585f10facb621d49a4e6ac833a0da83e967fd9fe66c83426b059ff0ce836e67259df6ac836e6c759771b7804e2bb8aea0e586869bd99762ba86de2bb804e0e5868614b82e29758a622d68a4296a83fe1098c1a318a5320c8803e2fa8d1e4148cb23db99a3157a5c565dcaea1b78aee01383969b459472f2830e014594365698ae0d99a6164ec0ae038592f318832164aca5e2908c6238f88ae32e59272d6904e69fa6b259c59236488796986592369287a26ab591f02b80a612b58b71e59b0d1ddcb5a98f96724029879148c6de0138aee2ba86ee90886de1dd86621bb804e2988a664d398b617d85ee0b68306148990f97181ea049805162dc04e2988a66971854207a81e204985fa0b6a3c559ecaee2b4a33d564caea2d68ad23f8a5fe3fa523356787fe56450bf2978a622998a4265da1920d49ab9198cb6299f86621d9e66256c466399f9701197db82197a285109c426690995a0cb99a9109c426652835266c44270ce832a65944170ca99e1102c35a0ca83566c783eb66f98d20e2cc620b4c0ae0c841873338389053cc0a8a1404f1b7814e9ce82d2061804e12f83ea9ab8426105840a19899b267599a20dba5ea6724663109908296c43eb061a45218e814e0f4a5c10b4c1860b4a4520538aee2ba83ea0f486850fac14e06182d2914863a198a5c10b4c2d2013814e06183ea12f8aee2ba8ad29aba6165ba867e1a0855a0f58fe90fac7662bb8aea2b48a4214f857215b91160fa867e98599be6cc99466a2833e0d08e7e06e98d26c7a5866c4806a2818c0e41d43eb2d883e91d9cb620c6831631880ae9ba853e15c87660fac75a2ba8ad21f08fe20fa47672bb8aea19fa6169ca43eb2d68b625b495460a99421061c04e06183ea12f819698943eb06186260538a66298a6f617c4187) (ReplayFast.packedGroup 6 0x779833279d56071b98fdd4c9cff22fa93265819002406939a59e934d61bc6e61c6567b2fa939218c8ed23da86ce478986e4b6a4ce635a54e1f9858e59ea1e961bc2a64b357632cf8a215a0d05e1a152d74b592b959eced216396730f98fdd581d3822fa55931c987e14c9d00e4e052d70a792d5484d3261ff932946cc1124844a132c791b22845527266a2694fbc55a19d53a72c98a214c4cc563398be94b4c146050960549cca9285a523b48e804e2d682ae0a793ed48ec04e2d68b624e782ba549505f044905e1c995ed0bbc2ee692520b00790ef00c81353fbc08a30b8fed42fcd8e3618be941bc2ba4e950632d78b5a94f4f7b0ae93d13aac2ba4f14ea3044905d35cce4a1414cfb0b882de1a1451b33e8be9099c2661464d17345994a661834e6264d17345989e0cd98e1345c3320d999c9300c51e1d64aef3009941298c56e09c4923021a5391eaccd20e1479316f8777318831917dce7e1464583309852701ea20d109cbc235641cf3929051013c04e1b781ce13984e2160804e073842611d8466116847213884e61b784022d8852617d8d166c39a3264d9b766789b8231480a2440910642991360c0859e880875117dc52601381ce109847213986de2d78aee2d68ad209c813227885f664d819a6d045f7109804e07384e21b787aa1dd879e6ab854218aa675149c1ce1b78aea2b49891109c04e07384e213986de2ba8ad210985266ac9ae22489b361e48d71149c04e1b781ce13884e61608a66298842601381ce13886de3de866217d82da0c285ee14984e62d78aea2978b5a2b48a423a88fe6353a2a694aa12a27887ee4d388aa5f49c1d3a8ca66298842601381ce13886de3de866217d8eaa3a84f7b2bb8aea9084eab109804e07384e21b78aee2ba8a6229984561a0866266885ed3a8c6de01381ce13984e22988b5a2d88a423dba11a3a89b9a6c19ade6de83e63c5999a6d8832e8a499e13a8cb621b7804e07384e22d6a11a59c9b0e6b7876e1879489109e6ce2b486de2488aea3aa8fe63a8804e07384e22bb8a62299867e198842611585f93aac3f20734ea3248804e07384e213986de2ba8ad26b89b361e78d736248d175a097cd248c04e07384e213986de160c3f298c442701381ce13884e61b7866218a84262d68b626c39a32190a455109d68259c42ef633835665b41cf073967a0bb43eb16085190bbc1ce1b783ea2ba8aee013a426189863210982ee248a73a62b9a7a692876265699420cc8c1201799aa8a190da44d8d161f0a6b21a64d176928eaa69386929ac9271344c39e0e6994634449230bb84260fa81ce1898aea2bb86de013a426345a73a2484d1399a8321248d9320ff847e344835663398d263d892263a4d1365b8d1265c4d1710983ea07386321898aea2988ad229083fa64c82da3008c62306832232c801e00f992a3478d3e2faa2063a585424454c0334598e20d599850bbc4260fa81ce18c86de0138aea2b48fe23fa87c20f783fa0bb99423008d170d69061300c4263008356638469331885a9109c3ea07386321898aea2bb86de013a4262b484261a49a7a35c8ea23f88fea40b8d261f08b5e8b883de34584a631b8d993a8cb5a2d8927269387c28b8a43a03c991296788a20669a5935cc4261a49a7a1b79a4a0fa81ce0138f9e9a88fb21f0a62269a8e1634546931b78ad21a481ce2bb827215ba2e29824d132ba8ad20f483de6648fea2489989300c3ea07386262ba8aee1b7804e90999866bd9b1e0fe8d111a4c6920b98c01345e2e20f784b1344caea2b49b5a3fa9271300e3de9a946930fa81ce189832a0e2a2e20659905109c1ce15da5c5073c1ce1099a42698834a0dd99aa8f798ad109d9fe8f7a6e9073c4260b583ea2988a42073a2b61b7804e2ba8ae6345872e42f8692318847e126832200f80ae30083fa62d8cfa43c8f6e40e8d120da9ad29bc8dc241b4d132d68b6263b98f63708fb23de4c031a4804e0fa8d161cb8c620c8803e125849a11f86de42f84260bc82d607399ea69c99126e0910246983fa3c38aea2b99a6a33e90f22fa9a7a39e8fb23008ea11a4c6de01383ea345872e42f84260bc81ce1a48d7266a90ee3d1903a69e83fa0f4a2e29729a6a12b99123338fb23008c560b28cb644388a2225912a6969a562378d1143bc6de1f983e935cc4260fe86de01383ea345872e42f81ce35c90ee3eb95923d1920943bcd721b783ea10982f22988a42073a2b643b87e5482dade0ce99e143bc69240e906e37c8dc2482833a6b490ee6af520b67199d643bc8a2456506f2d68b623ded5f20ab986d3aada4e69e892269a46931a49a4262b834666a4d171b787d60fa49233ec9271109c3ea1b7842601341cf0fa86de01381ce109e5aa1098c6214880ae105832116ace3a098452314885aa656835e62b45ab0da8352626452369099660d598c5073c3fa073440b22880e90bbe60e38ea28e12a41cf1b7852242f804e0fa8762100840a15681ce69a9a3a16a8cce191a2260e141cf)) (q (ReplayFast.packedGroup 6 0x9288f0e04d801e021807216585362ed8bc632c83226b887d247a5d6f02980e1585c6ca341859a2358f9e06085da58583e26619cdf3a7a449661c4da7f2561716680862cc827209088d604d4f2353987fe52a45db0fe8d5d0fad43e2cca4a241e81823e788d63c38e9a46186ca09c82320fa862615c85468b385da3418b566b887d21f08b3209c82429288f220ffa57e3219e467eea0be09e832a75b84827b74f230ee9aca5854b572ec8bd23bb45db17f99862d585da4ff8f264968f2261759872a18aa253653ff3bc972d0fad43e3c3907a3e786ca235818246183ea8b3a20a6619a7a2eb8bb234193fe1f19ae3321a0f14ffc6ca2cca4a246c8d0609c8242235942a6b884e295c861e321a08682f9f4e83b864210f93fd6b8c13601c8c86791835e737542b321a0314fce032780836671c4e7b0a793f10facb323c38f9e1b28272090823e2c08afa2358182461a4a21d887e61f59a7a341a2ce86482d61568c3a021a20e3bb83d22f18bd22f78e7a3a0a16e0fa9ae2321861e1839ffe8219f4e19194296b8cb5a1cb927636785f287c80c629d89662ac8b765f4a0e26488dce7eb43eb763a00e7f79ae206e83e9864cf9e3c399861628bae2ec8bb614d872e3679f6a3219e460d49fb980fc3e63575f6b7daa032373a03d535c29e535618b01c9d930f2a1696cbcc368dc51874faa0d141ed43e2a983ee45793a641e896a3a687fa69e8d064618f826c1c29e51a5a7b06099930a79501461cb2223e91863ee45db3e09759175c5da1758a75524cb3e15c9b2d50fc2767f9543b0fc8d5d290ca422c2543330a8c2e28a53eb2ed8bd2354418309d9fe62cc90428b9a42a94786ca09c823269e85fe50c829e4fa84ee1f886ee0608e9e53941830808ef26648b223c992564968182859827e05194914fac2767f9a2e6410a51e1b29a7a17f94320a7999250e8e9e4fa543b3bc8f26499a1b6587925e58d543309d9fe6410a2e62cc8b8694786ca69e8626664896a90a829e6c1943e50ca3a650e5a7b23587e613ba3164fe861e764821e71f54c72d59a79524d4c6866949185ac11204d611b5d587125b55b2f8719b2d834cc2a3bb5ff720f89657f9db9a9215f732cf8b097ccc29e53d5f0f0e584a97bfc16a0145ee30359705792d2764a25d0b3478be9738c23e0825c1f0ae93bd6e6c2ae3de5b7b13a87e141bc2ae41b5b171b99b156d9db6661c5b738d5a1a16d9c2ba5405b5b635972d678c23a844829204299e16d4c8b68db88b16ccc0ae03a4f232e7a1662c88a863a78a0a6cc8f216cdc95e259882e27a5b332368fb96cbe1fe28a5b270b585896c7caaa87e5b172d281f23b9a1896c4c12e1b7a3895bdc7021be96f5677d9de5635b073a68e9e445943d381cd6e24c919a3815b032668d6e24c919a549493335b893148ac01e00881712e9cab226f8ba53cad22a3ca5af71ba82463e3a6716b8e00e7c386467f75adf6999b463739b656b6d5ae0a794896b4c2461aea4216b2daca7cc9ff6191a0556b2daca7c7863e7bf5acb19486427f95ac31fc89f629d5abf01089fe9295abb0988c1a1095ab32ec8bc232e5aaf1ff8c8e8345aa70b882da17c47831e0878e1e89f911e0df721e5a0151dec7821e3877a1e89f751e0c7827d7879680047831e0876e7d659df1be99dd6a8c8ba22b9a9b308a2056a2c0a63cbc07203a4f2327b8b1a46e4b3724c919a382485b2a68b221ff8e9e2cd885928bcf2228b8f2d6a1c98a3208b8d69ec2368e84a132a18a1169cc59a1628e8a14d5a6b09c86de04d5a63057a159696e32e8ab5a4f1d0a125690c2920a58ae29244867262886547bd1ee71652e72e7917a3a792e568ecb3e68cc2461ac9a2707c8271219cb1a1ff8aa26e48c824969266859a1b6283821e2195a172ac89be2df51172cc9115681c2aa4f351172a981f244559ff084874684459f70aa939d67acb1a91359e308381be01459df1bc9569675c2aa0b093c1674c2da99b59cb0b6a6d5615ca82615494f2b6894d2e3ca822e352372a09235651c2da65159c70d8a599081c2060a24a9791c8a9566fc6a290959b32a8a29d656c6ce65659ab315a541668ccee95b59932a8a4b540fc62640f53a72a993a5663cb2e8be4a8f258895e20fa4f5267ca8e26791de48b8e0d662c9f2891494f047894d661c59a1628e8a3bb597f094828965dc7ee65ccb3e8d84fc31a28fc165bd032947595f1288d9d656d026654ced23f752eb40e87e54b7d2de4ba52e72c8a3454b7d2de34192e5652cab226f91b5650caa62c98a1d64dcaa62c9a36159ed67a895834e0d99dbd64ccf9a2c2592b35581323544a133a78a11649cb5e62d59238359faa370a0d9645cd9e25959130a792cd643cb063f959078cf8fdd59edce27b8833279251eb948967a47a9dba0d59bf163dced21b68fde18c98ef0fc87e519ac66a2c258eb41787e1638e57e0ff58d33e38fe5633c4ee1f958b72d287f627d98a7091989f3e38b09626d34e4059391624c96e8f2567b9489c3a) (ReplayFast.packedGroup 6 0x58645938f1859104ac24604a813286364674079065915d7a640298698ccd806402977567ad7ca402988d677c03a011817124cc97624c56f75bd99dd3f0d0063f0494f2c0894d092ca8267a4207092820523cccf623c4d130b68d112b1cb4a8cc484707f884525fc97e2b162632a0a261203c96e2034fc32c88fc1914c0f200063ff3278f6582dc62e8ff60b382da0b236da0ad913c67e1a1848a1d6499f322899d912c0da3229ce5911ced247864275f190025ee640f5f390025f063d7855847a26c63a362390026215a536948b0940ec03e01287f205c89591ced03a18c87d90eac73a8e883a9776c08a7764ca7329a3d584cc7fe84c6407021a1691c4c7125bb63d73268be98f4c9f68f563c78f485896c9c2e26c948c7231895d8eac9fe27e85357bfc0f232f91e9057c15e7bf63a30c284b5738c1e2738521b035921926cc8c626ca395887cb5e9628bea85f927926ec9ba887639f1b98ee607c94323f7638b7329e3a0cc9ed58e1c83a29d62a391b8cb175ecc868a8486775e8865776e206776965730ba20533ec24633e47031c09655674cc6e67463730cc9df58dbc6fa5d263630b882de19d485f20a896e217635702e83218a2cc2e30a8a1d382cd6e38250bb08b90ba8a2634f3b1a329416ce564164a332628a318d1c0a601463432a1a405842ce9e842632f2c8a341853cada85356571c196558c5cb2a2748b7d8bec3a21a162b7305a28513dc46e13d629f2cc9ffd043c10e234629302e81711abc6ae92f628f516896e5145ae32c79ae13efcb1e3ef62733218c8e5f6626b26d8b7d466ca929114e0b382919a24d610b262a109896c79668f610b2c687fe320a109895c8c281046bb1ae8271891cf068b6616b0f4a1697ffc6b27ff610b2a6a109880e02222d4183060a201889c142889622b3b88ec22fa62030aaa201889c1465036213230814681062030a7948d87ee392833516b0748e9a45a61db2cc902a90a619b2ac89be2de610b28291ae859a1b6496a109864ccf6234613725ea15d832c7fa64d52274898e0d810c97a24b603326388c28ea602f2ac882e26f88ad808c7f289c601340aa4c148dd17a2e7a345381c99a1348e0528ccb1a320a44e48da16628c925a6e45fff0918271457c1f22cc8aa68e7915d696c9be20b8ab29038ba545ad16a45e9a597f7c12649d5fcb3648e693c9cd063ee46073bc86063c94eeb07c8ee9300c68630086813baceea84151974658acd7d3c26e0c85f332ee8bca32c43eb2eb83e964ccbde2f587f664c59172f287f22f587f66455edf036898e791cc8e2e3525f2ef8bce32c507b0428ac12b2da8a27081752b0c0a605c41830608aca50f925e0a78ac223586da40c9bae2ac881636c8f0e32f90792b0c1822b05e0b0369cb9780c0968e15d8f33883bd75ec22208a9a85497c29e49786da6eb90322ac88d620580f23c894aa0369cc5497cb3253f94e2410a2e690a8b8652994ce25a88c2051882a24b919245b925d205e55a2055d3b1b690321f95cdf2ec8bc232c5b0713496d56abc8a232f5a7b08f8535664e55216359870428171636cbb22ed8f9950ccb3e28aa1c650ca35d2b2c1822b2943d50ac3160c680c209b52d307c915f2a9915e89693a52b2caa66eb8ac30a7950d284c88a80b881d23ec25e2c248f730da35d23cc1220ef48ef2eda4a9179c8ee2b088f909eca4a29385f1060c1826619cdd090c88684d4183060824234188d66619f322b285e623c808223da0fe1f487c27f2a0ca09e9d7675b81a273a48f71a9824636c81d23e78d5e0f788f63df999123dc5421a148f32848241179caca0908d0607486ca4b4a04223d8b3207485e623c52d3235824236c8d062b286ca2cc81d23e7876235788f618e8fee50e83fa63688f2804a022782868e01b8c1694b4acb2cc82423418db20748f9e2358f0e461a2ce1b281ea15785762848aca1c888f250a4acb1f59d9219d4a1307488f523ccb2223c48f73419a7923cdaae2a1a22a28491ae8598aca460925a23d88f21ff896a8d392d16b8ca8688a5aaf53986125c85a7b6c18f82664ca12912598707c8181585c93e2c252d35c2a12252a503f3068cae0facbc235442430fa81f209085fe074862640f424307c824209d9fe6410a2e64b484ee73780f273c81a27f552d309d9fe6410a2e607c80f209088d67379cf207a818a8d59d790fad2d20fa441713884154b4c2767f986d26648e7b41098cd0fac3ea39e45e71c898da14785e50fac24209d9fe62cc904290a8b861b287e613a8e4e39683ea4b48f168248fb283c52d309d817e4b49d79090c242664503f4ff960e61742433c38f9e07c857607a86ca2d582767f98b32410a42a8a587e628f84ea13b824240f83ea187860e4f5507b5399aae52a43eb09d817e4b49d39090c8d63e782423a18f99090cb322d68a39060d07a50f83ea69e88d63e781822cca4a21b2827208f96161898d060909ae2737a0fe1f499856b8d3ea0fea569090cf9e35786262cc8272090823e))) (q (q (ReplayFast.packedGroup 6 0x20a95323fca2322cca296293a2ee3c3a112868813a24b8936230a7de9f8960a1cda7699f8cd6e59267df88c8ff290696259dae76a58662ef8bb964d25fcff28a5423725f8235545d52a54b8c8254562ef8bba2318f6cc368f667db035a6ad9f5c8a227a67d33be8c963dd67cf1cba6ed9f2e7ca7d89e920ca9df99f2e7ca778833a76d67cb0cb835279c67c77099be20ca9bbd0afc2be58662339e9963d23bcf8688c88ed94ec6ce94e4bfb0188bf99f0dc7670184426e167bf7a5835a79867bb9b19be5797de6674484327ba5e537949e661919e5d9edc49a42067b316f90819ebe4b259267ab083a1a19acc5469ac67a70ae93f99e8e162933875d9e7d3fa0a795319e6c31a9cd83162f2801e22f559313a95919e5c9c28e542034f582024e767933078eee9e3cbc632e678b545951e32388616dcc23a6dca78702082719e0c7fe203677f93381ea6dc677b1ff9cb99abcb1a9ab67779d896199dcc6265864667199822d9dbc96a9d9676b592901259367672cc8b850afc2be4fe67630ad93f99d7ccd63878d599d6e52205f675724382419d4cc228d7664f11ba64d9d3ca761739f4d9d2d1c235d480701a88059d0ce2a9d0674702a80e19d0e5ea12e45f706e85f59cfcb5a41561c7022881e871a205015ce42015673b29a8f659cbc842039425b09691019caca0601a907706e8e7e41d666334ea6619c9c2b6530672311aa2919c7e29a29d5b4f3708de66d35a776918fb269d671b029a2d18e7cf868ca4a2b2d28ee607c8a2a1b9a39e2468fdd9c3cff294762532cba2519c2d0322e167072ce8b098e9ca9a3a7a3a59bfc7fe21766fb07ca1059bdcab641266f333a88d19bacaba4a2669308e86a61caa691923caba22e62a3309a2a12fecbfa9234a5f2978a4629b8a5291b887e32d5f3b7c69eb210c9d490b9c2e676d834e8e242e70b983668e25c177ce885270566e73068d519b8e09e7c984367b066df055848a93566d702e84820c564279098ffa40397bd179c7fe1795f9f00e804605e5f9b2c68d068d08e9e48d9259382c14a382553b13596191aec2461ae55370629c3d1c0c70254e954e1bd953554ec6f21bf9539609df9a7e88db67e7471f194871d5f7e2726098c8a5f747031be8701043c10e2c2566f26f8175596c2da0b784ad1c3d66e54f870e59656170a09615847e6d6847a07636da0799b5e07e8228de282566d318280d208b66cf8059e2e0cb9ec19b2c1d293366c70d7834676b66c37ab832e78666bb01ba6b78ee88019acc8261f48fdd9abc98e902c7fe898590334ba409446cd828e5471f1c791020e3800600599011c7e04e446871d9aac41e35d66a318b8efe17b563334196319a4cb329a4626b2caa2699a7c72a1f7669b410a4b16dec7366de6697410a4199a4c272678c1ea678668f1cd87d59a1cc563678bb232c667f34e901e1b8667b2cca1a999dc96a2e14fdb3bf8fd999cc0c60c7666f084a1115f9cf8e09197e599acfe23da8f6e316a2b15f9d7e692d66633e386be3f9665f3b58c1a3da43b70ed87260ee665b11e8b932528da50e0c8a203c42670e0838600180162e48ba2099a285995c4a2369664b1208c6287c451b27d89fa2bc8af6146640f90397b5990c0d2036949598fcc222086637333a64998cc8de213880198be1e2426507339083f22469ab93a9ca0620190723a96573396887632f656f29385ca985656b95ca56a95b900e5ed6627333838d988cc62985661b22991e5985c0120c880c229d660b3908261981e1ba8a165eb11c847697a569398196925b38ffe5a256934028ffa5a466075b896d24059695980c7be14065ff3758e0237ba0e1900c03290065eb1718f4218da5e697a8f423168262390905e12b65f33fe950d008c03200880e197bcc0a8a190ce8788cce0b265eb1718f4297a86361718f42316a5ee94688a22ed8cb997bc5c63d08c5a1f08e6e9468bb632c65eb1718f421ef8635765cdbe9c55d7f75f806601b9d9575fdd7e01a9e15979c5ce0e265db22980f1975cf622268cbd974cab22de64af410a429810c73692b518f029a4e909fc8c220aa042463917a09f43f70fda1e9972ce4232f59f70ad99f5971c1ba07565c30cc83567a065bf6d489e9675d9d64eb82ae51f65b320c88b596bc04a00b813596ac04600a8135969caba2ad89e9967c8ca259568f13584da5a3659b00d804205e65773738de683e65735f29886406987995bd7c295ad01240598710fac3ea09864931c9a491956c3fe3faa1463e283bd949ca92949655350a831a3188aed953c11a0ef654340395f194fcffa3fd987123ac8ea7f08dca7ed48eb3768dce837427f1ff88e908dc236080870e09f41db036898e07661cb08e8b3e07ca1c95a0c6da09196818f4cb6208ea3d194ec73218987dd94bcab62e26523255895e20f817193dddd277f834276a64c308e829192dcb4a92acf8e1b08fe5929c4e642f8e65924c4e21a887d51b8c6e26544f233c894c1923c85220063c703f8381863c2b6) (ReplayFast.packedGroup 6 0x6f89e620dc9e954aad2aa4ac833e0d09c6d4acd2aa709834e7d952ab0ce834a0d19c394a8d2aa4a8a4f60ce834a77952ab4aaa7be0d4836279d52ab76a9da60db9db94a8c32a0cda18d4a6dc7e71c8dba71d529794594ea26694b149cc492977521357495e63a795e145dd5ae5678e9e56a50c72eda2c92f5c41233486460e14a234e08ffa4e649734d89375211cb2e3e386be804473b2cb8b8508dd91245d931a1ce82364e047ef1319c491ced2da1df92da09492e21ce8f0e25c8a4e1fb8b328eb99763fc904a92881d24e6930e4b38ef2184960e4d947ef590935e1ce92da25c8a4e09492e22d4a3163c387ee2f78bba00fa3ae58499763fc90424c78eee4ca92a24d193064848f2e3a788467304a1f4e9857665049734b6804a00f9a4e05e997d08dd2da58a917608d92991a7ca1e1618a2108dc72a937877e08d804a00f817a00b80e62d9873a3c3935e2f28bba1a784ea11a84e232e93522798982883a3891a7c02e00f80e63c38bca2ee869e1f5832232e91ea14f86ae88342370ae8236597873a2d88bd64ac8e9e62d92c508dd60a597872a08d8b621ce935e00b98d61a998b60ae92c64ac92962c58ef243192aa25c927246681d217fa4a21f59d9293e50c72d898b64b1a4e6074898249c4bd73a687ee43142371ce8f0e62691764c6873a3fe8ff208d93991cecbd61ce92d92f5c2aa4d38bd62e593914b8cb5a1fd89f62cb989d2f5d6a24b5873b59093921ce8b964d3473b5a893325a891764c5872a094804a00f829205e92e2012803e45d96a24c5872a094829205e93922f58bca366847a1ce52e31ca877e4b88bca00f84e20c89f0d5aec36e0d89bb91cec69e1ce56b72ae88b55a9c0d69bf565f45d929b0ae929954ad34e40293994d8ce9e4d8517764491754d4cc8e321935145dd65e18e89f600f91762d68b324b6823a64c9bae29395295a8c2ba4b350c72aa90c5584c7ee00b87f200f8ab227596115a7c2b64d3565f4d396430ad92cd58ac2c24d3561303888ad582caaa65d552f4e9858665054c712781791b1c6c663351774b382ba4e048e72c889ee1ff8a82531917646888e63e98a0954ae112868873693a55233f48d51547caf62ba8a75545cae26434d7f1a9867535ed79235b96992e6cd7a2e68d7d506d41a67a9879544c6fa5d6541b98e9a1e5f34b7b2ca8b79503cd32742540711aa1f14f6d1424434bf72fd885220149b70f085251eed6ca0ae941909fc27e4f646cf40986ce28e427f1cd87ba2ac9bae5baa1ca09f87365b794063e0940e26d87321cd8ff659a96c65ac8a862c78e9e3418fba4a094134719d791eec7ba1cd96a5503c73604c960926dc73626d47bb1cd87ba26dcb965b947bb1cd827e5b7940e1ee96b221896ea50980d69b29a85218cff684247bb1cd94262ca87321cd966a3bc827e5b78c82269940e2a089ee07f80d618488625af89b62e18b7e3fc87ba29199b28698a360a09ccd503e1ca1cd96c5501c72a1cd967d09fd3da09f8b3292b53e70ff8e1247a427f08e93da410827e0a28a4e8eb50bb15c8f6529edc2a1edc1966e2427f4f690429db94061cd813a4f690421ed85fe947a41a92c87322e58b328eb827209f8a7a07496b24f9940e504965e5a796b607f8c8e42e541379196a5503d6a25b096ba2a0892d501d3da410a41a2cca3ae2938e7a1b29b71196c10a196a4e939ec6d239e492f20a87fe230885e459892d09fd40650294125038b1a09f53e703480da50153db1cd96d61cd82ba50953d740396dd4e7d6e63fe96e9499c572952a20d45adbc20cf9dad3c7cff65b74a3b18c87e5088c222762822a6ea4223088821e71748679cda1a11b6c69e93842370948f8e1ca86aa0a487de19f86829aca4e1080d65208090329dd4203594820208d85ae9d8961a6eb8a4e1b6a41a9df46db6eb8a4e9df88662cb8b8626d896a6eb8a7a2938a4a2918a3e54c8b5a24d86da08ea4ce868a11204e8736020891293a960a3699f9e28e8fde00f80ba3e28e9a8cfa22a74e8c7a12f8c7e45a8f1e590962a20a8e0945ad26642581b203593f9219cef259342378bb9611080d6528bb99f658690328eb8a7a28f8b2e2e185ae54c8b5a21993f64e793d60808ef245a89b65f993e64f6814608d48672e1896a8eb8a7a947953221080d60a7952e54895123bc89ee07f886692ba789219c9ee54b896a210893654a9516219886254689b654762ef9d8961a635a79d898c0d688ccb1a9e0618f0cb9f6528ecb0a2408a3984ccec28e7561f2aba10554cd3fa863961e455962654c8ab26eb8b328b98b7e25a96525928b9659398d624d93fa5848ef2184a1ca7e6963554cd532455829e45acb6624d93e22e581824fd493788c916a2cb89363fc8b82587516b24da2ee88c8ff2594961e3fda7ad24de2323fca51e24da2ee2a68b322e1896a4fe963658b89b6271962659280d61ff8b1a3fd8c826a1a132594916a898493799d89364fe667788c8b323fca67524dc29e8bb8936464916e8904937)) (q (ReplayFast.packedGroup 6 0xb782e21c98675791dc9e78b83668245dff1888fdd779c2120a25dbb7c1843274c5da79159795762d6d640596e5742cef29494f0b3a08f09733cbb69e35cc37c8842a7435bf33e386856dcc1c60865b57318a3556c7db1e7839dee0da9bd56c7db1e71f83527125b1f0d7a3bd6c5c7f21fd895608d5b03291a739634c6328fd46ab1aa98d1693ce6e3158e7542fcd9208d90bd68be11a57a5a2b1069e55688cc2630c90c9687c9f29c15a1b05588bd262cef63db45e726285e5684ca922d35a0f3358e1288d5a0b325862117bca5a29585ed680cbae8c659fb26a8e0d67dc15a85659f30918f8e9a259d70fca4b5548ce465485553554835e0da9de5554df660d59dfd1c5cb7e9bd8b851c3d9d61c382ba1c4c29e568470f0ad99d51c0c7021c387121c2871655b47131c49551186c61a185860251159ef2d286b5679c2121d1a38d667c23a8a6a35a47b5983295a1763bd594f271a30164fc492029894a64f594336da71564fc11a05e593325289dd109cbae10959272ab8821645cb2e68545c31708a750a1c0b60a159132ae88ad2a5ca9691c8a7e2a294ed642c3fe24d58df7269c9e3e99c91625e0626259fe9628c2da0b784a9625c6527c94f173c59be5195c6563ee4f173c59eb12dbcb6e7b0575f10c84427ae537f70a834e7e04f170d99dad35cd92608d4d03302a60634349f7222a30515fc2de27e89f615f4c1765a835a6bc47cb1f2835a0d598dd1f2d8960dc99811dacfb26d5457f338a28115ec5d208943f72528e2e9954327304a2850b1c5be125a735089cc6e1268325087cfb263241cf073994e089821e67982d664542271da81ce653822615899f1089c3f668498a2073994e1da85fe15e993e0898a3e27c8a5615f9a2a3dc8f165378a0668282c687d43f7073994e0fd876b073994e159856e1da99f1176cdb2176476b08799e6073994e0b5836e0ce836a684999e628990e67d99090b1c9f22948a3e22d88ba2439e01087c1ce65383e2073994e88282c668a821e073994e02398a215ba20e67c8c260dd9a11087c1ce653821e87a9a11087d93e073994e86f9a0a2818a5228f82c631f88b66289a0a21489f208794950b1c1ce65383e20b199f2073994e1609a120d2a3de66742c7073994e15c9a2a15b993e0b1852686f8c32158853e6829a1a67e99ee3ec8c0d0b1c1ce0f8994d073c2c60739a128f7833666746e73918d5115ac07e59541cf0b1994267c89f29619a0a01b8c16073993e1b9856a68aa286437924e1458805073c2c627ca5866828c1601b81ce01d80f2038884222880ae8a19a0e66790de49388022379a1a0fc832a67946e707485672bea381145c84203c44f73d685a90b1d91262883660cc9a12667a1d664c42bf3159a1d073c76a145850607387ca1458ad628f8e5e2df41cf07387ca1da85663a685162bd8ad60af8d723fa42bf1b981cf1da82be145876a1f281ce65099f2145876a1f2975e68484f61599a1a5948fb267e9a024df8d020b19a2d13dcc4e312999e6888e3213d4d033408cca6888e3258e537f39f9a4d0b1c56630482c64df8ba968bcf0e65099f2145876a1f2975e684856630491f20cd836666798a202b93166888db632488424148e5e683884a8ce9a09680c76a41387c95d7cf5a41647cb24d9a2d1dac5663a6851665099f22be8af62b58a3e1ef87d21f29a021a09a2e3f8a29667e8faa27e89fe189863214d99ee18f975d159da2a65099f214ecafa2b5a33d145d94267c99e61da851615a9a29145d9e6304876a65099f214e85660d6832a0d599ee64f9a1266798a239f806606e838a8a1859e1455a4f14e99ed1dac76a0d69a111dac76a0ca999d1dad9fa65099f20d598a20e285be680876a9dc5a1f27e89f6306a3c167dc18e06798a2683840b01c80ae10259eb13b893565dc8a23cb59430cb999e8f7835e62859330629909645d90e0659909644d8a206899e5643c07227d89fe042a345290ca3e29058b79c99785627cbae2ec8d9d5f6c9a226a97d905cc9f27dc404b00f804a05c57d7621900662357a326689aa5f5575b1ff98615b0c98e72d56bf5dc87fe5e8466b19b8669597d0564148f463fa56473c0a26d590d6427ef8dde7f1564336e8dc67ee44ff13fa28558ace4250e54c7042894a02e94c5584ce36931560b29ca56d1c3c7021c34b371348b35303cc0e9ca46a71a9a69d524cc0698c539b302a2754ddcdfa95d53676c79b154d8c3d6591535f408a251446c49a9ec48cb2329119201cc0e201503b1fd90394d4d91608d494f2bc894d248c3fa2484123048a1910ead65a0ea521b2a6921928cca8628c4b370529b0125dc9762cd4e070528e054d3c9f664c503b40e82354d1cb2e804532b07c94914c7cc629f383894c6cb462cfa2054c5c0ae993530f1d3827e1d753070228fee246a4ee8ec449f127a5b54b8c40e03f81854b6d1fe481a1e28138186001a2854b1ddfe0d39da94acc33e0cea7c53a9cc0e3a952ab4aa92b2850836e0da9bf14acd2aa) (ReplayFast.packedGroup 6 0x8244b6f0689f91089c22a08999fe089822a33c8b6e7e484d66de97b52dbc4e613a842a59493b6510a06280584667b08b6e3a9d93203c80d27274b6f3c3884232aa0920cd9e2e86f857215b853e81ca0a27679fea39f8ea510ad47e0349c9e107c02285e441b029807293a89c28cd422708a8cf2578822663597b5089d3b21069f921f8827e2db9f26089917249c8e6682793de10742277568226868441b4ec84ee58f4227083842a106a09e0899ec164cc0f25029c9d107c41e7b055435be968a9cda2c14efcab28b24cf308a9b0a08e93be8eba7662cc8a4e2ac8272844828a020a3368db9932727816e5858cf268b81a25505b07738805168bd8d609fa7369b84cf333ca54d4efd3be08a57df5ea82b653a56535d586f31bc97294efd3be5ed95e30ad94f54ecc74e4ec55431409f91526d84235b96d54efc2a261c823a81098d66c1903e7e4a0621efa54a80553b3818903f5d5972a1c296d50a8c9e282082a24ef98190a8c99a6d9422b0a8822a40f442303480da4ec41435268142108549b566814a54f53b71868636805503f1c38b328b9a51e86aa39281c903e95d923140fe51e8e4a0720aa82b64ed4acb06581a27569a8a727422b0a88aca40f822a2e59a2e818875e8f3949908ac22a40fc4ea28e422b2e59a2e818875e18ba3ce1f9822a4f04acb0a88aca2cca2f290a954240f84ea594503f05f9d5a0a7903d550e2f28eb8aa68e497dd2b2c2a255084ea7e481ae06581a28209d5a72780a60428ac9550e53a68b95e2550a0621319f921efa01618793c1526c0f2727829e502c0da526503f85c940908ac7be03ca01608a9c9d0a8c2a240f870e16b82a240f870e8e782aa95dc29e507639f2cba51e2e088165f7e56e81c541f51c8182521503f0a8a48616b82a2921903e0a7a2f28eb8aa68e4a07232fa0925f7818253787fe528540b5028182507503f8bca3ae2a9a39281ca11a40fa0164ed822a8e7656f57295da1ff95bd40fe3ae8bca5d640f654b53d860a5ca472f1cb862e1f74b6f101840e1048b6d94ee53a060a439863e18e1f956233579622826653b0a794b14efc9e2602898682053b74ed93be1ff93b1945c2b64ed63c30a794718dbd7d2277a0815cfd73e576603f5658d0656b563358ca03e034a3c180fc0d24eb5633544a36e037a3c1544c0d252353e357d95125f0503f330a0910a8e03e92193e27e48b328bc8b868a58ab60a8963240fa092373a51558ccb328bca53a2e142a358c95f606097ba0a894f994ee09a7e48dc2945e09e64c819675653e392193e250ea0994f8cb328a58ab62938a4a947a2f28e4a0722e193e20f89b0a6c380f295c9e4580fe486938a09a80f9f928bc8b9640f80f28248372727603f80fa2f22e5903e03c9e45938e51e8bca39281c93e248f965303c951b7e481a272753e34f8951a58cd4b60a795c5546d6321ff95314f8c20234193e20a7951948fe2f22e580f232f83e279148f323c923d58ee01678ba6ce0d793167275623594963a34196215cfe4e257f523348c95955ced73a5cf8e9e5d064f70cf9dc1633c6d640b98cd93bc14a8c264e727183ed4bac4ee4ba64e358095f6572886256f4b6f8278b6e75664c770a9f7e2139f7992ce3f67a964730cc9955915ccbe7e04e0b2618c82382640f314a6a93a9c06a3a94a8f6c58a8d650cbf2650613b372a139582ca5a5824d4b352a40d8d5c7f28d5549301894912b9c08a9d548cb27088c9253cae62535f9b3fd9f99908e5e69d0641b38da659499e362678521b2699219158c56249956172d796155a0cf8e5a063f70b6a79923bc8ee3f7613b110a1390b9c0ce0b963ef25ba3a58d3c2de9b763273c1a3253e4cf928d363c351a86fa4f4632729a8f028c963872d78f068e149472518a758c2c8c28c263572ee8bde8d562371fc87f688d63bf8ac93458c2c96e8c25443185944158cd63259463b31218dad8e7c0f2727628b27ca28a41a638391598595c3e57e64256ab5aa82fe5c3635b256823524bca8225b892d0e9c3a60e88bea0148f0699947a71e9a0018d5d0be1fda3ee08d63470bf9e8d8ced72a0bf96d58c6e07678683367ab63172938a723d96307543900a53d62fb0bfa14f68f942a79856f3853a19909bca7609ba67159dc2521d0a421599cc2232d42170859276095a2f9352e646987988934acd4a34a46ff59996f21bf9675599c6f61bc9665447dd124479ee9510c602510628f8a3945586ee1ba4e663032be8289851deb23779eb5093c24e0598051211cf9e21182011afc6be8514e0b20a8e098bbc32a786618f1f784e21d76147863a1458b2c9be2e25a431cd816e6905b376cd89e1129c3962d8a31e12c84a62938a72363a6158a0cafe2c0867d89dcada2bf8fe189bdab20ee4e0b1348e09894cc2630e8f7188dc96608d619303c9c7d863c55a0ff50175e99016619615b0fc84f9850d02694e611b2cba709842c49687c60130cd9be17dcc12219a469f87f869d7c3d85235b96e97c1c1222c25e77))))) (q (q (q (ReplayFast.packedGroup 6 0x54801a39090aa7b083b20cc9c9e26da6cd42ae1d6756891282081928f79c9d3a9c1521158ea126dc4fa141a71a1ef84b90ecc1520038e4204a801a6c29b0e33883b243f49b3813a2b50ecd7e657b412b00383f2054405f0d2a01615b853e04a9d9d003e09e826815200688d6017a09265091fe481a1e2870800e26c9c9e01e90aa7b08ea626d8c3a30fa0a281c834a0eca01615b9d9d42ac07a8738ea77c99b8275b9d5926cc00e827801a2359942481a1c22fea07205483e286f400f827801a235994247fa1e20549e2e0d99c9e0039f266e09d5a197890711a80a693a89b26a2400f78b800e197c3367b0400f78b83667278152115800e0ebc3ca8f8405f054a1ee017412b7fa83b239fa3e5017e09a8278152006805e7279e2e30288d604a9f260eb9d5a6e0910e44a9d960e0a0810ebcc0a0299a8a65d8842225a08281c9d9601b9112200412b78b8c0a33288d66c29b0e0f281122d1919e100845e1159d5a7b08c520e0a08236f9d9624aa74a47f405f78ba09e054812a7c983ae0178c0a875865e756412b04a83af0cc9ec104ac11205483ca00684560eb87760d7a01616f85ba04a442b247890657b866a3a880720ea9d6e12d43ab30682de3a880ae0e2a64a01c95ee09583a906ec07a75b415305481ba546842a824465b30e90bd10adf9208a83427b0422b01e9939054d51a06e8152160405b228805906edf9206e9f9278b951a1969e2e7e4840a0ca9ec1054c132006405b3898429006c152006805a0fc841e08a405b248822a78b9f9219680726c29b0e016887e22983520caa0167b0a5e69d18a75016c0720ca8059196c35a824452738fa7d508ac92208aa0820699c9d08ac22a2d9865908ac52602183fa08a9f91149dc9e7e4835678b401b054801a01c85263a983e2426c02204d4ea78269e2e3a9a0920cda3de7b04ea72d99e2e3a9a082302a57a81c806e237909a210a6b5426e57a81c88de01c9d927c98cce0279a8a36c8e2a7568d0e430a09d3a9c0726c29b0e2dba0920d883363a9508b1738a752dbce5a9f54527006a09a0548b667e4852606e80726c29b0e85a9f262dba0920d0836e3a9dec280580ae2fde74603a887a227a74d2dbccce228997627a89da6a280ae36c8e262499d5a7b0a09e4b893da90345277e4801a6c29b0e78b83520d6832a805a0927b080ae0e2a5e6172a61a3cb41bb06ba081027c9965f6405b6cc9ec1006dc9e149808601683e287ba0920d38376882a1be8839ec2805a0a281c8bae873853e15b87ea01894067c99fea7679d5a0b380fe06e8bf60278019016c5267279f920dc836a824a016309856e14f85727679fea828a1c601681ba81c8a0607780da42a91622014acb94089e92b1c2d602e9b066d5452772781522db852682646af0229d91149cb66149a082196de2e7279b0a6c39e460cc835e3969ec280589e227a8c62975960a20b8a763d085ce431a519149de2e7279b0a6c3896a149a0720229e460cc835e9d48c22223886e7b0a0166a88c62582998a3d085ce32c942a7d384e643b452778b8c0a727805e8ee9491129cc320f9852510acc568b1439330ba35d089dc9e78b9e460cc8c1a49a9ec1054c1522cc822610a9cd603c9c9e129865a0e49f920d5837278ba1ea82443930e48e4e9d9439319684022cc9cd603c9c9e18ea09a1ab9ec211a846611b845675686768279f2603f8cca0e4910e44a8ac686f93ee81c952e828a64228185567674ac736c9e2e7918c0a396a752343a082237a0711abc3320d39e2e87ba091196c4e61ab44a70548b32089842a73580f272784a61968ac67e4465b2cc9cd603c9c9e13ca4ae196818a7564ac76c29b0e0d5833e0da837278b9ec2805a0921dd8c6230985ca1738cba2ad826d129c226054842a12986ad1e4cb3273589c64329a2294b9a4e32e46af7e48b327358ac9129cb3273580f20f283e27279e2e79183320d79ec280587761e490e510adb0a6c3842a1298ac6357a09a4b786ae141953a7e446af79da69293844a7129842a0e5840218e83f27c9a09a4269102813a2f203c9c9e0f89e2e302805e8a1442b6c29b0e10a84fa2b19f92357953a82686da938442b10a84a77e4a2f22b2442b48f85010a8c9c605d422b7278136063810a756415392182261df815292182266c2822a6de95e210a84e61d0a3628d586ae14a812e05584a508ac152921822608a872a1a986da93084ee3a9a3221509ffe2b6a4fa196810a668a79508ac15208a96fa5a2954275682fe0528ea67b0978a420a1d108ad3b66c29b0e3a98aba50a93b1054c22692193de08a82a2510892609d863a100874205b83968c79d5a7c9820e8f180fe04b910a422815202780e272754431408cf27e453df08a98d61ca86da93784e29cd93b38ce9ec145cd77a5e587fe5d94cf313584da5ea422b6c29b0e2b19621089ccf208a823a089a3ae9d98b328b98a4e2718272844a1a2020a336727917211c8b6d45cc272020a336727a4ea02e9ec22db9c9e396834e) (ReplayFast.packedGroup 6 0x3a4d90a2818e924b891693a4c1123a452e3642839624d516b131939d41dc2468cf4e9336a8b2b12387e1197c65e45a4a075068b3273580f2018916119cc6723a485351b8ccee31ba3b1018ce269d9401b28190762ca800e00680621b8a2ea510a14a7e19f8a36e8b9a91550771b8800e4b890754e9d952352507728186e2018800e00690763f78c3a021813288350777e1a56a1f9963a7e0988241d4a0700386e22818bee4b8d9521e44f1b0dd834a70a822a799479335286321e44a071b880627e1800e7e28dba0068a067e092e22e693b67d69d3a3c64b9b6209f8e9cc8b9a3c6cf1a5ee861653e52e37e1a56a3018c474ed87e5301d8829cc9f8d2e6c5727d64a071b88a068bc8cbd281c0621b8801a309800e7e18a0601ac56e01a85728719f792b1d27617c4a071f9a5691b8c01a399963a3998a060068e6e0189f860038c067d6a67a1f986e12abcaae5e146e33998e6e7e1808687a86e204983d27ba8caa276892603c9c2a7e283467998b9a7448ac6034952a4ae4b9b36e84426e0910e4508b99301cae63014a070068e6658e801a3998e6e0189f860038a063118886301507715c9f8d311c00e87f8c077de806b15b806a7614a071f98e66006963a0068e6e018800e311856e76193b658889d687f80f27de93a615c9c2a9908a067e3406b301806a15c853e7e390767d44c473998c2639b9f5a31189d632e80f23189c2a470c3467994c473998c2639b9f867e28cca36e82d65068f9e2d28fe687a8ae63e18f8a0f49f7a4b889da7ba8c0632e892684f8c4631891fe79991c210d8d75017d41a01793df6269381359ca6a35940630038da2018417705d93de88556530258a26208563b04ca1e9588d41a003532b4ca9e01550d7c25f58ffe62249b304689b14f8e3325d94aaf608900a60d47a72ab8b3e1a747872a2a261054c7861e940634f88062006800e3998152021a16a54b80e275b991e10487b954be2f203c53d75b693d65b2551b1888ef63dd8a4631e53e3018801a00385820218152049838239b93e25458fde2d2858669a53e34f88a3a32fa2f24ec53e34f8a52e35253e332f88a62e284d64f854435458fde4fbc58671653e390997a91e4c7e635240631e480620909c8e0d09be5090c3720cf9eb1018c00e006879202181520189e020908a2a2898e6e49f93b14f7c0b605d40630189be6721833a717857215b853e4f6d19e7269baa3039c51018c33e0da9eb67aa9e8a0188c0615c856e14f9ebe7609e8641dca063e990754edc5723f7539f4e796d54ecd88694f98894b8c9c208d8ca51e4c01a00387923a947b714f92de06387b54b7dd4e7509cf67559d2e4b5cfa6303519f7248fa67264b470c19b051e4c08685a810a04d919e0b184d61f88152021810a1e48e6615c8fde0b180ba0b5933a5ef80522d181e214fa1ae19d93e11e4c0ba64b86261e4519f05487e61e4910b4429c8e0daa009442c3720db9c5d1e4cc6287c8ac608d816e1e484d64ce479308d87f630987929e58cba99f952a4b54ea706887b52d1e05e3e9a055104dcc2104840e754401b003990a0069dd63a9919e4429e66951832e7e09f5a2d19f7e9c6926b0669d112d1da4669281322d1519f006919e7df800e3a99f867e28dba3329dd64429e669519f8295e9f7a48fc06e2378d01467cea6006910a799a5460e09f81442e3de3a9c01a70a800e006990a775833279983667e0a64a17d4b4704480723a98b469d1a5da240997622880b20298a7612d8f4219aa26d006c01a467923e76ba546787910a73e83820679e19442c0a665d910948fe3de006519f0d6832a9c6a3de7409eb20e0819e7ab4bf702b80722fd516b6e2819e72251634589bc20dc9e1d458c35a0d59c8d006d16245a801a6f0516b45883561ed5163453800e642811212089b29b580ba0c782122f083be1cfa125453d16a0d5832a6f9511321089dd442c1ae78650ef26596c9434e4b650650c33128c527ac50ab0659d4d3a9cb4646748032009f7d368c13224d4bfb210881d26cc4828a441ab06aa079241c8de7de48030649d11197c1aa0639d4517dc18a744415337b8dd6825412b8fc805f8ac90d1006c18e73e400f017892200381520178e1e0069b0a6c39e2e58e812a72793167b083368248c1a29790fa66a88a63d083b329d822701ca74504ade2e3358e1e033833279182267b08c56875a156368405f0038152006a09a04aa0922fc88d60eb9f260b38cce0ec9e2e0f8a20a86fa0a281c87ea17d9c9e4c59ec2313805d17de1be81c834e0dd8bfa7b0a016453911a15b853e0bd9d9e7fa989617d43b30d99c9e4c5865d04ac00e054812a7b08c5638aa09a87b9e2e0eb9f263338332727a71a75682ca44083b201b89b10ece07222596650ebc46233b83ad04ac00e0548e2a006846e04c84f9003c00e2489e2e04aa092197a09e04aa09278b8bfe003815200688d60ec9f26244891a820a07201b884a200914e470a13a756890679143b33a9800d04ade2e04a800e)) (q (ReplayFast.packedGroup 6 0x3ac927277f43bb642840e1219e661239f8633b93263638d9208d9dfe9519f821f88d9208d8d8e123811233b8ca23898caa2fa9f7e1b6881e04c83b9207c24685f852e19f46db2aba752241440f103990a0098c5631b85335a39f81103d90a955813204b865a0448cee7e1932620786da1039f821f9862e420968d103cc563288e2632a840e7df903a2fa85324209e665aa89a25f8481f642a55604c812e196a4b67e18aae1039f825a38c6e127a6ee744818a70a440f3288e2632a9f7e2078905017c142003801a017840e95a8c46103a56a7e196523019f81103e56a6428b2a10350cb0cc9c29103d90a7e1865a92d80264ec8c563779f81017c00e4c9801a4328d8e3618d9208d8142017840e5109f8644693ee7e0544388a8fdd4fbd26a15c93ee7e3526b7d687da1269665446c00e006814201790ca103806b7e1806a00350cb003801a050805e49a90c9434cf123e996e20529849432df824349a4669296ca432911a5458fde2d28fe63e193b630ea1767d6834a6749e65446dd127ba939e797843a31ba6ee7dd9c2a44683767d650cb7e090ca51056cb28190d149ac142006800e01790d27e1806b1f9963a3098069434d90a1969dd64349f8239d926a27086e25a3e546799526b0d980f270a50d31b68e267df926a41e81a670a405f003932600690d2363805e6409419434c14200690d20035443127918e799834e70a50d35109f824349a4669293264f7941a5458fde2d293b685d9f5a88a8c6e599c34a799544343493263158c2601750d343486594fbcf123e998764cec2ba54253270b582de642465b6428cee5c343c73ad83c5050c01a003865a05052734c99389196d4422d28fe6339a4b6642970e12387e23f793ee3b28b4a92d990a3f98ce65c3848612392720b7865a3e1968a3398c5645693123d48d9a05496f24c993394fbcb4a3f98ce692d970e642848612392721968fde1f8a56a5a28c5636696f284b465b2d28fe63e18fde4fb865a599568b5a2832a0d09e1d5a2ddae0d69eb1196c2d619656674fb8d9208d8d8e2d28fe63398fde64282de88a53ef3f78b4a3f98ce692d970e54593ed4ccdd8a5a652e387aa20e18c8ed63da47b7131968d1e4deae2379ea9050c00e05087b62fb879142ed0ba3dd47b7050801a00387b64cc96524b895421f884a24ec952e3a95653309909d4ccd90a33b848612393322cc952a4b887e2550552b3158cbe8668d994ccd3b237b9e220ca9eb54b7c7e23524caf8bc8cad1edd89e4b78a0642792e255093b21f987e29d9856e44686261eda29e101930d4b7d90a0098c564b7952e45852e337b8dfa82152df4ec84d24e741430038da2050507730f96511ebcaba41d42232899e01050c14228e8221160c2d643c45331c8927614ca6a1088c142006800e088858239d8caa003a52e2ab8c268d787a61eb8d6776993e2263a3c92b2dafa6ba88de6b945830068582389800e05082220218aca2ae92de04d803286fa20e30e8d663d952df2ae822236482363618d8e38982d643c8f660bc8ef5160c01a00381420888aca24d8aba2708e26021812641d8dae2ec8a26881916a419908216050673bf862a419516b02182d6966918e880507741da7d142fcb629c74acb050a67a2b2507715ca2392b2c00e00681423898aca24d8a6208880860b58126319c70e305e29a8684a6354a9381281c3d295542230888a0639d8caa64284922984a07088990a12484863898581088c22239d9a4e32a8a06298c0f21974a0787c9a8a4534223642a55604b8cee95f8e260888a062708aba36ba23a2eb8c6631a90762b48ad64c68a769d1a5b10a6e29a0a64a073898a622cc8aca2814a63298a1aa2764a63389990a33ba57e2d790ca24e89c6298a4de1c34a633058669088d90a33b822241989c23198dad088ca6209a87ae52380f20884a636428cee42f893a2d78e2695f8246298866e19a8a422958f75298d90a33b90be2718d8a3898f6a0b7815229890f142fcdae2768ab69f44a6354a9331050c142368800d281c0f23a9440f2ca9909050c142298840e00687e61f8911a160c1967528342740440f298801a0038a06050840e0b58e263098e9242f89fa197807a95e88a69d1858221f804e29d8e8e3a0800e1f9856e06592dd298c00e0068a0605085fa103c40e39d87b69018ea654b939e99484051ede1de63586da1f884c64c3440f3a4a2f245a44071039d0e1019d0117ec4a21f8440f1039a29050ca06006800e5068b3273580f23a48e76271823605085fa00380f287f910a15c856e1ed45fb0b5849e12880860428136442863649d82f214f85fa3c090bd050c00e506801a2818b327358e9239d89c60068e92003941a03ca1fe29892e2442863615c856e14f92de8d284d605052e302182362cc82d6127810a877823a8eba29a09c8a4a844856e15585f21d34a635068b320918a624424e933158c2632e4a07006800e64281122818e9233b8b5a2cca3ae28fa4ae1f8a6f212383b619a98e1) (ReplayFast.packedGroup 4 0x2cc952901ac05e2cca1aa017806a39d89d227581427e09f86006800e09682ce87f9f7a94783ba7e385723c69f590eecf123e985825d6982d0b3d90a121968d096cb3227489c62759f86096a1fe7de80f270a88520ee82ce160cf123e997fd0eecaa61a742cf7e38b566808dad096df866429dd633ba51e36b9a027e38f123e990d20d9982e5ff986224b984901ac01a018805f0178a3a1b6825a003801a050805e0ee9f864c98d8e3648d8601a8e7608d85820039f8e3e98f6a0219f822fc823636c8f0e6919a4a1e988422ae89ce3d9a16a29a8ef67ba8c3e0b38cce7de88b61fa8bf67998c4e32491f247d8baa4548e7e2019f521509d851e9d0767de856e14f9d863039f51096c05e28e825a1b6c00e4e9805d096c05e28e800e0068142017806a65483ba39d9f863688a067ba8cce0219f822fc8db23c386da2108aba1eb89c236b8bb288381264198a264209e02799916a3139d12324825a0b246db2ab8a6241d89da1e99f7a3628d82160a3827e387fe3e9840f8cc97f101ac00e006814201783ba103814201a440f050801a3899f7e7e1805e00383ba32a90767de88de654963a2ab43bb4c9990a33b840e121848e79983ba9519f8231592de3f78eca))) (q (q (ReplayFast.packedGroup 2 0x84b4063009805e050800e00693262cb8fe60188e7627182367e0a24e3e38fde01a8c3a8ac8c6e4ed80f24aa406b0b38659009c05e2cc806a050801a003a2ea7e180260969f823778b99096cc563098cad009df8664280260969f81009cdde62095427e3a51e1f89a021238025096ccee) (ReplayFast.packedGroup 1 0x6814201780260188069096cf868fc931101ac25a7e08b2e3f7951696e8b2e3f98f8e01a425b2cb9a4a691951685d8fde3158d9a86685ae)) (ReplayFast.packedGroup 0 0x18c8de750819272140277009e1a0d7a005006c00e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(2,2237484180492277285),(3,34409087036),(4,52260007),(6,17623910801468),(8,71305),(9,1210847674190427483832892),(18,26218151055),(19,114349),(21,8354807868908204),(22,16455282543241),(23,9023447165395004),(24,1811172631684655127100),(39,16520107311697),(59,17140310936708),(60,102537),(61,8670227179323015),(62,2291836020967344802454),(67,2310066204542041168026),(72,27702433451),(74,2365749203812093622434),(83,39220169220),(84,3429363040469153841),(85,3500961729889246852),(87,3735818307338051204),(92,17209721459866),(93,2272956331818531495562),(95,27694546063),(96,8812358572575),(97,20493045880330),(106,4258729331405120009),(110,43327113),(114,17075376607974),(115,55399466),(118,14315832777289),(125,7507624615810182),(128,59070588),(129,41756302),(130,24602290323),(133,605380786274077743916854916),(135,3807662110110177800),(136,33473792677),(137,77449),(138,43862665),(141,105667),(144,8175715882131977),(146,23376050819604),(147,1912738515754624294532),(149,6838640511356036),(150,2365749731990394468514),(152,17074704732902),(153,10488935469307429),(155,4439367835574685334),(158,14936870577318),(159,25954172462),(161,13148813598346),(162,21381065870),(163,25543128214),(164,25543128206),(165,25543126158),(166,1792762621682010100868),(168,4349400908119741574),(172,14594324342815),(175,16455825729186),(177,25684168335),(178,20492642438671),(180,30917873289),(185,8177090298945545),(186,6767377853218363),(187,7859057902817340),(189,199475),(192,10351222040579590),(197,24473325190),(198,30917876903),(199,30915776134),(200,30917873286),(201,39222266372),(222,20357235100697),(224,61186697),(225,20492646374443),(226,31320526473),(227,20492646372874),(228,31863181509),(233,78678242767141770455531385930720388),(234,1126113366289273966120585),(235,62743211),(236,8670640303869065),(237,8246431608559242),(239,16105367754378),(241,9024343485819576),(246,219929),(250,8883536471118540),(251,59091664),(253,17693038444175),(257,3392699689545523759),(258,31327604361),(259,4547523493436389448),(260,4294053208595128879),(261,6803527818895021),(262,16589491084937),(263,53565577),(264,26884979721),(265,16524544678060),(266,295203862551187190304024385161),(295,62738063),(297,31856085641),(317,17692776320185),(319,4369742692633092),(322,13273317413793872),(323,21035958691346),(324,21043475934259),(325,70217),(326,4295746193206367394),(328,15349185595528),(329,8354737942796425),(332,4185967233103591472),(333,16655125669522),(334,64333497),(338,201515),(339,4620604876304791740),(340,8425382898654375),(344,9024610157808260),(345,55408788),(346,16315023723145),(350,16449637535366),(351,16317849118379),(356,2328765853329610859668),(362,17694253765350),(363,66450145),(368,2272956331817466426039),(373,4006810751191576243),(374,17349171300977),(377,11688991352199753),(378,8597930657007764),(379,14525359287986),(381,6626775655276553),(382,4620108371494788751),(385,6777925769841639991),(390,33333740089),(392,4566420599288202402),(405,6363594879814129756),(407,7331287750703153),(408,15350261967935),(409,6146009968129091592),(410,4006951489216804523),(412,17273063298706),(413,13081982624938),(414,172869),(420,17694253765287),(425,17618139181215),(426,9024617015509691),(427,27432149675),(429,17418838718651),(430,29577009812),(431,2337772276808968919722),(433,17624583205037),(435,34022458032),(440,32132126375),(441,4638583196686066380),(444,7893819194637883),(447,4474127653890196031),(448,6768205737049151),(451,58818718),(452,7894514719031321),(453,8882984697569472),(454,17626208790716),(455,1913049015802156581),(459,9024336357846703),(462,34426176208),(473,6768202486939191),(474,4403690527253647421),(477,31320530087),(478,13081981837377),(479,49114783),(480,9020143258632257),(481,5851778945561),(484,1921998831857687623718),(490,20493317463083),(493,32262675505),(494,16522784858158),(498,15971281604657),(499,215893),(507,9019312169836040),(512,3753621665627529225),(514,11406619798702596),(515,1660426326808758280),(517,4620602260527876796),(518,14595962014340),(520,15696547383940),(521,31856088719),(529,34020377275),(534,1155104911853104697926),(535,5911824375046506504),(536,4406376756714057),(537,12530342510230),(541,4439755275993715350),(556,15970888681608),(559,6838846670838916),(561,16383207119502),(562,32408182473),(564,16108059989642),(569,610339731838715503605279),(570,4619863110059090543),(571,4620604464796104876),(572,2171499380147937171098),(573,32936923333),(574,8811378329097365),(584,121509),(587,2996110820121608),(588,11759356201950734),(589,88193),(593,2272956331818946997391),(595,32131618447),(597,16383207118022),(598,14321487285390),(599,16383207117966),(600,16383207115918),(601,16383071587470),(604,4547524318470662752),(605,1182631125187361529870),(607,30256771201),(610,1211226843013882478948514),(615,2309826278006493744),(620,22995090575),(621,2217903236985716821129),(622,16593392081606),(637,14596634151561),(642,11970670340647492),(643,11969020535539732),(644,2106899606564699736713),(647,30254926009),(648,17347424092793),(649,127701),(650,67238613),(651,13238136269230136),(652,1182775344622614114324),(653,3479087575113048270856),(656,17209454072986),(663,16524007018121),(664,17347424125057),(670,6626775675205640),(675,4294759441364491396),(677,33344825433),(683,8881882359988812),(688,11978432910473),(689,1163494810061402775557252),(690,4258836270755650108),(691,7642403933415576602),(697,61186757),(699,15972895377544),(717,4512204749314607),(721,3501244099297088644),(723,12393708111573072),(725,17350658479828),(731,8213379964560009),(734,17622441763021),(735,30256771280),(736,34418833609),(737,34418833616),(738,34418831568),(739,1876493624525727752),(740,16524807330959),(741,65389249),(743,213885),(745,15973171958408),(757,10492578945065515),(763,67236577),(765,7825389793922697),(766,15695472822345),(768,2309308401263407873178),(773,6836922118378628),(793,4042064250229298308),(809,4367979984651125922),(815,33349030600),(816,8742243837465118),(828,16522789568561),(830,33603810979),(832,3948154343934468),(836,1144918902468562336425092),(837,15972892756104),(842,4367838968524921506),(848,4566173758384342178),(850,17349579210881),(855,17349582624940),(857,160001787766204786807633138188348),(860,66422459),(862,7261198173396544),(863,13288409490602),(872,105089),(873,32275012782),(874,16448965138058),(897,4511379444505135),(898,4511929871405615),(926,16591643570349),(932,17074569449637),(933,17212950832818),(936,62217387),(937,12938356226097),(938,16513910227486),(939,4370504658223165),(954,60141781),(957,8777913827689634),(962,17075646352566),(965,4185966545633048614),(967,8456223837188654),(968,14595961948696),(969,3507191623459914692685),(970,310057506563106747073982512),(971,52499078),(986,17625670340792),(990,41468446),(996,32670840503),(1007,6849983638756688443),(1008,13378666515169851),(1014,17136700190358),(1015,17626207213756),(1019,62236869),(1029,8740318610768468),(1039,7894105643860031),(1046,4638583952465035441),(1047,31860293291),(1048,32274497233),(1049,17625669538487),(1050,1192254240421764630419610),(1051,24469094966),(1052,17074301012657),(1054,23395376777),(1055,32936921749),(1056,32125836455),(1057,4294123577359228424),(1058,2051487104609281724054),(1061,217873),(1062,27425575556),(1063,17074705257188),(1064,204565),(1065,203559),(1066,8316450161850417),(1067,159513),(1068,25952075418),(1069,215833),(1070,9024343482937509),(1071,1163698193149439382459524),(1072,8175715895529020),(1073,33349820649),(1074,3392908723184750117),(1077,17625656949948),(1081,13081982627498),(1083,4331348913866185262),(1084,8777776389260450),(1085,221993),(1086,32140284616),(1087,8882986311865004),(1090,8175718317979697),(1092,16520780027977),(1093,64078549),(1095,2198555455842092605487),(1096,211767),(1098,208749),(1101,204605),(1103,16524545215688),(1104,208751),(1105,222017),(1106,39220169237),(1107,6626091433228337),(1109,59087561),(1110,16524813650120),(1111,30254930120),(1112,8175715633625137),(1113,171849),(1115,215881),(1116,2069861580121076435520),(1117,2328764796420014506014),(1118,213837),(1120,217933),(1121,4548371017213782220),(1122,211791),(1123,27694538377),(1125,6039122466071680026),(1126,1182775522677467684920),(1127,2254760799065951467528),(1129,203637),(1130,9024618089251515),(1132,31455797931),(1133,59093200),(1134,7516303143849202714),(1135,7444245549811274778),(1136,3392910784771416073),(1137,215929),(1138,201581),(1139,11980319313541),(1144,34426185915),(1145,2273154701721233337481),(1146,15966584522888),(1147,8914999500674182),(1150,25953123990),(1152,25817575993),(1154,53565575),(1155,33202468511),(1156,2328765220006869123102),(1158,3473901120498788766233),(1159,25030561684073),(1160,12806296000167),(1161,7498501159395565616),(1162,23395376773),(1163,217969),(1164,1959036859198928617502),(1165,3848456388410145284173),(1166,223),(1167,3948154345261605),(1168,9024618095294652),(1169,3752844855701686792),(1170,17419646130364),(1171,207685),(1172,34020377304),(1175,33349030563),(1176,1792762621681473227908),(1177,6838850167848597),(1178,620100448736092058017888304),(1180,1145030521620654243792001),(1181,6838365632402564),(1182,8812821709165722),(1183,34418830032),(1186,8670227180917398),(1188,17281394518724),(1189,16522792706584),(1190,2365478984454559264776),(1192,15967660887204),(1194,15967660887176),(1196,3320853204712841767),(1201,4185825808123709449),(1204,15490524221572),(1205,4546838826083861),(1206,12849799669241381),(1208,9024336353643140),(1209,3848456388753740832845),(1210,8777495997411501),(1217,8354667072948872),(1219,13150432353326),(1220,4530145099213014178),(1221,32124522121),(1222,30659676804),(1223,16037592256137),(1226,27432153765),(1228,8741143256302126),(1230,65073249),(1233,8918858413209773),(1235,8881747069334682),(1236,32263462030),(1239,34022474427),(1240,17349582608037),(1241,34013026488),(1245,9023586195264049),(1247,4185967229049790503),(1254,12815647305127461),(1255,8883534307066414),(1260,8883536467657328),(1263,34418826953),(1269,4476030496203399214),(1270,591072015667618787162880008),(1271,17072546218113),(1272,4547523493436362816),(1273,1140298101199673388255368),(1274,17349986081484),(1276,4259573488993491000),(1279,16517133823600),(1281,30916562575),(1282,15420031512585),(1283,4367980190405057186),(1284,14821433012432951),(1286,17350652952705),(1287,2291077966644354498072),(1290,7825802244218023),(1291,4439367835568378503),(1292,16799417866388),(1294,17349582624945),(1295,114719),(1316,22279761463817),(1318,7895478943669856),(1329,32132910735),(1333,15421642156063),(1348,50364425),(1349,17626205091995),(1350,162573078863389907082010677038242),(1351,17281662946454),(1352,4638336906081444556),(1353,6633810856246811184),(1355,67224201),(1356,59070536),(1357,8315624722817039),(1358,50419761),(1364,8175442373693449),(1380,9023786602034863),(1390,3428939867694849544),(1400,58769473),(1403,62223531),(1409,34426185964),(1410,15835324567191),(1411,2310249386641485844),(1412,8424486197093007),(1413,2309813579994122501775),(1415,33484286612),(1416,4620569552739203132),(1418,17349178923185),(1420,7050093563248137),(1424,4295746323644473904),(1425,4457805617201508002),(1429,16315023723140),(1430,16378903742094),(1431,1215958360881908363133116),(1435,4060607032258794630),(1436,4620604457397607077),(1437,8809037428513439),(1438,8389845798948974),(1440,8917958608647858),(1442,8175715909400625),(1444,4548369567645762094),(1447,51216409),(1448,99937),(1449,5911824787632853529),(1453,8776878598490248),(1454,6203737762984456),(1455,2328115855856634202688),(1456,3753900383104436232),(1468,17622439400078),(1469,12806291751487),(1486,2328764796423772602426),(1487,2328765782963018349598),(1491,40163637818),(1495,4294052922707957263),(1496,29046966420),(1512,7895344994361928),(1516,10317557298156644),(1524,16520376848465),(1527,16522789576800),(1545,2199422118674351553584),(1557,2039292057778137096),(1563,34426189044),(1572,1921998826287383482940),(1573,2364612604068494342203),(1575,32275024558),(1576,16380783058595),(1577,8916931445363899),(1581,53575756),(1587,17418424774829),(1588,17626208522433),(1589,50687647),(1590,33888783034),(1591,2365587071120497211400),(1594,9023511724122283),(1595,9023511724126381),(1597,17626208502445),(1600,17626206423740),(1601,4620603911939650202),(1603,28362481289),(1604,8775229331048584),(1605,34016173769),(1607,8385998717784711),(1608,2199422119911302156368),(1609,8776605868591748),(1610,17349582640356),(1611,31320526470),(1613,59091652),(1614,43848324),(1615,16452051345033),(1617,8139638313653380),(1618,59088585),(1619,33483506383),(1620,17626208524476),(1622,34022480065),(1623,8460704723598991),(1627,34016176833),(1628,56732356),(1629,31327588998),(1631,25140472974),(1632,1178151740606210692957338),(1633,23395376774),(1634,8670639898856598),(1635,34022474448),(1636,4404040798633553060),(1639,4564939341284840580),(1642,33348770537),(1644,13238136266059289),(1647,8809381025897114),(1649,12668041744933),(1650,8530729735642279),(1653,17626192241325),(1655,23396695183),(1656,13357122403989),(1657,1792636978496113550468),(1658,32397156993),(1659,34021169339),(1660,8914728121098925),(1661,16383070518923),(1662,6633810030940439088),(1663,48062111),(1665,17338547077656),(1666,2338007347317143078050),(1667,32140284590),(1668,12393711334111312),(1669,30256766665),(1670,3501490389229839492),(1671,8918855859934362),(1673,29583833242),(1676,57780923),(1678,109243),(1680,9022688970759839),(1684,1182643179598000991799344),(1686,4187377981426866377),(1688,16383070527115),(1692,3393263881845549202),(1693,4402950081741118000),(1694,16655125669531),(1697,2183723905202792456),(1698,52502153),(1702,16040145816196),(1704,1996074744839839223940),(1705,16929735394966),(1707,17074703671945),(1708,33347719880),(1710,8742248823232684),(1711,4511848055745124499),(1712,16934844335766),(1714,4258096022131628091),(1716,17205419663021),(1718,17343119423552),(1719,4295746328354415212),(1720,23381431069204),(1725,17411173080749),(1728,17625670340807),(1729,6838365628992644),(1732,7753916700240006),(1733,62496963),(1735,9019867303841920),(1737,25281250964),(1739,32939022533),(1740,26887393924),(1741,4331844944100693134),(1747,8389851825363505),(1748,2217796525469534095496),(1749,31320526479),(1750,16518620176438),(1753,63029360),(1755,31318429318),(1756,12531011235462),(1758,9023786602028703),(1759,8883537141147827),(1760,40026002959),(1763,39358331450),(1764,6777925770116633144),(1766,80993),(1771,34016178369),(1778,14311925762056),(1788,8914590545564826),(1797,1921998196476869644842),(1799,14589760940062),(1803,3428939595769740336),(1814,66401428),(1843,33349817032),(1847,33349031657),(1848,93843),(1858,1182775028789914136631),(1870,17416277291184),(1883,37556868),(1886,13238136268435511),(1887,6909078241572869),(1891,16311526184586),(1892,27426903684),(1893,12814753958240844),(1902,1737314583363931102759),(1910,4566454062713768636),(1913,24603604110),(1919,1211263826644805385549986),(1920,28507736741),(1922,8176261622960708),(1938,595813475054891043260011652),(1940,1737206710017479958566),(1943,1737170469836129591343),(1975,8326485414420),(1976,4546677822409159177),(1983,8742243842215076),(1985,2309849960703451027098),(1987,8880641365041775),(1996,33349030595),(1998,2143215012239865051183),(2010,2199422118262034716728),(2012,2051559162755627710123),(2022,1155105406359131167288),(2023,27694548623),(2034,4349789523488366767),(2039,6838367111687812),(2041,114846),(2045,16383071558791),(2047,57767572),(2052,3320499291467827720),(2056,7085755747341444),(2059,15489718126728),(2060,22962928652831),(2063,2327971456855651418142),(2067,203557),(2092,2199422119913181192254),(2093,4620460215217512623),(2098,59091525),(2100,8883537143519956),(2112,20493318781483),(2113,32805857940),(2114,30920232591),(2115,17063668138561),(2116,49888918),(2117,8741138678726721),(2118,34016174273),(2119,4295746327954907708),(2120,13238136269205017),(2122,4566173758381447842),(2124,66447031),(2125,22827235056196),(2126,12885122160547343),(2127,12815647716460587),(2128,17419498516127),(2129,2180901767238656489510),(2131,1050360928622021330362406),(2132,16589229743775),(2133,27836912270),(2134,32274473646),(2135,11687544483519044),(2136,66418324),(2137,213845),(2139,13353362459780),(2140,14177430941711),(2142,27425576073),(2143,8847113526539938),(2144,1088250721305268557792410),(2145,2217922837779799710874),(2146,27426903689),(2147,2364666647815671863966),(2148,9020967879733256),(2149,8460704180427947),(2150,17622442811081),(2151,16383207117454),(2152,41757838),(2153,15489719176334),(2154,33483506396),(2156,16935246204054),(2157,217929),(2158,10317556886820389),(2159,51730597),(2162,55935647),(2164,16593392079502),(2165,31319215759),(2166,34020377295),(2167,16452052139151),(2168,199467),(2169,65389264),(2171,61170341),(2172,30915776143),(2173,28506688165),(2174,2365009626313877659716),(2175,27432946341),(2177,15696548432516),(2178,64316069),(2179,30646815364),(2180,22962928651295),(2182,204595),(2183,298910405483810527054027113626),(2184,52093286970),(2185,14179574231055),(2186,8918513877615778),(2187,3320851128609951269),(2188,3102076522762760),(2189,62490254),(2191,1163919969537734050679446),(2192,44055174729),(2193,4169151857939541654),(2194,8882779749193841),(2196,8777844433973413),(2197,22962928651278),(2198,7436570533853752),(2199,4617465618506215972),(2201,56966798),(2202,30255718093),(2204,8458294949892684),(2205,17626207196860),(2206,1163753641890540521332362),(2207,15143566403226),(2208,13975604524722),(2209,39217809924),(2210,1192254240210520422848666),(2211,3718157473740518424),(2213,34418833624),(2214,6836922120737924),(2215,59078292),(2216,2291727934025726773910),(2217,17626208514231),(2218,4566174034208326818),(2219,34021169300),(2220,8918925657080994),(2221,39209683460),(2222,5588619561984085017),(2223,1182342260393806694420),(2227,8883537142993620),(2228,70278),(2229,3026854291336740506632),(2230,4439684908055106198),(2231,24607800974),(2232,58531465),(2233,63292105),(2235,3753620832672309799),(2236,67224265),(2237,174925),(2238,537784795454474921147392047),(2239,17143555274960),(2240,28361698446),(2241,17347406758424),(2242,22962928652814),(2243,1211263736361292946569378),(2244,14321487286926),(2245,17625670340759),(2246,4186671745179099196),(2247,13081841052814),(2249,2282522399502236216994),(2250,33618519735),(2251,1797563733255743338486340),(2252,8880231465402952),(2253,26881102468),(2254,15417636077607),(2255,32941109914),(2256,6777926045398510136),(2257,3429221057035267631),(2258,48053902),(2259,6837817086647940),(2260,16589230019214),(2261,16587612308639),(2262,14320815146638),(2263,30655221957),(2264,25550747299),(2265,17626208786652),(2266,66437845),(2268,3429220919596305929),(2269,31328409797),(2270,1996074744839839255176),(2271,3898583486015310984),(2272,8881883433730644),(2273,8142461599575702),(2274,4186670233074847824),(2275,917894696594268122326148),(2276,28507738309),(2277,16383207118025),(2278,8706511870202504),(2280,8883536442749025),(2281,2256062974621686345),(2282,28368792755),(2283,67224280),(2285,59093121),(2287,1196985704176084227021474),(2288,14044563013663),(2289,20486200776207),(2292,33612203679),(2293,14252499100335),(2294,16864779537033),(2295,85641),(2298,11689816658844234),(2299,4406372997044809),(2300,17626204326588),(2301,13081173905055),(2302,3500820990655270020),(2303,4620463864878575817),(2304,52500105),(2305,53565093),(2306,1071787896534285455880),(2308,17622442811591),(2309,17626207189140),(2310,32132915855),(2311,2236207379969595496098),(2312,1168651557805832794610825),(2314,17624591612111),(2315,8881876168130585),(2316,33864349721),(2317,8741138678726681),(2318,33344797816),(2319,15417622195808),(2320,24459406872),(2321,34426188475),(2322,9023160460567113),(2323,1182365901447415660622991),(2324,14320540622856),(2326,15417631883318),(2327,17418436285572),(2328,8455124324499998),(2329,8918790369022648),(2330,16522780663904),(2331,8213862748890262),(2332,7436019162959369),(2333,15696548432533),(2334,4566135199501735076),(2335,8738527338611258),(2336,30106239001),(2337,58801248),(2338,12528190827142),(2339,8776879538801800),(2340,13288006049453),(2341,17341768331895),(2342,2310249382204698132),(2343,17338547094046),(2344,29578589844),(2345,620115059423781990279502498),(2346,17626205108411),(2347,16591650660033),(2348,1755833809456456038438),(2349,34426181819),(2350,8914728121099418),(2351,6697975103970989),(2352,49888910),(2353,1921998832548505221168),(2354,29577264788),(2355,34007760532),(2356,25953123987),(2357,49888915),(2358,25005965882),(2359,25550470798),(2361,32405564111),(2362,27694538374),(2363,22962928652847),(2364,16314218419850),(2365,4617537911381051401),(2366,15212555105962),(2367,620167088573457360630143650),(2369,3735817413582200452),(2370,12393710260367437),(2371,12393708110520397),(2372,17626193820848),(2373,14039999611422),(2375,67224277),(2376,4294759446740548746),(2377,1182775521852833964088),(2378,4620604739269545148),(2379,34425127632),(2380,4566173758378302119),(2381,1755833244294187865638),(2382,4475466169712689183),(2384,2328618776941956481566),(2385,6626778619869223),(2388,1996037799321368610952),(2390,612870902832417705626519690),(2391,8742248285587529),(2392,17416687291012),(2393,8175441031532648),(2394,17074701303937),(2395,7473132541086238),(2396,2291836020415978103446),(2398,31326309001),(2399,31455796395),(2400,9024343484254936),(2401,31328406153),(2402,16592452820682),(2403,8882986581084364),(2404,14321487269511),(2405,7507834273096868),(2407,16386830994574),(2408,8175853072579641),(2409,17143418954444),(2410,53565603),(2411,53577388),(2414,16865849068186),(2415,2217796525470205970568),(2416,9019316196362761),(2417,18973426985476),(2418,17074301014193),(2419,14177456166025),(2420,17622442811593),(2421,16524004139705),(2422,61190793),(2424,17693038451886),(2426,4457767540835573385),(2427,3838056739380740),(2428,17334653993496),(2429,15421268400201),(2430,27690344070),(2431,8390126304813617),(2432,16518358590126),(2434,17074301029553),(2435,32140284639),(2436,4638583951248941741),(2437,4439649723683007655),(2440,4439755276799274151),(2441,20493049026058),(2442,14179603649673),(2443,26746521410603),(2445,20493050336783),(2447,16040144767620),(2455,17625668504248),(2456,9024617686595245),(2458,317525544645654402562316660898),(2459,49901215),(2462,65397473),(2463,34022482605),(2464,13097123768985125),(2465,17074705257134),(2467,6803527817059999),(2468,7929841251599519),(2469,32405560001),(2470,32405557953),(2473,15972895378596),(2475,4088545416614408),(2478,6882167130661),(2479,31318429321),(2480,3753620981390800953),(2481,6626091413303817),(2484,9857678887365652),(2486,24473325193),(2489,8882986311865036),(2490,8777841881485974),(2491,30915776137),(2492,16451657373322),(2494,64073941),(2496,15348109232264),(2499,59091585),(2500,7859057903355964),(2502,73353),(2504,12185803234954),(2505,53516353),(2507,18423023689),(2509,24473325199),(2511,17694254546624),(2513,39654020),(2516,31326310597),(2518,4294759099380866698),(2519,8425382100427436),(2520,88129),(2521,67224272),(2526,2143357926891024847368),(2529,29577262213),(2532,8883537141147848),(2533,16593392080073),(2535,88222),(2536,8914934680870036),(2537,88161),(2538,41753735),(2541,32128199847),(2542,3392558813812912678),(2544,2198483185216870440456),(2546,7331017444116560),(2550,4088545416614425)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33705,get4 s33705 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33705 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3168b2a6cd425b138920a26884e296ba5aa27889ea20b8b4a0969a621034143017a4b62d28fe63e291b223d801a0038baa4f5814228ec4fa04b8bfe28e82cd2ffc7be11441432bfa3f232f909e8e5843e05087be46389052eac05e23d800e2e6c4e224d4b2b42fa2792b2c9a65e848f7006800e352995223d4907241a7ba7a2490724183329b19df1241dbc20cb9c5d23dc01a95a800d123c81e36e9e221239eb5207deba789833272547eb1faa07a377a0751facdea37da0851e4c79281f8dba81e47933748dea82546db01ba5ed160c632114c6da241a00a0cb9e1d111ddf20cc9e890ecde1a0cc9ead006c00e3688019009c7ea8229d4a114a051006c01a00399ea00942870a1a06a2159c850b3c3b22ca4287212884e72340270b3800e00680260a18e2a0f8844611b8582882941a196c62a3da45b776e9e89111c00e0b3801a0098286111453f86f856e14f881d111c01a0f8808686fa20a38a800e482941a3da856e14f80e220742cf003801a67a800e00682ce009443b752833673e441b81d9e1a0d99c890b3c28638a941a0b3931611b908218a87ad0b3c2865068f0e0eb8e2a38d8db20b388061e980721068f6a75b9f3a28183b22ff83362ca9e567ad9d027af80fe3e9a13e47f920687891a6989a68218e9e8616d874d106c7a601c9d6e201941a2ab9f3a281841a24183363d58f3608999ba7ad99b61e48a7621c88f5106ca067ce865a0d99b8a10c9c090a1d5163f78b4a96e82850ecc3b2740842e74343b3111843a795428767a8b4a3f98ce62bf8e360a184e6106828604b8e2a0ec8a3b75b87a50ecc28613983ae2d2a4b65458e2a28e8aca0ec4b2b74f9ea610c9f110ecc3ae38a87a60ec9f3a281833694d9e550eccfde3b28fe63398aea2bd95164c092fe6609dfe31a8b2a3d583b12cae46603c4acb92d95161d39de61d54a3b4cc87a67ce8a0608983367959d0210e9ea60a28755281ddc676b843273e490724186d9106cc6e36ba5920c742872d28fe63398fde13ca5ae96a8d8e88a402700680263f7a20a006800e67a8026006800e0a18e6224d84e62d28fe63e2a4b63f791b204b81263b484191ebc7ae7879bc20dd9df11ebca3a0d78362723441b4f7933210682da8f787ae2814a3b80283667174a074cc8a061faa08a7c684427524a070b693de3058755106c7a610681410a1c01a003802624d84e62d28fe63e18f8a2bfa4b63f795168fc99ca3969b161398b4a46c812e04982863b39a0a32a8f323d4a63e2819f9e677895629b9aa61d3828d281c95e0508a050a1d332050843e1d3828609c855e28ea33e17c4a3b6c58a6a59189567e74a074bb92f64be98924bc49db062819a00049d33f795168cf49a38b487a5241c34a0cd9df1160c31a0c58bae007a20d009c026006800e0f88086764920a04d810a16084ea88392e22eb831e050939d160c026006a1ee398800e50680860f88136045810a87ba1be00885822918a6a42e481f26893da207834e821a08e76692d67f8481f7ad9ebe76092d67a147eb1fa83667259b8a1149c811fade2673e845278447a71e98f15009c00e00682ce00947a724183360d39bc1009c00e00989351c3cada2c0840f9e18135064e3325fd4027003801a0098e62064a0867888366724841a1c383367ad419300684ee064800e1e9840e1c38142201470f049812e13b82da88d8c651aec0da034a332502469f7029c961109b89103c026398841a3c3812604b84ee36c8a621fa881e10388422708aba93a80be22d967a43090661d389062fc8c9247d91ca1a7870e41f9b2e2cf86b9241de1e72383327ac470f3e9919e78a8366823440f0a18a621c389a22ab89061038a2603149072898905268e06a721834e7aa490724195e245c93e20369c85241d00a21fc2ba523481f10f88075a696d640296e910fc80610f9eba10b9f21201df1281684367a947eb0b687af9cd80ba6c147a700684ee588470f8d789da2068bbe2cf870e093823a07982711b6deb276b83627a2443f112843e795469f3328d0a4878c0a787458325996b62764193006858200340c71ffa381018c2961c34027009a096788806203184ee13a920a6db9eb60cca2d272440c77c79afe6be80c6139920a0649eb61a783320cb9c92803807203a887e22982269088a751a7e71a123c3327244193396a07a8759d4e5068caa0648f2e72440c7396a07a0319eb610d969232a833203c9c91031e1d6318a6ee753819272440630099e220f29d9201c9c9201884ea473806b0cc9eb5018dc92396a07a123845e0649d4d009d9ea0b384f2160812e0498e5a5068aae3258caa9d48aca009879201888de785833203c9c85018c0f201a40275069b160b694061dda6ee0c78efe49d80c6018941a6bb844e29d969a3d88025196deae6f9819274045830f28935123c3ca13c41430509eba7958442740444f81f9f161108436751a1d67ab4143050975e10d9d510eee6c280142cf1398935050df221139d0d01adc8a0cc9e19) (ReplayFast.packedGroup 6 0x3d48fe23e391b10ecc2ce23b8026006825a0f38ce20158b4222695ee244891a46a81ca32f8c5e0ec491f57b95923a848ef0068e4222698ea096489b006a56a39082cd113c89a23b40ef01e80ed03accaa03a4243113824279948ef7e28dc67e0489b3758dfa822424311382426f9481f2079eb20db9e89207c33a0d0a009096c25a201c92200645a35b796d640096e9153cdf6374a08910fdb3610f8ada2bf854d14fceb223b443f356841f3379b35096c25a0b3807214ca71210f801a9d185a2107831e14f99b60ca9969107c5320b3a7124979aae1078b9a643991a0679a45168c80609687e5107c26232f88a691b43bb260984509bd50a4039501096c43e201801a0fc889a09b962a43f89122f0a60a168825909bc01a10f83f22268c1a201881e09689b69c68a5e88d826e25883ba2da841e2478d2203c8aba3278bfe4da89864d64bff188a669107c3f2107489b1e989b6114481f0fc9aba972826241c891220c83b2168c9b69c683ba0669d0273e832e74c43b30ec890620788ae1ef8dd22938b6a844a46910fc43e14c82ce168880610f82ce0068bfe2268c064e74bff01c9d6e12b443f006843e201489b34d8d1a34e8d2e10fa7120b3853296aa5ae48280722d2a16e03aa45e3268ca6045a2b249e443f3908e4e13a84528c687be10f8b6a5b5480722688060b38bfe352801a2eaa5692ffc0a664784062684bab14c82ce01c99762e6831e33c953a380899635398290c7c5320b3a7126919e66775853e0c74b6f2d28ba9201c89a2db8bfe2018c071319e667ba84367e24bff2ca80192eacc96682a30d2dbc89a006853238f8b6e2e6df7e8bb9ead14cd68a14c4b6f226893612b801a34f8b2a25a8b6e39c42cf0b3914e7994b6f5068caa6a28392064914e9314b2b34e893529ec3f213c4a3b2669821281e56a4e1982a2638b4a5fb8c9e279c6228c3489b23d889a0068e429c687a5268d6de5a6901a5b5489b22688f509bcc1a297826d23fcf523f848f700683f2141426f2db88a223f826d226c01a3908803200843b10e9d01200c01a3908e4e066a3191facc6294a4413104911d1eed10a7e09f5a0dd9c291e4d1627759c2a0d99f81197c65e2009c2903bc0ee42e470f506a48e064469f2da84190edc3b61f845f729e8ea617d465321089e9178c1a681e45cf315894a86545b702a942d101c40679745a332a80f1123cf323d3848d14fcf423d8a746123d1e603c444f4df83420cf9c8d103c0da5dc431f0cb832a7d642cf45390ca775426f25989e5050c5a219496ed009c0264ec41373dd8aba03c405f53f94ea3fe94f9009c0268e89879009d00e3fd987d006c00e3688136009805e0f8801a13e41370178026050a20a3f7846e11a80860f8801a003813614181164b893b26cd8791050c026021805e0f8a1ee006800e8828fde48285064b893b28b4a14614f81420d2834672341438038dde8024027006848e050802631b805e4c5844e2788b5e23d90820c780c20b3a5a618b8efe1a7826d0b3c01a017931631b90826278cb204ac6261eb4027123812a017844e00689e22d789ea23d81420b6800e13e812604b85b66cda2362b68af22bf8fe68f78026969942a49d8efe09b40272ca82ce1eba60200942cf3189b6e1dd889a07280c209b85ce178858d04ac01a123814204a8c6e0b3805e4c5844e27889ea23d90820c780c2103a5a618b8efe4a2869f65a98ca0d79aa904ac48e017844e00689e22d789ea23d81420b684fa049812e16d9b3688d8af204aa5a650a8efe792448f017844e00689e227a882e23d8142138846e11a9b36698870d113c8f6050801a003805e2e6844e1e487ea87589a1113c05e003801a05088f62e6844e4c5848e1279082268862e1eb448f006805e003814223d8b9a1138c6e0b393b1113c05e003801a05088f62e684fa04983ca16da3de017801a113848e5b7444f5b7869e11380d24a5412b006805e13e812616da3de006800e04a93b116de736635a72104ac01a003805e4f5812a123c0261ef87ad04ac2da31881290b3cb4a28e4143006805e23d814230182ce12389ea2288bfe435448f00386320ee8dea7889eb60cba00d0b3cc0623d814200682ce27a88a216042cf30188f6017848e0f2812e2ea801a16d87ba75b82cd16dc3ca04b87be0ee8c0e75b83ba16d8a060cb819a7404c0f43b96ad301c8f6096814128ecfe63398d9d268cc563698d9e6278cea8c49159123cbaa00684fa017425b18c8905050c8f6006800e01781422688c062e68b2a09684fa2db83ca123961228e82cd301c00e2688baa1e487ea006a6850ecc3b27224b2b2ca96ce40096e12cad00e3fd96d128ec7be24149a3050840f00693b2003425b13e83ca28e4143003801a2d281420968fde545840e8cf8451103c01a003805e2dba3f2427848d096c7921fa8c5694a4143017a4b62d28fe63e291b22bf8aea2bd95163f788f6006800e050825a4f589e227a882e13e8a3a049812e226a3f249781ca7cc909e)) (q (ReplayFast.packedGroup 6 0x1898129054c21248a80e104adaf265a83626aa40c7015807a018801a11a8a7a201806201e805611aa1d604aa73501ec07a9c6806101ec05601880ba01e9b6e201879101ec9360068062090805612589220a1807a5068d4a1e48caa0648e3e3bf8a620c282da34f940e2ab8392931815216e8f523d880c64a48e95054d41a05483c6359407b01582860c2801a09082da01ea56a4f7825901ec0560a1830a00682da01e8d3634e8d1a34ba5ae15f407b0a18efe015830a00689220b687920bb8c1a32d8aba01e85ca3d49ac21c6407b01582860c2801a24882421e48c1a32d8aba3bf82da3db8eb23f5807a34989350a1c01a248805601880ba64b8791031c6ba0319c85096e1328aa424301580621f982c61f840c70318aad04dc286101407f50680f201f80e103ae6ee31c80ae6dba6da18b8135018c0568f7801a01880ea3908e4e248841a069819a6e2406300680621978e3e09040630c8825a018801a0ed85a10c8c05617d80620068cd6154425b0068b2a03ac062006a15a17d4063015a3de0ee8412506801a09683ce2488e4e03a83ba104841a018891a22c8286064406303a8412006825a0f3892239383ba015846610683b21eb83f2358920a2f083221728061104c01a09683ce2488e4e0ee805611b80ea34d98b6106898e25e89965fda1d261043cf006825a0fc85060eec0568f7825a13a805611b80ea00689220ee891a24488b210e43bb09680ea006892213a87ae1388056189842648283210eac5ca422425b015a3de17d42432488791031c0c606440eb006824209680ea2ca941903ac24201583aa02b807203a43ab090801a38f8e42197425b0068242384a23638f8e42015865e0ea931e12c42430068c1a0158c620b68cb60988aba104846e88d82421418d4a349825a84a8ef60ee89e627e85ba0f342430068056318826210a801a10484e21078d5e0158c620988c1a32d824224699121cb8011090c01a10484e2107824110ac72e0e2441f015841211b8c6200684e20b6a236098853e350920a1cb992d104c01a0158c6209882da104841e352842a8f7865d10ae236244843e6cd8d2610a441f31882623068cb62ae82da33582be9838d9a23b8ef6352928a58283b9104c01a0158c62098a0b60e2865e015801a3068c62098a0b61138412244841e3544413318826282d844e64b803e24488fe482841212c444f64b803e31882623068cb62ae82da33582be9838ef6985443b106869e15382865fb442b188a275104cd2635182da3188cb61fa83ba84a89e62ae8ef616f89fa0f3cad298543bb0b68c6203bccb62ae80ed0ecc01a30b83b20a1870d0edcea2104425b3bd862209643b32918a6a960431f2d2823e2c242432448d5d03bc622262407b352927227940570ed801a0158cd60ee83ce01e831e10a83b209080a603b86323be995e1f6424300680560f3807a0c783b2090442b0c7807a0f3805600683b214c440781d9c8a214a0650ecc5fa683431f01e83ce0ee83b6006880635282ce0298ba9096e2b23a5a12901ec01a0ec807a0c783ce0ee83b60158632634825a4d8840616843b301e83ce14c407b006805633583ba0f3a60e31583b636690fa20ba1563068d5217d8c1a149807a2568ada2bc8afe2798fe200aa746123431f0f3801a0ec801a248801a0158cd60ed8c5636690fa8558c1a0f383ba0b3852601e8b9a10a8072380831d01fcaba01f88a90f3c01a0158cd60ed83ba0f3843a1608c320f998d2355443b0ed88f50f3c3b600680563358c1a6838c5643e8d9a8f583f29d743bb006805666a83b60ec99aa0fc84fa11e89221e9807210e819a8c6891242643b700680563848e1e0ecc92214c425b207926a7e0407b1fc87f68d64057006825a0f783ba015801a0968ce201e811a0ed407b41784b63a8405701583ba11383b2006825a33882de95a8d4a4e2889a352801a14c82420f5807a15843bb096801a0f383b23388a060ee802626d8d550eec806006825a0f383b213e88260158ce257b880224488c611687a68c6822615383ba8c7a469281c25a00683ce0ec8505226e65e22648033568c2a47843b30068922015801a0ec88022448e71200c05620043b301583b214c49b718ca65d0ecc01a09683ce01583b1247cb4a629489b5468f69200c25a006882620043b326d87a5015c01a248801a096805663a83b1015c89a0ec825a00683ce33880563068d5657b905e2d091aa091a33e1f7489b00683b2247825915fc6221c643b300683b20f7825910ad82a352899628143b315f8a5e0ec801a306825a2268bca2daa7123068ce2356953a69184292dac50615fca5e0ec801a09683de2da801a390a7123388c1a3588c9615f8e4238f9b1610a4b6b0068ce20b78c1a38f9b162db4a5f0ec801a95a941a34e8d3609689b7044a17923fcc1a33895ee0f7905e3e38d5a1f68b4223f48ef2f792711c6e2b21c6489b3528ce20b78d5a14f927235043b30b3825a0068ce239083b20f38c1a35580562d08906) (ReplayFast.packedGroup 6 0x4f38b328a58b8654b80d21368c869759c3a1ef84e22ee9ca92ffcff23fd95d657793c60348e9e2cc8b868bc896a33095b623b81325714b1f1138a2f0a78505113c02e17f844e5cb8bfe559954e5568f823218e9e2c78a2e49681322e78f265554bff1138aae060829e04c9435113caae2ff8c0e113813258095f60968aa23bc85fe31a8c5a6054c6b3e08ef217f8e9e8d0925a2e78fba34195c9303c29e113443f04c843d113c1321134bff3bc802e17f8bfe560958a55e813255d899a7e64bff060829e00b81325154aaf2ab8b6690e4aaf17f8b662ff8ffa403805e0a78aad2ffd06e2ff82ae9274bff0ab8eaa7078b163bc8e9e26a91991b3c9961b345b35ca903e8ce85b1197c7c21974bcb7fe86467cd4bbb1c295452eade7e3ea9e652dacfae73a472713182fe1c8465f1979e811c8de6a48890829cd870f7bb9fa21109d15197d222420a7361c39ef50dec65e0de470f7f4844274a46a32c59d0900bc02e0918b6a1c386a21c887c29e8a4b615796811a8c02e1a88f8e1c38246151867d1c3c24600b8f8e1a899ee47887c20f7868109bc26e53d44b731a8c0e970a4f500bc6a200b87260e5867693e824689f402f1c386a212d877e094872a8d8920e47e8a4e2968b969a48b322ff82728eb8bba2f2802e15b904232c8ba92ffc6a22cc824609c87be0f2854235f44b71a8870e2cc824609c81d204c84b690c8b962d9843e52f95063fca2f294794a67b794e112dcbfe12d8ce5316c4da31644b768e84b5339cbfe68e94e52ffc6262ff86a21c38b32091827207481322e585fe339a2e60a795fe5729ede56f4ce70a795fe55a8b8e9264bff1898bfd32bc44e5424bff1a8870e2cc824609c81d204c8b9617f8bfe8b9950a5309ede52a4bff28085062ff944d328cab26a84c6b3039bd60ca9bfd30cdc2a3ea9c45303dc4a9709ded25ccb5a6859f051c3c6a230c872a8d8a4d2937870e04b81551c3c63230c98d61ca870e47e8c0e8728c0604b8bba2f7930a4ae93724c089723bb82fe9d180d26fe4c6753b93c206094b1316cc86311cd062668f2930ccc0e9214bab2ea91ea9a98c1b9d1942e0384c0f0ae9b9a4b38c0704b91fa29b8a5a293920e1a8872a8d8812642f4c030ab93cd2f9d002540450b2c58ffa1428be52ffd4e692695092f9dd7a6d94bab9b6a5512e6c2ae91643b32d9844e0eca4963bc93fe55a85fa5c543b30a795ca580954a57d8b360f383b12e3d5f657f8ff65804b6f41087e1012c04a4d44b6b3e399bd2d0e46257f4b2b4f1900e4f246cf26a95c513eced2656863216686ce0f984f92b4c4c68be4aaf95095f92a0d05683a4a7b82e86427d24a633218c8e5da4a5f3d691e928dc2e20b5858d284c70a8d14a0714d85910eec7360ee49ef11aa3f5279c286161967126dcdb67ec498b2d8a7368c0942925bc2e22ef82d62f88eee163492f3bea2d923fe5f254248f71c2946913ac4ea9a348ef2c6a409239c28666446170a19a71173ca1227d43b718483b510ac61610a449312485cd0c7c9fe0c745eb0a185e90bec4be0be48c730292d9226c286965482740998d1207c28643948072999609200c28664047f70a19345165c286165459b0a18599163c286163458b0a185891fccbe68d547eb0a19b250e9c2de0e947db0a18c011d9c2868ef45930a185911acc6b2499472f0a19dd90bec2fa4ac415705b8236055471b13499f91c3e7360c5820e8c746df0a187d61f88632411401b0069f911b2cff200646bb1b88e651a7ceba8ca465f43d926d18bc2b653c462327b8b1e46e45fb3fd8181172c2b652845c3036892d168c7fe51b45832a0a23115fc3366ff4527521852653e4563230896e23945334048531154c9c69d9454f94797a514fca9e035898e8b545333fd97cd141c506542452740495090bbd6f60bb45075438ff6540425b2c7825913ccc8a2e3443f10f950512dc29e57640b302a80b286c403f12d803e3cb44b73cba402007803a0298c15129d48240d9485123d48a4089485113d3d206094c110fd3ce06094bd10ec29e57f442b480860a5bf44278a6a111107d536747441b11f8482930424309097c9104d8be0689a3d101e3c256542ef1d997010a1c6ca0a182ed0f3c9a632080d628d9b910f1cef28d043bb9359a190edcef28ae43230c8915d0ecd5be68595cd0e4c5c6170432364d890e0fb42ef1b796190a1c6de9d8425b2c89815090d5b20609785064d41e4eb41530ad9a0504acb328448a4e2df411f2cca2662df40c70ad82aa4f2407b01e896101fd76e263977d01ec95e2918ada2df406303480da52840572108cb9003c00e006c01a015806202e807a875846a031a6ee31d811e13c85023938d3a01f411f015807a031806211aa6ee31da6da006931604a8e4e047918e054a58904ac056018807a031846a9bb8c769b6931604a811e4638956054cb0242c411f11a817e9c8811e255412b015806201e80c611a80ea009801a13e8d4e02ea6da054a6ee129a1d627889ea227a386))) (q (q (ReplayFast.packedGroup 6 0x90f985a8d0925644885b1142c00a1ca86561a944ef13aa48204c8c6513ad33a6e682ba513950e04c804e2a586d2002850a13b84ea1f5827e18382fe1318ad27988a4e219450b4a58509195e6121f54633341865694245c323c83bd03ac0ea62f9429111cf1e5b944231119c5d0edc60a284425b03c8ac25bc422f2ae892d017de4e80e835e739402f7a39ec692c9ece0d88fb276c83e67b2401b0a1875e1f5400b18c805e10886d22d2823a002902e34e9905002c05e108a4ce07486d204b8126635802e17f800a8728576150856e0068fde0fc95ee94486ee09f873608b9bae846952e293a5d6868a73647a422f2a594f6131822e5d497264dc936e0bf8c169cd9e5108bc0d25ca81fe0bf822e42b83b5006c422017812e2d2a4ce1f0a3d2096400b0ae8b6610898d68728a96017a4ce15b854215d86d204b81323e7802e17f87624a5826e17087c23f78cfe0fc95ee94486ee09f8736002865e511400b9109b661348f2a0069f5677b800a7bd47c3017a4ce15b81e215d86d204b8b4a04987c21f48fca930a55a0ff82de05545c393385762d2a3d20968fe1108c6d20178b4a108902e34e89d1108c632108444f349a12a3bda3fd108c05e1b4813211385c265b9bae84690322aca5d654b8816330842295b9cb9170c44e57a8f7a113c132017844e65b9bae84690322aca5d654b86d2017881617080622ee87ef0a787e352e94de5288c8a9de45c3170829e1c9d4b6536949e0368c8e9de45c3321829e158cf2278294a9113c1320aba53a0f6c29e09b405f18c805d0eedd6e6f7405f0ee844e0178132872885a543983661a987e0348b3292ba2e6614858260143bb00b86d201784ee11398d604b856208e83ba1c985c20f687ee1f88ff25ca8b3254b80d213188fd1f8d8d603487e11fbc27e2db96611f8d72a59a904254b87ed0f6c02e1b4805e13b844e04b85620ee8726170823a1fc8ff21f8827e0f680d2131987a3fc8b3254b88ff8cf8c310f6c44e01784ee1b4802e635812e15883ba1c985c21fc8ff21f8827e0bf88fe07f823a17f8aa20ed91260f680d2131822e07482720498b32288937a3059d6e9cd9bdd1fcc8fe635865e09f87f123fc6ee1c287f31f890425b545c3635944e635823a17094f63fc8b328a587e28cf8a4e09fa1a20bf84c69cd8ba91c9d8d60ae88fe51385c317087250eec4ee1b487f21cd83ba93082da0b582de6289d6e4f94727509865f0bf8726131865d170c70a4b294264b383b9158d8d608e946a1588b32410a29654b82728cf9b7a1f88a4e15b930e868a73612d80d21318c31158d46a0ae9755113c6321139602113805e1588ff20a788fe53d8b3292ba69a9a5a51e53394a652f94e205185c1158c44e158485b0ae950d158c29e0ab843d113c44e01781322168a3a57f805e11381322168ff228e8bfe2ab8b3292ba69a9478c020a794ca52885625374c030a794b92ffc2ba23f4a3b3fc8ffa28e95ca57a8b3292ba69a2e1a51e57395be25aa3a65764a3b3fe8ff20a794f65308b3292ba69a94794d252a8562539485b01781322168f7a57aa69a410952e94784228e4a56e731485b0ab87bf0a78cad1a8dc4a0659ba1113c05e00b87be3fc885a11386a23fc844e28e957e034a69a9a5a51e55c957655e8c8e3a7a6ad28ecff20a7844f51994622cca4ae9a6a696947945a514a28e113485b3fea47d1efc02e93687be0a7958d1efd4664ea9462060a696515444f515882a323885a517405f18c86d200b844e2d8813208e805e2cc82724d3812e15b8b3263587bd017c05e54286270ae9879017c44e08e81322d886d200b805e1898b3209c934e04b81e22cc825a9d9a2968bc8a4e277a1a24e5824d189c0266d9844e04c805e04b8c8687298d617f84da4118a3a034862626a899a6074a3b51294f253892962c39d09017c44e08e81326358b621b4802e0178b3209c934e04b856e1efc25a9d9a2968bc8a4e277a1128689a421efa7367bf425b15b87c21f4a4c26789d6e0b6925e47a405f6d9805e113813204b8ff632180d2136904618989aa28e405f6d9844e63581328729296017825a17f8c86910a52653d462718987be930a11275b8a4e2968a6e29c9cda73989e27cc925e05690bd189dfb67f09aae712444f189844d017cff60174b9b2e682ba90b4b9b30094f1113c44e10e95091a8c29e561444f1138b3e1a8972e2e68aa694783ee1f4944e64d8eea32184da03481328d788861739c392e6c6a22e6906e5574b9b2e686a311386a20fb896a2ff8c470a7a51e3fc993644581321fe8e9a580a1224968b9e45e95f68cb95c92ffc44e9478ff22d98b2b04c8cad1a8c6a22ca8bfe57995de3fd8aa23bc85fe32184da04c8c465704bff0a786a12cac2ba1a8c5fe2ff93c24f193ce2ca89aa32186a12ffc1320ab94f253a8ff63194b1f0a79561113c44e2c795fd2eec29e53e4b1f113829e5424aaf90d94ed113c44e2ab972e3fd944a0a795652abc44e3fc8aae00b8b1e2ff95e656295f2) (ReplayFast.packedGroup 6 0x18282fe13b437b09683ba03bc01a1b5800a40987de1caa1421f984e26338ed265684fa2098a362798d4634988e62f18bde03b425b002801a0968b4a0de987a2d69d3a6eba11a40c8b8228f8a4a293a57203c806271f9ce60d883e26f5437b0068b4a00298ce0de9b662d69d3a6eba11a40c996e2e08a3e2928a4e95c813203ca3921c984ca1879b5a03a437b0068b4a002837a2d69d3a6eba11a40c8b8228f8a4a293a57203c8c860f8805d0dec23609695ea635860e321972a53da33a0de99b1096c01a1b5800a6338236096841618381321b3956a57295f657f8b122a48b4e50491d9096c3ba4ce98d6006a4ce096843e2d9800a633843a6d9443f4c092fe4c399e110ec132006812e04996a20ae8a924b294c2305a50a04e91d2462893266794d10eec2363de425b35c8c0508dc01a08d85ae50f4237002801a63383ba2ee801a1b5800a633823610583ba2d2812609d813210ea11a40c996e2e089de205825a32f80621fb443b09da4390eec2ae09d8c0d08dc27600686d6002823674e903213887de675875d08dc2ae61e801a2d2800a63386d608d8b6674e90322e0818213881321f78cbe03ca2729e889e601742370ab827604ca539027c09e08d401b002801a63583ba2e58e7a111843e00698d610e960110fc00a00683ba39e8b96635843e111ca2e2e3443f00283ba39e801a1b484166358b9604b843a04c8b3257d954a5728b365739a164b4973d10ec29e0ee801a2e58b666358b290eed43e00698d60ee95e90f3c0d291443bb0ae943e00698d64f443b3091868108dcaca5fb898e60640df04b9fdd009d5ca0ab9821006c0262e5801a5cc800a0098e7a1b48b3200680de04c823a09c944e0eca2f23fc82350ecc1d25cba1ca0ec97067b897126a1971d0ecd70a5c588625c84237002802639e8b3200680de04c860e5cb9a165cd971659a8b365c640df002802639e801a5cb8b960ee80de3fca2f254b8cbe2c78ff61878c867b89c6d037c3ba009801a2e58b1e009801a2d9813255a81825c5401b002802639e8b962d686d2006860e0ec950e08d8ff29d9a3ae8bc86a61f987de54b8a3e2928a4e95c83e20fc860a03486ee09f93f271b80de37797f908dc0260ec8b96623800a0098e7a0068b321b483b2543823a09c81d23bc8612132823660183ce62242371b48b3208e8272183800a39e8ab26858b7e97882364e5988a5ba99e21349f0e10e43b3006860e009800a39e8b960ec8ff2111a3ae54b850629382fe18280d2868a7366f843b31b480262cc801a08e827218381320028e7a2e583b210f84ea00fa1ca8e484ca6009832621938e4e496e661980d667884d21ff87c670c44eb10f8b3218381320028e7a2e59a1660c98865b98b36613443f1b48b3208e8272074800a39e8ef2184960e10fa1ca5fa83ce617443f1b48b3208e82723bc861218381320028e7a8bc8ab26858b7e97881d2583843e13aa1ca61744eb872983a2cd96c510fc236604982a4d596b267884d235b843b1f19f6d0ecc0262e5950a1b480262cc801a08e827204b860e04c81260028e7a10e94aa53092ca4b395020ec88628a68c1609381e6539443b2cc860e04c800a39e9a160ecd4c254094262cd94d1006c00a0098e7a2e58b5a1b4801a3fca7668eba2f21f9952e28f8a4a293a5720ec8505006c43a006a43110ec01a0098b962d9843d006c00a0098e7a2e58b5a1b483ba0068ff29d9a3ae8bc87e654b8a3e2928a4e95c83b318280eb0349c6e0a78cc1006c0260ee801a2e58439006c01a00983ba0028e7a2e586120a78cbe03c8cc20349c6d006c0260ee8b9610e83ba184802604c8b660ec801a074a49a13a401b2cc8ab22df896a68582361b481260028e7a2e5827208f812e1fa86166c4a0220f883d20068c461859e0203a43b30ee861200981320028e7a2cca49292881d20ec44eb07c981606095d9132c00a8bc84e90eec00a0098e7a2e5850600981322e583b72d98cad03aca062f18bd24318d9a64788b5013d88660c986613c980100bd4fa01887e1009c0265ca80260ae944d009c02e61f84ca04b86d200280264ba860e04c8b620ee802e4e098725b598223018d065d583b640f9872608899a5b5860a01380d20bf87c603a80de5fd40eb2ae80ea7a49e9a6f889e221ea65e354a58e75ba59d13bdea29b69c7d0edc00a93086de27b83b507fc1fe9b444cb00ba4850eed4f600bc2ba54382ba00b404f18284ca0bf9f62969a14d00bc6d200280266e692ea18381322898b1653992ce4a594c25098be65408a7e301a50e34188f61348e0651a91d647794d23e08b9e48b8fba1c695263a68c7e35a8f6a01387c68fd82fe00b404f3a6812e0138c7e50984d24b392ca0bf899e52a8aba20b8f722b499f629c8376305898a0ee40df18280de0bf80f27189be2488a7b69cda7c113ac60a034a191009c0268729fe5009c00a13a8ff21b1802513ac4ea61e84ea13b972a18386d214294f616c987d183c6d200284e29a345b307f8612)) (q (ReplayFast.packedGroup 6 0x8698aea2d982b632b49af27189ae2564aeb271811e1428166141416b2718d9205a80792b4c1ea078805119edce218d438f0e3867a5244acb2718e3a9d9416b05a8b322b2450707881ea1414acb0b7812e1ca81e214149af2b6a429143ca4646d438f237884e26b42f787882f614385120058ba20e34ac704280ba014425709586852abdb4a6d18b092a6d8ae62a8b092a5da5669444cb31584c924ec93a9bc4a7329c8dda37ca0f929ce0e6370a0e9297df6636d9f6d233cac205f88ce9e5a4010d4c35270e4a3b0ba84151b0d5521b0836677441f707d84b128bc75212a4a2b3158c6212a46c30dc9551055c15621e41f716f84ad07bc1ee27c81f621e80be22f465729c8656844442f3e386c20ec40eb7e59e7210b9ef1018c7d20a2404f03a804e3798061207e2523b5858d0e8c81e0e88725113c87a0788155003c2860034203113820110ec43a0804a2367c820100bc02e080427f09f8201037c0de0804a1392f82011d9c7660804a0799882010e9c3a608048632188201085c21608049ef59d82011afc6be08047e31f882011f0c7c208049e795682011fdc7f608049d36bd82011cac72a08049b73448201267e53208046cf1b38201265cd2608043d30f482010f8c3e208043f30fc82010f7c3de080412f04b82010f5c3d608043c30f082010f2c3ca080439f0e782010e6c39a080498b3478201139c4e6080498334c82010bcc2f208043970e582010e8c3a2080444f3e18fce113425b096820125ec00a5f7444f351844d24dc28609c4933091a1621b08f8e1a0a4ba3a8855e67b492f2cb8fe9244c50a0bb48ff1b2a09923ec26a23e44cb33b86c50eec4ca0ee425b132825909fc4ca09f40df13280dd113c4ca113415f132815d23dc4ca94148f31328b4523ac4ca2b148bf13290bd21ec4ca305429b1328299219c4ca8c9476713287650e9c4ca0e948631328d29085c4ca085424f132824d216c4ca6824827132999d205c4ca3bd47f313299e51fbc4ca8e347e713296451f8c4ca50347df132a2a91f5c4ca88a47d3132a2991f1c4ca8d346b313286b11f0c4ca92947631328ca51d7c4ca887473713299e107dc4ca07d473313291ed1cac4ca6c4472713292751c6c4ca4c4425713282551c1c4ca22f46fb132a2b11bac4ca43c46e7132a16d1b7c4ca85f46d713292611b4c4ca86046cf132a1291b1c4ca2fa40531328051017c05e1b183620d99c7d1b1e25e78346ab2bba6151a9c84232d442713284251a6c6a61a6897a26098191a9c98626689aa602469b60f8996603465f0a19f19195cefe1d3463334e8201189e47a080459b1b08599184c2b64b2460f3d2904d182ca422df45b32f68bbe2dfa29624486e50ffc3fe080459b3e38cf9049c12608045636b48201142cb320a1a4c9141c4ca0b7a3f913edbf67a7835e76f44f31328fde9978b2e2ada66913bc23a0f944eb34f820104cc13208044e399f8201132d2ce002969d111c84a72a400b002820110fc6ea08044231e786c9105d67e56387065d143fb1be86f655242039e982010f9cb3e0a19a250c8ca7e2c38631080d63e0fe832208084160749ae246ba1b60f9a76258695322cc8422592a69692b93fa58996a658b442358f83fa0c8820210581d26b8a16649691ae86d8e9e54c893648693f9105d63e2cc828609c823a9e743fb58fa7625868b9659343e758fa76258695322e58a9a2a793f50f6ca5e12d432358d95322108321013c4be013806109fc2de907426f73983327b9423736d8dbe837414f6669b620d998fd03bc8ea7f4a0f637fa0e903ac0ea7ea9fba36f9fbd03ac0ea3788dca7f140eb26d9fad018d9223768df283b404f3738dfe838404b3758dee83b401b0b9a38a4919bc9002c00a03b8ff263d801900bc59a0fe8fdd002c0ee3fc800a1b1801a053802e03b8ff228aa7668bc813225a8062012a4ce074804d012c01a1b580ee3fc814e0029d3a10e8ee23b0a2f232f80f28eb8a4e2928a4604b8b2e04984e29d9841603a804a7389aa6014825a0c480ca8778c79053c0ee3fc800a1b1802e03b862609b40eb03b8ff200686d6002a18d00bc0ee3fc800a1b180ee3fc801a1b58f9e002876228a814e9d9a3ae8bc9d3a1f78132293a39232f80f2138802e18780ea635827e86883f20f8a7362e493f259e842236e869a5cb913a0bf912a4879e9503ac61e32f80e9053c01a03b8ff228a8b4a0f684161b58f9e00287621b283e61a698d604c91321f9812e08d83f20f89b2e813826e18780d205380e275ba7a9053dbbe7199c7201b814d08dc2363f743db03b8ff2006800a09d83da28aa2f204ca39232f80f200b861e03a43db0f680ed00bc0f232f802e1c98c86158443b0fc8fdd105c0ee3fc801a2d286aa1b5800a63b43e72d095e908dc3e608d43bb2bd8aea91ba2b10dec5d2163425b8aca4fd08dd24223940ef00686d6002823609685ae40987de0de80ee1cc95e903bc00a00686d609690261f984e216b837a5b5823603b93c255780d2) (ReplayFast.packedGroup 6 0x80cfde0808fe1149ccda3e6403f36c8532149853200f82b604c977d00fc2b636ca56a14c8ff28bc97763fca51e5e787fe2cca29629388d68bca3929d98db20a780d627795aa142803e86881d225298563719cbd14ccdb23fc8f0e14c901295a8b2e2c48c822e097752c4c1323c398b64048b8e5e98db295a8ff2523a2f22c497763a6a7d92e3cdb23c3a70e95a4b134048db23c3a56a3fc948e0a185328bca4165dd81d203598551bdc4160ba86f62c44b6f7ca9c0e2149f2d2bcdb1a6ca8db66c845ef0b582de0ff45a717b85a52abc15e7fd80510c7c31e23d4a8f40a8fdd295c0da03494a9216c15e2a347f308e87f11e8cfc63e646cb1dc86c91e2c55e097867d1ddcffe054476b1ba8f691abc34e768468724386ad17cc5f2796833270645f30d983366f645ef17b9ec60cc9ca917bc3662bc45a778c9db20d39bc5159c0f25448001146de4e770834e6f543770d283766ec45130d3a085130ddd288b9e61126dc2a4709f5910fc92e0f5ccee33583fd09cc23a2d2873609c438b049812e209436b9c688790cec0a601442f72be85b61b942bf10f8859087c2863fa41434059859023c08e27c8132780408f2be8af60a1856615b8586155800a0f8814202383d60879a4668d9a760f481ce1a186465d0869618082f644b421f0a1856615b858615583e2050808e0f58cfe0bc82d62be89fa2b582be0db836a0ce876a2ab8c621b1821e9bb838a0e78519087c21e63c438b318838a9bb849a17b42bf04c8286159856e16185560f8814202383d60f481ce002836e0da87a25e084c20af9a8e6a598b223788a26a444c36b985a663288de2289ae90f5daaa68f9ad66a08fb20af83d207342bf0028afa2bd837e19186865d08696130a62e44b414315985860a18af62b589223fa408f0f88566155856e2958a5a02385ee17c814207383d611f9a666b1836e0da9b469af98e5050c56615b8556023859e0f8800a16182860b58afa2bd837e1a187760509aaa6b59ac66a08e7e1918b6e14482be8869ace4418bd51ddc922699414315985560a1808e05089226be45a70db9af1050c59e05089226a741431e286460bda221023c3e20bc800a1598556161856e0a182d62be8af627c808e07386862489afa6da9a666b19a9e1e28646050836e5ce97425bb9b226d18c9e169851a9ed8aad023c3e20bc856615b808e0f59a666b187760ce99cd1ddc9fa27f8a5228f89b61dda6da22d4b6f6b589f22958a3e3dc87965ce4b6b04980512d3c4d61369799159c2861594b4765999622c24b430dd96b92cac2860ff483b256895e20e8e323674b1f2c0893e0a44ac725a869a867809d2a1c5b68b44a731cd850925bc36666544ef3f884ee3f7485b2d2901e18c8fde3f98eca3ac8f8a21687c1179c12293c83fd092c24a8bd85e510ec43e10e4323400832113cd02213c492f95f83fd23ce5fe29c423736e82351f7c06e8ad47cf0b68ac5132c2de132461b0a1892d124ce2612446130b88e8a1b145cb0b688f1160c1a2160454f46b91821ff8b1a84d44ef3e187dd129c6fa3f9407f1298b3286aa2e613b800a172807d13bc61212984ee1538ff2002807e8b98b1e14281d23a79ae22a1a1661f3925a4a086063ef974a1df9709129c4a6184c54e002807e40a82b654344a7002807e142808204c8b2a1298126078861221e808223da7268fb8619129cb2a13b854e002807e129850a07880822cca1aa271811e23d82b64af44a7049850a40a80820748b3286a813225b813a12998b525be1a221e821218d896d2cac00a01f82b608e83e6539454f002807e947854e0ad94e52c7c2b6525454f002807e153a2e61e1c2b652a454f2cca296293850a868813a90a800a01f81d2153824a468918a8c2861b0ad94d1153c1329c944a709291a2462a30a0ad94c901fcb3286aa2e6153976e129807e5f144a704c977e40aa1da94794865e387865e7407f2cca1aa153823a01f83e65e7407f2cca1aa04c854e5df8b228b9976e4cf807e14280820748db2280824a1ff881a46b918285781265e3887a271a42a05984a63cb80d672d454f04c97861428082153861a049934a5e4824f1f4887a078824d186c61a8b9a3ee5dd461b08e83e65e9454f18697ce40a854d186e2e65dd97ce04ca1da52397921e1978510ad20218684292bcc3366fa444b7299bee1129cd110ac42a5214aeb85ca2264e849b3186920226c4aaf67399da3ec99b51dacaf62bc8aae1da9af12b0d8de2b08b6a73c4ac33ea8fb273b498f5e1898e5dd49b310a84a526bce222e1440f5dc97825af840e5b0438f26b811a2ba816a271892604c8b1e2538ac226c83ca3a8a40639a994a9d48db22d984d60e39c4270d9c3e6ee9c32332923d0e3cb2a0cc9e7a79c838e79b4b2b7789dea0e39ddd2c4cb125b94b1f0f28b1d143c50e2554b1f271816a26b811a2cc81322ba907a90189b2948a42a38891e92c5c9c601e49af26b8a4729189c646d4b1355281829c949af27189ae3fc895a2b6a2fe)))) (q (q (q (ReplayFast.packedGroup 6 0x6d440eb002871251f402f002a56a3fc8ade911800a95a8ade3fc8dd610e809e27a80ea44f8c62002a56a3fc8ed237583ce18aa2a600ba7ca15582790f3c00a03c90fa0f389a21d384c61129f961b2951103ac00a27a809e10e8ade3fca56a3b4986e3e18dd6196a31657b83ce268874e13180ea002874e03c899e31ba73656e829658c870d0f3c00a03c83cd159c9b6488443b0028ade3fca56a3b484390f3c3ce1598002540901a2ee4adf0028d490a1cade2c18935046c11a9d641370a18135305c2863054c330a18c311b2c2861b24dd70a1995117bc28617b47a70a187a510fc28610f449b0a18499080c28608042730a182710f5c2860f545330a18531114c2861144ac30a18ac1179c28617942570a1825513bc28613b4dd30a1a4b927bc28627b402f0a1802d189c28618947af0a187ad13cc28613c4a230a18a21096c28609649070a18905284c28628447bb0a187b91e4c2861e445f70a185f5085c2860854dcf0a1a281372c2866fc4dc70a1989536ec2865454daf0a19d7d368c28684749e70a189e5367c2869134d9b0a1a36135fc2866b2477b0a1877924bc28624b4d730a1a4f935ac2868fc46d30a186d1359c28676b4d630a199b5357c2866bc4d5b0a19eb1355c2867874d4f0a19ea5351c2868124d430a19c8534fc2867514d3b0a1a07d34dc2867e24d330a19c9534bc2867544d2b0a19969349c2867714d230a19a45347c2866324d1b0a19aa91a0c2861a0467f0a1867d344c2867204cff0a1a07533ec2867234cd30a19f81319c2868024c470a19e65300c2867df4bf70a19e192c4c286722492b0a19e8523fc2867a247070a19be519dc28670a466b0a19d49178c28673e45130a18675128c28679544930a19b89110c2867d6440b0a19c5d0ffc28680043f70a19d110ecc28682043830a1a0910dce2d29c6803a21e404b0128c450cfc2860ec42cf93582da1f387050a8e1ba452422b38c8476369422789186f9081c20611ca4d506ec07e0a841ab0629d29067c6fa413418f0a1a5467e0832a78740cf0a182cd01ac00a412405b0a180ce7e190aa0a1806a825818e033805a0ff94c6124993e1e9405b0a1818e01aa09606788fe03394c67ad810a0fd894a17b805a1449c923198339016c286063806a82580ce7e1805a110419f0a180ce7e190aa0a1818e0339f8617b806a825894a067850a1cd81a2128918e724419f0a1818e01aa09625280ce7e1810a9738441063c28610280cf00282860339eb601aa0960639c92067a07a0669d4e029847a93a81aa38c9a8a4ef88fd06ac2860339eb601aa0960639c92067a07a0669d4e11e8501067c2860f88382788418f0a1806a82581a6062a07a9069d4d033c28601aa0964c59c9206394c6033418f0a1806a82593161789c91033c18a753406b01a83e20a180ce7539f86063828601a9f860339d4e08a80f27ad834282188a206740cf0a1806a0339c920a181aa0f89f8506ac28602183720cfa0867ad80ba64b9ce21f340cf06e806b0a19e22033806a06a9c9202982866be9afe65da0860cd83620899eb506ac2860d983560cc81a9110c1a27244283046828219a85c1102cc0281e41ab7e1a0868759eb501ac286033806a9c69c9101ac286788806a0a18366821406b0a181aa7e180ce788a1d601a41ab0a181a9063c18e72442272fda00d067c19e81e40cf0a180ce42a9f85033c2867889afa6bf80ce724822681e83827ad840a2fda0860d8a00d0e0c2860cd838282142270a19d4e0f29f1e6e0910e450844233480ce724892a84ea0860898db21398d769af8c527ad42270a180ce72483ca7c79d4e6e0910e450a13a8219102813800a01c9e221408cfa374a09a0899b3222587de81b42270a18d6a6be9afe7ad84ba0cba00e089a5da2c4a5ea4794cfb0a19d4e24a83ca7c79b8244391421108cd235d8c528f79eb5033c0ce0a19d4e0629c9133acc1e1844b5387f9e022d49989339cea21f6460b0978609329d7ae0ae94851e0c286002965d108c28610887812a3c2862a34ba30a19249168c28610842b348c91720a985a20ac42fb0d582fa76a43770dd8ca51b0c6c22e84cc377d9e8e0cda01d329e566329a0126ef4ca70d992c531ac7d265f433b01c810a0ce4c67935a5cd012d64237e8049311cc4683da0f23709fc1316e30652349032408939311d3767f38db63799fd130ccbbe2f68d5217b4c1782e876e8204b53292a399129c2862cb84a5213cb5289588c2465471b3078719111c446729a0a6214a0ad111c446728885682a44472138445303dade6d39a5e36d9a6d301cebe3b786c5300c1ae7e14bff2ff9c1e5744bff0ab94d52face3a47a4be702e99852f7de02455a1f52eec0d25024b976098b963798dc28304b972e5a0bd251cb5e2514bab079961d0dde5660d883752e8dc6e6719bbd2e5cdce8314b9323d88792e3c33271d4b83308a23d2c4ce563d68cbd23cd08e06c47ef1f487ed1f1c7c6081478b23c9fce7f48dbe7ed45331d68789) (ReplayFast.packedGroup 6 0x8588082091893a14c99ee0f783f2372842e070875a12b852e651899d15bcb32858831e05788463e3859a0918b5a23e860a29489fa277853225999ee1b38d96339415f21180823e3859a0918b3236781c215799ee0f783f2248842e1d6815e277866e182431f211812685880823e3859a2d68c6a15b89de24f831d15bcb32049a1623e38246182856e93c81221d786b515bc126166856e858453304982462d289360208f8e166855e274882614c47733e389960f783f20438dca150a25a346475f1578dc915bc08220942172ad8b32085455318a9aa510cc74229c440f20b83a50e3d9fe7f942b39ba83a5076cab20e9418797483a505ac0d62c5411b1718f3e18d40e710c818502de0260cb9ed5010c0428b983a5010c84203c80420e380e60e9994e02d8c8e20e40b702d80e6010838e27181320e98a82035898e73240b702d89c6388a765039e4e6271813220b8ab28dea02d02dd94e2cca4e6010816a0e380e6271813201f811a2bf856e02da19a398a752295a7922b0840d02dc04201f994e0e381322d98ff2090404327183ee2718132010a392022882e328404301080e62ca855240d8e5638ca02e0e980420398b2a13989c604c8b66049807e94887722bf8b021f640432cc82d603989c604c8b5a2d9a2fe01081da0ac83e239a807e360894e254998641e80b62e98b520e9877209182f21d742b31399fc9076c07e076400b00282b1329c00a32944070028405067c00a0674ce70028ce52d3c00a2d3403f002803d14cc00a14c460f002860d050c00a050498f002898d10ac00a10a440f002840d19ec00a19e4e7f0029ad9244c00a244465700286550bac00a0ba44170028415298c00a29842ef00282ed35ec00a35e42430028241123c00a1234193002819139ec00a80f4cf30028cf11edc00a1ed4e6f0029175390c00a8f04c5b0028c591c5c00a1c54703002870138ec00a62d4e1f002a73d385c00a4164d9f0028d9d1f6c00a1f646630028661381c00a4d04e03002933537fc00a4cb4503002850137ec00a4a74df7002970137cc00a5654def002977d375c00a5de4dcf0029321362c00a5e34d4b002979132ec00a51d4c5f0029599309c00a5e94bbb00294792e1c00a5f14b6b00297812c5c00a51c4b0700294852b7c00a5224acb002947d2a0c00a5234a7f002904d292c00a4144a47002905528ec00a4d24a2f00297cd1d5c00a1d5474f002874d28ac00a5a54a13002968527ac00a50049b300295a926bc00a56849a300295a5257c00a567495b002956d233c00a54f48cb00295ad219c00a56c483f00293ad1d6c00a1d6474b00287491d4c00a1d4483b00297c91bdc00a5ee46d300297ad164c00a5a643c300297c1095c00a5ed420b0029745076c00a01080e6271825639a8d8a3608d9208282d604c81da20b8ab28d488aa7808c3e1b18f9214b875a37341db00283a6271813203c81da62d425708289c613982560f0800a04782461f6456f40aa365095cafe3e5895a20ea411082c20a2718b1638c8b85082c04203989c639a8d928bf8132685a1fe0e989c604c8b6604780f21dc4043271a2fe68580423098cba3a48c5e258404327189ae27180420398132021a40687b810a39b807e233a75a2bf8b020028ff201f82d6271a2fe68586d201081322d98db22df893629287da15b85561d586f629588ea26c9c61010c00a30982d62718b5a1398d9205a8086216803627f80422328762874882e2aca79685488662bf82566d58a2d010c16a36484e6271a2fe0b580421b484ad010c0e6139816a36489c60b580862168e6e40aa2fe05b83ee002823e010803630982d632e9cce19e8a2a2b4820a164852a1d440e72b280e51dcc00a04d87561dc8445039c9c6039a7651dcc6f61dc8a39046c11a257425714b8255039c0e63858e4a271892220f810a2688a462558ada2c089362b480ba47a4867037886629d49a30b691e920fc9c63858079039c9c601c883e38580e6260813227183ee696483f26089a1039c0e68cd883e25849a3271927e04c9a5a03c487f002969a5ba8ffe5b9481f3b996051fbcaba64946ff00286fe5f2478729fa2bd1cfc8b20e9467f3fc802e18c8db9147c00a00b8da62a04253094873e147867d1b4dab27338c6230986c51a7dcaa33e8642706466f04985e50e9c7861fb43a334180590c4c16221e42173bf851e18a881e09189360788082049862a1478efe091871208588ea0c486d1085c3a2147862a19b869e08583a50e8c3a23f644f33b48a3613c47ef00297751f1c74236687420918a1214a812e04987ed1c4c12e2da470f0d087050d6c18e311835a359463700286351b2c24669e46ab1f18155196c0da2b0429b08e8299121c4862ca444b09186d110ec00a2cc87150f3c9fa2f186aa47a422f049816e04b887900bc132168802d080c08221e402f00b80eb002887d00bc00a03a802e95a932e2b78ff208e8b4a24d80822d88aba08081263b28ece3ac9b2e1f4887a096822e6438c9e)) (q (ReplayFast.packedGroup 6 0xbe8b2a04b82622658bda3368cde0f599fe002871221687ce02f809e5f4869a2ac8555027c0020689de20cc9e71002c03608fa5fa2d7850e8e5817200b8a4a04883a6027a1fa7ed9cda1e5800a05a431b04b812617242630be82620c4c4da13583c10bec98a2ca42632ca83d62f69062049812e03785ca098991e8b442632f08bb247a826232d8efe21d99a691c98a90bdc5ca12b42cb1b08b4255483526f342c70be84c109ec31a16f8379089c4461cf41bb06e82ea10541bb0fe8415066d6b60e941170458901063c8b60e94123292800d03dc9ce0e940cf18d88e502bcab609e842902ac3ba41a409b2938726988402b008812e049802a03c83728b99fe500ac022033812604b802a39784e639583e21eb87a60268b1206684921f38be69cd85be935409b0698bf60d98cfd00ac02a0ff84fd00ac5f617b8e5200a81a233e809a7f987d284487ba0d082c61c1409b06881ba02e870d00ac5ee19d802a2758a5500accd219d85f67f987d284487ba0d382c6311402304c802a008806900ed5022c58d062b74023008802a00e8e1e033809a02b82b60aa950213780f64f4850a0208cbe2ac9cde049812202a87d267f877e348a2a224b40f700a8a4502bca820f0802a008803a0ae80d23fc84da19d812e04980aa090409b02b80ce016802202682ba0a7802a00e849e034897a26886f63478cfa1428a721878a62020840a2e98ab219e863604680f68d287f293a40af00880ce01682b6026c49e540403b0b682d649787a500ac022033805a00e8bbe00a8a2604ca20602385ae3b48a363d68f5e96f8135023c08e0ad95024a98d064b0408f3808dce3418e0500ec022033803a408808e0ad829e0348132016812e049809a14280aa19d844e1ed40ab1408206055409b39e89a1023c0ce016803a4088f0e0089502136849e3d6849a3188132026808e20f8e42341848d026c2aa540808e4f38d06945408f049812e29ca10a21e403b7f98022033805a02382ba54084da00e408f7f98022033805a25e8cf200ec49e3d6849a318803a64b831a00780320c4403b7f9838e87c852d008c3f601ca71a8b4802203c80ae0dc9fe62d68ab200e809a0f8808e15b8c1a0db8f3e110409b1148f3e3068d5e358833634a403b03c807200883727f98ab22cc8b7e2228b5a8b480ae02a809a00ea71a03383f60168566063845214083ca18d8402167822615d85468cf8dae2be82f601aa24604687d633182ca19a8d5a197a5ee35542cb2fc84a20cd82ca17844a3359892a128871e35342cb31383360c08d2643a854a0b242272ac8b322df888a2d680aa00e8c4201a861a2bd8225159e2d202ba71a03383f60f88566097856e0db844215ca2ae01a456f334819619a436f0db834a311444331984420d088fd159c07200883727f98b5a03c8ab202391562cca2d202a803a033893616182f201a861a08981210fdc3f603c455745583ee8df449b126a1ee241452f17da2de140449f136855617d8cd236d852e1278d35155c5020f887a611a846e14c8db634c818a34b453333e818a19a452f37986760d38c45033c0ce0fc85f60fc89228b480f202b818e0fdc8a2229835b00880720dc91b67f9418f063835a35640cf0fc810a0fd89229c6879203380ba64b86923189b6e0e3913e67f966e87944ff30081a619d43ff06b81a22c443f70fd8e4a0ff81ae069a71a19d43ff0fd8e4a3918c02068a71a2c443f73928e460fd81ae0658d3d0fdcc0206683f5064ca4a82e413722c81360e9417734e878e80a415f0fb8bdd048c12605785ae2cc9916048850a24489361d4823e04b81761f3a5ce18d842a7189e8e0689f5e0f8a37105dc50a1d4891216b817618d842a10441772cc893608f8ab22df85ae22881761fa871202b842a74d81967d783e2330412316b817610a812105dc5ae18d4123048815e3e781920f883f20ff855e41f81760739a826588d1a6ad86466e387dd05de2f205781920f883f20ff8fc6048825e0208b322ac991604985ae2d6810e2f08bda3c28ad213f817616d87520bb841374d818a71843ff2398f861864193048825e645a2f2049815e2cc8b5a0648b2a0ee8fd28ea858d064c58606443bb2ca85e6104419302081e20498a36808a36a0488ab28bc815e16b85560bc89222f781920dc861a1f483ba22d41933fc8b661d482ee7c2877a0ff9fda06486460a7895913fc12609c887a1d3847219b8b2a104cfca2c24123057a4060f295ee09780828bc85ae07881223e28f861e886720c7c6361634123645812216b8b3225c8ba23b8a33e27e842a1598b4668f832a66b415f16b8b322d682461668f8e85880820579916049831e2748dca374875a0f783ca25c8c6a1ad918e8cf842a104431f049a1623e382463e7855e67b8996248a4f20439a1e3fb854210a87722d18d1a6b59ab6304806e13f415f049a1622cc831e057856e18289d215799ee93c853214b8079182c75a24c452f3e3859a0e585622748d9611d86be14b86cd14cc126) (ReplayFast.packedGroup 6 0x29c82e22f38bbe3fc83c20828d7e02385ae3f1a55e28d85fe04d80d64ab92a628c92bd04dc20a1a78db632086fe72b410f00b810e011a11229b823a07c87360a4816e09a85ee1408e5604d408f04c808d04dcbbe0b88e5e38c89ba91d813509ac73607a82ce08e829200b810e09a8bda0b58bbe9c681320fc8bea354426b07c8fee1cd82e208e829200b810e011a1122968b6218c8fca3f488fa28d8a462c78f5a04de71a04d410f19e8735033c3423714047011850604ca112083821229b8a5a293823a2d880821cd826a0a482e20b58bda2f88d9a93a81f2043820a0fc84e635fa71a023849e16ba3ae3f180cd127c9e21ad80da12740471418132844820e296823a2d880821cd826a0a482ce01182d62f68be2366817a04384aa18f86263e6463f2f3a185141e1120838506930434319f85b1089cdfa0b092b504dc73e0898136190863e0d09ef91afca363d183751adc69a27880010a0c2821cf467f19f8bc919ec2e20b78d9a0828dc619e867f190863e7c0467b0b882de366820a2f28dc5130c1da2a984c119ddd6a7588db675946731d2870236a8b9519bd2520f042f33a78ff634182f2489466b4d78209187d036187466710a86360bb8752806466301083c10d3cb2e18c834e20087c1197c77e082461f1398ab60d7844239d8e723358d8e1ba8f666c0861e205448b32e8d6e27a42fb0dc83a50a0c9a60be427f1228b3a0878ebe301827e33d82821d5404b0128e660f0461f30b84a1182c91a2ca45e319082090c9cc0a3ec97b20c945cb2cc85bf0768b7d013c04e39a83c116cc51208245a3010a34a67f8212251850262a43572b68355061c35e061457f12880f20e9420b08282b651a456f2e28b7e2cb8069159ce56140455704c8bf9154c40e258449f0e99a9a12743c354082b60f0452f2ad85ae2cc85b214085ed10cc4321d08d9914acff2076a3ad0bccb2248d42e70bc82e50a0c48a0a041232f68121146c1261cc450f2c3878510ec07e10e42f702282f513fce861c644fb3bf855113bc6322a344e32108abd130c84220844b3210881912bc84232f43a722e83a5128c8aa0e9449f22b83a5126c9c20e9449722183a5124c88a0e9448f22383a5114c8720e9444b21b83a5111c86a0e9444332a83a5105cc9a0e943ff20483a50fecc9e0e943f722583a50f5c8820e9439f22783a50e3c8920e943872aa83a50dec8360e9437320c83a50dbcaba0e9434710087210bec2fa736426f146826e0d9857d0cbc4fa0cb9bd20d19e050cbc32e2e3435f27583a50d6c9ca0e943572c089350d4df6a2978dc2379a03503cc0f222288920d6434f2f18ec213b4343705884a2159c110cede024ca93650cac90a59542fb837885283342f7243a2050bcc2f276d9e420d18f5a77e42f30d783327b68f5a7a442a726f83a50a3c39e00242730a782b626c8df22328c5e8fb895d096c02e29180ed06adfee71588527fc41732a28666283416b05a81a20629d2505adb9e0659c45050c1a206a402f050816a138802d050c16a00b8ff20508b4a28141431688a3a05a867e2d289360748ca600b8ff218ca36604c8e3a3e18f8a05c87620e9881e7b7814105ccff205a802e18c960619f8b4a049a3663e1828e09687c27f98b4a24d855e09c874e3c1893602087d205ca33e23a428f05a802e3fc8801098c9b20a98b05070c2ba37e41730a2893602e810a2b4416b05a8171064c12622f4173168825505ac2ba31641232f4898a1f0409f0bc89822ca400b2f0809e00282d20f5800a04884aa1d481920a38bc22f68bd22ca87e20f5809e05c8cda647871227f8cde0028996048886205a8b0a2cc802e05b869a2789fb6790832a7b641932f683d602781722ca8cda647871227f8cde00289960488bc22f487e2218816a2c28b32292416b2d88b5a41886628b8802e2b18752064409f2f68bc22f48b2a21887e22658bb205a825e09a828e02789fe0988b6241a409f070828e2f68bc22f48b2a218812e04987e233783d62ab87ce1a689e202741c30a38b2a3378cda05a8bda048800a04b81260f58b5a23e89fe05581c10a3c1220028bda04b81260f584b221e875105acbda2f08bd22ca88621f88cde0f5816a2cc828e6cd8ac600089da0689d190a3c16a0bd8bc22f68bd22ca87e22cc8ae204b812621887d205b828e1a689e2125809d0bdc16a2cc9fe5098c03627fa5fa2d7906905ac93608f823a04b812200283d605a81c31f3875212a417301c991e1b9416b048800a0f5875212c412304c8b2a2ec8bc22f6844a2658cde0f58bd21f881260488b32292852a00b812e1c48aae64789e21a69cda00b89e21a681a27ed412304b81262f08bda2f48b2a1f8824604c8bb2112863a3368cde0f58cc61009ffe290855e07087122ab923a9be991e23e8fee29481ce0e19102441a04e44d812227889de8bc802a1a3817205a81a265541731e58a9905ac7de0d58a95048ca426a883a65f480da000400b04c83d6049812e0bd8bda0029ce20ce400b))) (q (q (ReplayFast.packedGroup 6 0x438132194413f30d812b0228555045c08a04c84b1043c90e02284b22fe8c36445410792a8dba17040ff05086a1039cb9a03981960688fb26e540e71078fb2025c15239f406f6d09a7e3769b75019c13208881327808c3e0258bfa0e1833a4c6806601b835e01aa29501bc15e019c1327808c3e0259fe608e81f24c68935010cf721128a75005c81629f400704883e204880060fc9c71001c1ca701812201084e636c840a0059c7a6ef8c123ec8cce84f832647f88c6001a1e2989863a1909c620199be20dd843638a9c75019c58e174827a2f188e5010c1220a483c206b9c720109c7636f9c6a36d9c6e0059c7a1028fb26ef812212f98ba6308ae671987de43390da141a1e244d88e22369b821a581b2193864a4258acd010c1220109c6211d8501010c1ae71c8122140801671e840a3ec8122118847a7019b86190974e98d403713983c1005c0160729c05005c1ae71c81160df8cce08a9bbe302804230d8016440910e813912a4529ba6286907e0bd88d671a8d0e7658dea3789c7671f9c6e3d18b5609a401701b822a06b9c720df8066436801604e80fe039a63604aa6266f89c6215e863a17480361578615019c1ae71c822a6ef914a083401708a9b860428e8a0b880420229bbe10298c662f90a2005863a190855e7189ba601981022808a1607781b614d805202f85d5040c08a30d8132881401706b9c7298980060059136428840a1a382b6075820d01bc04206b9c7208a9bbe302840a713864698980068a190da42891361a382b69719ba604c907d010c1ae08a9bbe71c840a04884be62e98c2719806e23788e2236804271386461f790ce436a1e244d82669898696040813e3e891be23c404306b9c72719806e2379c6a08a81220419c6e0109c7e3978231010c1ae71c822a6ef8c0a1028cce0df812200b8dde3eb83c234284e638d804247f807e878817e04a41070b881ae71c9c6601b88de71a81160488e5a0f081064a684fe0eb847604341073d1831264d8e1501bdc6606b822a71c82a26ef806e302840a333812212f98c2713864634087de9ae90ce43690de269a1e244d924e099a6261a5880a040813e0418fa2188909206c42a308a9bbe719806e06b9c72302840a33381161578d021f79ba636c90de0a8924e3eb880a71f8a0208c83133d19b7d08cdc6e04883c21408db671d846e0dd422b0f8812106bc3f2048410f0df840a0439c61045c1220fc81220f89c7206b9c6e6ef81ca70181320c4823236c8db63789c7671a81160cf8ed208a433f63198be247820908ac122631840a62f863a19086467189c4e08a8a4611d874e2508b76175423306b9c6e2fc8f9e04883c284f8e5e4818232813907e4529ba50c4c1ca7019bbe06b9c6e71c8bf23e7840a71f802e3778b2e84fa4aa481820a8138646452820e71341cb0f2812106bc1ae00b9c7e3d1812200b9c7e3958a4506bc1ca06b420f1579ba506bdc7e06b83120f041cb072820e06b8b2e2d998c662f8ff23d18fc612b9cde0a9835a04988d22c2823a09041cb06b81ca0cf8f4612b433f102879e71f41cb06b83c20729c7e0c4c4f200f41cb04881ae140820e1259c661028f463f481ca71c8c621db9be2718845a11ca20a7019b861b69bbd0a4c3ca701420f06b83c22cb9c6a26985bd06bc1223958e5a1ce41231029c26048829271d81ae71a831217b9c7237083c2394820e71f802e1e68fae0cf8d6a1298c96010813201f84c6135ccba0a78c5d131c82a1278b162c1883e8909166884449f0a788650c4c1ae71a81227098e3e0c441af06b9c25048c12270981ae71a423371a9c6e719884a1cf41230b289220b282d671b9c2610298ba71c8de60f084c613592aa127835e04c8042323854a30e85860488fae3e88fb671f90362dc8d8a37b893620a819608c884d048c12240d902a2e141233998c6e1d98a2a2e181221da454b1029c7a13b8fb22e190363da449f70984d671c8de60f0840a00b9c7e38b9c761278eae3129c722fc8de61028f9e3ec9c7a1528f0e32491f287885661569c4d159c40a2f583d2701454b00b8a7e71f449f71c9c2637983c200b9c7e38b9c763328c4a1318bf204ca5f62498d7648591ca3429c721028fb271e854a15683d27138bd6701433f01f8e7d09ac40a6ef9c0631582921278cea09a833e0eb9b86100847671886428f1910281387de2b99c6509ac26a0a4450710290e244a83f271c8fb24e6449f70182921029c4e191820a14484760ebc29238a85010cfe41a0a4dc260a48e260c44293709831271a9c26315840a3848e2217b9c7271f802e3eb879a49f81328dd9c662378b6a35a876509adc6a87b8e2a0f0899a71e83f271c8dea71f840a3ec9bbe0eb9c064e688c61008565083ce520d7802e71f41370d783c104adb867019b8271d410f0cf85e1023cd122148d45011c506011a11208382122968a4e08e8b6207486b2082810e010a3ae04a8a72020829289a82a624f894a2ef8bda05ba72e23e81f20238fca64a408f) (ReplayFast.packedGroup 6 0x17cc620be402b1b78561008cc2e308804d002c00a00a810e12584920198022017820a02a91ea11d809102ac46e121409347a87a6169846219080f5017c022043805e02a8b72002802a125849201983962ca846e11d80c20dd4023043802a1008496124806600891ea1e9967a02485a611680f6032863a1d087aa44191361a380df0ad82aa4f440cb019800a0438496124802247a802a02485a6022847201780aa1e9835a11183d608280ca1a282b60378a5a27c8af62be828a6cb861a02540df1e9820a1a283760468b5a0e4863640887524b08191032c0660438496124802202485a602280aa0dd811a0178b5a11183d6032839228e81921d440cb019810e124849600891ea00a809216984721118a5a27f89f203282f62ef8711024c10e124849601780aa01980221bb83762dc802a0248396030c5121509ffd024c7a647a820a19083ca03d4023017800a00a810e0d783c22d6849611184920f580660088b2a30382ca0e5847e10683aa0bb8b95008c05e02a800a00a810e0d783c2125846611580922bd8afa2bc81ce1a0820a1908021024c05e02a802a119806602282ce11a810e2d6849611184920f580de96884120ea86363d28f3e29d80c202480e5037c02a02280de11982ce0c68a220bb40df01780aa00a8466019845602282ce043835e2d6849611184920f5806a03782ee144809229d8f3e050814f1278a81050c76e1eb40df0b6810e0178b5a11183d63bf80de29d413f92d820902ac10e01783d68eb400b043805e0d68b3230b802a0a9835e2d683d60198fee0f783f2049a51e00280aa548825e841409303085de6dc402b043805e2cc802a0f5897d00ee4b61d5402b0178b32043835e0f082a60d68492019812600a813e00e8da635e8142024815e1429ffe05f81ba053415f2cc907e01189e605f80fe053dd5e0629cad050cb3227c8af61cb4093043805e0d782a636983d62cca29604983c20d68b5a124806614084da17b85e62ca9c42279891e0ef818a30d8fc60408bc209f9d2100ec13e04383d60178b328a581260a9835e0d68b5a1258446019803a14280460248da601a852e1f4814229d86567dc85022ca41430f08502303403b04f802a043805e0a9835e0d6817e0f08da602581420a7a22600e848a75c413f00a810e0f5805e2cca296049835e0f082a60d68b5a2d9806693c813e76383f203380aa097a1063f4823a025814228987bd050c8ce37c8b3631740ab27c83ba8a2402b04383d60178b328a581260a9835e0d68b5a124806600aa4f204f83f202a413f0918fee27c891e8a240ab30b820a76380ce27c80aa08e825e05fa10617d8fd21a2809500ac10e0f5805e2cca296049835e0f082a60d68b5a1258446019813e2ca802a3698c0e1e3876e0d48b960e49f7219c823a170413f043805e0d7850104ac68a0e840ff1bb8a2206e40e79228595033cfee2ca405f00b810e125849201980ce47a826e1e98e5e140805e118847603d85a6190820a10b8a49017c10e125849201980ce47a802e09b8e5e14087a601780e6117847216980f6190820a35c9ffd03dc5f26ed86ae77340e704384961248066033805e11191ea00b826e39780e5033c0ce019810e0f58492111849600b814211b846a139805e039c132278835625940cf04384961248066065806604383d6124844612580e61268aee0b283aa033863628982f63fb86ba02740cf019810e0f58492111849601780cd039c0660438492125805e00b84460f583c2136817203980ce77b40e7019810e0f5844612484960f084da05c805e00b80e60339c49039c06604383d61248446125805e0f084da05c802e0d99fc2033caee0b283aa04a86363d28f3e1658a760f381c614d80c21f18219017c10e125844612483d6019815e03983c2136805e14082ca2bb817204a405f039815e00b810e1258446124806603d846a11b8456119813241f89e22598afe15883f22e8820a292805e15080cd03dc0e6057809200b810e1258492019890e0b28aee049907e03d82da024810e0f5a6fa0c68ad20ca8636030814d03dc0fe07887cd039c15e024802e043849611184920f5806603d907e04f84e60b2879203981f20ca40e713982da2ca8482106816a03982be0c6863504fc13e39782ca2bb812a065c7ca05cda5e655836662a414f3cf814d057c1320438496019802e124826e34591ea39783760fc81f202485762918f3e05381fa17f81d225a87fa91d81262ef87d20098bfe1438b1a05793c20aa8ac9057c0d205c414f04384460f58a765478ad60878a49050c502397813f017814e04a9b5e25b98f904ac3aa50a410f0458b3e68c813e043813297d8142019812604a8bb22ef898224b808a36483e62c0823e2ab413f045813e05085162cf81960828e5e043802e05784e6019808a1a1812604a80ce2ed81f219e842624d86ca06e85ea78d9ed20cc9cb1065da3a045415f04381423978e5a139802e019812a2eb8c3609e851609b4153091823a1d54143)) (q (ReplayFast.packedGroup 6 0x3eb8faa2b0818a75d40e33fc802e2cc8186145866201f817e2fb80e200480da421887d031c776031421726b813200b8dd606086d1083c37a063420b36c865107ecdb244441f70d383c1077cdb227841d736c84ad061c1860f041cf10c8209072c216082409f02783c1071cdb214741bf094820906ec7c608241b718e85c106cc4ee0f041af36c8c31069cdb22d341a399e83c1067c63a10f419718e852501fc07e0f0419327b820905cc63a195416f18c83c1057c7f60f041471668209050c63a0d1411b36c8501043cdb21c540fb36c909d03dcdb241a40f336ca6e503bc8020f040e736c83e9038e29e08240cf36c93e9032cdb246140c336c943902dc63a63640b336ca2cd02ada3a08240a38bf83c1026cdb236940933e38209022d0360f0407b39683c101bce4e0f0406b38683c1019cd860f0405f36383c1015ce3e0f0402b0918209008cdb201a401b36c8a49005cdb2291401318e8755003c63a1d3400304c8002022800a00383ee12c400f00a8003004801a13983c200089a626689aa00383fe1a68dd605b82aa570400f002801213983c200089a6022800e04c869a881840e0e1857d003c01600484e60f0800226983f6006845e11c808a4c68562082800e0fc8781003c02e00381a6708864272c401700484e60f08002269844a0028afe2558021000c02e015801200584e6002806629180f20b98001015c012006845e11c800a0eca0ea82e8a7a7d2a1024419136305868d006c0f200640437909eda0cda0dd006c016002806600680020629d060cc9cfd006c01a00484e60f0800a269899a26189aa1548132602401b002807a002811e005801200683ca12e401b0108b5a005808a00484e60f0800a0198056017806e004804213983c200280660069cfe0249e3a32189b20518d8901bc01211680420058402002806601b801a78f9cfe76d9dca31480a26e091024298302167860218d9df9024c4ae0fd89d9006c0420058012139800a00684ae0fd80020cc89da741401b019800a0048016010845a2d684e60f0801a0248c8a0d8833607684526709e920e48635024c0160028042100a0da7b59d6202d9f3e31480a26e091024298302167863501bc0660028012022801601080562d684e60f0805f2ad82e6000805e01b80e202480aa02d9b3a02640ab0d883366709e92026cf3e16d409378e997a76d834a16d811a77e406f0fda5863ce80b29cb405f49f9e427b6a0ea2dea5860cd823615aa0d5015cff294b84e600f83c1010c0121398041005c01211a800a13983c200589a61548022010c3c2269802b00285c9008c1321a640178f780120fc845611984e60f0800a005820a0108c2231886a6002801213983c211984560fc80160828042123846a022802200a4043368a0b21909f427cf8db67d1402b002808a00484e60b6846611583f2005820a024802a0108a4a04ca5621bea2063b3821d010c02e29e800d00ac02e0f08cb22918a7a36840230b6830e0c2805e293836e1b58665005c132004800a00080da11982da022801688183860178029005c01211a800a0fc84e60f08c222768675004c08a03c800a0088042005804e019828e0b291ea0b68fee0f7930631d80121b181f63ad8baa1f34043002801601380420158c764c18016010805648e830e01ba72e0e3406f002801600880422f18066015830a01b8c720c38c762f38a761c481be0718636162406f01989fe27c89b6033405701992a20158f0618d4057002804e0088c7a0dc891a2fe4043005806601092a218d8066005804247a800a008828e01589fa01980164a891ea9a9800a01380222468fee0f78bfa12a83861148391015c6c69c69659010c00a005804e00880660a382da1b1804229a8f020b49305010c0660028016010923a0f080220a382da1b189fa0138056130a61600f80ee01a86fa3f480f23a585ba0b2405709683c1010c00a005804e13a80228818e7218c83ee29f40170028022019828e015802e022804204ca57a8818bfa27c806e00582da1b180aa0308a66201809a6c7839a1a48b29030c9f248e80f902ac7e63a38e820c74017112848e00b80660a3a70212d85aa17b8b2a1b1819e0e680aa29d80163a0a56208740ab1c9842a18d80070b1800501bc08a002802204c8bfa95e8042015802e0198c621058a4612d404304c808a00280221fb805600b80660a3a57a8818bfa27c83fa11080aa0b688161b18eb601083c23d6880601b8b81010c2da0198522010812602640ab022800a0088bfa110a20627ca57a1fb805600b80669c084b60f68f3a3d186be9f2804258781be2168699015c08a0028022155800a00880560fba205015c44a0158ab6019828e002802202a88162d683fa1b189fa29d861e0f083f61828b7a0e683963d688be02687260cba7ca1d482ee3769c2d015c132015800a00880c2105808a2fe40c300284ae123856d015c00a0088056123808a024c0922df40ab0b88bce0b785ee033927e13d8899024c9162c9a205) (ReplayFast.packedGroup 6 0x2c880ae00e9a124758b9e3e780da3e08fba3a78e9a29f9a12477922e00981a60014023008803b0b08ca5008c0da02b8b2268491de48b807a001c0fe01b400301382c2019804e3e7800601f802200e802a0008a7e03681a20f9921201240673e7804e008803a845804e3e7802200ea10d013cf9e008803a08580aa0138c262c880ae68491d603692e5013cf9e008803a0988215008cf9e01085fe008403b03b80da29f823a0f9803a01382c261e8e9e616404f000804b83f80c27f5403b095823a02883e62c8803a47691c630985fe01281b23df81be37d83c620e404b3a78839009c1f2009816a839404303a825500eda12329403703a800717f8006008c68a04a81160b0928e45180221bc80e21ec4023006862a039838203f9879001c2c20ad941606e8035000c006307810200881d602c80fa0e199720008119008c006307810248e857615c8546010802e29f804a3b18b3e01380f20f780220a38039013c02e2ca80261328221012c00604080b1010c00604080b20018a1e2b983ed00ec15208d402704c800a019402330a80ca27c80f5001c102008810200e80262cca296076803e001403b15c8026040802e29f863600e811a0c6826d00eca7e03b802e7129fc20d99ded009c102151802204086360408042066803e17182363c18e8229aa3ae145803e19e804a00e84a225a867a01ca71a044829a90e80262e68bfe03b80fe087404b3ba99722cf86c605b821a33b8ce2013404315c810208f804a07d8a4e138839e00b807264ea71a010a1a2028802508fc60e07dc516076419b48e807214e8c19040cf4a08c8eda3d28f5207d81022fb819908dc34237185b107dc53a48e8f363d58a85066c1f604c819908ccbee00b422b2fb803d066c1de002840e0664007912800504ac12a00142231e28005087c2f2001420b8fa800504cc132082800507ec00604c81f9077c00604c81dd086c13286241f70a08005075c1d6001402704c8025071c1c600141af001813206b41a70698005079c24a001403f00f800506cc32200141ab04c8cad068c5fa001419f35e8005062c132090411b0468005061d49a00141833828005043c10e00140fb03e800505fc13238e40f7001813203d40f304c80f200140e70018132039416f04c85cd033c132033800505ac13250c40cb04c80ca001415f001813217640c304c80c2001413f2cd800504dc1326af412325d800502cc0b200141173f08005041d856001409b026800503fcc8600140ef1368005038c4de00140db3418005031c132892800502bc99200140a32668005027cc82001408f4018005022cd6e001407f133800501ec4d200140230088005006c01a0014017005800501bce0e001406b4048005019c3865d840570798b9100ec1328f6400700e82ba0158006095405f0ae8215015c2b600e404b145838500eca820b0800653d40370aa93c1001c1320018b6601f8b3200d80a232b81322cc8036028807e2d980061ef8b3200d80a201f82b626c8aa2015804a2cc8036028807e0768aa600e40572cc80362df404b01f8662573829e04c8b3200d80a201f86622d980064ee94ae06094c900dc04a01f93d20ad8035012c2aa00dc13201f840601f8662135805604c8136012a03201fa4ee233803620f80d6001808a289895e16087fe71289f67e9405704d804a80c807e20f8a9e00e8aa6035866e2328b22832880d012d19245b813620a807e012883e2a780d614f885e832895d012c13201f80060a781a20ed403b04c8df22578b1a1ff854e2828e9a06c8e6d001cff200b8b32061807e198a7669478bee045804a001807a01b803605f8516017853203f803a0234007012812e00b8b320498ff2061a51e045a296015806605b815e06c8dba03b9c5a17b855e8cf86fa16181e2001406700b8ff22fba51e2cc818601f8662017c132145827203180da2c58bba1ff8d41015c04a00b8b323fc818601f866205f851617d404b06a8ff200b8b32061a766145804a01589220b2805e3fc802e9d9804a24880562cc818614581aa2fb86360c691e9017c13200b8b320498662012a4f20f78ff29d9806a05b818614581aa947a29628f8bee01f8b5a05f80963ea816a8348e8623e80e1012c1aa04b802e2cc81263fca29628f818601f86622d685ee0128c7e017815e06c8d6a0a186fa157858607885762ca8106001c51665180ae001405f04c8ff200ba76625a8bee947809609c879e0368faa2c588ee2ee404b06a85ee3fc802e2cc8186145a2962fb807e012813e019805e062819e2ca809e1968095027c5162cc809e184858615c80da1ca812210a830602b419f14586620f486e247a418b3fc85ee07d802d04fcff2012802e2cc8186145807e198821a062815e04f8286161819d06acff200b8b32061a51e045a76601f866201e806e0f28036145818a086815e00e80fe04f82862db864615781a9086c13200b851605f8ff22fba51e0258fae0369b9609c8ae9062c02e198807e05f8ff206c8096))))) (q (ReplayFast.packedGroup 5 0x17837a00b806e073802901bc03200b8b5a2cc828e06b871204d812e04980b60318b2a01ac6aa00a405f0b5802e00a808604981560788509000c176000405b048817d006c01a4b04057028817d014c01a533404300693cd00fc01a50840370ad800100cc0220a9802f000801a0b0862d008c002007802200b998e00c82b60008b664f2806a06a4033000802e0ad92ca0e2402f000801a008802a142811e0ad81ea078816605692c2014402b0068095008c00200682c20ad9fe64ad838a53c401f0aa8001006c002037800200482b653d817e000812e04982b60238b22036801a53488c204f820a50991820739286045401b4b2850a007805653940130b0800300080422ada3b605f8002010801200c8a2e036859228e8ab600a813e352801a219850a05c801e04981ee309401f0088509004ca8200482ba09540130048a3a049801a219820614281ea055401b0a78a81004c00200485ae010401305f801e28b80da00f801a00480ee7f3401305f803e095801a28b801e00484020008036997802e031403f05f8a2e036803e2a08a3a03b80d270f829e01c81260da886500fca8200a8b322d68a3a00480ce065802e049849e08b812e04d815500bc15e0a3401f0008ff208c401300a802e004817e000801e3bf80ee16480ea0958ab616b843a8d28a8200e8a2e9c680d204f85a2352403316b800100bc14e99b801f00f802a003802a00b82da0c580ba007803203b829a16482ea050403f16482fe37d402f00a85920038df601e870a79a402305f81d2079802100ac17e03a82560008a263098a822a2802e28b8b220368b3228e802a24d81ca0748df6079802235288c2082917e42d81fd00bc0ea000866a095400300082ae0008276016400301b8002017883d000c17e00b800228b807e0e2803d01fc1c237f406f05f803e2d9805a20e8a3a2a0850a0748082008809e03581063098126015403f010803e01b850a020812628e844d01bc0422d98059019c1da012403f0108b66016817e0498042142808220e8a3a00f8d4a164819e21e8182052807a98a817a02f81da0488c7e012405b00f8189013c1320ac81dd012c3a6002818d00ecff208a802d009c1fa04340230a985c9001c20e05e4003001825600080da3e78a7e10880c2811878e01640070ab802200e8f7a00180262c880ae68491d62e780da3ee8f7e2a491da4718192164860606f9669009cf7a00180ae00e80223e78a7e0368e9a3a782c206e80262844007) (ReplayFast.packedGroup 4 0xd801e4f4803a04b812600092ca21e4003001800208e816200640030018012142804604985ae000800e051820204e800a00181261428146080809204b80462d280222e489fe585401300494f5000d9fe001801616b8efe0848002008804e27f84fa08e812e04988f60184003005800602685ae0778056004862a0618001005c01667fa34a049813a009800b463817a02f800a31f950a0278065002c0ee509800a5344027001a34a08e8166006d2ca146401700180160898389005c016197821201581de00687460718012061401b00180560ec9b3e03b9fb608e8b622d2829629e810a11781b5002c08a0164007001802e2cc802600a8036006802e1428082049824d001c02a00f800600b803201a800900fc00600b802a08e850a0738072049807606b8062029805e01b400b14281264638201001c04a001803600f400700d804a01e802e03b81da00c80520068042052808a142805a17281260808c7e002800501ec52a00b404b012807200a4043007804101cc206049812e055806b00d8019012c05e00b81da06b828e049807201280f22ca812e01a4073)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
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
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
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
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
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
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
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
  have Z3158:=m.sepC 61 (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  intro h8 h16 h20 h22 h63 h70 h76 h78 h84 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s33705 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [61,55,47] (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1148,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1754,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1754,Z1754⟩,⟨bk49.1.2.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 20 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R (zp true [11,55,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u70 Z1973 70),(zp false [6,17] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2736,(zp false [6,18,29] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 53 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u20 Z1418 20),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2155,(zp false [20,30] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2860,(zp false [17,27,53] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨Z962,(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u127 127),Z962,Z962⟩,⟨Z1578,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1578,Z1578⟩,⟨bk109.1.2.1.1.2,(zp false [29,54] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,24,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zu 63 1 [55,47,31] (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1164,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨Z1837,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1837,Z1837⟩,⟨Z2574,(zp false [3,23,54] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),(m.conC 5 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1336 90),(zp true [14,22,47] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2028,(zp false [9,23] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨Z2777,(zp false [6,29,33] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 57 2 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2879,(zp false [17,39,63] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u20 Z996 20),(zp true [31,61] [16] 1 0 (by decide)),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1612,(zp true [28,31,61] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk109.2.1.2.1.2,(zp false [39,63] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3087,(zp false [20,39,53] [] 0 0 (by decide)),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(m.conC 9 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1186,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z1874,(zp true [55,59,61] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2645,(zp false [3,29,30] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R Z351 u72 72),(zb 37 3 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u90 Z1352 90),(zp true [14,28,55] [] 0 0 (by decide)),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u8 Z2058 8),(zp false [17,51] [40] 1 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2816,(zp false [9,18,29] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z764,(zb 61 2 (by decide)),Z764,Z764⟩,⟨Z1516,(zp true [22,31,38] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk43.2.1.2.1.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,23,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z1063 u22 22),(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u16 Z1633 16),(zp true [31,37,61] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨bk45.2.2.2.1.1,(zp false [23,29,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 0 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u20 Z1206 20),(R (R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨bk45.1.1.2.2.1,(zp false [3,27] [46] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2680 u84 84),(zp false [3,33,57] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 44 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1392,(zp true [14,37,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2081,(zp false [18,39] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2844,(zp false [17,18,63] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u78 Z1555 78),(zp true [22,41,59] [] 0 0 (by decide)),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨bk45.1.2.2.2.1,(zp false [27,51] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u90 Z2979 90),(zp false [18,29,63] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z1122,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1122,Z1122⟩,⟨Z1658,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1658,Z1658⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3182,(zp false [23,51,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 0 [59,55,31] (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1152,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1769,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 24 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1276 u26 26),(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1985 70),(zp false [6,23] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2759 u22 22),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 54 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1423,(R (R (R (zp true [21,26,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1423,Z1423⟩,⟨Z2178,(zp false [20,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2867,(zp false [17,29,30] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z982,(zp true [28,31] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1586,(zp true [26,37,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.2.2.1.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3063,(zp false [20,29,30] [] 0 0 (by decide)),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zl 63 1 [62,61,55,47,31] (by decide)) u127 127),(zp false [29,30,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1168,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1168,Z1168⟩,⟨Z1853,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1853,Z1853⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z326,(zb 33 1 (by decide)),Z326,Z326⟩,⟨(R u90 Z1340 90),(zp true [14,26,31] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2041,(zp false [17,20] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2781,(zp false [6,29,54] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨bk109.1.1.1.1.1,(m.conC 2 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1477,(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2883,(zp false [18,20,23] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u20 Z1000 20),(zp true [35,55] [32] 0 1 (by decide)),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1621 u127 127),(zp true [28,47,59] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [51,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3093,(zp false [23,24,29] [] 0 0 (by decide)),Z3093,Z3093⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 1 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1190,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z1878,(zp false [3,6] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨Z2649,(zp false [3,29,53] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z360 8),(zb 38 2 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1356 90),(zp true [14,31,35] [] 0 0 (by decide)),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2063,(zp false [17,57] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2823,(zp false [9,27,63] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z774 u80 80),(m.conC 6 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1541 u22 22) u26 26),(zp true [22,31,59] [] 0 0 (by decide)),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,27,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z1068,(R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u127 127),Z1068,Z1068⟩,⟨Z1638,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1638,Z1638⟩,⟨bk49.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,29,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(zb 17 1 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u8 Z1211 8),(R (R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1939,(zp false [3,30] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z459,(zb 47 0 (by decide)),Z459,Z459⟩,⟨Z1397,(zp true [14,41,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2089,(zp false [18,53] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2848,(zp false [17,23,27] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,31] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u78 Z1559 78),(zp true [22,47,61] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.1.2.2.2.2.2,(zp false [27,54] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u90 Z2985 90),(zp false [18,30,63] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u70 Z1127 70),(R (R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1669,(zp true [35,37,38] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3195,(zp false [23,54,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 1 [61,59,47] (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1156,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨Z1781,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 26 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u90 Z1283 90),(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1990,(zp false [6,30] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2768,(zp false [6,23,54] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z577 16),(zb 54 5 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1436 u26 26),(R (zp true [21,37,47] [] 0 0 (by decide)) u22 22),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2203,(zp false [20,54] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2871,(zp false [17,29,53] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R Z986 u84 84),(zp true [31,37] [16] 1 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1599,(R (R (zp true [26,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1599,Z1599⟩,⟨bk45.2.1.2.1.2.1,(zp false [30,53] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3074,(zp false [20,29,54] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1178,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1862,(zp true [41,59,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.1,(zp false [3,27,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z343,(zb 33 5 (by decide)),Z343,Z343⟩,⟨(R u90 Z1344 90),(zp true [14,26,59] [] 0 0 (by decide)),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2047,(zp false [17,27] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2785,(zp false [6,39,51] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(m.conC 8 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1503,(zp true [22,26,47] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2887,(zp false [18,23,27] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u20 Z1004 20),(zp true [41,47] [32] 0 1 (by decide)),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1625,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [51,63] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3098,(zp false [23,27,39] [] 0 0 (by decide)),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 3 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1194,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z1882,(zp false [3,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2665,(zp false [3,30,33] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 41 0 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1361,(zp true [14,31,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u8 Z2067 8),(zp false [18,20] [46] 0 1 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2836,(zp false [17,18,20] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1547,(zp true [22,35,59] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk43.2.2.1.1.1,(zp false [24,53] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z2968 u26 26),(zp false [18,27,63] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1076,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1076,Z1076⟩,⟨(R u16 Z1642 16),(zp true [31,41,61] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,6,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3167,(zp false [23,30,54] [] 0 0 (by decide)),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zb 17 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1229,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1229,Z1229⟩,⟨Z1960,(zp false [3,51] [46] 0 1 (by decide)),Z1960,Z1960⟩,⟨bk113.2.2.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 47 4 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1401,(zp true [14,47,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R Z2099 u72 72),(zp false [18,63] [46] 0 1 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2852,(zp false [17,23,39] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u90 Z1563 90),(zp true [22,59,61] [] 0 0 (by decide)),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨bk109.1.2.2.1.2,(zp false [29,30] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u90 Z2990 90),(zp false [18,51,54] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1675 u80 80),(R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3207,(zp false [24,29,51] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 1 [61,47,31] (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1160,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 29 2 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1293,(R (R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1293,Z1293⟩,⟨Z2020,(zp false [6,57] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2773,(zp false [6,27,29] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z618,(m.conC 9 (by decide)),Z618,Z618⟩,⟨(R u90 Z1452 90),(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2875,(zp false [17,30,51] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u20 Z992 20),(zp true [31,47] [32] 0 1 (by decide)),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1604,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [30,57] [46] 0 1 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3080,(zp false [20,30,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(m.conC 3 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1182,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨Z1867,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1867,Z1867⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z347 u72 72),(zb 35 3 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1348 90),(zp true [14,28,35] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2051,(zp false [17,30] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R Z2809 u63 63),(zp false [6,53,54] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(m.conC 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1510,(zp true [22,28,38] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2891,(zp false [18,23,39] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R u20 Z1008 20),(zp true [47,59] [32] 0 1 (by decide)),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1629,(zp true [31,35,61] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨Z2475,(zp false [53,63] [46] 0 1 (by decide)),Z2475,Z2475⟩,⟨Z3102,(zp false [23,27,63] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 1 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1198,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1198,Z1198⟩,⟨Z1886,(zp false [3,24] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2676 u84 84),(zp false [3,30,63] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 41 4 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1385,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1385,Z1385⟩,⟨Z2076,(zp false [18,27] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2840,(zp false [17,18,30] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z2973,(zp false [18,29,51] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨Z1090,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1090,Z1090⟩,⟨Z1647,(zp true [31,47,61] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3176,(zp false [23,39,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zb 18 3 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1967 u6 6),(zp false [3,57] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 51 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1410,(zp true [14,55,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,27] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2856,(zp false [17,27,29] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u90 Z927 90),(zp true [22,37] [16] 1 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1573,(zp true [26,28,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.1.2.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z1137 70),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u22 22) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,47,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3264,(zp false [24,30,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 0 [61,55,31] (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1149,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1755,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 20 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R (R Z1253 u72 72) u84 84),(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u70 Z1979 70),(zp false [6,18] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2748,(zp false [6,18,39] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 53 2 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1420,(R (zp true [21,22,38] [] 0 0 (by decide)) u22 22),Z1420,Z1420⟩,⟨Z2175,(zp false [20,30] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2864,(zp false [17,27,54] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z979,(zp true [26,31] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1580,(zp true [26,35,61] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.2.1.2.1.1,(zp false [29,57] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,27,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (zl 63 1 [62,61,59,55,47] (by decide)) u127 127),(zp false [27,53,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1165,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z1841,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1841,Z1841⟩,⟨Z2575,(zp false [3,23,57] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z309 8),(zb 31 5 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1337 90),(zp true [14,22,61] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2029,(zp false [9,30] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2778,(zp false [6,29,39] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 57 3 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (zp true [21,55,61] [] 0 0 (by decide)) u22 22),Z1471,Z1471⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2880,(zp false [17,51,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u20 Z997 20),(zp true [31,61] [32] 0 1 (by decide)),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1615,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [51,53] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3089,(zp false [20,39,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 10 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1187,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z1875,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1875,Z1875⟩,⟨(R u20 Z2646 20),(zp false [3,29,33] [] 0 0 (by decide)),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z352,(zb 37 4 (by decide)),Z352,Z352⟩,⟨(R u90 Z1353 90),(zp true [14,28,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2059 8),(zp false [17,51] [46] 0 1 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2817,(zp false [9,23,29] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z767,(zb 61 3 (by decide)),Z767,Z767⟩,⟨Z1517,(zp true [22,31,41] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk43.2.1.2.2.1.1,(zp false [24,27] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z1064 u22 22),(R (R (zp true [55,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1634,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1634,Z1634⟩,⟨(R Z2485 u80 80),(zp false [3,6,27] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨bk109.2.2.2.1.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 2 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨bk109.1.1.2.1.1,(zp false [3,27] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2681,(zp false [3,33,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 44 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1393,(zp true [14,37,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2083,(zp false [18,39] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨Z2845,(zp false [17,20,29] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u90 Z1556 90),(R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk45.1.2.2.1.1,(zp false [27,53] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u90 Z2982 90),(zp false [18,30,51] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z1123,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z1123,Z1123⟩,⟨Z1660,(zp true [31,59,61] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3185,(zp false [23,53,54] [] 0 0 (by decide)),Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 63 0 [59,47,31] (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1153,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1778,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1778,Z1778⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 24 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1278 u26 26),(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1987 70),(zp false [6,27] [46] 0 1 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2760 u22 22),(zp false [6,23,30] [] 0 0 (by decide)),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 54 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u20 Z1430 20),(R (R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2195,(zp false [20,51] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2868,(zp false [17,29,33] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R Z983 u84 84),(zp true [28,47] [32] 0 1 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1589,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1589,Z1589⟩,⟨bk45.2.2.1.1.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3067,(zp false [20,29,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,(R (zl 63 1 [62,59,55,47,31] (by decide)) u127 127),(zp false [29,30,53] [] 0 0 (by decide)),Z35⟩,⟨Z1175,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1856,(zp true [41,47,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,24,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z340,(zb 33 2 (by decide)),Z340,Z340⟩,⟨(R u90 Z1341 90),(zp true [14,26,37] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2043,(zp false [17,23] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2782,(zp false [6,29,57] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zb 59 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1493,(zp true [22,26,28] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2884,(zp false [18,20,29] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u20 Z1001 20),(R (R (zp true [37,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1622 u127 127),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [51,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3094,(zp false [23,24,63] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 3 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1191,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z1879,(zp false [3,17] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2659,(zp false [3,29,54] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 38 3 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1358 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u8 Z2064 8),(zp false [17,63] [40] 1 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2832,(zp false [9,29,33] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(zp true [22,31,61] [] 0 0 (by decide)),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [24,51] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2942,(zp false [18,27,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z1070,(R (R (zp true [61,62] [16] 1 0 (by decide)) u63 63) u127 127),Z1070,Z1070⟩,⟨(R u16 Z1639 16),(zp true [31,41,47] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,6,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [23,30,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 17 2 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1943,(zp false [3,39] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 47 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1398,(zp true [14,41,55] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2092,(zp false [18,54] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨Z2849,(zp false [17,23,29] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1560,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1560,Z1560⟩,⟨bk109.1.2.2.2.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u90 Z2987 90),(zp false [18,39,51] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1128,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u22 22) u76 76),Z1128,Z1128⟩,⟨(R Z1672 u80 80),(zp true [35,37,47] [] 0 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3201,(zp false [23,57,63] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 1 [61,59,31] (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1157,(R (R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1157,Z1157⟩,⟨Z1782,(zp true [37,55,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 26 4 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1284 90),(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1996,(zp false [6,51] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2769,(zp false [6,23,57] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z579,(zb 55 1 (by decide)),Z579,Z579⟩,⟨(R u90 Z1440 90),(R (R (R (zp true [21,37,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2204,(zp false [20,54] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2872,(zp false [17,29,54] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z988,(zp true [31,37] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1600,(zp true [26,47,59] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk109.2.2.1.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3075,(zp false [20,29,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 0 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1179,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z1863,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1863,Z1863⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z344,(zb 35 0 (by decide)),Z344,Z344⟩,⟨(R u90 Z1345 90),(zp true [14,26,61] [] 0 0 (by decide)),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2048,(zp false [17,27] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2786,(zp false [6,39,53] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zb 59 3 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1505,(zp true [22,26,59] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk107.2.1.1.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2888,(zp false [18,23,29] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1626,(zp true [31,35,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2435,(zp false [53,54] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3099,(zp false [23,27,51] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 4 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1195,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1195,Z1195⟩,⟨Z1883,(zp false [3,20] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2666,(zp false [3,30,39] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 41 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1362,(zp true [14,31,55] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u8 Z2068 8),(zp false [18,23] [40] 1 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2837 u127 127),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u78 Z1548 78),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk107.2.1.2.1.2.2,(zp false [24,63] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z2970 u26 26),(zp false [18,29,30] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1077,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1077,Z1077⟩,⟨Z1643,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1643,Z1643⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,9,27] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3169,(zp false [23,33,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 18 0 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),(R (R Z189 u72 72) u76 76)⟩,⟨Z1231,(R (R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1231,Z1231⟩,⟨Z1964,(zp false [3,53] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.2.1.1,(zp false [3,51,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z492 78),(m.conC 10 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,(zp true [14,47,61] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R Z2100 u72 72),(zp false [20,23] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,(zp false [17,23,51] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z883,(R (zp true [21,55] [32] 0 1 (by decide)) u22 22),Z883,Z883⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨bk109.2.1.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u90 Z2991 90),(zp false [18,51,63] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1134,(R (R (zp true [11,21,38] [] 0 0 (by decide)) u22 22) u76 76),Z1134,Z1134⟩,⟨(R Z1677 u80 80),(zp true [35,38,55] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨bk113.1.1.1.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3208,(zp false [24,29,53] [] 0 0 (by decide)),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 1 [59,55,47] (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1161,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 29 3 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1306,(zp true [14,22,26] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2021,(zp false [6,63] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2774,(zp false [6,27,30] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 55 4 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R (zp true [21,41,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk43.1.2.1.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2876,(zp false [17,30,63] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u20 Z993 20),(zp true [31,55] [16] 1 0 (by decide)),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1606,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1606,Z1606⟩,⟨bk109.2.1.2.2.1,(zp false [30,63] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3082,(zp false [20,30,63] [] 0 0 (by decide)),Z3082,Z3082⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 4 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1183,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨Z1869,(zp true [47,59,61] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,27,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 37 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1349 90),(zp true [14,28,37] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2052,(zp false [17,33] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2810,(zp false [6,53,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z724,(m.conC 1 (by decide)),Z724,Z724⟩,⟨Z1513,(zp true [22,28,59] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R u107 Z2241 107),(zp false [23,57] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2892,(zp false [18,23,51] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u20 Z1009 20),(zp true [47,61] [32] 0 1 (by decide)),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1630,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1630,Z1630⟩,⟨Z2478,(zp false [54,63] [46] 0 1 (by decide)),Z2478,Z2478⟩,⟨Z3103,(zp false [23,29,30] [] 0 0 (by decide)),Z3103,Z3103⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 11 2 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1199,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1199,Z1199⟩,⟨Z1887,(zp false [3,24] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R Z2677 u84 84),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z406,(zb 42 0 (by decide)),Z406,Z406⟩,⟨Z1387,(zp true [14,35,55] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2077,(zp false [18,29] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2841,(zp false [17,18,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u90 Z1552 90),(zp true [22,38,41] [] 0 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk107.2.1.2.2.2.2,(zp false [27,33] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z2975,(zp false [18,29,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z1091,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1091,Z1091⟩,⟨Z1652,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1652,Z1652⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3178,(zp false [23,39,63] [] 0 0 (by decide)),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zb 19 5 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1249 u84 84),(R (R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1968 u6 6),(zp false [3,57] [46] 0 1 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,9,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u90 Z505 90),(zb 51 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1411,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1411,Z1411⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,27] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2857,(zp false [17,27,30] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R Z932 u84 84),(zp true [22,38] [16] 1 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1574,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1574,Z1574⟩,⟨bk109.1.2.2.1.1,(zp false [29,51] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u70 Z1138 70),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u76 76),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3275,(zp false [24,30,53] [] 0 0 (by decide)),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 0 [61,47,31] (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1150,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1756,(zp true [37,38,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 20 4 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1254,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1254,Z1254⟩,⟨Z1981,(zp false [6,20] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2756 u22 22),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 53 3 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u20 Z1421 20),(R (R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2176,(zp false [20,33] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2865,(zp false [17,27,57] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z980,(zp true [26,47] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1583,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1583,Z1583⟩,⟨(R u109 Z2328 109),(zp false [29,63] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u127 127),(zp false [20,27,30] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zl 63 1 [62,61,59,55,31] (by decide)) u127 127),(zp false [29,30,33] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1166,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨Z1849,(zp true [38,59,61] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z310 8),(m.conC 11 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1338 90),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2032,(zp false [17,18] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2779,(zp false [6,29,51] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 57 4 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1474,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1474,Z1474⟩,⟨bk107.2.1.1.1.1,(zp false [23,29] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2881,(zp false [17,51,54] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R u20 Z998 20),(R (R (zp true [31,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1619,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1619,Z1619⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [51,53] [46] 0 1 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3091,(zp false [20,39,63] [] 0 0 (by decide)),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 6 4 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1188,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨Z1876,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1876,Z1876⟩,⟨(R u20 Z2647 20),(zp false [3,29,39] [] 0 0 (by decide)),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 38 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1354 90),(zp true [14,28,61] [] 0 0 (by decide)),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2061,(zp false [17,53] [46] 0 1 (by decide)),Z2061,Z2061⟩,⟨Z2819,(zp false [9,27,29] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z772 u80 80),(zb 61 4 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1523,(zp true [22,31,47] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk43.2.1.2.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,27,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z1065 u22 22),(R (R (zp true [55,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1636,(zp true [31,38,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R Z2486 u80 80),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨bk109.2.2.2.1.1,(zp false [23,29,54] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z139,(zb 14 3 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z139⟩,⟨(R u20 Z1208 20),(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 44 3 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1394,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u127 127),Z1394,Z1394⟩,⟨Z2086,(zp false [18,51] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2846,(zp false [17,20,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,62] [16] 1 0 (by decide)) u63 63) u76 76) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u90 (R u78 Z1557 78) 90),(zp true [22,47,55] [] 0 0 (by decide)),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2983,(zp false [18,30,53] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u70 Z1124 70),(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1662,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1662,Z1662⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3186,(zp false [23,53,57] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 63 0 [55,47,31] (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1154,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1779,(zp true [37,47,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 24 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1988 70),(zp false [6,29] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2762,(zp false [6,23,39] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨(R Z559 u76 76),(zb 54 3 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1431 20),(R (R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2201,(zp false [20,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2869,(zp false [17,29,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z984 u84 84),(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1593,(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1593,Z1593⟩,⟨bk45.2.1.2.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3070,(zp false [20,29,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zl 63 1 [61,59,55,47,31] (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1176,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z1858,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1858,Z1858⟩,⟨bk113.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z341,(zb 33 3 (by decide)),Z341,Z341⟩,⟨(R u90 Z1342 90),(zp true [14,26,41] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2044,(zp false [17,23] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2783,(zp false [6,29,63] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 59 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1497,(zp true [22,26,31] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.1.2.2.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2885,(zp false [18,20,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u20 Z1002 20),(zp true [38,47] [16] 1 0 (by decide)),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1623 u127 127),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [51,57] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3096,(zp false [23,27,29] [] 0 0 (by decide)),Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z88,(zb 9 0 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z88⟩,⟨Z1192,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z1880,(zp false [3,17] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2660,(zp false [3,29,57] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 38 4 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1359 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u8 Z2065 8),(zp false [17,63] [46] 0 1 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2834 u127 127),(zp false [9,29,51] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z776,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),Z776,Z776⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.1.2.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2946,(zp false [18,27,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z1071,(R (R (zp true [61,62] [32] 0 1 (by decide)) u63 63) u127 127),Z1071,Z1071⟩,⟨Z1640,(zp true [31,41,55] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R Z3153 u127 127),(zp false [23,30,51] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(zb 17 3 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1949,(zp false [3,39] [46] 0 1 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z483 u26 26),(zb 47 2 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1399,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1399,Z1399⟩,⟨(R Z2097 u72 72),(zp false [18,57] [40] 1 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2850,(zp false [17,23,30] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u78 Z1561 78),(zp true [22,55,59] [] 0 0 (by decide)),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨bk109.1.2.2.2.1,(zp false [27,57] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u90 Z2988 90),(zp false [18,39,63] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u70 Z1129 70),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u76 76),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1673,(zp true [35,37,55] [] 0 0 (by decide)),Z1673,Z1673⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3202,(zp false [24,27,30] [] 0 0 (by decide)),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 63 1 [61,55,47] (by decide)),(zp false [27,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1158,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 27 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1286 90),(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2006,(zp false [6,53] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2770,(zp false [6,23,63] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z582 16),(zb 55 2 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1443 90),(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2206,(zp false [20,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2873,(zp false [17,29,57] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u20 Z990 20),(zp true [31,41] [32] 0 1 (by decide)),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1601,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1601,Z1601⟩,⟨bk109.2.1.2.2.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3077,(zp false [20,30,33] [] 0 0 (by decide)),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1180,(R (R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1180,Z1180⟩,⟨Z1864,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1864,Z1864⟩,⟨bk113.2.1.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z345,(zb 35 1 (by decide)),Z345,Z345⟩,⟨(R u90 Z1346 90),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2049,(zp false [17,29] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2787,(zp false [6,39,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zb 59 4 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1506,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1506,Z1506⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2889,(zp false [18,23,30] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u20 Z1006 20),(zp true [47,55] [16] 1 0 (by decide)),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1627,(zp true [31,35,55] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u16 Z2455 16),(zp false [53,57] [40] 1 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3100,(zp false [23,27,53] [] 0 0 (by decide)),Z3100,Z3100⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 5 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1196,(R (R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1196,Z1196⟩,⟨Z1884,(zp false [3,23] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2671,(zp false [3,30,51] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z372 8),(zb 41 2 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1365,(zp true [14,31,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u8 Z2069 8),(zp false [18,23] [46] 0 1 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2838 u127 127),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1549,(zp true [22,37,47] [] 0 0 (by decide)),Z1549,Z1549⟩,⟨bk107.2.1.2.1.2.1,(zp false [27,29] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z2971 u26 26),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1083,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1083,Z1083⟩,⟨(R u16 Z1644 16),(zp true [31,47,55] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2505 49),(zp false [3,9,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3171,(zp false [23,39,51] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 18 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R (R Z190 u72 72) u84 84)⟩,⟨Z1236,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1236,Z1236⟩,⟨(R Z1965 u6 6),(zp false [3,53] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 48 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1408,Z1408⟩,⟨(R Z2101 u72 72),(zp false [20,23] [46] 0 1 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2854,(zp false [17,23,53] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u78 Z1565 78),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨bk109.2.1.1.2.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u90 Z2992 90),(zp false [20,23,29] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u70 Z1135 70),(R (R (zp true [11,21,41] [] 0 0 (by decide)) u22 22) u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 Z2521 113),(zp false [3,18,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,(zp false [24,29,63] [] 0 0 (by decide)),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zu 63 1 [59,55,31] (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1162,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),Z1162,Z1162⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 29 5 (by decide)),Z300,Z300⟩,⟨(R u90 Z1334 90),(zp true [14,22,28] [] 0 0 (by decide)),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2025,(zp false [9,18] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2775,(zp false [6,27,63] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 57 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(zp false [23,24] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2877,(zp false [17,39,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u20 Z994 20),(zp true [31,55] [32] 0 1 (by decide)),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1609,(zp true [28,31,41] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk109.2.1.2.2.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3083,(zp false [20,33,39] [] 0 0 (by decide)),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 0 5 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1184,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨Z1870,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1870,Z1870⟩,⟨Z2626,(zp false [3,27,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z349 u72 72),(zb 37 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1350 90),(zp true [14,28,41] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u8 Z2053 8),(zp false [17,39] [40] 1 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2811 u63 63),(zp false [6,57,63] [] 0 0 (by decide)),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u16 Z732 16),(zb 61 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1514,(zp true [22,28,61] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨Z2242,(zp false [23,57] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z2893,(zp false [18,23,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u20 Z1014 20),(R (R (zp true [47,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u16 Z1631 16),(zp true [31,37,47] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2482,(zp false [57,63] [46] 0 1 (by decide)),Z2482,Z2482⟩,⟨Z3104,(zp false [23,29,33] [] 0 0 (by decide)),Z3104,Z3104⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 3 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1200,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1200,Z1200⟩,⟨Z1888,(zp false [3,27] [40] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2678 u84 84),(zp false [3,33,51] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 42 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1388,(zp true [14,35,59] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2078,(zp false [18,29] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2842,(zp false [17,18,51] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u78 Z1553 78),(zp true [22,38,59] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk107.2.1.1.2.2.2,(zp false [27,33] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u90 Z2976 90),(zp false [18,29,54] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1093,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1093,Z1093⟩,⟨Z1655,(zp true [31,55,59] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3179,(zp false [23,51,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z194,(zb 20 0 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),Z194⟩,⟨(R (R Z1250 u72 72) u84 84),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z1969 u6 6),(zp false [3,63] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2731,(zp false [6,17,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z512,(zb 51 2 (by decide)),Z512,Z512⟩,⟨Z1412,(zp true [14,59,61] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2858,(zp false [17,27,39] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z936,(zp true [22,41] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1575,(zp true [26,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.1.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u70 Z1140 70),(R (R (R (R (zp true [11,21,62] [] 0 0 (by decide)) u22 22) u63 63) u76 76) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1731,(zp true [35,55,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3276,(zp false [24,30,63] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 63 0 [59,55,47] (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1151,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1768,(zp true [37,38,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 20 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1275 u26 26),(R (R (R (zp true [11,61,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u70 Z1982 70),(zp false [6,20] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2757 u22 22),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 53 5 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u20 Z1422 20),(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2177,(zp false [20,39] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2866,(zp false [17,27,63] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨Z981,(R (R (zp true [26,62] [32] 0 1 (by decide)) u63 63) u127 127),Z981,Z981⟩,⟨Z1584,(zp true [26,37,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3052,(zp false [20,27,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 63 1 [62,61,59,47,31] (by decide)) u127 127),(zp false [29,30,39] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1167,(R (R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1167,Z1167⟩,⟨Z1850,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1850,Z1850⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,24,27] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z320,(zb 33 0 (by decide)),Z320,Z320⟩,⟨(R u90 Z1339 90),(zp true [14,26,28] [] 0 0 (by decide)),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2038,(zp false [17,20] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2780,(zp false [6,29,53] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk109.1.1.1.1.2,(zb 57 5 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1475,(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1475,Z1475⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2882,(zp false [17,51,63] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u20 Z999 20),(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1620 u127 127),(zp true [28,38,61] [] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [51,54] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3092,(zp false [20,51,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 7 0 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1189,(R (R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u76 76) u127 127),Z1189,Z1189⟩,⟨Z1877,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1877,Z1877⟩,⟨(R u20 Z2648 20),(zp false [3,29,51] [] 0 0 (by decide)),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u8 Z359 8),(zb 38 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1355 90),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u8 Z2062 8),(zp false [17,54] [46] 0 1 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2820,(zp false [9,27,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R Z773 u80 80),(zb 61 5 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(zp true [22,31,55] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,27,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z1067 u22 22),(R (R (zp true [59,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u16 Z1637 16),(zp true [31,38,59] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [23,29,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z141,(zb 17 0 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z141⟩,⟨Z1210,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1210,Z1210⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z455,(m.conC 4 (by decide)),Z455,Z455⟩,⟨Z1395,(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1395,Z1395⟩,⟨Z2087,(zp false [18,53] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2847,(zp false [17,20,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u76 76) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u90 Z1558 90),(zp true [22,47,59] [] 0 0 (by decide)),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2312 45),(zp false [27,54] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,(zp false [18,30,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨Z1125,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨Z1666,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1666,Z1666⟩,⟨bk113.1.1.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3189,(zp false [23,53,63] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 1 [61,59,55] (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1155,(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1780,(zp true [37,47,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u90 Z1281 90),(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u70 Z1989 70),(zp false [6,29] [46] 0 1 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2764,(zp false [6,23,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z576 16),(m.conC 3 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1433 20),(R (R (R (zp true [21,35,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨Z2202,(zp false [20,53] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2870,(zp false [17,29,51] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R Z985 u84 84),(zp true [31,35] [32] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1594 u63 63),(zp true [26,41,61] [] 0 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk45.2.1.2.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3073,(zp false [20,29,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 0 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1177,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1859,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1859,Z1859⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z342,(zb 33 4 (by decide)),Z342,Z342⟩,⟨(R u90 Z1343 90),(zp true [14,26,47] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2046,(zp false [17,24] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2784,(zp false [6,30,54] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zb 59 2 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1499,(zp true [22,26,41] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2886,(zp false [18,23,24] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1624 u127 127),(zp true [28,59,61] [] 0 0 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [51,63] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3097,(zp false [23,27,30] [] 0 0 (by decide)),Z3097,Z3097⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 9 2 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1193,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z1881,(zp false [3,18] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨Z2662,(zp false [3,29,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z363 8),(zb 39 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1360,(zp true [14,31,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2066,(zp false [18,20] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨(R Z2835 u127 127),(zp false [9,29,63] [] 0 0 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u90 Z1546 90),(zp true [22,35,41] [] 0 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨bk43.2.1.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2958,(zp false [18,27,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z1072,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u22 22) u76 76),Z1072,Z1072⟩,⟨(R u16 Z1641 16),(zp true [31,41,59] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,6,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3158,(zp false [23,30,53] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(zb 17 4 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u20 Z161 20)⟩,⟨(R u8 Z1221 8),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1955,(zp false [3,51] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 47 3 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1400,(zp true [14,47,55] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R Z2098 u72 72),(zp false [18,57] [46] 0 1 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2851,(zp false [17,23,33] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨bk109.2.1.1.1.1,(zp false [27,63] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2989,(zp false [18,51,53] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u70 Z1131 70),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1674 u80 80),(zp true [35,37,59] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3206,(zp false [24,27,53] [] 0 0 (by decide)),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 63 1 [61,55,31] (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1159,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,59,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 29 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1287 90),(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2018,(zp false [6,54] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2771,(zp false [6,24,29] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨Z589,(zb 55 3 (by decide)),Z589,Z589⟩,⟨Z1446,(R (R (R (zp true [21,38,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1446,Z1446⟩,⟨bk43.2.1.1.1.1,(zp false [20,63] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2874,(zp false [17,29,63] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u20 Z991 20),(zp true [31,47] [16] 1 0 (by decide)),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1603,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1603,Z1603⟩,⟨bk109.2.2.1.1.2,(zp false [30,54] [46] 0 1 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3078,(zp false [20,30,51] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1181,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z1866,(zp true [47,55,61] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z346,(zb 35 2 (by decide)),Z346,Z346⟩,⟨(R u90 Z1347 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2050,(zp false [17,29] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2797,(zp false [6,51,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zb 59 5 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1507,(zp true [22,28,31] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2890,(zp false [18,23,33] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u20 Z1007 20),(zp true [47,59] [16] 1 0 (by decide)),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u16 Z1628 16),(zp true [31,35,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,(zp false [53,57] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨Z3101,(zp false [23,27,54] [] 0 0 (by decide)),Z3101,Z3101⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1197,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1197,Z1197⟩,⟨Z1885,(zp false [3,23] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2675,(zp false [3,30,54] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 41 3 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1371,(zp true [14,31,61] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2070,(zp false [18,27] [40] 1 0 (by decide)),Z2070,Z2070⟩,⟨(R Z2839 u127 127),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u90 Z1550 90),(zp true [22,37,55] [] 0 0 (by decide)),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [27,29] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z2972 u26 26),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1089,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1089,Z1089⟩,⟨(R u16 Z1645 16),(zp true [31,47,59] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3173,(zp false [23,39,53] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(zb 18 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84)⟩,⟨Z1242,(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),Z1242,Z1242⟩,⟨(R Z1966 u6 6),(zp false [3,54] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z503 78),(zb 48 2 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,(zp true [14,55,59] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,24] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2855,(zp false [17,23,63] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u90 Z926 90),(zp true [22,35] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1572,(zp true [26,28,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.1.1.2,(zp false [29,39] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z2993,(zp false [20,23,30] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z1136,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u76 76),Z1136,Z1136⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [35,47,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(zp false [3,18,39] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3210,(zp false [24,30,33] [] 0 0 (by decide)),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [59,47,31] (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1163,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨bk107.1.1.2.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z303 8),(zb 30 1 (by decide)),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1335 90),(zp true [14,22,31] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2026,(zp false [9,20] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2776,(zp false [6,29,30] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 57 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u63 63) u127 127),Z1467,Z1467⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2878,(zp false [17,39,54] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u20 Z995 20),(zp true [31,59] [16] 1 0 (by decide)),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1610,(zp true [28,31,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [39,63] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3085,(zp false [20,39,51] [] 0 0 (by decide)),Z3085,Z3085⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 5 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1185,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨Z1873,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u63 63) u127 127),Z1873,Z1873⟩,⟨Z2628,(zp false [3,27,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u72 72),(zb 37 2 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u90 Z1351 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u8 Z2056 8),(zp false [17,39] [46] 0 1 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2812 u63 63),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z750,(m.conC 7 (by decide)),Z750,Z750⟩,⟨Z1515,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1515,Z1515⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [18,23,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z1042,(R (R (zp true [47,62] [32] 0 0 (by decide)) u63 63) u127 127),Z1042,Z1042⟩,⟨Z1632,(zp true [31,37,59] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨(R Z2483 u80 80),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3105,(zp false [23,29,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 4 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1201,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1201,Z1201⟩,⟨Z1889,(zp false [3,27] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2679 u84 84),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 42 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1391,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1391,Z1391⟩,⟨Z2080,(zp false [18,30] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨Z2843,(zp false [17,18,54] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,59] [16] 1 0 (by decide)) u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1554,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2294 u76 76),(zp false [27,39] [46] 0 1 (by decide)),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2978,(zp false [18,29,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z1094,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1094,Z1094⟩,⟨Z1656,(zp true [31,55,61] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3181,(zp false [23,51,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 20 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R Z1251 u72 72),(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1972,(zp false [3,63] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨Z2734,(zp false [6,17,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 53 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1413,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2859,(zp false [17,27,51] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u20 Z941 20),(R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1577,(zp true [26,31,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z1143,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1143,Z1143⟩,⟨Z1742,(zp true [35,59,61] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3277,(zp false [24,51,53] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
