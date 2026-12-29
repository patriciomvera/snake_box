import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s31368 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 197891) (lf 5637) (lf 5637)) (node (lf 42283665) (lf 10877021469712) (lf 42283665) (lf 42283665)) (node (lf 17205419664538) (lf 7262026287585352) (lf 17205419664538) (lf 17205419664538)) (node (lf 66435797) (lf 12254925841450) (lf 66435797) (lf 66435797))) (node (node (lf 22720877191) (lf 214327) (lf 22720877191) (lf 22720877191)) (node (lf 24876765863) (lf 11840163174424) (lf 24876765863) (lf 24876765863)) (node (lf 14114132549) (lf 14523474927652) (lf 14114132549) (lf 14114132549)) (node (lf 29150759) (lf 16239836559396) (lf 29150759) (lf 29150759))) (node (node (lf 14175577117830) (lf 202101) (lf 14175577117830) (lf 14175577117830)) (node (lf 14911036943) (lf 8881876168130590) (lf 14911036943) (lf 14911036943)) (node (lf 28105873039) (lf 16799551514734) (lf 28105873039) (lf 28105873039)) (node (lf 29138479) (lf 12668021796912) (lf 29138479) (lf 29138479))) (node (node (lf 40185479) (lf 17068647837740) (lf 40185479) (lf 40185479)) (node (lf 93751) (lf 24981304366) (lf 93751) (lf 93751)) (node (lf 45639) (lf 11703823127566) (lf 45639) (lf 45639)) (lf 126647))) (node (node (node (lf 99975) (lf 208137) (lf 99975) (lf 99975)) (node (lf 10280713976038404) (lf 14175560031248) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740695599) (lf 8741145121177678) (lf 8740695599) (lf 8740695599)) (node (lf 30255718560) (lf 23932729394) (lf 30255718560) (lf 30255718560))) (node (node (lf 71179) (lf 209221) (lf 71179) (lf 71179)) (node (lf 6486041818646664) (lf 8738526533284888) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 31329718981) (lf 14525355555882) (lf 31329718981) (lf 31329718981)) (node (lf 33481412297) (lf 7330466323521574) (lf 33481412297) (lf 33481412297))) (node (node (lf 54862479) (lf 19344949264) (lf 54862479) (lf 54862479)) (node (lf 12869165) (lf 14591099699240) (lf 12869165) (lf 12869165)) (node (lf 10892384785) (lf 11288263542792) (lf 10892384785) (lf 10892384785)) (node (lf 28627505) (lf 8177091625394224) (lf 28627505) (lf 28627505))) (node (node (lf 24872563337) (lf 25007259706) (lf 24872563337) (lf 24872563337)) (node (lf 33201942195) (lf 17347405463598) (lf 33201942195) (lf 33201942195)) (node (lf 111193) (lf 12113702576142) (lf 111193) (lf 111193)) (lf 17144231350456))) (node (node (node (lf 51712645) (lf 210207) (lf 51712645) (lf 51712645)) (node (lf 24606232199) (lf 14175560040464) (lf 24606232199) (lf 24606232199)) (node (lf 17071673) (lf 14311929716744) (lf 17071673) (lf 17071673)) (node (lf 118435) (lf 15970877886544) (lf 118435) (lf 118435))) (node (node (lf 88715) (lf 212309) (lf 88715) (lf 88715)) (node (lf 8245948021818506) (lf 8881875362824216) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54368971) (lf 16795918460976) (lf 54368971) (lf 54368971)) (node (lf 28087851) (lf 8601226896791590) (lf 28087851) (lf 28087851))) (node (node (lf 75283) (lf 13770107686936) (lf 75283) (lf 75283)) (node (lf 23801712784) (lf 15416273427500) (lf 23801712784) (lf 23801712784)) (node (lf 28105874065) (lf 8315212405953544) (lf 28105874065) (lf 28105874065)) (node (lf 16271074901) (lf 8317830188539960) (lf 16271074901) (lf 16271074901))) (node (node (lf 79499) (lf 30107549760) (lf 79499) (lf 79499)) (node (lf 16257413657) (lf 14181197185082) (lf 16257413657) (lf 16257413657)) (node (lf 65385161) (lf 7331837491841038) (lf 65385161) (lf 65385161)) (lf 129661))) (node (node (node (lf 39657095) (lf 207143) (lf 39657095) (lf 39657095)) (node (lf 14107824679) (lf 8739899849088016) (lf 14107824679) (lf 14107824679)) (node (lf 8036632798268098) (lf 14523470733332) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 6907841270010916) (lf 30722629) (lf 30722629))) (node (node (lf 4165213703) (lf 209251) (lf 4165213703) (lf 4165213703)) (node (lf 45438629) (lf 8879264827995166) (lf 45438629) (lf 45438629)) (node (lf 62233291) (lf 28374507580) (lf 62233291) (lf 62233291)) (node (lf 16805829165) (lf 14316489177130) (lf 16805829165) (lf 16805829165))) (node (node (lf 76435) (lf 14594742986782) (lf 76435) (lf 76435)) (node (lf 8527424342803602) (lf 7472853885685804) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 124627) (lf 16236078462984) (lf 124627) (lf 124627)) (node (lf 33484557013) (lf 8176268870715454) (lf 33484557013) (lf 33484557013))) (node (node (lf 10069198377856014) (lf 17344999782478) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 95803) (lf 17344184225856) (lf 95803) (lf 95803)) (node (lf 108187) (lf 8315626333429780) (lf 108187) (lf 108187)) (lf 64872127)))) (node (node (node (node (lf 34311) (lf 201987) (lf 34311) (lf 34311)) (node (lf 18979) (lf 6555857423192080) (lf 18979) (lf 18979)) (node (lf 16794286651) (lf 8739907365280840) (lf 16794286651) (lf 16794286651)) (node (lf 129757) (lf 13491876431914) (lf 129757) (lf 129757))) (node (node (lf 27022135943) (lf 203069) (lf 27022135943) (lf 27022135943)) (node (lf 31321313959) (lf 8878301950007320) (lf 31321313959) (lf 31321313959)) (node (lf 5912387943877872708) (lf 14522670142502) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 8316590553594916) (lf 61197991) (lf 61197991))) (node (node (lf 74257) (lf 211321) (lf 74257) (lf 74257)) (node (lf 8468059663) (lf 11842315376680) (lf 8468059663) (lf 8468059663)) (node (lf 32132404935) (lf 7328125834763272) (lf 32132404935) (lf 32132404935)) (node (lf 29153897) (lf 13492657616944) (lf 29153897) (lf 29153897))) (node (node (lf 41758343) (lf 26894700590) (lf 41758343) (lf 41758343)) (node (lf 5588619561984085014) (lf 27669332014) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6165082517612825622) (lf 14315163262990) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31779433))) (node (node (node (lf 99987) (lf 215313) (lf 99987) (lf 99987)) (node (lf 60117669) (lf 17336668019728) (lf 60117669) (lf 60117669)) (node (lf 8471211551) (lf 8881883415887956) (lf 8471211551) (lf 8471211551)) (node (lf 54887) (lf 14318389207096) (lf 54887) (lf 54887))) (node (node (lf 73355) (lf 216393) (lf 73355) (lf 73355)) (node (lf 8175442375036040) (lf 14588952215576) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31327621769) (lf 16246161070122) (lf 31327621769) (lf 31327621769)) (node (lf 33481411241) (lf 7331016079339558) (lf 33481411241) (lf 33481411241))) (node (node (lf 28093784719) (lf 17064345530384) (lf 28093784719) (lf 28093784719)) (node (lf 8737021457) (lf 7472853348814888) (lf 8737021457) (lf 8737021457)) (node (lf 13040393745) (lf 8314800089090056) (lf 13040393745) (lf 13040393745)) (node (lf 53841) (lf 8389847126954032) (lf 53841) (lf 53841))) (node (node (lf 6484940155332744) (lf 15419384053818) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8668436978558102) (lf 8738530559816758) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23374361) (lf 8315625528123406) (lf 23374361) (lf 23374361)) (lf 17143959761080))) (node (node (node (lf 43330181) (lf 218399) (lf 43330181) (lf 43330181)) (node (lf 15828072088710) (lf 17336668028944) (lf 15828072088710) (lf 15828072088710)) (node (lf 17070641) (lf 14519711049742) (lf 17070641) (lf 17070641)) (node (lf 124611) (lf 16798732839016) (lf 124611) (lf 124611))) (node (node (lf 45425285) (lf 210267) (lf 45425285) (lf 45425285)) (node (lf 8200149547) (lf 8878302755313694) (lf 8200149547) (lf 8200149547)) (node (lf 8247326714725514) (lf 14527773581362) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62248619) (lf 6908254392180778) (lf 62248619) (lf 62248619))) (node (node (lf 47001235) (lf 17064347627544) (lf 47001235) (lf 47001235)) (node (lf 46485648) (lf 8738254339730476) (lf 46485648) (lf 46485648)) (node (lf 30253882057) (lf 7330462296989704) (lf 30253882057) (lf 30253882057)) (node (lf 13096848487663700) (lf 14319978842172) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 49102491) (lf 33865660480) (lf 49102491) (lf 49102491)) (node (lf 10985779033821208) (lf 17342305173562) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 47691) (lf 8389842563551246) (lf 47691) (lf 47691)) (lf 16807942717))) (node (node (node (lf 52252295) (lf 203051) (lf 52252295) (lf 52252295)) (node (lf 14105727525) (lf 8881049655355408) (lf 14105727525) (lf 14105727525)) (node (lf 8036632797480068) (lf 14527765717012) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 6486041118662692) (lf 64344805) (lf 64344805))) (node (node (lf 10611334667) (lf 207209) (lf 10611334667) (lf 10611334667)) (node (lf 31856089765) (lf 14589757521950) (lf 31856089765) (lf 31856089765)) (node (lf 62235341) (lf 32804497468) (lf 62235341) (lf 62235341)) (node (lf 31871310509) (lf 16790399776810) (lf 31871310509) (lf 31871310509))) (node (node (lf 55915157) (lf 17339227109406) (lf 55915157) (lf 55915157)) (node (lf 47008405) (lf 8739766168229932) (lf 47008405) (lf 47008405)) (node (lf 15725791765) (lf 7331836686534664) (lf 15725791765) (lf 15725791765)) (node (lf 66448101) (lf 8317831799152708) (lf 66448101) (lf 66448101))) (node (node (lf 25677872791) (lf 17072537792608) (lf 25677872791) (lf 25677872791)) (node (lf 8202769947) (lf 17069842143296) (lf 8202769947) (lf 8202769947)) (node (lf 17209452237978) (lf 11704364717092) (lf 17209452237978) (lf 17209452237978)) (lf 64609470)))) (node (node (node (node (lf 69253) (lf 207763) (lf 69253) (lf 69253)) (node (lf 84643) (lf 7892863572529168) (lf 84643) (lf 84643)) (node (lf 11126791401141292) (lf 7895482965728332) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 115297) (lf 16790411339818) (lf 115297) (lf 115297))) (node (node (lf 27022140041) (lf 211265) (lf 27022140041) (lf 27022140041)) (node (lf 31319216805) (lf 6556820569615384) (lf 31319216805) (lf 31319216805)) (node (lf 28104298181) (lf 14526159816742) (lf 28104298181) (lf 28104298181)) (node (lf 64868007) (lf 8177090014781476) (lf 64868007) (lf 64868007))) (node (node (lf 10884489737) (lf 201607) (lf 10884489737) (lf 10884489737)) (node (lf 14914706983) (lf 15415736556584) (lf 14914706983) (lf 14914706983)) (node (lf 14321487285390) (lf 11703821554696) (lf 14321487285390) (lf 14321487285390)) (node (lf 56937) (lf 16378886649904) (lf 56937) (lf 56937))) (node (node (lf 78361) (lf 30115938350) (lf 78361) (lf 78361)) (node (lf 33200369331) (lf 33855406126) (lf 33200369331) (lf 33200369331)) (node (lf 111255) (lf 7329638468569102) (lf 111255) (lf 111255)) (lf 6777679273082794040))) (node (node (node (lf 9703941) (lf 199957) (lf 9703941) (lf 9703941)) (node (lf 85543) (lf 8878988071037968) (lf 85543) (lf 85543)) (node (lf 50165431) (lf 14522125405192) (lf 50165431) (lf 50165431)) (node (lf 118501) (lf 27959271484) (lf 118501) (lf 118501))) (node (node (lf 40705675) (lf 216397) (lf 40705675) (lf 40705675)) (node (lf 5370334616419582986) (lf 7472851201331224) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177095005538440) (lf 14524551819312) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17073763371176) (lf 15965226039334) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 54862473) (lf 17336668030480) (lf 54862473) (lf 54862473)) (node (lf 8737020433) (lf 8739903070313512) (lf 8737020433) (lf 8737020433)) (node (lf 25469517) (lf 7329775102217224) (lf 25469517) (lf 25469517)) (node (lf 12955422593949744) (lf 8316592432643122) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 7612490269928584) (lf 26894700608) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8739122729) (lf 8739492632498230) (lf 8739122729) (lf 8739122729)) (node (lf 31765017) (lf 7331012858114062) (lf 31765017) (lf 31765017)) (lf 66451187))) (node (node (node (lf 3936775) (lf 202021) (lf 3936775) (lf 3936775)) (node (lf 6587436581) (lf 7895062595801104) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 14524542906382) (lf 101059) (lf 101059)) (node (lf 117349) (lf 11429460593700) (lf 117349) (lf 117349))) (node (node (lf 53828241) (lf 211297) (lf 53828241) (lf 53828241)) (node (lf 14645746219) (lf 15414394379294) (lf 14645746219) (lf 14645746219)) (node (lf 14654151237) (lf 28368205880) (lf 14654151237) (lf 14654151237)) (node (lf 65918635) (lf 8597104265027626) (lf 65918635) (lf 65918635))) (node (node (lf 11415071251) (lf 17343520503832) (lf 11415071251) (lf 11415071251)) (node (lf 10774259678340642) (lf 8738529217639468) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 15421268400328) (lf 7330599735944200) (lf 15421268400328) (lf 15421268400328)) (node (lf 33484564181) (lf 16245742149692) (lf 33484564181) (lf 33484564181))) (node (node (lf 82581) (lf 17344194476104) (lf 82581) (lf 82581)) (node (lf 24878338713) (lf 8880642975636538) (lf 24878338713) (lf 24878338713)) (node (lf 38427) (lf 11289874155540) (lf 38427) (lf 38427)) (lf 34022746348))) (node (node (node (lf 5509489161) (lf 220463) (lf 5509489161) (lf 5509489161)) (node (lf 7663276553) (lf 10878095211544) (lf 7663276553) (lf 7663276553)) (node (lf 20745735) (lf 28364587050) (lf 20745735) (lf 20745735)) (node (lf 62245573) (lf 8315628480913444) (lf 62245573) (lf 62245573))) (node (node (lf 21378702987) (lf 203117) (lf 21378702987) (lf 21378702987)) (node (lf 6589011495) (lf 8739489411272734) (lf 6589011495) (lf 6589011495)) (node (lf 8318658068976836) (lf 16795923703876) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34019318445) (lf 7331841249937450) (lf 34019318445) (lf 34019318445))) (node (node (lf 55913093) (lf 13425306530856) (lf 55913093) (lf 55913093)) (node (lf 64320165) (lf 8740315924047916) (lf 64320165) (lf 64320165)) (node (lf 32940337861) (lf 8177086256685064) (lf 32940337861) (lf 32940337861)) (node (lf 31780407) (lf 8389851421921360) (lf 31780407) (lf 31780407))) (node (node (lf 11016497343630) (lf 17350645315704) (lf 11016497343630) (lf 11016497343630)) (node (lf 25684698795) (lf 17070110579776) (lf 25684698795) (lf 25684698795)) (node (lf 32817757) (lf 16239850215460) (lf 32817757) (lf 32817757)) (lf 32830017)))) (node (node (node (node (lf 99973) (lf 211867) (lf 99973) (lf 99973)) (node (lf 84517) (lf 8737563386861584) (lf 84517) (lf 84517)) (node (lf 97855) (lf 8741144852742220) (lf 97855) (lf 97855)) (node (lf 30256771280) (lf 14317315465264) (lf 30256771280) (lf 30256771280))) (node (node (lf 7048438653193348) (lf 200005) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 24876765833) (lf 8738251655375896) (lf 24876765833) (lf 24876765833)) (node (lf 31325523593) (lf 14523476500522) (lf 31325523593) (lf 31325523593)) (node (lf 31773257) (lf 6204154091426854) (lf 31773257) (lf 31773257))) (node (node (lf 18702447682056) (lf 13421542128656) (lf 18702447682056) (lf 18702447682056)) (node (lf 90673) (lf 7049678807921704) (lf 90673) (lf 90673)) (node (lf 107089) (lf 15964429144072) (lf 107089) (lf 107089)) (node (lf 56881) (lf 8316592164207664) (lf 56881) (lf 56881))) (node (node (lf 9857679021583368) (lf 13425310200886) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 24878337687) (lf 17070110579758) (lf 24878337687) (lf 24878337687)) (node (lf 126663) (lf 8314938333350926) (lf 126663) (lf 126663)) (lf 33484559033))) (node (node (node (lf 18106885) (lf 211225) (lf 18106885) (lf 18106885)) (node (lf 5299825684777029154) (lf 8738525459543056) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740698681) (lf 14524541333512) (lf 8740698681) (lf 8740698681)) (node (lf 117411) (lf 14319194513470) (lf 117411) (lf 117411))) (node (node (lf 53302923) (lf 215375) (lf 53302923) (lf 53302923)) (node (lf 5372024291182003210) (lf 8739763483875352) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 104011) (lf 14527773057072) (lf 104011) (lf 104011)) (node (lf 17073762832552) (lf 7331840713066534) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 23798817417) (lf 12803740038168) (lf 23798817417) (lf 23798817417)) (node (lf 12866065) (lf 8881877510307880) (lf 12866065) (lf 12866065)) (node (lf 21271057) (lf 11700580406280) (lf 21271057) (lf 21271057)) (node (lf 64349875) (lf 7331430812122168) (lf 64349875) (lf 64349875))) (node (node (lf 8140299) (lf 27431573568) (lf 8140299) (lf 8140299)) (node (lf 16255315497) (lf 8881879389356086) (lf 16255315497) (lf 16255315497)) (node (lf 56994457) (lf 16236883769358) (lf 56994457) (lf 56994457)) (lf 128747))) (node (node (node (lf 37556871) (lf 197927) (lf 37556871) (lf 37556871)) (node (lf 7663276583) (lf 7895337473710096) (lf 7663276583) (lf 7663276583)) (node (lf 11428729413) (lf 16795909548046) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 6204153822991396) (lf 27576869) (lf 27576869))) (node (node (lf 105133) (lf 220075) (lf 105133) (lf 105133)) (node (lf 14645746213) (lf 12528167971870) (lf 14645746213) (lf 14645746213)) (node (lf 11688645606021706) (lf 16246164740152) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 28628557) (lf 7331016616210474) (lf 28628557) (lf 28628557))) (node (node (lf 18977855382532) (lf 21918941214) (lf 18977855382532) (lf 18977855382532)) (node (lf 48064147) (lf 14591636570156) (lf 48064147) (lf 48064147)) (node (lf 15421267873936) (lf 8597649457442824) (lf 15421267873936) (lf 15421267873936)) (node (lf 64349909) (lf 16386402865212) (lf 64349909) (lf 64349909))) (node (node (lf 81439) (lf 17069861826636) (lf 81439) (lf 81439)) (node (lf 65368745) (lf 14045636759616) (lf 65368745) (lf 65368745)) (node (lf 128733) (lf 7330051590738964) (lf 128733) (lf 128733)) (lf 34021169372))) (node (node (node (lf 4757210232804084740) (lf 202035) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 23800925861) (lf 11565289984024) (lf 23800925861) (lf 23800925861)) (node (lf 60661447) (lf 28374548560) (lf 60661447) (lf 60661447)) (node (lf 60132005) (lf 13078728570916) (lf 60132005) (lf 60132005))) (node (node (lf 27824824975) (lf 216433) (lf 27824824975) (lf 27824824975)) (node (lf 8468586023) (lf 8739901728136222) (lf 8468586023) (lf 8468586023)) (node (lf 6020121941324106766) (lf 16248990390376) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17349179185324) (lf 8317828309491754) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 8138259) (lf 23128211500) (lf 8138259) (lf 8138259)) (node (lf 32797451428) (lf 8883527314632748) (lf 32797451428) (lf 32797451428)) (node (lf 7755433910044820) (lf 8319473013542920) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400503) (lf 8390129521055848) (lf 65400503) (lf 65400503))) (node (node (lf 13078081645710) (lf 7891764060893200) (lf 13078081645710) (lf 13078081645710)) (node (lf 33738815147) (lf 17345794844736) (lf 33738815147) (lf 33738815147)) (node (lf 59095757) (lf 14315973287974) (lf 59095757) (lf 59095757)) (lf 62049))))) (node (node (node (node (node (lf 9733) (lf 199555) (lf 9733) (lf 9733)) (node (lf 59064985) (lf 7469963909544976) (lf 59064985) (lf 59064985)) (node (lf 17205419660442) (lf 7895344989902920) (lf 17205419660442) (lf 17205419660442)) (node (lf 113365) (lf 12667242704938) (lf 113365) (lf 113365))) (node (node (lf 27015844487) (lf 201017) (lf 27015844487) (lf 27015844487)) (node (lf 23800925833) (lf 11840167893016) (lf 23800925833) (lf 23800925833)) (node (lf 10890807817) (lf 28362962980) (lf 10890807817) (lf 10890807817)) (node (lf 62771943) (lf 16377276037156) (lf 62771943) (lf 62771943))) (node (node (lf 14177456430730) (lf 205173) (lf 14177456430730) (lf 14177456430730)) (node (lf 8468059687) (lf 8883525435584542) (lf 8468059687) (lf 8468059687)) (node (lf 32132931271) (lf 5780013451320328) (lf 32132931271) (lf 32132931271)) (node (lf 62772943) (lf 6697698719199280) (lf 62772943) (lf 62772943))) (node (node (lf 48050839) (lf 26221245486) (lf 48050839) (lf 48050839)) (node (lf 7664854567) (lf 17067426214958) (lf 7664854567) (lf 7664854567)) (node (lf 45591) (lf 12116139991054) (lf 45591) (lf 45591)) (lf 64868023))) (node (node (node (lf 75403) (lf 212235) (lf 75403) (lf 75403)) (node (lf 10280714512909316) (lf 14587878464528) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740695583) (lf 8881882610581582) (lf 8740695583) (lf 8740695583)) (node (lf 52837) (lf 13080633310258) (lf 52837) (lf 52837))) (node (node (lf 11279883) (lf 211273) (lf 11279883) (lf 11279883)) (node (lf 8175442375036068) (lf 13764315349016) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31325522569) (lf 14526160865322) (lf 31325522569) (lf 31325522569)) (node (lf 33481412265) (lf 8174891259944998) (lf 33481412265) (lf 33481412265))) (node (node (lf 21647138441) (lf 26210238480) (lf 21647138441) (lf 21647138441)) (node (lf 8737021481) (lf 15415736565800) (lf 8737021481) (lf 8737021481)) (node (lf 21274185) (lf 6907425195051016) (lf 21274185) (lf 21274185)) (node (lf 55889) (lf 8317829114798128) (lf 55889) (lf 55889))) (node (node (lf 29167530633) (lf 26221248570) (lf 29167530633) (lf 29167530633)) (node (lf 24608853655) (lf 17350626701358) (lf 24608853655) (lf 24608853655)) (node (lf 25473621) (lf 6697144399978510) (lf 25473621) (lf 25473621)) (lf 17144231342264))) (node (node (node (lf 76421) (lf 213279) (lf 76421) (lf 76421)) (node (lf 31052354215) (lf 14587878473744) (lf 31052354215) (lf 31052354215)) (node (lf 17071665) (lf 15971274248200) (lf 17071665) (lf 17071665)) (node (lf 124651) (lf 16245755795536) (lf 124651) (lf 124651))) (node (node (lf 105099) (lf 217429) (lf 105099) (lf 105099)) (node (lf 16105366963338) (lf 8883524630278168) (lf 16105366963338) (lf 16105366963338)) (node (lf 61709003) (lf 14524552343602) (lf 61709003) (lf 61709003)) (node (lf 62773995) (lf 6486041923969066) (lf 62773995) (lf 62773995))) (node (node (lf 13380115) (lf 14044985595928) (lf 13380115) (lf 13380115)) (node (lf 46487720) (lf 17065547160620) (lf 46487720) (lf 46487720)) (node (lf 30253883081) (lf 6486037360566280) (lf 30253883081) (lf 30253883081)) (node (lf 16808995413) (lf 14319173532732) (lf 16808995413) (lf 16808995413))) (node (node (lf 95899) (lf 30115938368) (lf 95899) (lf 95899)) (node (lf 16255308313) (lf 14593515618362) (lf 16255308313) (lf 16255308313)) (node (lf 56988313) (lf 8177087061991438) (lf 56988313) (lf 56988313)) (lf 32828013))) (node (node (node (lf 43851399) (lf 208167) (lf 43851399) (lf 43851399)) (node (lf 14103629321) (lf 8880637338491920) (lf 14103629321) (lf 14103629321)) (node (lf 7473132551373956) (lf 14523739169812) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 7330053738222628) (lf 30722597) (lf 30722597))) (node (node (lf 6316368399) (lf 199017) (lf 6316368399) (lf 6316368399)) (node (lf 31855040165) (lf 13765120655390) (lf 31855040165) (lf 31855040165)) (node (lf 31864494789) (lf 31193878588) (lf 31864494789) (lf 31864494789)) (node (lf 6561611424266754092) (lf 15965762910250) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 55913107) (lf 15419376713758) (lf 55913107) (lf 55913107)) (node (lf 48588453) (lf 8739491290320940) (lf 48588453) (lf 48588453)) (node (lf 108179) (lf 6909211901459464) (lf 108179) (lf 108179)) (node (lf 65399525) (lf 8177093504442430) (lf 65399525) (lf 65399525))) (node (node (lf 5155429569463331854) (lf 17345008171086) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471737907) (lf 14183613110336) (lf 8471737907) (lf 8471737907)) (node (lf 128715) (lf 16237689075732) (lf 128715) (lf 128715)) (lf 65662190)))) (node (node (node (node (lf 9739) (lf 203659) (lf 9739) (lf 9739)) (node (lf 20003) (lf 11564216242192) (lf 20003) (lf 20003)) (node (lf 16793237037) (lf 8741144315871304) (lf 16793237037) (lf 16793237037)) (node (lf 49759) (lf 14316510158890) (lf 49759) (lf 49759))) (node (node (lf 20573393541) (lf 205117) (lf 20573393541) (lf 20573393541)) (node (lf 31317118601) (lf 20417895448) (lf 31317118601) (lf 31317118601)) (node (lf 5911824443228325896) (lf 14523475451942) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64872167) (lf 7331840444631076) (lf 64872167) (lf 64872167))) (node (node (lf 6581132809) (lf 214393) (lf 6581132809) (lf 6581132809)) (node (lf 14914706987) (lf 8737566608087080) (lf 14914706987) (lf 14914706987)) (node (lf 32132404879) (lf 8172550771186696) (lf 32132404879) (lf 32132404879)) (node (lf 56941) (lf 14317294483504) (lf 56941) (lf 56941))) (node (node (lf 48053911) (lf 27431573550) (lf 48053911) (lf 48053911)) (node (lf 25684176563) (lf 28476211246) (lf 25684176563) (lf 25684176563)) (node (lf 111315) (lf 16239308625934) (lf 111315) (lf 111315)) (lf 31779385))) (node (node (node (lf 6836920372497540) (lf 216337) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 45435525) (lf 12526288923664) (lf 45435525) (lf 45435525)) (node (lf 8471207455) (lf 8883532683341908) (lf 8471207455) (lf 8471207455)) (node (lf 58983) (lf 16242534570040) (lf 58983) (lf 58983))) (node (node (lf 79499) (lf 221513) (lf 79499) (lf 79499)) (node (lf 8175442375035016) (lf 15413589082136) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31329718921) (lf 16383600024618) (lf 31329718921) (lf 31329718921)) (node (lf 31332864681) (lf 8316178505166886) (lf 31332864681) (lf 31332864681))) (node (node (lf 28097979023) (lf 17061789074960) (lf 28097979023) (lf 28097979023)) (node (lf 17064495) (lf 8739490753450024) (lf 17064495) (lf 17064495)) (node (lf 21274129) (lf 6203875186985992) (lf 21274129) (lf 21274129)) (node (lf 53809) (lf 8390122004863024) (lf 53809) (lf 53809))) (node (node (lf 7610840062175368) (lf 17067437518906) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8668024526163094) (lf 15417615614006) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473561) (lf 8597100506931214) (lf 25473561) (lf 25473561)) (lf 128635))) (node (node (node (lf 51718789) (lf 220447) (lf 51718789) (lf 51718789)) (node (lf 8104935117636742) (lf 7191375148781584) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17068593) (lf 14522663851022) (lf 17068593) (lf 17068593)) (node (lf 124579) (lf 16799269709932) (lf 124579) (lf 124579))) (node (node (lf 53813893) (lf 212315) (lf 53813893) (lf 53813893)) (node (lf 14642600491) (lf 12528165346334) (lf 14642600491) (lf 14642600491)) (node (lf 105037) (lf 15971285258290) (lf 105037) (lf 105037)) (node (lf 65920747) (lf 7330466860392490) (lf 65920747) (lf 65920747))) (node (node (lf 47003283) (lf 17068642594840) (lf 47003283) (lf 47003283)) (node (lf 23801712784) (lf 8878991829134380) (lf 23801712784) (lf 23801712784)) (node (lf 28105347729) (lf 8174887233413128) (lf 28105347729) (lf 28105347729)) (node (lf 13097123365570644) (lf 15969252575292) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 42284693) (lf 33874049088) (lf 42284693) (lf 42284693)) (node (lf 48590505) (lf 8739493169369146) (lf 48590505) (lf 48590505)) (node (lf 47643) (lf 8390117441460238) (lf 47643) (lf 47643)) (lf 34023009005))) (node (node (node (lf 6977933276680327) (lf 207147) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7661177353) (lf 8741136799678480) (lf 7661177353) (lf 7661177353)) (node (lf 101959) (lf 15971277393940) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 12116655366180) (lf 61196997) (lf 61196997))) (node (node (lf 10611334663) (lf 209257) (lf 10611334663) (lf 10611334663)) (node (lf 62218925) (lf 15414394388510) (lf 62218925) (lf 62218925)) (node (lf 58038981) (lf 14527776727102) (lf 58038981) (lf 58038981)) (node (lf 34019330765) (lf 7331428933073962) (lf 34019330765) (lf 34019330765))) (node (node (lf 55915157) (lf 17343522076702) (lf 55915157) (lf 55915157)) (node (lf 64317093) (lf 8880503657633836) (lf 64317093) (lf 64317093)) (node (lf 6128983214411523140) (lf 8176261622958088) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66448085) (lf 8388200543854660) (lf 66448085) (lf 66448085))) (node (node (lf 25677872783) (lf 17072546181216) (lf 25677872783) (lf 25677872783)) (node (lf 16524801579) (lf 17344721098816) (lf 16524801579) (lf 16524801579)) (node (lf 113245) (lf 12116681580580) (lf 113245) (lf 113245)) (lf 33619041470)))) (node (node (node (node (lf 71301) (lf 209815) (lf 71301) (lf 71301)) (node (lf 85667) (lf 8878025998356496) (lf 85667) (lf 85667)) (node (lf 21732014455354) (lf 8739907902151756) (lf 21732014455354) (lf 21732014455354)) (node (lf 12391577405141072) (lf 12255731147824) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27022144137) (lf 219457) (lf 27022144137) (lf 27022144137)) (node (lf 24874666633) (lf 12527362665496) (lf 24874666633) (lf 24874666633)) (node (lf 31325523653) (lf 15971282112550) (lf 31325523653) (lf 31325523653)) (node (lf 60657319) (lf 8317827504185380) (lf 60657319) (lf 60657319))) (node (node (lf 18702439554056) (lf 213919) (lf 18702439554056) (lf 18702439554056)) (node (lf 14910508559) (lf 12529510149160) (lf 14910508559) (lf 14910508559)) (node (lf 16383207117966) (lf 12253577372680) (lf 16383207117966) (lf 16383207117966)) (node (lf 29151825) (lf 16791205083184) (lf 29151825) (lf 29151825))) (node (node (lf 7656974857) (lf 33337176110) (lf 7656974857) (lf 7656974857)) (node (lf 25684176551) (lf 17069305270318) (lf 25684176551) (lf 25684176551)) (node (lf 108231) (lf 11426507803662) (lf 108231) (lf 108231)) (lf 33485089513))) (node (node (node (lf 18092549) (lf 202005) (lf 18092549) (lf 18092549)) (node (lf 7394316839) (lf 12801166832656) (lf 7394316839) (lf 7394316839)) (node (lf 50165407) (lf 14522662278152) (lf 50165407) (lf 50165407)) (node (lf 120549) (lf 31180509244) (lf 120549) (lf 120549))) (node (node (lf 44899979) (lf 221517) (lf 44899979) (lf 44899979)) (node (lf 5372024291182269986) (lf 7895063669542936) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8177644761352328) (lf 28366108720) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16042568028328) (lf 16240104994854) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 46482065) (lf 17343518406672) (lf 46482065) (lf 46482065)) (node (lf 17064493) (lf 8740315387177000) (lf 17064493) (lf 17064493)) (node (lf 21273105) (lf 8174200038640648) (lf 21273105) (lf 21273105)) (node (lf 124531) (lf 8176267260102706) (lf 124531) (lf 124531))) (node (node (lf 7612490269927560) (lf 27400372259) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 8739122713) (lf 8880230121902134) (lf 8739122713) (lf 8739122713)) (node (lf 59093717) (lf 13488094214158) (lf 59093717) (lf 59093717)) (lf 66451179))) (node (node (node (lf 10228231) (lf 204069) (lf 10228231) (lf 10228231)) (node (lf 7661178405) (lf 8739487532224528) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 28357195790) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 7329778860313636) (lf 28627557) (lf 28627557))) (node (node (lf 88709) (lf 213345) (lf 88709) (lf 88709)) (node (lf 8200149541) (lf 17063668112414) (lf 8200149541) (lf 8200149541)) (node (lf 5984586550283113540) (lf 14526164535352) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 61707947) (lf 7330604299346986) (lf 61707947) (lf 61707947))) (node (node (lf 11415071237) (lf 26213899294) (lf 11415071237) (lf 11415071237)) (node (lf 10774259140674578) (lf 13766999703596) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 14390073069712) (lf 12662653087752) (lf 14390073069712) (lf 14390073069712)) (node (lf 65399539) (lf 16383181627452) (lf 65399539) (lf 65399539))) (node (node (lf 113313) (lf 17344202864712) (lf 113313) (lf 113313)) (node (lf 33468804777) (lf 8741142436823098) (lf 33468804777) (lf 33468804777)) (node (lf 6237280849675981850) (lf 7329639273875476) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34022746332))) (node (node (node (lf 9804456457) (lf 201009) (lf 9804456457) (lf 9804456457)) (node (lf 14107828777) (lf 8736602387921944) (lf 14107828777) (lf 14107828777)) (node (lf 54366919) (lf 28366159920) (lf 54366919) (lf 54366919)) (node (lf 62245541) (lf 12666411184164) (lf 62245541) (lf 62245541))) (node (node (lf 27821153931) (lf 209261) (lf 27821153931) (lf 27821153931)) (node (lf 8468586027) (lf 8880226900676638) (lf 8468586027) (lf 8468586027)) (node (lf 106063) (lf 16246171031632) (lf 106063) (lf 106063)) (node (lf 17349179197644) (lf 8176266186360874) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 77335) (lf 22591340584) (lf 77335) (lf 77335)) (node (lf 64320149) (lf 8881053413451820) (lf 64320149) (lf 64320149)) (node (lf 32941386437) (lf 8317823746088968) (lf 32941386437) (lf 32941386437)) (node (lf 65400563) (lf 8600957656027216) (lf 65400563) (lf 65400563))) (node (node (lf 13078217176214) (lf 10464704606224) (lf 13078217176214) (lf 13078217176214)) (node (lf 25684698779) (lf 17344989535296) (lf 25684698779) (lf 25684698779)) (node (lf 24422989) (lf 11704633152550) (lf 24422989) (lf 24422989)) (lf 64097)))) (node (node (node (node (lf 71303) (lf 198921) (lf 71303) (lf 71303)) (node (lf 10276865685341188) (lf 8878300876265488) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740697655) (lf 8881882342146124) (lf 8740697655) (lf 8740697655)) (node (lf 15491466895520) (lf 15966582919216) (lf 15491466895520) (lf 15491466895520))) (node (node (lf 7048439726935172) (lf 202053) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31321318057) (lf 8878989144779800) (lf 31321318057) (lf 31321318057)) (node (lf 29180138181) (lf 14523744937002) (lf 29180138181) (lf 29180138181)) (node (lf 31773225) (lf 11704606938150) (lf 31773225) (lf 31773225))) (node (node (lf 38084233) (lf 26210229264) (lf 38084233) (lf 38084233)) (node (lf 6589012521) (lf 8879266170172456) (lf 6589012521) (lf 6589012521)) (node (lf 10892384841) (lf 5851894024521736) (lf 10892384841) (lf 10892384841)) (node (lf 29139505) (lf 7331842055243824) (lf 29139505) (lf 29139505))) (node (node (lf 24872563351) (lf 26220199990) (lf 24872563351) (lf 24872563351)) (node (lf 33200369319) (lf 17344989535278) (lf 33200369319) (lf 33200369319)) (node (lf 102039) (lf 6204150870201358) (lf 102039) (lf 102039)) (lf 33484550841))) (node (node (node (lf 70277) (lf 214297) (lf 70277) (lf 70277)) (node (lf 5299825134215644166) (lf 8879262948946960) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740698673) (lf 28355622920) (lf 8740698673) (lf 8740698673)) (node (lf 120551) (lf 14319999819844) (lf 120551) (lf 120551))) (node (node (lf 74379) (lf 216399) (lf 74379) (lf 74379)) (node (lf 12804953031818) (lf 8739900922829848) (lf 12804953031818) (lf 12804953031818)) (node (lf 20748875) (lf 15971284734000) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 8177090283216934) (lf 120427) (lf 120427))) (node (node (lf 28093784713) (lf 13425302336536) (lf 28093784713) (lf 28093784713)) (node (lf 17064465) (lf 8883526777761832) (lf 17064465) (lf 17064465)) (node (lf 25469457) (lf 6907837511914504) (lf 25469457) (lf 25469457)) (node (lf 65922739) (lf 8175855748545592) (lf 65922739) (lf 65922739))) (node (node (lf 15482395) (lf 27691621440) (lf 15482395) (lf 15482395)) (node (lf 16255315481) (lf 8883528656810038) (lf 16255315481) (lf 16255315481)) (node (lf 59093705) (lf 16374323247118) (lf 59093705) (lf 59093705)) (lf 128699))) (node (node (node (lf 39654023) (lf 200999) (lf 39654023) (lf 39654023)) (node (lf 6587436553) (lf 8739762410133520) (lf 6587436553) (lf 6587436553)) (node (lf 5840188786643076100) (lf 28361959444) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30726757) (lf 6485628801799204) (lf 30726757) (lf 30726757))) (node (node (lf 14041896522884) (lf 221537) (lf 14041896522884) (lf 14041896522884)) (node (lf 23801976485) (lf 8738252460682270) (lf 23801976485) (lf 23801976485)) (node (lf 11688645606021700) (lf 16383603694648) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32823885) (lf 8316179042037802) (lf 32823885) (lf 32823885))) (node (node (lf 18977856170500) (lf 26213908510) (lf 18977856170500) (lf 18977856170500)) (node (lf 63794867) (lf 15416273436716) (lf 63794867) (lf 63794867)) (node (lf 43603) (lf 13487288907784) (lf 43603) (lf 43603)) (node (lf 34022484709) (lf 16386939738172) (lf 34022484709) (lf 34022484709))) (node (node (lf 10069194215795726) (lf 17344731347020) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 65368729) (lf 14183076237376) (lf 65368729) (lf 65368729)) (node (lf 113307) (lf 8315214016566292) (lf 113307) (lf 113307)) (lf 65924847))) (node (node (node (lf 4758337232222555140) (lf 205107) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 24874667685) (lf 7470652178059288) (lf 24874667685) (lf 24874667685)) (node (lf 54365831) (lf 31730778220) (lf 54365831) (lf 54365831)) (node (lf 118375) (lf 13491047004196) (lf 118375) (lf 118375))) (node (node (lf 27824823943) (lf 218023) (lf 27824823943) (lf 27824823943)) (node (lf 6589009423) (lf 8880639217540126) (lf 6589009423) (lf 6589009423)) (node (lf 6020685853485732878) (lf 16798746208360) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8882779749193900) (lf 8319477576945706) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14433815) (lf 23103045676) (lf 14433815) (lf 14433815)) (node (lf 32797451412) (lf 12806265531438) (lf 32797451412) (lf 32797451412)) (node (lf 8600134121530516) (lf 8390116636153864) (lf 8600134121530516) (lf 8600134121530516)) (lf 126707)) (node (node (lf 42286745) (lf 8736188997316624) (lf 42286745) (lf 42286745)) (node (lf 33737762475) (lf 17072526508096) (lf 33737762475) (lf 33737762475)) (node (lf 66437853) (lf 16377557605414) (lf 66437853) (lf 66437853)) (lf 62017))))) (node (node (node (node (node (lf 5639) (lf 199939) (lf 5639) (lf 5639)) (node (lf 59064977) (lf 8736601314180112) (lf 59064977) (lf 59064977)) (node (lf 17205014647962) (lf 8739769926326344) (lf 17205014647962) (lf 17205014647962)) (node (lf 66435789) (lf 22858987562) (lf 66435789) (lf 66435789))) (node (node (lf 22722974343) (lf 205113) (lf 22722974343) (lf 22722974343)) (node (lf 31319216807) (lf 7048714587756568) (lf 31319216807) (lf 31319216807)) (node (lf 14112033289) (lf 14315684667428) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 16789594470436) (lf 64869095) (lf 64869095))) (node (node (lf 14177456430726) (lf 207221) (lf 14177456430726) (lf 14177456430726)) (node (lf 6319525391) (lf 11842310658088) (lf 6319525391) (lf 6319525391)) (node (lf 28105870991) (lf 5850382196022280) (lf 28105870991) (lf 28105870991)) (node (lf 62770895) (lf 7331017421516848) (lf 62770895) (lf 62770895))) (node (node (lf 41758355) (lf 42762286) (lf 41758355) (lf 41758355)) (node (lf 8470687271) (lf 26862452782) (lf 8470687271) (lf 8470687271)) (node (lf 42567) (lf 12253578945550) (lf 42567) (lf 42567)) (lf 127609))) (node (node (node (lf 83595) (lf 197903) (lf 83595) (lf 83595)) (node (lf 45437605) (lf 15412515331088) (lf 45437605) (lf 45437605)) (node (lf 8740691487) (lf 8883531878035534) (lf 8740691487) (lf 8740691487)) (node (lf 54885) (lf 24738035768) (lf 54885) (lf 54885))) (node (node (lf 19682827) (lf 213321) (lf 19682827) (lf 19682827)) (node (lf 8174891678910600) (lf 14039194304536) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31329723081) (lf 14527771484202) (lf 31329723081) (lf 31329723081)) (node (lf 31333388969) (lf 8315628749348902) (lf 31333388969) (lf 31333388969))) (node (node (lf 23794622089) (lf 14590444349456) (lf 23794622089) (lf 23794622089)) (node (lf 6589010449) (lf 17065010298920) (lf 6589010449) (lf 6589010449)) (node (lf 10892382737) (lf 7329637663262728) (lf 10892382737) (lf 10892382737)) (node (lf 55857) (lf 8388197859500080) (lf 55857) (lf 55857))) (node (node (lf 29173826201) (lf 13770116599866) (lf 29173826201) (lf 29173826201)) (node (lf 25683644055) (lf 12806267106358) (lf 25683644055) (lf 25683644055)) (node (lf 23374409) (lf 6908250634084366) (lf 23374409) (lf 23374409)) (lf 8777846451450040))) (node (node (node (lf 84613) (lf 215327) (lf 84613) (lf 84613)) (node (lf 12529537205382) (lf 15412515340304) (lf 12529537205382) (lf 12529537205382)) (node (lf 8740172337) (lf 16246152157192) (lf 8740172337) (lf 8740172337)) (node (lf 120515) (lf 16795511613520) (lf 120515) (lf 120515))) (node (node (lf 53828235) (lf 210263) (lf 53828235) (lf 53828235)) (node (lf 88621) (lf 11840973199390) (lf 88621) (lf 88621)) (node (lf 61710027) (lf 28366633010) (lf 61710027) (lf 61710027)) (node (lf 65919723) (lf 12117460672554) (lf 65919723) (lf 65919723))) (node (node (lf 39660179) (lf 14594741413912) (lf 39660179) (lf 39660179)) (node (lf 23801712784) (lf 17340426116140) (lf 23801712784) (lf 23801712784)) (node (lf 28105872017) (lf 12112897269768) (lf 28105872017) (lf 28105872017)) (node (lf 16271067733) (lf 16243326221372) (lf 16271067733) (lf 16271067733))) (node (node (lf 41760403) (lf 33328787520) (lf 41760403) (lf 41760403)) (node (lf 10981929802813464) (lf 15418152484922) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 65385113) (lf 8317824551395342) (lf 65385113) (lf 65385113)) (lf 32827965))) (node (node (node (lf 52240007) (lf 197931) (lf 52240007) (lf 52240007)) (node (lf 7663276581) (lf 7895887229528080) (lf 7663276581) (lf 7663276581)) (node (lf 8036082504795268) (lf 14524544479252) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 8174478674646052) (lf 26511909) (lf 26511909))) (node (node (lf 10611335695) (lf 201065) (lf 10611335695) (lf 10611335695)) (node (lf 62216875) (lf 14039999610910) (lf 62216875) (lf 62216875)) (node (lf 54893253) (lf 31730751548) (lf 54893253) (lf 54893253)) (node (lf 34019333837) (lf 16240641865770) (lf 34019333837) (lf 34019333837))) (node (node (lf 40184453) (lf 17064349200414) (lf 40184453) (lf 40184453)) (node (lf 48588437) (lf 8880228779724844) (lf 48588437) (lf 48588437)) (node (lf 109141) (lf 7331424369671176) (lf 109141) (lf 109141)) (node (lf 65399509) (lf 8317830993846334) (lf 65399509) (lf 65399509))) (node (node (lf 21650814607) (lf 17070927179860) (lf 21650814607) (lf 21650814607)) (node (lf 8471737899) (lf 14595931543616) (lf 8471737899) (lf 8471737899)) (node (lf 104091) (lf 7331425980283924) (lf 104091) (lf 104091)) (lf 65662142)))) (node (node (node (node (lf 34315) (lf 205711) (lf 34315) (lf 34315)) (node (lf 22051) (lf 7189176125509648) (lf 22051) (lf 22051)) (node (lf 16794286637) (lf 8881881805275208) (lf 16794286637) (lf 16794286637)) (node (lf 48719) (lf 15965777612842) (lf 48719) (lf 48719))) (node (node (lf 22720877189) (lf 197951) (lf 22720877189) (lf 22720877189)) (node (lf 24876765861) (lf 17062862806040) (lf 24876765861) (lf 24876765861)) (node (lf 5912387943877872648) (lf 14524549197862) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770887) (lf 8176265381054500) (lf 62770887) (lf 62770887))) (node (node (lf 10876100105) (lf 215971) (lf 10876100105) (lf 10876100105)) (node (lf 14910510607) (lf 8878304097490984) (lf 14910510607) (lf 14910510607)) (node (lf 32132402831) (lf 8313288260590600) (lf 32132402831) (lf 32132402831)) (node (lf 29153873) (lf 15966568216624) (lf 29153873) (lf 29153873))) (node (node (lf 48049799) (lf 28505319470) (lf 48049799) (lf 48049799)) (node (lf 24878343847) (lf 30089969710) (lf 24878343847) (lf 24878343847)) (node (lf 111303) (lf 16376747580430) (lf 111303) (lf 111303)) (lf 16271069753))) (node (node (node (lf 68101) (lf 220433) (lf 68101) (lf 68101)) (node (lf 60119717) (lf 7471613176998928) (lf 60119717) (lf 60119717)) (node (lf 8470158879) (lf 8883534293954656) (lf 8470158879) (lf 8470158879)) (node (lf 58987) (lf 25543343164) (lf 58987) (lf 58987))) (node (node (lf 87691) (lf 211277) (lf 87691) (lf 87691)) (node (lf 87595) (lf 17062862815256) (lf 87595) (lf 87595)) (node (lf 8177645701663940) (lf 16795916888106) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481396905) (lf 13078997006374) (lf 33481396905) (lf 33481396905))) (node (node (lf 42279561) (lf 17068640497680) (lf 42279561) (lf 42279561)) (node (lf 12869137) (lf 8880228242853928) (lf 12869137) (lf 12869137)) (node (lf 21273161) (lf 11425702497288) (lf 21273161) (lf 21273161)) (node (lf 27566641) (lf 8601228238968880) (lf 27566641) (lf 27566641))) (node (node (lf 7612490269928596) (lf 17068651507770) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 8668436843023510) (lf 17066889347126) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765065) (lf 6697281838933006) (lf 31765065) (lf 31765065)) (lf 32831035))) (node (node (node (lf 51726981) (lf 198949) (lf 51726981) (lf 51726981)) (node (lf 15829951136902) (lf 7261743893483536) (lf 15829951136902) (lf 15829951136902)) (node (lf 11263474171670576) (lf 14523469160462) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 100003) (lf 5992772710976548) (lf 100003) (lf 100003))) (node (node (lf 88721) (lf 221531) (lf 88721) (lf 88721)) (node (lf 8199099941) (lf 12803044301854) (lf 8199099941) (lf 8199099941)) (node (lf 14649955909) (lf 16246163167282) (lf 14649955909) (lf 14649955909)) (node (lf 62772939) (lf 8174891796815914) (lf 62772939) (lf 62772939))) (node (node (lf 7400970914441363) (lf 17339225536536) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 91699) (lf 12804924929068) (lf 91699) (lf 91699)) (node (lf 30253882001) (lf 8315624722817032) (lf 30253882001) (lf 30253882001)) (node (lf 13097123769010260) (lf 16244131530812) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 82587) (lf 17069316567112) (lf 82587) (lf 82587)) (node (lf 48590489) (lf 8739768047278138) (lf 48590489) (lf 48590489)) (node (lf 42571) (lf 11703824700436) (lf 42571) (lf 42571)) (lf 34021432029))) (node (node (node (lf 70153) (lf 208171) (lf 70153) (lf 70153)) (node (lf 14107824677) (lf 8881874289082384) (lf 14107824677) (lf 14107824677)) (node (lf 20746823) (lf 16246155302932) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 7330466055086116) (lf 61196965) (lf 61196965))) (node (node (lf 10615537167) (lf 199021) (lf 10615537167) (lf 10615537167)) (node (lf 62216869) (lf 17063668121630) (lf 62216869) (lf 62216869)) (node (lf 62233285) (lf 15971289976900) (lf 62233285) (lf 62233285)) (node (lf 34019330733) (lf 8175853869497386) (lf 34019330733) (lf 34019330733))) (node (node (lf 76421) (lf 26216520744) (lf 76421) (lf 76421)) (node (lf 64317077) (lf 8739903607184428) (lf 64317077) (lf 64317077)) (node (lf 6128138514200037396) (lf 8316999112361992) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883537143515348) (lf 8319481066606660) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 25677346447) (lf 17347415701600) (lf 25677346447) (lf 25677346447)) (node (lf 8471209515) (lf 14596199980096) (lf 8471209515) (lf 8471209515)) (node (lf 25475669) (lf 22053681188) (lf 25475669) (lf 25475669)) (lf 64121)))) (node (node (node (node (lf 75397) (lf 213919) (lf 75397) (lf 75397)) (node (lf 87715) (lf 11839094151184) (lf 87715) (lf 87715)) (node (lf 21732013667372) (lf 8740320219015244) (lf 21732013667372) (lf 21732013667372)) (node (lf 30257029793) (lf 23664293936) (lf 30257029793) (lf 30257029793))) (node (node (lf 5921439234722948) (lf 222127) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31321313957) (lf 7049401782529048) (lf 31321313957) (lf 31321313957)) (node (lf 31327621831) (lf 16246160021542) (lf 31327621831) (lf 31327621831)) (node (lf 8671741968485542) (lf 8599302482993188) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 18702447682062) (lf 211867) (lf 18702447682062) (lf 18702447682062)) (node (lf 14914706959) (lf 8738253802859560) (lf 14914706959) (lf 14914706959)) (node (lf 16383207115918) (lf 21510518792) (lf 16383207115918) (lf 16383207115918)) (node (lf 29151793) (lf 7331429738380336) (lf 29151793) (lf 29151793))) (node (node (lf 9857674860046344) (lf 33865660462) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25684176535) (lf 17069842143278) (lf 25684176535) (lf 25684176535)) (node (lf 126675) (lf 6696457205206030) (lf 126675) (lf 126675)) (lf 33485083321))) (node (node (node (lf 9710085) (lf 205077) (lf 9710085) (lf 9710085)) (node (lf 13838868007) (lf 7190413076100112) (lf 13838868007) (lf 13838868007)) (node (lf 50163359) (lf 14523467587592) (lf 50163359) (lf 50163359)) (node (lf 124645) (lf 31717382204) (lf 124645) (lf 124645))) (node (node (lf 53288587) (lf 210255) (lf 53288587) (lf 53288587)) (node (lf 5372023466279846922) (lf 8739488605966360) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177645701663880) (lf 14526162438192) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8741766846058664) (lf 16377544472614) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 54870673) (lf 13421544225816) (lf 54870673) (lf 54870673)) (node (lf 12868113) (lf 8881052876580904) (lf 12868113) (lf 12868113)) (node (lf 25469513) (lf 8314937528044552) (lf 25469513) (lf 25469513)) (node (lf 30729779) (lf 14318368225336) (lf 30729779) (lf 30729779))) (node (node (lf 79387) (lf 27423184960) (lf 79387) (lf 79387)) (node (lf 16257413687) (lf 8739767510407222) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 14312731080718) (lf 56994505) (lf 56994505)) (lf 66451131))) (node (node (node (lf 10231303) (lf 207141) (lf 10231303) (lf 10231303)) (node (lf 5513169417) (lf 7262018771392528) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 15971275821070) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 8174203796737060) (lf 30724709) (lf 30724709))) (node (node (lf 105093) (lf 215393) (lf 105093) (lf 105093)) (node (lf 14642600485) (lf 17338547067934) (lf 14642600485) (lf 14642600485)) (node (lf 11687544482993220) (lf 14527775154232) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 8812479994762410) (lf 8315766725174314) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 18969802318852) (lf 12803741611038) (lf 18969802318852) (lf 18969802318852)) (node (lf 10774259677545490) (lf 14041878659116) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15421268400272) (lf 7331012052807688) (lf 15421268400272) (lf 15421268400272)) (node (lf 34021435093) (lf 16795500060732) (lf 34021435093) (lf 34021435093))) (node (node (lf 113301) (lf 15420594372684) (lf 113301) (lf 113301)) (node (lf 33468804761) (lf 8881879926227002) (lf 33468804761) (lf 33468804761)) (node (lf 113363) (lf 6204151675507732) (lf 113363) (lf 113363)) (lf 34022742236))) (node (node (node (lf 9808650761) (lf 197939) (lf 9808650761) (lf 9808650761)) (node (lf 14105727497) (lf 6415121007530008) (lf 14105727497) (lf 14105727497)) (node (lf 60658375) (lf 55394364) (lf 60658375) (lf 60658375)) (node (lf 64342725) (lf 7331015810904100) (lf 64342725) (lf 64342725))) (node (node (lf 21378702983) (lf 205711) (lf 21378702983) (lf 21378702983)) (node (lf 6589011471) (lf 8739764289181726) (lf 6589011471) (lf 6589011471)) (node (lf 14919441935) (lf 16383609986128) (lf 14919441935) (lf 14919441935)) (node (lf 17349179197612) (lf 8317003675764778) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 8139287) (lf 17343524698152) (lf 8139287) (lf 8139287)) (node (lf 64309909) (lf 8741140557774892) (lf 64309909) (lf 64309909)) (node (lf 32939281045) (lf 8388192490790920) (lf 32939281045) (lf 32939281045)) (node (lf 127735) (lf 8390126299830352) (lf 127735) (lf 127735))) (node (node (lf 13078217176206) (lf 7188076613873680) (lf 13078217176206) (lf 13078217176206)) (node (lf 33738815155) (lf 15421642156096) (lf 33738815155) (lf 33738815155)) (node (lf 32815693) (lf 12116950016038) (lf 32815693) (lf 32815693)) (lf 64065)))) (node (node (node (node (lf 75399) (lf 200969) (lf 75399) (lf 75399)) (node (lf 10280714513697314) (lf 19344153616) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8740697647) (lf 8883531609600076) (lf 8740697647) (lf 8740697647)) (node (lf 30256771232) (lf 16241460828208) (lf 30256771232) (lf 30256771232))) (node (node (lf 7048439728771718) (lf 204101) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31319216777) (lf 12802240574488) (lf 31319216777) (lf 31319216777)) (node (lf 31327621829) (lf 14524550246442) (lf 31327621829) (lf 31327621829)) (node (lf 27562537) (lf 12116923801638) (lf 27562537) (lf 27562537))) (node (node (lf 42279567) (lf 13425300239376) (lf 42279567) (lf 42279567)) (node (lf 8737021485) (lf 13766462832680) (lf 8737021485) (lf 8737021485)) (node (lf 13040393805) (lf 5992631513925640) (lf 13040393805) (lf 13040393805)) (node (lf 55913) (lf 8176266991667248) (lf 55913) (lf 55913))) (node (node (lf 24870465161) (lf 15419383005238) (lf 24870465161) (lf 24870465161)) (node (lf 25683650215) (lf 17070915889198) (lf 25683650215) (lf 25683650215)) (node (lf 126615) (lf 11701385712654) (lf 126615) (lf 126615)) (lf 33481405113))) (node (node (node (lf 39129733) (lf 217369) (lf 39129733) (lf 39129733)) (node (lf 5299825683971458054) (lf 13763241607184) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071677) (lf 14311926571016) (lf 17071677) (lf 17071677)) (node (lf 124647) (lf 15969267273796) (lf 124647) (lf 124647))) (node (node (lf 45425291) (lf 221519) (lf 45425291) (lf 45425291)) (node (lf 16105367230114) (lf 8740313239693336) (lf 16105367230114) (lf 16105367230114)) (node (lf 28088907) (lf 16246162642992) (lf 28088907) (lf 28088907)) (node (lf 28628523) (lf 8317827772620838) (lf 28628523) (lf 28628523))) (node (node (lf 28097979017) (lf 21917368344) (lf 28097979017) (lf 28097979017)) (node (lf 5478632320136138768) (lf 12804923350060) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 28105874121) (lf 7330049980126216) (lf 28105874121) (lf 28105874121)) (node (lf 8813030826419378) (lf 8316593237949496) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 81563) (lf 27700010048) (lf 81563) (lf 81563)) (node (lf 8739115545) (lf 13768878751802) (lf 8739115545) (lf 8739115545)) (node (lf 65389273) (lf 7331425174977550) (lf 65389273) (lf 65389273)) (lf 65922747))) (node (node (node (lf 43848327) (lf 202023) (lf 43848327) (lf 43848327)) (node (lf 14105727527) (lf 7473262444452880) (lf 14105727527) (lf 14105727527)) (node (lf 5840189336398889988) (lf 14522128550932) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625477) (lf 11704338502692) (lf 28625477) (lf 28625477))) (node (node (lf 73231) (lf 197987) (lf 73231) (lf 73231)) (node (lf 46488235) (lf 12803045880862) (lf 46488235) (lf 46488235)) (node (lf 54893259) (lf 16795920558136) (lf 54893259) (lf 54893259)) (node (lf 32823853) (lf 13079533877290) (lf 32823853) (lf 32823853))) (node (node (lf 40184467) (lf 13770109259806) (lf 40184467) (lf 40184467)) (node (lf 49112723) (lf 17065547169836) (lf 49112723) (lf 49112723)) (node (lf 109267) (lf 14311925774344) (lf 109267) (lf 109267)) (node (lf 34022484693) (lf 16799258171452) (lf 34022484693) (lf 34022484693))) (node (node (lf 10069198377858070) (lf 17070121873486) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33468797593) (lf 15420031537216) (lf 33468797593) (lf 33468797593)) (node (lf 108235) (lf 12114507882516) (lf 108235) (lf 108235)) (lf 65924799))) (node (node (node (lf 4758337233296296964) (lf 210231) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 22726658697) (lf 8737289582694424) (lf 22726658697) (lf 22726658697)) (node (lf 8106588688450694) (lf 32804520052) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29151847) (lf 14315683870756) (lf 29151847) (lf 29151847))) (node (node (lf 10877042234502) (lf 199029) (lf 10877042234502) (lf 10877042234502)) (node (lf 14911036967) (lf 8740314044999710) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853485730830) (lf 16386966215788) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17349177612460) (lf 8601227433662506) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 40185491) (lf 26217578540) (lf 40185491) (lf 40185491)) (node (lf 32795871380) (lf 24444431406) (lf 32795871380) (lf 32795871380)) (node (lf 8599858840176788) (lf 6202639041701902) (lf 8599858840176788) (lf 8599858840176788)) (lf 64874167)) (node (node (lf 42286737) (lf 8876926486720528) (lf 42286737) (lf 42286737)) (node (lf 13081846043802) (lf 17347405463616) (lf 13081846043802) (lf 13081846043802)) (node (lf 115421) (lf 16789874468902) (lf 115421) (lf 115421)) (lf 31769153))))) (node (node (node (node (node (lf 9735) (lf 201607) (lf 9735) (lf 9735)) (node (lf 15414813339792) (lf 11564211523600) (lf 15414813339792) (lf 15414813339792)) (node (lf 8740173357) (lf 7895482428857416) (lf 8740173357) (lf 8740173357)) (node (lf 113357) (lf 13079559568426) (lf 113357) (lf 113357))) (node (node (lf 27017941639) (lf 198973) (lf 27017941639) (lf 27017941639)) (node (lf 24874667657) (lf 8737564460603416) (lf 24874667657) (lf 24874667657)) (node (lf 14114132489) (lf 16246159497252) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 7331428127767588) (lf 61198023) (lf 61198023))) (node (node (lf 14177456166022) (lf 203659) (lf 14177456166022) (lf 14177456166022)) (node (lf 14910510631) (lf 6556135522326568) (lf 14910510631) (lf 14910510631)) (node (lf 32132931215) (lf 9776435043336) (lf 32132931215) (lf 32132931215)) (node (lf 32139496654) (lf 13080339183664) (lf 32139496654) (lf 32139496654))) (node (node (lf 48049811) (lf 51150894) (lf 48049811) (lf 48049811)) (node (lf 5588619561984091158) (lf 27400372270) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 36375) (lf 21512091662) (lf 36375) (lf 36375)) (lf 31780457))) (node (node (node (lf 99979) (lf 211217) (lf 99979) (lf 99979)) (node (lf 44386949) (lf 17061789064208) (lf 44386949) (lf 44386949)) (node (lf 8471211567) (lf 8741145926484052) (lf 8471211567) (lf 8471211567)) (node (lf 58981) (lf 13493755480120) (lf 58981) (lf 58981))) (node (node (lf 9364133860875275) (lf 214345) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 8175441434724488) (lf 14176633782296) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 29180138121) (lf 15971283161130) (lf 29180138121) (lf 29180138121)) (node (lf 33481411273) (lf 12666679619622) (lf 33481411273) (lf 33481411273))) (node (node (lf 23798817423) (lf 14594739316752) (lf 23798817423) (lf 23798817423)) (node (lf 12869161) (lf 17339889254440) (lf 12869161) (lf 12869161)) (node (lf 25469519) (lf 8174062599686152) (lf 25469519) (lf 25469519)) (node (lf 28615217) (lf 8319478382252080) (lf 28615217) (lf 28615217))) (node (node (lf 29173822089) (lf 14181219474490) (lf 29173822089) (lf 29173822089)) (node (lf 33201942183) (lf 7894105623393334) (lf 33201942183) (lf 33201942183)) (node (lf 31765077) (lf 7330463102296078) (lf 31765077) (lf 31765077)) (lf 17144228196536))) (node (node (node (lf 100997) (lf 217375) (lf 100997) (lf 100997)) (node (lf 15829951401634) (lf 17061789073424) (lf 15829951401634) (lf 15829951401634)) (node (lf 17070649) (lf 16795907975176) (lf 17070649) (lf 17070649)) (node (lf 120483) (lf 16248977021032) (lf 120483) (lf 120483))) (node (node (lf 74373) (lf 214359) (lf 74373) (lf 74373)) (node (lf 6588487205) (lf 8737565265909790) (lf 6588487205) (lf 6588487205)) (node (lf 54367883) (lf 14526162962482) (lf 54367883) (lf 54367883)) (node (lf 62248651) (lf 6697148158074922) (lf 62248651) (lf 62248651))) (node (node (lf 47000211) (lf 15419375140888) (lf 47000211) (lf 47000211)) (node (lf 46487696) (lf 12530047020076) (lf 46487696) (lf 46487696)) (node (lf 30253883025) (lf 6908249828777992) (lf 30253883025) (lf 30253883025)) (node (lf 13097123769017444) (lf 16380765699132) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 41760395) (lf 33337176128) (lf 41760395) (lf 41760395)) (node (lf 10985779033828392) (lf 17067426218042) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 8741146621743256) (lf 8319473818849294) (lf 8741146621743256) (lf 8741146621743256)) (lf 32823869))) (node (node (node (lf 43855495) (lf 199979) (lf 43855495) (lf 43855495)) (node (lf 6587435529) (lf 8740312165951504) (lf 6587435529) (lf 6587435529)) (node (lf 8036632260609156) (lf 28358768660) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 8315216164049956) (lf 62247653) (lf 62247653))) (node (node (lf 10615529999) (lf 204137) (lf 10615529999) (lf 10615529999)) (node (lf 46488229) (lf 14177439088670) (lf 46488229) (lf 46488229)) (node (lf 58041037) (lf 31999188028) (lf 58041037) (lf 58041037)) (node (lf 34019333805) (lf 16378081343530) (lf 34019333805) (lf 34019333805))) (node (node (lf 78485) (lf 17068644167710) (lf 78485) (lf 78485)) (node (lf 64320179) (lf 7895341231806508) (lf 64320179) (lf 64320179)) (node (lf 15727897109) (lf 8175849306094600) (lf 15727897109) (lf 15727897109)) (node (lf 34021427925) (lf 8177094309748804) (lf 34021427925) (lf 34021427925))) (node (node (lf 21650812559) (lf 17070935568468) (lf 21650812559) (lf 21650812559)) (node (lf 8202774059) (lf 15420568410176) (lf 8202774059) (lf 8202774059)) (node (lf 128667) (lf 7331838297147412) (lf 128667) (lf 128667)) (lf 65658046)))) (node (node (node (node (lf 4650039322884967428) (lf 206083) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 26147) (lf 7470651104317456) (lf 26147) (lf 26147)) (node (lf 21723960603692) (lf 8883531072729160) (lf 21723960603692) (lf 21723960603692)) (node (lf 48671) (lf 16240655521834) (lf 48671) (lf 48671))) (node (node (lf 27022135941) (lf 209815) (lf 27022135941) (lf 27022135941)) (node (lf 23800924809) (lf 17337741761560) (lf 23800924809) (lf 23800924809)) (node (lf 5912387943877871624) (lf 28363487270) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770855) (lf 8317002870458404) (lf 62770855) (lf 62770855))) (node (node (lf 10884489743) (lf 199555) (lf 10884489743) (lf 10884489743)) (node (lf 8468057615) (lf 22565379112) (lf 8468057615) (lf 8468057615)) (node (lf 16383207118022) (lf 7328538151626760) (lf 16383207118022) (lf 16383207118022)) (node (lf 29153841) (lf 16241447172144) (lf 29153841) (lf 29153841))) (node (node (lf 6414433838244998) (lf 30107549742) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24878343831) (lf 33317486638) (lf 24878343831) (lf 24878343831)) (node (lf 126681) (lf 11289068849166) (lf 126681) (lf 126681)) (lf 31773241))) (node (node (node (lf 5509637) (lf 198933) (lf 5509637) (lf 5509637)) (node (lf 8033879178167428) (lf 8738250581634064) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11193036841708590) (lf 14519709476872) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 6381115388755739682) (lf 26348652604) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 104075) (lf 212301) (lf 104075) (lf 104075)) (node (lf 7931189803) (lf 17337741770776) (lf 7931189803) (lf 7931189803)) (node (lf 7614145052117128) (lf 14523746509872) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17073763371208) (lf 14315952306214) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 46473865) (lf 17339223439376) (lf 46473865) (lf 46473865)) (node (lf 12868137) (lf 8739765631359016) (lf 12868137) (lf 12868137)) (node (lf 10891858449) (lf 6907562634005512) (lf 10891858449) (lf 10891858449)) (node (lf 41521) (lf 16241715607602) (lf 41521) (lf 41521))) (node (node (lf 7612489329617032) (lf 26886312000) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 94777) (lf 17341768302646) (lf 94777) (lf 94777)) (node (lf 23368217) (lf 6697694155796494) (lf 23368217) (lf 23368217)) (lf 129787))) (node (node (node (lf 69127) (lf 199973) (lf 69127) (lf 69127)) (node (lf 86569) (lf 7472850127589392) (lf 86569) (lf 86569)) (node (lf 35395) (lf 14523737596942) (lf 35395) (lf 35395)) (node (lf 8530729332999330) (lf 6203878945082404) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 105105) (lf 207763) (lf 105105) (lf 105105)) (node (lf 14641550885) (lf 21223201822) (lf 14641550885) (lf 14641550885)) (node (lf 14651005509) (lf 16795918985266) (lf 14651005509) (lf 14651005509)) (node (lf 62772907) (lf 8315629286219818) (lf 62772907) (lf 62772907))) (node (node (lf 76309) (lf 17337741772312) (lf 76309) (lf 76309)) (node (lf 10770410849977362) (lf 7471891813004332) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 30253879953) (lf 8385993467518984) (lf 30253879953) (lf 30253879953)) (node (lf 34022484723) (lf 15970863194172) (lf 34022484723) (lf 34022484723))) (node (node (lf 79509) (lf 17069324955720) (lf 79509) (lf 79509)) (node (lf 65368759) (lf 8739905486232634) (lf 65368759) (lf 65368759)) (node (lf 42523) (lf 14315164835860) (lf 42523) (lf 42523)) (lf 17419646130396))) (node (node (node (lf 3359904261) (lf 216367) (lf 3359904261) (lf 3359904261)) (node (lf 14103628297) (lf 8883523556536336) (lf 14103628297) (lf 14103628297)) (node (lf 27041351) (lf 16795911120916) (lf 27041351) (lf 27041351)) (node (lf 64346853) (lf 8174890991509540) (lf 64346853) (lf 64346853))) (node (node (lf 4866635143709463558) (lf 200045) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 16241464267940) (lf 17338547077150) (lf 16241464267940) (lf 16241464267940)) (node (lf 62241485) (lf 16246167885892) (lf 62241485) (lf 62241485)) (node (lf 31869737645) (lf 8316591358901290) (lf 31869737645) (lf 31869737645))) (node (node (lf 109205) (lf 12804414010408) (lf 109205) (lf 109205)) (node (lf 48581269) (lf 8880641096588332) (lf 48581269) (lf 48581269)) (node (lf 6128983214411523092) (lf 8387367857063944) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126583) (lf 8319482677219408) (lf 126583) (lf 126583))) (node (node (lf 25677344399) (lf 17347424090208) (lf 25677344399) (lf 25677344399)) (node (lf 16524273195) (lf 15420836846656) (lf 16524273195) (lf 16524273195)) (node (lf 25475661) (lf 14315704852516) (lf 25475661) (lf 25475661)) (lf 32830049)))) (node (node (node (node (lf 83589) (lf 222127) (lf 83589) (lf 83589)) (node (lf 91811) (lf 7470925982226448) (lf 91811) (lf 91811)) (node (lf 21732014455340) (lf 8881057708419148) (lf 21732014455340) (lf 21732014455340)) (node (lf 30255981217) (lf 13492681738288) (lf 30255981217) (lf 30255981217))) (node (node (lf 7047339141565572) (lf 198981) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31317117577) (lf 7893826718952472) (lf 31317117577) (lf 31317117577)) (node (lf 28104298121) (lf 16795915839526) (lf 28104298121) (lf 28104298121)) (node (lf 119401) (lf 8319476771639332) (lf 119401) (lf 119401))) (node (node (lf 9575653213215752) (lf 13420736819216) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5444222897855681550) (lf 12804388058152) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 16383071587470) (lf 14315161690120) (lf 16383071587470) (lf 16383071587470)) (node (lf 56913) (lf 8175854674803760) (lf 56913) (lf 56913))) (node (node (lf 9857679021583380) (lf 33874049070) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 33201943223) (lf 15420836846638) (lf 33201943223) (lf 33201943223)) (node (lf 108183) (lf 7329775907523598) (lf 108183) (lf 108183)) (lf 33484559065))) (node (node (node (lf 18098693) (lf 206101) (lf 18098693) (lf 18098693)) (node (lf 5298136284355380230) (lf 7471888054907920) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684438174) (lf 14523736024072) (lf 25684438174) (lf 25684438174)) (node (lf 117443) (lf 31985818684) (lf 117443) (lf 117443))) (node (node (lf 44906123) (lf 213327) (lf 44906123) (lf 44906123)) (node (lf 5372024290913567754) (lf 7895338547451928) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177645701662856) (lf 14317295280176) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17073763356840) (lf 8175853332626470) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 54878865) (lf 13424765463576) (lf 54878865) (lf 54878865)) (node (lf 17064489) (lf 8741140020903976) (lf 17064489) (lf 17064489)) (node (lf 13040390673) (lf 6204150064894984) (lf 13040390673) (lf 13040390673)) (node (lf 65923827) (lf 16242520913976) (lf 65923827) (lf 65923827))) (node (node (lf 8140307) (lf 27400373824) (lf 8140307) (lf 8140307)) (node (lf 7664849433) (lf 8741141899952182) (lf 7664849433) (lf 7664849433)) (node (lf 65385173) (lf 15962004813838) (lf 65385173) (lf 65385173)) (lf 128755))) (node (node (node (lf 10235399) (lf 208165) (lf 10235399) (lf 10235399)) (node (lf 14103629349) (lf 7473125005498384) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 16246153730062) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 8314941286140964) (lf 27576901) (lf 27576901))) (node (node (lf 53828229) (lf 217441) (lf 53828229) (lf 53828229)) (node (lf 14645748269) (lf 6556821374921758) (lf 14645748269) (lf 14645748269)) (node (lf 11688643994620996) (lf 15971286831160) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 121453) (lf 12667216490538) (lf 121453) (lf 121453))) (node (node (lf 9716662359303172) (lf 13425303909406) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 49114803) (lf 14179318136876) (lf 49114803) (lf 49114803)) (node (lf 15421268398224) (lf 8316174478635016) (lf 15421268398224) (lf 15421268398224)) (node (lf 66448115) (lf 16248963387452) (lf 66448115) (lf 66448115))) (node (node (lf 29569922196) (lf 17069853438028) (lf 29569922196) (lf 29569922196)) (node (lf 48583321) (lf 8883529193680954) (lf 48583321) (lf 48583321)) (node (lf 113355) (lf 11702191019028) (lf 113355) (lf 113355)) (lf 17419646130396))) (node (node (node (lf 9808654857) (lf 199987) (lf 9808654857) (lf 9808654857)) (node (lf 14107824649) (lf 6555858496933912) (lf 14107824649) (lf 14107824649)) (node (lf 52792967) (lf 28371402820) (lf 52792967) (lf 52792967)) (node (lf 64342693) (lf 8316178236731428) (lf 64342693) (lf 64342693))) (node (node (lf 27821153927) (lf 211313) (lf 27821153927) (lf 27821153927)) (node (lf 14911036971) (lf 7895476791712798) (lf 14911036971) (lf 14911036971)) (node (lf 6020685853485732934) (lf 16795926849616) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16317982808236) (lf 8177090820087850) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14430743) (lf 23102248995) (lf 14430743) (lf 14430743)) (node (lf 24742807700) (lf 8881878047178796) (lf 24742807700) (lf 24742807700)) (node (lf 8600134121530564) (lf 8599298724896776) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400551) (lf 8601232533936208) (lf 65400551) (lf 65400551))) (node (node (lf 13078217174158) (lf 7469551592681488) (lf 13078217174158) (lf 13078217174158)) (node (lf 25684694683) (lf 17070915889216) (lf 25684694683) (lf 25684694683)) (node (lf 59095765) (lf 22322116646) (lf 59095765) (lf 59095765)) (lf 32817729)))) (node (node (node (node (lf 83591) (lf 206089) (lf 83591) (lf 83591)) (node (lf 5263725831013024772) (lf 13763241597968) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740697631) (lf 8740320487450702) (lf 8740697631) (lf 8740697631)) (node (lf 30256767136) (lf 16378899782704) (lf 30256767136) (lf 30256767136))) (node (node (lf 7048439728771716) (lf 206149) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31321313929) (lf 7049676660438040) (lf 31321313929) (lf 31321313929)) (node (lf 28104297097) (lf 28364535850) (lf 28104297097) (lf 28104297097)) (node (lf 6489412817325690920) (lf 6697147621204006) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 46473871) (lf 21915271184) (lf 46473871) (lf 46473871)) (node (lf 6589012497) (lf 14041341788200) (lf 6589012497) (lf 6589012497)) (node (lf 21274189) (lf 6203737748031496) (lf 21274189) (lf 21274189)) (node (lf 28627537) (lf 8317004481071152) (lf 28627537) (lf 28627537))) (node (node (lf 24870464137) (lf 17068650459190) (lf 24870464137) (lf 24870464137)) (node (lf 25683650199) (lf 17072526508078) (lf 25683650199) (lf 25683650199)) (node (lf 16934037458070) (lf 8315213211259918) (lf 16934037458070) (lf 16934037458070)) (lf 17144231350488))) (node (node (node (lf 43324037) (lf 220441) (lf 43324037) (lf 43324037)) (node (lf 5299825684776764422) (lf 14038120562704) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740696625) (lf 14527762571272) (lf 8740696625) (lf 8740696625)) (node (lf 118467) (lf 16244145182788) (lf 118467) (lf 118467))) (node (node (lf 53813899) (lf 211285) (lf 53813899) (lf 53813899)) (node (lf 16103487915146) (lf 8881050729097240) (lf 16103487915146) (lf 16103487915146)) (node (lf 20747787) (lf 16383601597488) (lf 20747787) (lf 20747787)) (node (lf 29152811) (lf 8599302751428646) (lf 29152811) (lf 29152811))) (node (node (lf 28097987217) (lf 26212335640) (lf 28097987217) (lf 28097987217)) (node (lf 23801975441) (lf 23102250028) (lf 23801975441) (lf 23801975441)) (node (lf 30253883085) (lf 8174474916549640) (lf 30253883085) (lf 30253883085)) (node (lf 125557) (lf 7331843128985656) (lf 125557) (lf 125557))) (node (node (lf 79507) (lf 28505319488) (lf 79507) (lf 79507)) (node (lf 16257413673) (lf 14043757707322) (lf 16257413673) (lf 16257413673)) (node (lf 59093657) (lf 8175850111400974) (lf 59093657) (lf 59093657)) (lf 65918651))) (node (node (node (lf 52236935) (lf 204071) (lf 52236935) (lf 52236935)) (node (lf 7661178377) (lf 7895474912664592) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336935760900) (lf 14522665423892) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625445) (lf 6696735035905060) (lf 28625445) (lf 28625445))) (node (node (lf 4165213707) (lf 204131) (lf 4165213707) (lf 4165213707)) (node (lf 31856089771) (lf 8738527338591262) (lf 31856089771) (lf 31856089771)) (node (lf 53843653) (lf 28371355708) (lf 53843653) (lf 53843653)) (node (lf 28613165) (lf 13491852310570) (lf 28613165) (lf 28613165))) (node (node (lf 40184467) (lf 14044987168798) (lf 40184467) (lf 40184467)) (node (lf 63796915) (lf 17340426125356) (lf 63796915) (lf 63796915)) (node (lf 108227) (lf 15961199507464) (lf 108227) (lf 108227)) (node (lf 66450165) (lf 7331843934292030) (lf 66450165) (lf 66450165))) (node (node (lf 10069198377858062) (lf 17070130262094) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17067308306584) (lf 17069305270336) (lf 17067308306584) (lf 17067308306584)) (node (lf 128723) (lf 7330463907602452) (lf 128723) (lf 128723)) (lf 65920703))) (node (node (node (lf 20573393543) (lf 213303) (lf 20573393543) (lf 20573393543)) (node (lf 31317118629) (lf 8878027072098328) (lf 31317118629) (lf 31317118629)) (node (lf 102985) (lf 14522669618212) (lf 102985) (lf 102985)) (node (lf 27577895) (lf 15964957603876) (lf 27577895) (lf 27577895))) (node (node (lf 7258857692533894) (lf 200053) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8468585999) (lf 8741138678726686) (lf 8468585999) (lf 8468585999)) (node (lf 32132931275) (lf 16799283079276) (lf 32132931275) (lf 32132931275)) (node (lf 122479) (lf 12255704933424) (lf 122479) (lf 122479))) (node (node (lf 41759383) (lf 17065558470700) (lf 41759383) (lf 41759383)) (node (lf 32797444244) (lf 17066889341998) (lf 32797444244) (lf 32797444244)) (node (lf 8600133718083732) (lf 11428945218574) (lf 8600133718083732) (lf 8600133718083732)) (lf 126695)) (node (node (lf 59064991) (lf 10877016751120) (lf 59064991) (lf 59064991)) (node (lf 17205419664554) (lf 17350626701376) (lf 17205419664554) (lf 17205419664554)) (node (lf 58043085) (lf 12117486886954) (lf 58043085) (lf 58043085)) (lf 49729))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189809e68480560a68b360f78a1e08351df6ae906e6bb8cee69884168019a1e1739fee6aa842261f91de69e808a11785221b59ae26a88cfe0a187061f3869e43b900e42d849e7e29fdd477cd9237a857a15f8f9a3e587ee7e8506f69885ce108906e4779ae2148a021477daba3e285ce7fb9aaa3c68caa8019a1e1308cfe4778d3e23fa02a3a69206406913a80ba03180dc8a20268cf223260331739fae3398dee3618e226ba602f8019a1e265a02e6b4889e01b88bd80bce3a2769ae580acaca2b49ad2805c8a20268cf223351df1739fee6aa8f1a32a870a6b2a0166a8a0066878422472900e47791fe3a68e8e2b28ad23169ad2228809a33c88d22659aba2769ae637185a23849a7a6ba815a473c7e27c9506f698a00668785ce7fb9aaa41b849e1489ae232a8f1a33fa02a2b28ad26b488a20268cf223388fe34f91ce406910a7ed878d80ad06e1489ae21739fee6aa8f1a32a849e6ae9fb61e3910640391fe3e28e9941bc5ce1a15023408906d809c422808ccda807c08a117601b48790c9805c4168019a1e1739fee6aa828639a87061a990ea40191fa8059fea6b48cc22b48f163a460171739fee6aa87061058e6a8019a1e0a186a643b900e42d849e1489ae225b80aa7f7601342da00f48890ed800c41e1308706800600b0999a2d801c3a268b600325b800e1a95fff1249ffb00d857d7fdcb6a7fccc062bd513748391357fbc51a1089fea6b49fee009805a0249a1e1b186e26a89aee6ae841e0a18e6a2b482b2417900643a86aa1f087ce15d9a797fbc51a7fa9ad2108845e1b786c61b88c663288ce66879aa26bb9aba6b982862b4841e39a8f923a591fa40190ea1aa87c21f3857a69e5feb108809a33c845d7f9c6e26bb5fe317381467f7da127f6c23e1a35fd748390a17f4c24e68b5fc732f806a1115fbf36981721605fbb6849aea0599e73367857d37ecbee2d98c3537ccdf23198df9082c40a0ff84062fe8c322c68b1e2dd8b7a2d9820a7ef9aea38c8e163889a926b99ae235b85367ed98825ef948e576955a7ee9e720ba81ba08b904e40c90820f088323f45fbf0828bfa30c8b7a2dd840a7ef9ae235b8d061279f1e3579aee3288cd63338cda6b49ae669280723e1841211090a640692063a68ad20e89a1d7eed7ee4e39fba5f45fbf38e9ae63959f966a45fbb22c9ad233888c17e5c5d61a35f8b10680aa182847579cda127db81ca5f8420b2fe8c322d98b7a2dd840a3fd8fda0829f967e29ae23958e3a34c9a926b99e725f05f976ba8e323858e226a49ae66b88cce35b8d5e14d8c7a6aa8f166bb8eda79ccde21a3420b2fe8c322d98b7a2dd8b1e10283fe0829e726ba8e323858e226a49ae66b88cce35b8d5e14d8c766aa8de63c59aee3e58fc579ccff679c9f8a6b88d3251e97b657181ca7ee9a1179ccfda3fd9e7234c9ae23418d5e3d78cd65fc97d622c9ad1082cbfa30c8b7a2dd85be0829e7234c9ae27e2cd6e3419f1e3579aee3338f166b99aaa39285366a445bf2c78b1a7e2420b2fe8c320ff840a2c68b762de8b667f19a127e68ff62c7988261f8a162f4836a3828fca0829f967ef8832031865a16f822e0ef9fcf4139fcb48a90817f1cfda3fd81ba28a8e0a7ef820a07195de5718d326b89fc37c78fa5082d47a51f820a5215fbf5c2970e5c5820b34c88b26b89ad23358d5d081c20600d82097eedf9a0815e7379c8ff63d79fb33f697c179cd7be3fa8f5e607549b5268a722969fb1526de727ec8a3e5265e732998a5660054eb1df876a1e094e91dcc7721e19525220c88279c887a79a4883220888e7a15fb76ae888e6aa5fb352a8a465255faf38e9ae57eac0a633f84757e9c5521508cda3575fa305c8bd17e7ce723348ed96accf1e3c49ab17e6cb16058816a2f45f972fe81fa0839f931028a8e30f5f8f0598d9216145bf10283fe16f94017e2cc2e3f18bc62875f872c58bd17e0c5921f396797dfd1f64545f7b6989a921789a797ddcb762a78c3535cc1ea2504d6f35c8c6235b5f732ae8b662cf5adf12e84a26935a5f2de8c3916fc0222dd80422d988c62c58036084820602c8bfa00f959e57195ca5748a5e22c9ad26978a0e6b7860e17e8e1669d9a8e6b685be0d95f6f29f898228849430de83e1249c9422498b3d7dacd9e3835f67368857d7d8c80a7d7cf7e3de8c9d7c8df220fc838f0e3805525bccfe11e496325b8b1a2585f5b2288aea33a88d17d5c8a22728cf20b788d17d4ccaa3c48d3d7d3cd9a3658bd17d2cb860d75f470df83820155f43489918126ac97626a5f3f2638a2d3eecb3e3ee8bd17cec8e62608a7a2885f372398a297cccf763f35f2f2a49f2b2fc8c317c9cd9e16147ff0cc908248a90710d9c57615f83863688da62f443530d98b220d447fb1ff8bce1fe5f230c2838a0fc5f1f3348d5d7c6cdca3758c9d7c5cdce3768c9d7c4c3920f95f0f3898e1a7ab5f0b1eb835d7c1c37a0f95f036ba9ae63879a917bfc1560578bd17bec41a18587ca1595ef7104843d) (ReplayFast.packedGroup 6 0x692858a163858269e6013428920e444881d7e0c41216385617d6c58669e50f72da8b3d249ccd2359474734484260049a4a104987e11184363288cc6332849e6bb9ad23588d663c989261d180ce12550171048cb21114f5303484953d0c0967d648273d08b1e3d4401b15a801a317414b3618de9004c0122099a9205284fe3959ae1403da1234786ab0318499004e0721b19aa243d86aa434901643ca07200488267de900e7e046ab698814a81c852a6b88cfe00488267de9a7a819849e1aa87ce6ae46ab10685661588c5a002801611da0121aa607710690b24328476002856981cc14a11280122099f7a6aa9aba6a4888a819967d81bcc0a3e9500f1f0900d401d0ca4019fe7443881d400d0020075f830049a7a2099a921b19aba7e09aa1004c0126aa88266a49fe62229ab981ac15a15d5fe7056a06a7f99a6181ac15a43da0662099a92108857e3679aea17e967d7f9c14a13f9ae243d88266a4842239091bf4779ae543dc44a052401343d8d9e00450f7052852a6b888266a490ef38a9ae9004c012052844a1f0842215e500b402801d41fce726bb4013004907d43acce637a4013004900d406c3d668b500f05284f669884161b886de6bb9a1e39a82861aa401305284f669888266a4842200485f617e9a126ba8166367844a15f40130049fe50f7c3de07e401305284f669890ee40390b6105849e14a9ae233f847602a9a12059801243d901a46f90ea401910e819842232a8e6a3178d7615f85c66ae9ae63e48829819c58a2099a921089aba16485ae69e9ae6818c15a477605f3688bd180fcaca2b49ad2807c8a27eec9da2344fb32278cc22b488bd052c422052858a807814a2099a923399ae616b9ab9052daba7ee9aee0528fb2016809a6b480926878f8a80f605b48790e980fcad23309aaa80f91e60a1907d80fce6a41fc6c66a8502f40b907d3ecc8266a48fb27fbce4a6b951e73a582b2408d0224824fb33ec9a1e0529aaa6ae9fba6bb8422339845e17186c669e91e66a8841a1f38e6a0a186aa7fb90f248390d13ecc14a1b79aa93e8cfa22ec8fb14ffc8a223452033db8e79476cd0635951933c58e8d40ccd06358502b44e822747a9205052c8266a49aba2229fba6bb808a80f85c21769a7a4799ae61068f920529a1e1b49aa21f39fee7f78821052daba022a03e1769fba6bb9ae63e4845a32d85c269e8d7a10691e6620987a4808aca2b48ace6b488a223489960688dc647690064329fee15a87ca1f487d605281466b28ba66849a2e46491960f5903240a904e42182260ef93fd480c8266a49aba222808a80f85da1169fba6bb9aba6b98f9232d88266a48e427c09ae23418d623c28e9a480a057405911220b603f2099a92108845e3368ce66b88e426b95fbb6ae9fba170a03d814c0c6124604f123a04b3449ae180fdfba33b88266a4842211786ea1b886d60099a1e6aa9aa2222841e812881e443900680f90ea698870641b604b10887c215d5fbb33b842280791e669e841a2099a926ae9fba7fb90ca1b890066aa910e222881d7eeda7a1f39fb9479da7a2099a927de85ea47980c668451e769e88266a484227de85ee1248d1e6ba502740991e5811d21e42c50bb40590b9470cc5e40991c123ec8a60328a1a34688f9810cd7a159603b379a033362a02b3638bd17fbc58a7fb600769e9a927de85e61ce9ac97fbc56635e85da6b94e9342d896f48890cd209c5ce25b84f2108a01e8019a1e33b9aee173896e13c9fea336896280a9fee6aa9ae23c68ca23189ffe69ea0426b4806e2278422123849202780c66848146209a02e6b2873a6a8828639a801e3a4a03240048271c0a0066878cee6bb85ce25b84f27fa8cda258a02a7fb9aaa6b88f1a328a0422099aca1cea0397ffc4f2108a03e1178c623199ffd810c4f21738422106841e69e9aa280f845e3188c6612386ae15e603f00880261248c7615f602f1f29ab9209e006173896e13c9fea6b4a02e6bb9fee6aa8422022845e3368ce66b89ae63c688266ae603b6a88e6a41b8e9243aa03348791f9209da1e2b48cc26aa88723e48e9a4809016444882580bc96e13ca0231739fe31088cee80751df364857d25bc96e6ae506f0a1869d187c6061879a7925bd1de6b2906e6bb896e1f19fbb1b59aa125bc5ce477a02269e906e6bb9fba69885ce7fb9aaa4779aca1c2906e6bb8cee105a006687842200981661179a1212785221b580aa6b89aa225b82867f85fbb10885767d986d60e18801187c6221879fb9808c5ce7fb9aaa4779aca698870a41b9aee33b84168019a1e10886061f2808a117849e14886d66b89aa233f828611c9fe3804869d7f7e01a44351df41b9aee4779aba6b99fde69e85a235e9a62105a00668785ce7fb9aaa1b59aa20a187061f3869e43c90164349fe215b5fdf41b9aee33b9a6280185ce7fb9aaa108808a117849e14886d66b89aa21c1815a6879aa20a18cfe105987e15f85763228da636787c21fb9aea1a790ee40390b611c896e)) (q (ReplayFast.packedGroup 6 0x69aaa1a690a248391122239a1e20b41df16e9a7a051820a6988002162842e0049a4a1049aba1d187d21ce869a426921e432904a15a856235f87c26ba8d1e383849a279809e07783b221b469b0049a4a10486991f4c58a0049a4a1049aca1f28562434920e428843a32f85d66b947470069aaa0049a4a6ae820a698800216e9a7a162842e104849e1369ae2344a09a6b288721f2856243490ca483921e428910e1d1882201c85d66b49ae62288cd63e4907e327420b16e9a7a162801a6aa801269284a61f4820a6848c4702a860a10490ce11d8c46314843a44fa075433c41242c90b6487922242690ce10e8c4a81d47d30049a4a129858a1049aca1c29aba0a5921e426869b10e869a10d8cbe6bb87d26b9605781590a1445c0c22cf420b68b824e0f5820a1034e6747a911521dc28e10b801269286c23998e726bb9aba33188761a650071048cb23c7843a1e3909e4889105000c5ba69e858a0069aaa0049a4a1048d761759ae66ae8cbe0009a62129843a426921e42c90ca1119aca11f9aea81d9a1208f900668b6077051860a15a50070f58e06081447f1838d0281d44471c2847d000c01a6aa80126929aba1759ae632f8d7631d85ba69e858a104a096111843a000849e8269aca21c87ca401856d826c42e1ce848d825daba35d858a0049a4a104909a48790ca825856e1f0a089825d0a248391120069aaa6ae85d66b98c76162842e0519a12031849a1ce9aca21ca0931f2a08f3e38821822cd760049a4a104856e1f29aca1ce98811d1c58a0069aaa0049a4a104844610d8cb21299ae21d19a61821cbee2bd60832e08d5a3d24dc73e38dc581fc412129862211c6067059857d818ccde802cc123e946cb3008fa50a5d0b2432847d006c012692801a6b9829616c9ab90a5c01a6b9801269286ce6bb8cc60a587c21049aba3e486ca8195fd3008901b40681f91b2c0121b29a4944fe01a426401b0a5913e0e1801944fcf760a5401b61f9fee006405b467913d006c01a1758059687cf823798cde3e29aed016c42e8188059405e046426405b0049a4a69e805a1669ab9016da1e0169a7a0a587c2006801269284128029a62405909a48786861a3849e81c860a7f49a11405c01a0049a4a10490166b885363338dee31d8d623cc9aee3318445802c5021a15a1f8028df11b2c06a1b29a1d405c0124059a4981ec412111600b802987e3049efd802c01a80281b5819c44680fd0a2483911220a5fef27089de2f45f8312b9a6143bc9be2f449d733f8d3d0a5c01a10b80126929aba0a5871b16685b269e9ae60568d927ee42970049a4a1b39aee33186ca687806a6ae801a10b8412111909a48790b243290ee0a586c21c087161c69aca698847e69e88d316ea06911fc6061f285661588c52002847d0a5c0126928412331806a11190a647a906a10b82820a582b2014802a011987e2b28ad26b488d27e09a79234c5ba7ee9fbe3198da223489d62f45f832b49ad20049a4a1048cc601a8446428920e4789f823358ce27eb9ae17e0cad26b48aca014802a0049a4a33188d280f89966b98f9243fcd7a37150ef1b39aee1b29a1e6ae801a43f90ee14d9f817eec5ba16050ef1b29a1e6ae86ce6bb90fe0049a4a1048cc601a844642991ea48190ee7e0cf126b85efb23b805543fce660049a4a1048cc601a844621dd0a647a920621d50ef3998c7a31a80126928cc63588f0a21dcf8a3a340af2278ad222e401b6a48012692801a1289a62127871a10b84d2813401b6a480ae006871a10b887643b4acf43f856521dc7c20049a4a0319a126ae8ace42690a2487920e432911221d9a7a17a81467e048770049a4a169887543fd0d248390a210e401b02b871a6a4842e0049a4a10485f243f9882819858669e9efa31e8e6639c849a1239aee02780c61448cc66849ae2051843a6ae909a48790ca41291ba7e0801a1f29aea6b2886e7d6ce0e0ec89e60775efb10b871a1b0803a43bc48a126851234790ee6b8588310b8c76321849a00e86c1006cd7e33e801961edaea6b291cf35f9ef943fc71a360c42e36045f310b85f2360c036011849a31e86c117cc42e17c849a00e80c61b09a1232185ea7d645f331d8d1e1619aea17b9a7902bda9210b9a6202b85f67de85fa17c9a126ba9aca05991cd02bda9202b921e4269aba2b3c01269285a61a686ce6bb47d33378012692805a01c806a6b49a1e2288aea7ee469b1048cc610e40af6989a921d7869a10b8012692841242c90ca1b286ce6879aba6bb85a681ea07e69ea0721f587ca1f49fee3e28012692841201a843642991ea4818cc6620987a820856a3148c5a360847211d8e8e3a580ae3b88ace1c38ba643f922646560830049a4a331841200284763158cfe3a59ae22b48cce6b4808e80f5fef7fb9a9181fe07e3679f033649f0181fc15a161607b0049a4a1049a921699a1e01a8436428920e4449a621f0a07221d9a7981cd0ca42c85661588c52002847521dc7c21f89aca21d881d819c012) (ReplayFast.packedGroup 6 0x10b841217d8c4602a9a7a11d8d026ba815a7c9420b05b862a07790a647a9206426921e43280026a4801a6aa842e0049a4a104820a6b2873a17c988236085e61619a1269e81461d1856a6ba8c4a3168d7a3479ae6126848e00e80d21558e0e1b08cce2888e722609aee3798f8246445e703182961558489082daba15c9a7a0009a9205b85e61c085f218a81de426921e432801a10b801269284121f2820a15885560518296684462b0009a920049a4a1699ab9187cd9205685ca16045e70009a9215c9a7a179801a6aa887e0049a4a16381de426921e446a02e2174573056816e000842e7c99f02161416f0069aaa0049a4a0009a921f0816e6b2887e6ae85a680481dd159c70a340a07d0a5cd121aa41df0069aaa0049a4a0009a92132869905bc7c20069aaa0049a4a0009a9213284121f887ea1f99a7a163869a426921e432816e6ba85ee35f856505bc01a6aa80126929aba0009a9269e858e22284ca1a690a24839112208909a48790ca61f816e35d8d7a6b99fee687416f0009a920049a4a69e858e10b841215b85660519f7a801900d050c16e2f4400310b861e00085726ae400310b8002187a06a69e9aba050823e000868d050c1426b987d2187869a426921e4328296000842e0049a4a1049a120518c46698873a82287466ba8d1e1268e0e00e80d21b08a2231a89c237b41431f4869a426921e432829610b8012692841235e81de00d8142054871a15a41df000862a0a5887235e87d2187869a426921e432829610b801269284120518c4615a9a62186873a0779aea6b88d1e126803a21d462b35e80126928cbe1f4869a428920e4788acd187c7d20a580020049a4a10487c21f89a7a6ae859a1a6909a428921e48390ca478861e6b98cbe35e856e0508146684862a2b3c996371461f0a587e269e80126929aba16687c21f4869a426921e43287e61fa8002104987e7fb861e1588142051887318a9a111f4c2960069aaa0049a4a12984da69881de6b8461f61f82961fa87e67fb87e269e800210b861e00d81521c6da12186860a6ba9a62347873a126461f18a9a12186861e3619ae918ac23e7f481b5187cdf2184e06237b447f3378fa50a5c2960049a4a6ae859a69e8296000842e0049a4a0569aba16c91bd0a5daca000801a6aa842e0049a4a11f82966ae88725a396121c284da8139a610a5c6ae0a5447f0a587c26b2800210b80126928412127847e69e8612698861e1f4a071184c49e14280126929ae232c847e69e829600086ae1f09aca10b80126928412184849a3479aea35f86162b346136b2801a6aa80c6684861259f88726ae447f0a59aca000801a6aa842e1fd9aba21c86ae5a3870a698967e11f9aea3f5862a348871911fcd1e3679ffa12642976b2847e6ae849e10b85721a6909a48790ca0069aaa21c80120a5854e6b8800269290ce6b9904a69e87ca473967a6ba86123479a12031849a1c09005433c49e10b85721a690a248391120069aaa21c90ce8249a79433c2966b8800210b857a3678e126ba507f3629fed412cd9215e4297127850a6989aba10b8002187801a6aa870a0049a4a10485721a6909a48790b20a5847269e8d026ba8d9e15e447f6b280020069aaa10b8012692904a12984da11f9a626b89a7a2799a121849aba15c87ca59e504b6b2800210b904a69e9aba15c87ca583504b000842e81a47d3487909a1a6447f000801a6aa842e004847e692471b1aa9a1111fc4a615e9a6231d847d15cc0121c69a4911fc57600d8491077c42e1ce8d12142848d000c00216e9a79000c00200680121629a626aa9a4a1299aba1a69fb6428920e444858a1759ae63e3882d011cd7e11f40030069aaa0049a4a6ae858a10b841201180021369ae234489e68269a126b2814618488721f28562432921e44388221758f8e6b940030008322162869a426909e48792224329106077820b10b8012692841241f848e00e80c631e8d1e1b09a126ba87c20518d7e1868571011c0126929aba1628412127867e1a6909a48790ca0828d1e0119aea684874735f861a0518569082c0020c89aba127858a0049a4a1a6909e4889106077909a487904a432850a6b8842e104849a00e809e03180d268481460829aca1f4861a6ba88761f0856e35d8d7a3839ae628889821d14877006801210b86c239c86fe6ac88751f4c1460049a4a104856215a87c235d8d7e21b9f5a6ba420b051883218487d1077c01a6aa87021ce878a21c9ac9000c42e0829a6200089e66b880c607785ba69e858a0069aaa0049a4a6ae907e19f804612687021ce9aca21c9005011c0c641f81de1a6909a48790ca31e84863479aea35f91ce6b290ce0119019433c42e0049a4a10486c21f0856e050901941fc1de1a6909a48790ca10b84921228d1e1ce9879279cd12142a051077c01a6aa842e0049a4a12784da8128491000c20a698800216e9a7a10b9a1207786121869aca6ba873a347a09a126849e14280d23839ae228889826ae9fae1d1c58a))) (q (q (ReplayFast.packedGroup 6 0x442504747a9069317d21e31750034879001317d1ba3174ba74668ba5404d1962e94b134638b11053d046053401f404801d7e3ccfe11ec41611e5f670bd83bb30783b9309cb56305cc1630943e70de83f60bf83e57cbcb8a8344fb301b8fb10a5c4260a5474710687457c9c42a8195aa3109a05117cc42a17c5a9f10a9f8d692c42a7d9550b10a9f25230c8a223048cf22888cd39ecac239e429b2b18299117c42211744971098495126c426126457710a8575124c426124448f109848d122c4261224aff2ae8afd2bccaba2bc4afb2ae8af9264c8aa26448c722888c5232c8a2232458710a858515ec42a15e458310a858115fc42a15f522b0049a49480c0026a846c310b86c145acf5e82851533bd9201187c42a18749e710989e5420c42a7ef507716d9ffd34dcb767cb435701582ba0be83552bbe1265418aee5ae8b624338fda34d96be3d7907650a8696038867284d8bfa2dd8c3a30c83fe56282ea42050772fe840a7dd91e230f96a62c78b6628c8a8e2a680ee3f196b25ab96aa37f88b230688da25d89ee832891d2bbd5062fe8b7a30e83fe56282ea43391e250a80e230c869619c90825a9813a34e9a962bb875e1db968e8358ef23d18cd23598c763418dea6a78e166a64aef4338bfa2de91e250a867254180e21a58c3230e83fe56282ea420813a61a96a634e9a962d78a3284a950a41d907a3cc921a47d9052454822e24781ca22b96ae2bb8a7e82e50833078a327cb8a865aa96ae25d81ca08b904e48a908245a83b60f089f60dd883237f9f325a6613704e8d6e6a5612b0ffa12a0cc613334b882584bceea3d3612b0ba95892bdcb6e3018aba0b78af5849e10e5ad91be3f996bd848c19e5aa611f0c28941846c3b62e889f1845c8e62a289692bdceca2bd5aab0bb862b2d58c160cc9aaa18a51bf3048ebe46f611301d8129843e1025ad610b0bb871121ccefe21c61073d78209822cc062ae82de82261033fc96b983fd6120b082da83ec17601560f72398b3d24cc9322cf60f32b499812b3cace45760ef312891183ac1e207a8055839cf3e3e78d2e36b8e61838cc1e0ba83b9837da1e0cc60db3d98f62327514f486914d424cc9e1f48ee63cf4f534248f5222650f348390f1835cef23af879e3d160d33bc87aa3d360cf3c0886d7ebcb727eb420b21a8209832e0aa451419706580552b6cab62b660c782a904d830cef21ea8f4582fceea3d160bb5aa88b25ac60b31bca0b21bd501f007919e4075faf3b59fad82dc0e20cc60b3024845d44adf7e41e505b44a905982bda1e41460ab48a91696a1cf6a3af8fa5542d0ce04e9a8603880ea54251df10a91dd47cd1f647c60a72c88b3a3d160a33ba8fc97ebcaba3009fad827cc0a3ea50e344a90e1437d1f643742e32ae9fad0b1c2e20b1609b0e483f1825c9822f460933c09ff9822ced62bd60870c1879a0b3835981fca0e081411704580fe0155ff72ae9ff581ccab622c8ad543ed22a43e606b2df8c39813c2ce812c386584518b48a918a2c4602f3bd8efe32760133e98faa3618cde37b5ff32ae9ff1801cb7630c56170b3961330483ad45dd1f645d50cf43396163fd96117fecf5e3f25fd303983311b2ced61b25f132199f117ebc2d62bd5f7b2b08bd17d6cd123595f037bf805579cc0e60ca5aeb22c9c756accaba821509744a9095440d21a4405aab46a9a1f4869075620ceee3b98c9d0b1c2c6015587f3048f6a3e950cf433961161ec3e62f38fc9403cc160dd8c26468922a0ba8856403501b406908159ecf723db8c9d480cac2480561b1869e21583cf762198fd5582caba2ff8af54b6caba2bd52073338de9441caba2bb50cf43391063faa00a58651073d79105478c40a30e51cf361801946fcf5e3e951b30ba8dc504fc8ee2cf413b04e802204f51933d791832fd8fa5449cd06448ccce359511b34b875e3d351073fa9619433cebe5868fea58450cb3a98ec632750b33048fa9428cb8a0d6501b48a91a1403d0820ee4d730c48d71401c4062fe83ad3d4d1b24494447078818e01542cb21884450aec2ca0ae80553adcbfa6974dc7307883e0dd83b9360cbfa30e4cf72478c4b4608acf489914921fd182489908521dcb7a1c648733418fc5217c1ca08b48232ae8ec27d38c9d1f4ce9e3ad8c9d1c6cbf630e46ab420922a448469b3b28b6e3d1462b2d58c2510fc07210f45f30569e7115ccd263488b3d111cf76082cf023f241df1098d263d4416f3338d61011cf323348d61006ccce37b4003004801a0829a6218a81de426921e43290b26aa9a4a104857269e80026b284466ae40030829a6218a81de426921e0069aaa0049a4a0009a92132857269e80466ba85427de92da58290b210b84121778d8605b847633d8cfe6b88fc23338c9e3588d6639c8b823d1416f05b9a120069aaa0049a4a0009a92132820a18a85727de81de22581524279222439867a084809e40645e7021805505bc20a698816e18a81de426921e42c801a6aa801269280026a484ca) (ReplayFast.packedGroup 6 0x34b891e1ac915639f902e3d1875e84a51f731292f228c800250a95062a48a7e5a996ae0398b5e236a18e5ae8d3224691467f2a0aa47d83fe562618f4bc83fe31292f22a496a629f96ae23695062d7800250a80e60758a3256282ea072a16e4539a1e246a12a34b875e862cebe20941d75af81d685c618702c812d47dc2ea07291f5075d2f20ff81d5860c866446cf763f241d786096be31292f2562911a5ab8a7e5aa8df236d8bea3baa18607541d30e18f7607461875aa95065a98b5e000942a0398c4a30b8a322bb8aca22c8efa34b8d521ac88c239f9ada14f8f45446d5060baa1825a98b5e000942a0398c4a4bc8c2e28c88da072a16e3ba914e687891a4468331860d6be85ca17f2bb8d5a31292f230ba1033ba92f9834cfca3f1883237f83c227d9f5745d908d04fc0c204f52fb1ec8f4d4bccc4a000840e0de9216304a1022ab8ab22609f565ae92f22c58f5e2f452f33048aee4bc92fa8348ebe2098f463518d522caa0da2f461773ea8fa62f48cde3638ded840d2165ada176840617b3d98fa23388ded85dcaee3568ebe834882585ac9d206d4efb8348f4d1adcefa1ad8e79312d506849a16a2fda10e5ae8b62000942a31296aa2999ffe30c96b22dd8be65a980e634c88b21ac891e3c5a176455567f7bf81b5312d50684983fe56282ea85a8bf6000942a34d8c325a98b1e3d78c4a0398a723f288320f0908e415822e196967d85dd02e84a616b5afa16a85ccfda5ae4c4b071967d1acc91e3128ad50c3c30e1ac616f422917247d616b849a1672fea10d858cb0e245615f01d81b600d812d856cb6a82261577d38a1626461532398a21853e0da3e9613b0bb87760cc611723689f183bccde37a60772618bd1000c00228ca0ee84ea14a83b800285396aa29696a628f96ae2bb8b76048a116356a075483c31a483614f83b800228c8bf230fa13b102a0ed843cb7a30c60ef84396b62bb800229a8a4e5a996ae722c1222e08d5a845516322c8ada26989ab4589185074cfc627f8bd1000c1d28499c8a541800226a60d72f988b283b8ad9452c2de3b649ab2a796a65ae8d322a396ae2a6a0765a996aa26a96b2450cb661c649ab2368b5e2f988b2244914a45089a981de0765ae4acf2448ace2695c8b8499b9f2de91e32fe91e16bae0520ee5aab0c280553d0cb2225041d300081d237e96b26ba9b9e85096ba6aa8bf62fc96be5aa8e867228f4271d88b27f1d6a62dd8c416aac00230f81d36aa80026e781d284e5aab07496b2541a0d60008aee4bc92fa0a7832668b810204681227f187765a39f466aa8b2205d80561acc6b20a65fc72bb8002541a0d60c9829e68b812204681d25ac96ba2db9aab3018af24b6819e0caccea23241d35ad95062d59aea074a0d62f68c164699f427f141d35ad96ba0749aea2f695062d5a0d61d780022bb9a2e305812246991aa5a99f424539a1e2b7832a39f8b0e6aa41d35ae96b62f695062d58c162bb80da0749aeb2b2a0d60008aee541832668b811a04896a60679ae9852cbf630f614738089f96bad6aa2319ae9850cb7a31060d7000a0d684fcbfa30f613b0b796b184dcba227c60d75ada0d684061330c28299848cd1e126611b7d38e0d074d1a67d08ada074a121835c0022bb87b271460d31ec8aed82ecf5e3f360773f696bd819dfd610d605320ca091801cbf6801604333588c97ffcbee2d98c317f1cf162b75fbf3d78fc57eec97627b5fab1b484fe1d5400300096ba1029f573fc96b56b7cb323d35aab84c8919074c8ae22c96a63568961000c26a000401333588c1000c1d22bd950610296b62d583fa56282ea5ac8bda309862a46a875e687832a0a7825a00080121bb41d72bd96b1074c40a5ad83fa5628af65418b562bb96b22f68c2646891a67f2a0aa7d081d25a9819e5aa88b22b68ad60a7832639f87b279fa0361bf41d303695060ba82122bb849e4bd92ee23f8b82356a11625a89625ab88d622b91f62b681d2075805e0a880f64029039489cbee30e52231db9aa9487c0be2cf521b3378ce23cf8b3225652175af8fe65ad520f0c3805547fca3e36d8ea326989ee82a9159208cea220851f7306a11947acd8637b436710a8365403cb5640351d70229f5510fccca10f504b10a904946ec42a7ee477f105a0751dcc77e1dc506f12d9add107c41e41b519f1319fa9466c41a81051971049fc50efcc1e0ef446f105846d1a9c41e1a946a310786a11a7c41e1a74477105847511cc41611c456b1068569158c41a158456f106856d22dc89e22d48bb22788b922fc89e22f443b104843927ccc1a27c4adf2ad8add2b5cab62b543c730783c50edcc1e0ed43c330783c127ecc1a27e49ef30689ed27dcc1a27d4443104844110dc41210d401f483801d419d20e419500b4889009463d22247f51334889131418d222418509f488909d458d1f6458505747d90552c4d21a2c4515f4869215404d226404414f489814d450d226457511f44791d5442d11e450503f467903d41ad1ea)) (q (ReplayFast.packedGroup 6 0x8a9ca3e2919805600ca4e29a98018a8cd863794ebb2db8c023ae91058a7c94633580822335f7f2d29f7d8a6ccce3378f3d406cb022c38c1640683b98a5c15a16162933548f498a3c0823358946232628b3648ce61718ded727c2d22bc5a5723f8d5d68fcce233a8fa168dda3e13484ba13a9a3568fda3e13784ae6955a3f7279a3d8a1e2867719cfe1639e198a1e28616485a67326287737859a76662833028dd63ea627f12b843989ec23e09b8a210f2c4ae12e9cd5058c3ca058574f5d39751058c16207e62773d790b189cc03e010a02d89bcce611752ef2d192ed89ad05a46d61f72d1a1f5899ca7e30c62638788d61897cd9e15e5c9f1319c9d5d3cff25d356a734796a54faca7629893e9896c95a14f895d895c9f62e48c15894cfce3f48efe59e624f3198e0d866cc064414b9b42391764228c1e2e6512b2d88d32039833244a891d2e6c1ca2368b122e689f1263c98e01560eb0a680556fdc5f66fd438f021808e2bc430b0c2838d1c3e19a1c343ef33385490e3e0ea0c283ee0fa83120e3624b0548201111c37a35c830a11183e9835ca6e83562470de8c0e0eb5c277099c2a1f39bfd890c3920fa41ef23d81ee28860fb063a0f984ccb7e22d438b0e2a1310c2c30a7c1623f0de83ad88ecc0a88dcde23ea623340f91d188bca0e2aa622b25d89f56aac3126aa621f2fca21d889c07686149134538f1224462232dd8a9e310621f2a68c3d886cc8637b60b782d83c5885c3860eb5f7f2f988b27df62133dc8fd5883c58e16a85a6772620b166859e78760d70398629458cbe625da0d638e9161881c2f60bb94e5343cd0e3428b3d878ccd28784adb22c8ad9880cf6a3eaa1fe202456305185ea15861ff17291dd25bc96e43961fb0e1a17987dd01a87161f325d81da83461ef009812d87ac0e208b61e70598055878ccce3e861df3d78eea3e98fc630291e9876c65a08b61d73568ab143acd9243a60b77d589f91e1c78682d61d3056857d873cc126a161cb22a8bd1871cbda30561c3351a0d986fcd5220961bb19681c608b61b7341967986ccb3a0fc61af3418cd232761ab216a1a707183c1868d67a3f1619f21583bd866c7ce18b61973528d5632761933d7a009863ccde85fcd86327617b3dd880140bc1ca40b89f585ccd5a3d3612735690cd832c1ca0ed60533038bd17f1d13622d507f2618c0e278839a41f5fbb038922142be07a2dfd10a42b400384980022df8d8200084068495f9f3828e063275f673f18fca37f88327d989f97dfcad626a89b57d9d17a42583bd489d2260ed5bf333a88c16bacf763f555072398a1d042c10a0c095055afcee639e56bb02388c55adcb3a0d656b30238cea23356af2369fb95aac1ee01556a703184995a6cf5e5a3ceea3f14b372c68b360d7558b3548c9d541cb8a1ee835d50accf24ff52f77209bf212b9bdd4bcc6ee7e786fd46bd17646b52ef2b79f424698c15489cb0e27c4a3b28e9fb9485ccd647dc08e4ff515721483767d943570c08355450cb2a2f4502f2e883b530ac8e62aa49ef2d99225037c0ba151400330a800203795062d58b625ad88765ae40038498002037914230a40035ac80de30aa12621d96ba47d96a634c9506000942a039902e30489ee2f391565aa88b22f986b239f8fa5455d50627b837a56282ea2f3836a0378c2a84988765ae91f65a98d32000942a039902e30492162c78c3e29f8fca5ab883223683ba2469f7e42349ef0378c2a84988765ae91f65a98d32541800250a80e640b8c124558cf65aa92162c58b1e30f8a7e3d78fc65ab8bd237f88da25c891a83289ed33dc8b22f98cf62b65217037871a30a51f70378c2a30488dd455cc2a037829e584514702388c940bca32037800250a8a7629c9fc65ad500b687a16d3c1c1f62504efb05481b53b7cb8284b4c4b1ec882530ad6be30aa1712bbc8da0728aee85b4c2b0378eb64854aef4538919237cb7630e47df1b983ad1c4cb0e0cc432f1218f0634a41d73d78fa9053c08204b40df03796b20758c4a4bc8c2e82240df4bc83fe6ba8b2a47d96aa5418efa5ae8b620758c4a4bc8c2a28c800250a958a0baa12a5a6837603796ae2a196a603988b234c891e45191567f2902e0eea13a814968d037d58a4bc8c4a30a81d647d9aea2ca800284a969a0dd95060ba8c1e3b796aa2f98ab63be96ba2d88a3250a8aee12792f64bb897607283b6421908a423901268791022c491763d588de23889f637f8e023c08fce5a388321dda13a1c4870e0cb80de11d82861f790b605390096bad2f20ff91f65aa8be65418efa5ae8b620758c4a4bc8a32000942a56282ea85e96ae2a196a603988b234c891e1ac91464558e7e7f2902e61fa13a5a6968e0dd9ae985ed6aa2f98ab625d81ca85e969a3daa0d185ecc1e0dd83b6421901285dcf568344efb47d81d631292f230b8c2a3be96b23ae910685e8fa53bed1f65aa92f22f9a17e5a988b23ba8ef984ac3863daa1753bed506000942a0398b523128c2e28c8efa) (ReplayFast.packedGroup 6 0x8a500b236900993ce0da93c652f060920d94ac79621b65273d58fcd26cca6636f89b1948dfce08a5c8371d8012720651f16f8c312c2cc1e2c2651b3c08fc52c2c9760728a4290c83b62c2a5174049085944ca8630c650f19094397e8dfa20d9650b3338d5d588c65619b9621941d01e430650306685f193fcece3768fad93eca3e076a43993dca3e07683c67d5a43993ccfaa3e98eaa7c564ef048896993ad17646164e715c8495925cc6292564e331c8c8235764df31b8c7e35764db150829615564d7054a4cd934c51e80864cf02c81f9932d4f603a93ed931c09a50a64c368f88c192fc87289860af82b822d92ec65e70e60ff00d838283f64b73198c7635864b32548d6d92bc15207e64ab31c8c8e37b64a70378112155448b122848e0338571886c17216149b731aa21926bc9ae2e489b5928c5561508d127c7604324ea041927c3863dd8805926ccce357a49731d8de51d4cb1e2c88751924c8ee0448965923c0b204a648b1768df191dcc663218ed947dccea47d646791da4651d0c2ea832473f1d0873e2cf648730186e22bf64833c08fd191fc5d637c5083420815a2f4a47b3dc858191dcc6a3218de591cc8ee25a56ab05681b5079c1e65aa646f3018aff7fd8afd91adfca86a64673378ed9918cc062f450f723990f55d9c1ca83440df0378555518d7660399461037c0de04b430f0df830d869cbc63f143eb0baa1a50a2c37a7c183ea054828930ac96630a8961917c1ca7d9645b856a01e258645714180ba04c64532898a2e2398ab1884ccde8a8a212379644f3dd9fa22014aff80d8afd912c4221bb644707183bd910df4683f643f19b867650955031958666540643b380a22990dc02200981f990cc97607283b67d589f190bc66e19990cd2bccbfa2d98af1822cb668225e63738a20a7675dab76a9dde79887ce7a25dab90b9dca1f19da990bc7da1f29e5d90ac8a62af8b3d064caba3008f5e7bf417b05e819201564077278b720caa4050d5cb220d556b72c796b5909c42e1098755908de127898ad26ee641f25a895e33593fd906c0b201d8131905d8a22cf54bf2998a6228f94bd904cab62f99011903ca5a34c8cf5902d2d24b58055901c2d27fc45e758482c2179632f3018386854c2de0eb52db2a2a1512d8cbfa2d982de4b64adb2f98ad90a2c3120a280551e1cb621e14cf72d28cf5486ccce4864f232d88f2109ec27a8cb62a7293a2a54bbcbda4bb627f32ca27d882c58e88261ab0bda1a984ecb6284e5f932fe9f912baccea2ba6403341816d899cbf289962ab033a2a98ffc16615d63fb2dea0bd10fc41210f48d310a88d17ddcbfa7dd63972d9a39581ac40681a610f2fda10d35cc3fa35c63f71af9151263ca2a28988f626361570de83f60eb50f72ae90f505acbd205aa1557ddc40a7dd4ea325d8ea147fc9762fa91fd3c8cee21dd8f21876c0e687663f32288c062bcc2de2bc63ef8fb8fee3f7938d8fbd3963fe93e18facabe2298b8a3ba8b3d8f9cebe3e863e377c9e461649ea1727cc067275cdf2d98bee4415cab22888a631f8c6e2dd8a9e256895e0488d61699dede7908e1e7b85a37147845d41bda36737906e72a84ce69963df22888a62e189651fbc7ee2f463db2979f7d8efcf028ef63b730488aa2afa3b56d9de126d985ea76f5c9f2dc9c9d8f5cf5e22a8abe304a3d30de8bd1737da366a59cde12a9d458ebcc9e8e8a3ae3f98ffe4e591be4e360b3148a0b18f3c52280963cb3d786c98f1cc062bc63c32e28abe2298ef28efc3062cf61f787d83b98eecc128edcf6a0e18bd18ece1fe20263af327a3a24f593863fa91be4f763ab0bf8b3d8e9cebe2e287b682f63a33fd8ff24e1639f4dc88b24df51bb05691b98e6e2a23798d8a3f163972fb8af12bacaea233558b35195898e4cd063658c9d81acbfa81a638f008803606d601f0238ce2807638b59296423a1964d5cbc1ca5cb638734484f2336845e00884918e0cd9e7c955f707395f587fc15a87f637f10b842a202637b39e8c9d36acdaa327519f105919d8ddc0ba04a626f022a26d8dccc66117636f8ce84418dac15a15d6367022845d8d8c0d6015635f09382058d6c7268d5cd121236353405846d838c376838634f336852e8d2c07e117634742a903e03c634341890398cfc0f68ced03e42a633731d8ded8ccc6e23e9632f14e86958cac95204c63273448495313cc4e1a9632302e84958c7cd7a15a5fdf7f788298c6cd1e12363175c481ca50e631302e84918c3c0ba122630b02ea30734484918c0c0a203d62ff405a2d18beccc68bdce6a3a362f34438f8a20a62ef5938fe659162eb029a2c98b9c0ba34784918b8c88619e62df02984798b6c21208162d70988aa98b4c0aa189a2c98b3c0ba01562cb3408475374cdd232762c7468a1c72d1a1c58b0d11e431496f05185ea25b86798afcd1e6a862bb44f85698adcb8a3d341372e08b8a04d62b30189ef58abc93e80d496f25b85698aacb3a3f18fca347874a12658032989801)))) (q (q (q (ReplayFast.packedGroup 6 0x7e7a1f252e607781d8c9d9ade6f2533a6f60ff837a2fe942e1c68b162c78b229ad89419bdcfe253465db2fea5d97c1c86a7c166f32fe8b7a976c3fe30e63d30bf82ce1ed90a17c1c3167c162370de9fed342cfa62098f46342a0d96cdcde28f9542f3048f5e88d942e511a6f251b855e8f4a25e521863a97694ce1a38ffe532a10e21d8a7e0ff94ba08194060769b359bce5da87394cd976cff652163d33d7924a4938c129769fbd86ccf5e3049fbe3f38b2a3c0a3d221b50d786c8fd5407d01e4355a872fd9a859bbcb7a3ba8f3d7c2cb2e2c59f09932cec6333882506bc18a06b80553f4ceea3f4549f3449aa136acabe2b08bba2ef8da940accc240a541f932941e03b80e252764cb93295619baccd623366e7267890622d66c324e88c18bfe01a4665c3f1628ded40acad202b902a3a651e739a828647947332c8873203347db35e9c5a1f187da7025c0f16c919535ec7c61f39c0d077cd7a15b40cf07784960338b3d6fdccda35853df8fb93864f78fe24f55b1b251a6c16c1db066c6973e3f897196c6cfee3f7971d6c1d7465d08ffa5c854438bf844127ac21e27a94416bfdafe70f9bf66c65aff6bf86021899be96bfdb0617e9afd9b8d7ba29297dd9b7c03600981319b6c03600981299b5c34e25581390abc2860ab46a739a86a59b4ccc601a84418cec0668ce80f5315c70631566cf1298441002c47600285699b2cbce0fc66c707682f60f066c33358d697f4cb5e7f466bf02ca2499aec3fa2506533072a25694c50230a18ad239a82ae4088e9522fc2ae97d88bd9adcf5e05a8fc59acc2860aa66af9a98c2a2ac66ab013803206d66a72e08b7a2ac498b2628a2d9a8c67219b94398cee33a10f669f059858589ae26a08a669b155854602e8499315e046816a2de31586a59a5c40a27b428b0e882899a4ccae46788b644c90b59a3c5320d081299a2dbda1639c09913cf769134b072c18b0e24666870e48f76583a38220142e32dc82e1854cc06854668363c8bd199fcbfa30c667b2878a2623d81f999dcb8a3d1667302a85f611d4da3368857999bcc1299acf6a3ea666782a9fca48961db29ca1d9975ca6e97566633c08fd5997c2ca3c085863688fc57c1c3fe7c1665b3dd8fc5995c90a22d66531f89509369cda615f43bf0dd883e0ef664f3f99721992cfe65d766470c18ef21eaa425979cd4e3509679895e0aa7f2a5e52c0d08e89591762c089f940bc1ca7f2a0aa84d88323f48dfe40b664300f804a07e643b28fa439486cb824864adb2d28ad9906c236906621b369a21944aca7244a5163291916184acc1284a44470fe84452e6ca4a2e65fab14a9fa91accb4a1ac655306fa5516b7cb1a6b7663f3ff948d98ecffe5f8659707281c65cc56ff211884a5bf62c7294a6328b149f7072a59627d6637142869198cca5284d662f3ff97f198acffe5f951af07691ad989ceee3d356535628555507d41e0399651988ce0638287d1981c1da981661f3f997fd91ae46a871661b29381da380a2560f065cf29aa5cd985cb6e582522303b9221984c04201388a607e8a2184de0aa7f281ca0f083be2c3a135983c2ea0f0660b339844a37b46530718651958c08a958660721283c1980c8565d261cb2afa1c997fca525ed65fb3468e0d774deba7748596789644b10ba449548cde23eb47831e0952197dd04644e54c707694c597cc9d22708a1d97bd13247265eb0e98bd1979c1ca40b430f0b0830d40bd02e2c389f9978c1c6876619f0dda19d977c9823829f79976cef63bf9f1a3ea65d7039822d91ae46a46865d30ef862e437908d46bcfc63f28dfe20ca2560ef8b962e88c1646b89f57decc9e7d79f79489c1ca489497325ca0d1895d08e7f29176468a255867c1c68675ae36b89d2212a9d75973ca4e5ed5f032cb83027c065cb3438d618dfc3868df65c71679c097f0c8727f0552f1da878254b4aeb0258ae9970c4820356573211a5716dfc60a6df65bf7c68fad96ec2f621183c196dc71a2c79ff996cc4b68ba6443063a44196bda3e4ff65ab1c98fc9969c2ca5e265a30318495967ca3e5f7659b3388cde441659745e90960ed658b29188da076a589964cc7637a658f3238de9962c856380a0b5851c8da85151170329115961c0b201565830ba82f654d657f195867651456bb27296b98dcc08a05685c28dc857d95edfce08b57375cd81ca514652394883bd95dca6e08c657321296f595bccca81e656b7bf8991959c0c607e4b4f22c8b4e5abca365ab4a072818b3d93ac8fa2cf4b4f93a8b4e2f98ad5913e44e2f458a366a996208798a127cc1ca25d89f1958c5c25aa5aeb3c088626ba655f1199741956ced23ab8c9d94ec87235749b3299a53a26c65132dda51127cc3c27d589f1913cf769138806955cda626446531948229954c1c2400654f196951527cca4227c654b2ca8fc51c7c71e2cf65473188e0d6accb666ac65432dd88e62a1895d7bec8a67be653f297823194ec22a459d05a4596537413822d94cd04e) (ReplayFast.packedGroup 6 0x80985ae3e4845e7069bfe3188f1a3299b9a1b49c0239a8e8e47e920a811a05a016a0026f98dbe22d800601986a668887028c84ca78099c1a01b8e95315c58a7f849d70b89c120ab88fe9719bd21279c0a16b9bfe14784f26889be601980a68bda5c66f49c0a16b9bfe1489c1a13c9be633f82e2704851e688849e4639c2102bc06e02b42e39719bd21628cf20b89a228d39a3627542e33159c069719bd21629fea12782ae23f82e270886ea1b59b9a7029c02017832616b82866ff84f26f980a64724c579719bd21629fea146a7710b8e5c66f4858a7fa82e26f984f213f89d79db9bfd0b8ccb69719bd21629fea12782ae23f80a60b89b9a017832603e90424479c0a16b9bfe1489c1a3c689d52ffc28631542e332da5c66f4858a7fa849e0ab88fe1b49c0a70085ae1c19bfe1489c1a3c68cfe8b09f8d0abe5c66f4a76a688a7729dd849e14884f21469c1a6f99c063298cfe9de9c1233c809a2338aca0ab9c223c682e21b49c0a7008f921c18e9a8b78aeb81191f90b8c09a33c82ae7088f1a233a0362ff82e26e6a6160c9a68a55a42af0268cf22338aca2ba86d66e69c0201783260a182ae315905d9dee7729719bd29dd852270684f26f98cfe9da9a22029851a701849e019890a702918e708a2f71ba86d66e69c020c98286472c0fa3159035463c90a3298f1a3e4940634f9b9a47286d2463a2f670067779719bd2162a7768099c199dde76a688a5c66f4858a7fa9c1236b890a9dd86ea70886de7029c063e484ee3e896599dde76a688a5c66f4858a7fa9c1224280669dc9b9a3a5dfea7048cba8089c222b480ae44e82267028f923a68e963c68e6a70186c670067736ff85ae702676f3909c199dae5c66f4858a8d39c1a9da8e426ff676b9719bd2162807e68d851e33b8cf27089c12097a6de04e81b60c882ce2659b9a97dcfb201b8ad297d433b02d833a04a676724fa40604b5f5b1429f599a2c9ca9a267636f49be21689bd97fdc08e2329ff64ff5c1f707a5c716ca5c5707dc1e1669c6968dc07e68d675f2cc8f3d9a2c90e705623334fa23203e62c38b08d3d987c51a20956133c494050e0c382584a61e164a68997de5f60ad675b23f812d9d5c58a37c56130e09bfe6f485a670243830e0858a9d4808a33981b66388f6737c8dee3048f667bf4383162808a06da75289b83820eaa75616498e65846757162a26e63a96137bf8d8a9824383162808a06d83829d4961237c67539d3a752707859271a675316b8596702674f6ff9c3a1689c299d2cad201b91e59d1c40a21d640790188c59d0cb823bc87a685c673f01d812d9cedaaa2cf673729ca1ba071904e4149fca4538b060f049273bc8b8a7cb89263d167332368a4a27e672f2ef968d9cad962657870664567276598f9266067233d886b59c7c10683e671b3ba91199c5ceca9856657356a6559c4ceea820670f3baa1815adcb8a1ed835d0d4c3525ad89528ad64473438d65226cbaa2cf46532269fce194489b212a4451aac89a1aa91b180acc120e1a02a99b670b0399fd2225822d95dc0e695d63d30fda3d1870cebe3e8a00a932a1c220962373048f5e4fba2363ea5c7f0b79ff1428cd9a264435722c8dc271f42bb0ba877a1ff41172e0a0f503fcb8a05d818e0d580fe04582ba0be90a10d5c3560d866572e08969972ccda9725f8b32ba65535fc3923dd8866201400b3408d7e1838009314c5d61739d251dfe0468069f8a314877d9c1c53635967037719d621829b6d9bfe6fe72984c66b866ff10c84de6b866fb6e19a122429b8169edde22429a799bdc90a745661f6ff9c2a1669bd595cccce379642f3fca61d877e3e6932a1dd5d4c84620f975156bd48e196971d566c65a5c8541719c947d197e42e000865e19a9415565e57256695ae20e9595566c83621095999adc37a4ad92b27d143030c0921d95cc83e95c662395a8bd1125c4960ce8571964cc6296456fb5c0959e21496f997ecb3e7d3a5f997be4be250886d92fc3060bf886d7c0c2fa7c056877d389fe26456835a196815a2c3861fc9fa15a1d6865a2a4433fa80015a1e20a5a1a35f3af9191882cff600060b782da1f37c39e9e3849ea182ddea67ac8e3e7ad56bf5afa20e8829d895afdcd6740859672e47ff0388b521ffa0e1534c02a1b054cf13584be72854cb3418d868eb50af01c90ae22d54bb3d7a4bd52bc52235954872ef8fc9516ca5e1acc8b21ac54472368a4a072a0b5358cc9e3589f5e3a986be5af542f0f5a35d501c05e32a890a2b488ba97b8d3d0cdc34a0cd8b3d4fbcf5e304837a0ff871a2c58b1e2c88fc605a8941493c3fa35ca441492d24a521428b0b68289492d24a3ff94c9492d4d23fd94ce8438a322dea6b6501945a20fa06a4fba0e242391f20ba942e52b8bf60dd924e4928f5e3ba968e37f9446195a4f6839a62252e546f1ec844a5628545516d46e51694d33fa94d1516e6b650182ca51682f63da924e4928ff6533a10e5a38eea28c944699b987e50b8cde3a794ae)) (q (ReplayFast.packedGroup 6 0x39f8f023c893354a3d28e4e352a32d9a3f14a3cfda4e5528b27ea3a24e352870dd82ea90c528321a820a0c5a6c949bc2020fc526b4a880e64e94d7b7168d7a71147430dd874148bc126356a3dd27ec9fa5b74f572288032014804e01092c23aea40927ee06a48b89fa9bc92b527ed22e4de89fa49aa10e28c927e3d5a7464914f572288eba4df8be60ba89760dd8b0a27d8f5637f968d49ad3960dd927e3d68bea2c29b9e4914b0b0ba8b0927ec37648b937a49a81ca4dc927e0ba8a56832908e45d905634d89f949ad3722de8bf2704924527ed36223680e627e8e3208b522f4de88a24b5928e49a883e0dd96de2de8fea7069c064a8926e3aea10e3bc93c64a28a320b98dc642191e248b81ca51192824a154470dd8c1a25da176904528334d92825118dfe5a65c1b4a396de81a87022de920b3ba9209704ca9a30c5c0781a96dd4a3cffe4b5a3d29bc928d6f9cfea4a8526b3ff92c64b5a06a49a52eb0bfa3e9312cebe31252d74b5a6f25b748773ba887668852d73fa8c8a3248c9a31f8c6e8eb92d646c908e415908a687937a0c88b7a85991e228c91be4998eea0729be648293a69d092ea90fa1e94b5d1be4b55be70ba81ca9c2487745a83d221d5b8f2fe838687253c73bc9a214efc3fa0eb537b4de93c63fd93bd4f1d37a46f8fea4f14afb3b28af9689c3928724afb2dc8af9688cb7a90a56e7707a7615b7cc923268c6e3228c7e8eb56db2ef8b3d5b5ce226e34c1789a8c15433c2ea43356d32fd8c315b2e03248156c732a890a02b51ff23688b247f56a30f5a4cd5a4c9ca90156831b88f3d564da2268987ce68a51c31058d02470558f69084b672855133d79fc1474cbd226e967d402ceae9c84afb0b58af92e7c2d69c54b9b07ca6b92bbc0e62d682ea2bb8f1e4024b132e68b122e7a0c93a5cb5e79c47ff1ff8e96474550f21aa481402c1ca0ba8a724029fd1516c2ea071945a0f15433361a54647a50cf2d780e62bb4e970008f5e4338bf63a591e21028b1e887a0127ef4e974338e96475e5da2c5a2353a5c7fe3fd943256391d63a596c5475c7fe47596da07290ce81a950e0ba8f5e34d96d225d8a4219da0d22ca8f0284a97525a894370dda521475d0ce2fd87fe3a5a5125b14e9719d87fe433a06a5438c2229c8e965a891b2423905697896813a5c7fe433a06a54382ea30882ca5a4876647581c65a047ff3a590ce1ff8ebe8fe4e9700090ce2dea5da3a58fea5644e971ff90ce8fe8b7a3ba8f4e34b8e7e000a06a85991e25b7a2662a196d63fa951250d96ca0398e963b296e55b7d0ce81a8b7a478a16628c87fe3ba8f4e3fa951250d96de0ba8676072902e413907208ba70a038a1265b25b9b0f582055b5cfea5b556f30398e955bbdffe7378cd624e8d655bad6ea7829d521289ce95bad6ea73684b272956eb12984ca750569782c86f126dcf6281b89b5516dfce87650cf0008ffe433491324491714bfe4f628f8b0e7d950cf43396ee46fa20a5ba520b01080520c7a42947ec0e623681ce292822e83189f943bceea2e0a5e63d350cf3e091f9408d4ce6964e8f216a6c5210ceea3f4a1b63f247ff4bf87fe43b875e5168b7a40887b6910a5da2de848a43386865648c225a080025a5884211995121918eea74f886e9968dfe2dea1664788a323a394365b780e248256e374e9b421829d89122e31a9cb8489516d2fe47ed1fa000542b3468a1a38352ff46f87fd472c7268c6409702588c5408c79e1ffc7fe408448f123a31a3bf9fbd1ffc7fe43ba06a1ef4e972f994591ffe20a1ff879a54347ff47490ee00090ce1d7a3ca5b88b524bf958e0ba91ca5a8883e46c87fe4229432687833203b96c67dd8e95472c6ae3da91ca99b52ff84191d1482c1ca895a535474c0023fa8ff65bc50ef1eca20a43b80023fa96f143bc0023fd90ee2fd91d27fe8f5e3f38faa3618efe4bf9302956a00947ecfea3ff96ed474c7b243b87960008ff647451d7039a0ae7f451d32fe80023fa96f23d791923ea86e61b391ca21b93ee0ffa245472c3868ec518f102a13d451e0c608b50ef1ec902340880013a3c2ee2a18a8e5b294367f490727f2a1aa3a350233fd8e973ff96e93a3e5da5644dc3361a0ed32de67a0814ca7272a041001e5c60018dae9d842af3359145055c0f229c80f9001c2ae0018596168858a7179c2a7fa8522719815638f9c61315c32601780f9055c08a09b89ca50a81b64758c0605583ad0cac8c60ca9ab22ac47372cf873693949d702390ee59f48bf106814602890011a9cad232e82864088dc222f42af32e800616585a29718dae162a76270a808a0ab849e146851e14884f27129a2a7199bee019890a0298cfe0b8860a6c3815208f81b62659f8a44b805a442a04647490428b78d3e1dd80f90b8c90a0198dbe9a442af36ba5c69d88006168858a8098e3a7194007971858a6f482ae23f82e270480067019c0a16b9bfe1468ca61b79b99001e5c66f482ae23f82e27048cba2758c56708858a702808a) (ReplayFast.packedGroup 6 0xc998751e6d8c20c998691d3c4aa01883268d1a6cd1d2cbfe40d43477f3a1b9042c3d6042824e1e6a07e21ba65a2ca8f7650b8a020e1a5e90cbcaba918410b09383d61e6a07e946824e1a4942e1e68a0a0f5824e81f872e042832e0d1842211496791cbc04201381f90d1d42e1e68a0a04283461e8872e153874a1d396d91e8c34604283d6093879a30b840e1e8945215343471e683d6093a43650b80b25cd83460f5824e50ba4361e680b25cd8bbe282a3bd5cdc40e2a1812d531cb4a81c472f1ca872e5b6532f4cb8a6629894a14cbd49629d98053eecb323f08a1d1ebcff6578479b09383d6042942e531840e1e68bc63ef8fb91e6c79a1eb86911e6c79a0b282ce4cb868e1a4844a5a997354cbcfc62c78b3a4cb57375cd86911e6c2ce21b879a1a3869211286ee1ce97374d1854d531c10a50b824e0f58bfa1a3869230c844a2c585be2858fbe7e68bd2933a5660e1a52a1535453054a5654cbe4d60d7531760c98363f897cd3eec15299e4b375f088b25fc410b0e8824e1a4853614e83d60428b162ea8b2e2ef835e1038b36514886d2cdc3d6093810a2c5869214d853a2cb835e1038b2a2ea932e996410b3ee8b3609386920f5840e042a4ad2cdc3d60938fba103869214d853a2cd9f4a030a4ad2cdd4c63dd824e1a381b20e18fba4c5824e1a381b22ac83d690d840e3dda4e2937869214d853a2cd942e2878bae7c0835e2c7a659531d4c60f5824e3eea0ce50b81521a381b22aca1a699e56fb0dd8651531c24e1a38fbe06c839a4c5c3a605a4fbb09383d650b8bfa0548fba30b85be28593153eec3d60938bfa05481fa03080ca50b8b3e83383863ee8a0230c5453946932f81f8c314c5c39a4c55327946886d4c6d09e01884353a4c46e3a491994c5e67a3ef8bd11fcd43a3fa8ffe5148bf651247ef1fc87ed4c4c5068b9530f4c39e5238e9e554c3ce163889e4d4a9c39285e4ebb5cd81c653148777e79699058c20e5b788764c58a7e2fc8c3e08396de21d931622a8bf22299f6e2af804208e81622f4930e3d78fea4cb487721d932e3fa930d21dd6de08388a22fd8f5e872836a4c98eea5a6a10e2de88763ae916a6888dfe28c8a8e2a192a64c688320b993122f98b4a0ee88b2421908e7d091f22b58e7e48da0e54c9d6fa4c943970e5a3955becff64c356a30399ad5583c90a6b9523748d930e196924548dc65619d9235511c90a22e53eb815a0794f8c1520908a0e031820140ac06e40a47332ce87314f5d5965be49eb18089e94f1c8669a153ab019a691458c8da458523b01c92394e9c1665a85387330a7494deccba9b9535309ca68d4c0c04e4c0520b165920943ac5c643a534b36192054d1c236935533f14fa6d502bccc202b533b144a3594b8c8aa4b85337173a3cd4ccc5da89b417305ca555369c1723695323381a5dd26cc66a26c5307008a4a5458cb4a4585303012a0fd4b8e61208352d70b7a4854b1c5460d085494abceee344a2b549dc32603e526f3038c064ff523b332a13210f520b17a81468c750d7435920a73684ba748520b12b84a279050d775d9d421349ca540bd3ea4fc8a6655b4bd732fa2b10eddf122ce960d083d6de2f5820d0bfcb1e7ef420f08383b63fd9345083d0d60ed820e4b192ad083d26e2f5820e0ed9345083d26e0bf83b64de820e482a3c249d8b7a40b91e248e502f3bc81ca295867640b904e08b80e203992e29d09349482c2ca083d26e0ed820e2f59331083c20e0ed92c64c1420f0108c7e126804e435820e21182fe49b8b7a0ed937a324805207692c61b0886e6d69b2a1c184666d792e21ee92094b1cbd649bd0d64b583b64de935249b88624c892c64ce82f64e18be24eaa606423917693e526f4b583b64d4a71a0bf50d74b582fe0ed90d69bc9351435e70e0bf43572e089650bfc35606782fd2f8cf7622a8abe0e1a0510d5c3b64d682fe0d593d60ed935a8eda3ed0d5d3b22288c8a31ba3b6066840a7dd93e24a8930237d939e0d593cd0bfc2fe0ed935a2f5cf766e342ff496937a0bf81ce4c942ff01380420808bd64b3925a0bf92964f5937a29483b64d6a3b64f88be230991a282a90d637fa22a4ec8c0e3dd9a25435c3923dd88664354bd70bf937a0ed935a4f5925a4a583862948f768728bd630991a2895a63237f9aea4cf885a4c942ff49683b64d6937a22882fe4b381ca81a93d62949c9e4f3a1c64689fca895926e4cfa5ba4e3526f37f9ae90bfc3b64d682fe0e4804e010886649b52d73228c923268c7e31b8c228eb52c30688de94a3c46618d9d314a2ddc276585a673148df2fe88dd27ecb868ef43b70ed89fa1f088aa3228c7e383a1b23fa8aef3fd93e10edc3b649189fa2288c8a3248c9a31f8c6e2bba3ae72aa4de4d8840a9a5a21e8e79c79457c3769624aef0ed924627e938e34c936272aa3a10edc9fa4e3937a4a2a06a49f928e22a8bf62af8f5e2f4836a2958032010a6b607282ea2bb83b64d8908a4238d3645791764dc897688a91928348e22))) (q (q (ReplayFast.packedGroup 6 0x1d824e0a5993a14f881e923467b118858a0118aba8a7994601c8cca81e90aa016829e093829664e867a02c8bc22ea80764d483ad19eca326518bba2c98baa28885d665489e226788b623f9735093d806011422723f8139011c67a6529866093989608680a2018822623f80468cf9c11011c0460a5993a6198bbe2ca8789089c46219e994a619824e625821a028829664e80461628bbe2ca822665189068ce878b12a99124ce8fc9089c29664e8046089993214d8d6e3cc995a331824e62598660188cd67d6a7066448d0612a9442655424f0899932093804608999320a5825264e467b011822664c829664e85361a482266d79931094c5361a44047619994e595994e094994a0118e226554253089993211885d66d6404765382520849866137822664c8046118829664e8abe2ae8ac62c98b2e2c5867a48e8ab2069818225986924ff850231ca36119ed94e094821261984de011923a88b425361980621379c1242a903e08999320a5993a388995609480f602880a66259912140a2bd094d6566194227089994a09485ff38d9955094c2266528252396994d094d866089994a08880621339c1242a903e2ae8d06094878a109802e64480a603d88fe241a6ea6514253619822665280621339c1242a805a1188aba2c98b16654937a6518cd602388ce06ca41d089d86601884ce704909e43990a6089942e23f96566539b2a0949896085867a17f991119ec46216285f619e9caa6538d060a5993a942878a3c28f3210b8fea656a2fa64d425350b9b2a23f804628382522ab5b2b619942e595994e23f80621339c12426a0460a5993a71e995550bd866133806270490aa40f942e6258046090923a88b9c4548ec4621629239011d8666ca804665399433959931094c252638404764c80621339c1242a903e426a0460a5993a650942e62580466559c5a64485125274047133806270490aa40f942e6259c1a01690a63998462162829664e8d062839d3264480a603d821263883a262f8046727973648ec996272923a6515c9f118858a2b08aba3558d5a24e994602b995a3b68f8264f889220b404701884ce70490aa016829664e9c9e24e994602b80466565c9f133806270490aa40f942e7275d33144a2bd650c8fe6505c9f6259c9e72ace4a6545c9f2748aa62839c45650d9320a5993a7279956341994244887b29425943118843217745ff118858a0a5993a14493e2472989665085fe8b85c9f01884ce704909a811829664e9c7b71699121448d124488e1e6545c5b17ea5b1706cbaa2c58c316cac29664e9b2a14d994e1188e3a17599516cadb2a1a45c13118858a10d5b8f34187896cacbaa2c59b8d595caba595424f09398e14eac90a4ea446311894866ca5b8f30e827e30c5b2b1a38461521c266638481f0d098e1118d93264f85a61ff429710c8462644842664f9b2a64c888a16984ca5218d1270490a6427906a439881e19e829662586026559c1a1e2cac22af8cce85f4297344993e64c888a0a59aa21c085161e29b8e619481f63899327089896031993e222881d711ce326555c2308482160879866652807602e85168ca481f344849212685161c098661e283262075c136ca9932132993e169843610e9c1232f9951521db2a64c993e16984325219c1b17787fd521d4866385c132ae807270454872aea01e52198666539946118991202e9b2a64c84ca64f85a632c843a429906a01d825a0e898be70688fe04b874f0c8874d706db2a64c84ca64f85a632c843a42a805a11899121098ac22af8e2a02b99566568d1e86354876539b2a64c993e169875e10c8aba0368556521890a704e01e6515b2b64f888e11899126ca99564c4986634784261d78ac22af8b262ca8b167048d863278cce3378ce2653995a3d299462598f1a24297bd704c4626449b2a655931261984d6654993e2ef8baa3ea8f8e593850a38e994d701cd863835b8f0c99ae56d7c27e6385b2b37f9aeb2efa549595c8fe242890e65196ba652548701884ca10d90aa40f84626448e2a50b99568af989550bc0a208580f5207c3a262f479324296551d3cf1e2258791118caba6ca9486118874e04298e11d3daea50b870664d8ac21c08ac61b0993e1f090a6399881d118c4621d3980709698e11d3daea50b870664d8ac21c08ac61b0993e1f090a6399874e207d93222285a6207474f6ba942e1c199362b087022b186c264f87c24298e6660144636ba989602a942e1c199362b087022b186c264f87c210b90a639984622c98b2e61980d66d7874e0859932601c68e16285d660199511d3c74e6b95b5f2af8ac683e542f64f98e26ba90a641a909a81184a6223878a0e898be50b8326619825a689989602a9f8e11b994e17d993214e86916d6ce3e6545aeb6ba8aba6caccca32f994680799516bae6ce01a9ae762f9ad70e898e1521cb2a5215a2701d8abe2b181529615807223a08d5cdcaa6526994950bc75e9124a0b282990e16898fd282c5b216699511e8d8ce) (ReplayFast.packedGroup 6 0x52bccda52b43df2cf80c303083dd595cff23ff971d570cfea5d054f753d8ff63f6972153dd71e3fa9745521cb82257542f3ffa64d507c7da710502f0c9902d48ed23a69651073f697d13b0cb6e4418ec23cf522329a9221441ccd6334910500ac02a04c4927991a3c2249523b48e9d61501c84a20e95c14e1c60a1869d690fbcce60fb537b17796be1ff49273db8f722ef83061ea8b8a7cb90ee5628d0e24952776a284c6786523b1379ca1471cb8a8304e1f4718e1e39399e9471d9fa38d99e544fc7b28a450e70d0813911cc5fa11c50bf335a6c102ac0aa9414fb33ec99f1427d8da67f8ad26774fb367f8f1a66c467b17e86793a6c5c61ff4cc73e499f532ac42a2b08abe3648ce6327478b12e87892ffc4f64724aeb2b08abe86b481f44fa31d1e4c73a848474f2b08abe863474b13ea31119ec4b21c184733408471115c45a1ff424f11587fd011cf9261d40036b5993e093993201198fe2f08bbe2ae98be19e8002222881a204993a1b186e2202995a3e49952176a01e5a78ad2651400319e98be64f824e64c804663f8bc22ef8aba1d2844a00085ae205995280799461d386c61b8880a6568ad25e1474f64f867a01198fe1d2844a000881662f8bc22ef8b2e2c5993a1d3994e8d398660d783261e48aea54e474f64e8aba093993264f804663f874a112800216b9952807867a3e08b262c58d2e207874e25689d2922474f1d2849e093993201198fe1089a2662584fa644878a42f906a42d91322ae993e112800216b995280799462ff89026528262274874e8574bff2ae824e64c993e01198fe1d2844a00085ae654a01e651867a20598be2f08bbe5de80ae2bac80a1b59959207cd2e64e98be01198fe2cb8b16619835e0a5832659595451d2c74a19ed93e093993201198fe2ef8baa207995216b867a64e888a000844a3ea824e64c804663f84222af8ac659384e612c84e2653991261980ba689817a6259c22524467b62f881e654824e64c993e16b804663f86c664d86e265687fe011867a63f481f62f804663f8aba807994620786c61b899364e19959207c04663f9332176993e09399322ca8b2e64e888a20786d664d8aea8d384fa65399121d587065d78ebe3c797592bad8be01198fe20786d664d828664f824e64c993a2228aba807994601b93321278b2e2c598660d783265578ebe0aa955a4178f1e2ff994e13f9911207d93e093993264e888a2aea01e651804663f933217698be2cb8b16656881e2b48cc2554835e127824e64c804663f8422689a34e13e989665399123c6878a2ba8e99207d95a64e824e64c804663f84222ef8aba2ca8baa2c5832661998e2689825a625881e651a016807a29e24f8fae6538f4a6528f1a08794dd207d8e20c998660968322656804663f808a64f824e64c8bbe2ae8baa2b4881e6548fae16b87fe112812a59a80ba12c9911207c24e64c804663f84220c998666899896638825a2ae8ad2492821e652832217689d28d3a15e65388fe3c690291e4cf8a64f474b64f804663f93323e3995119ecaba4e1994606ca4c513bc44a1ff447b12c870658943632cb8b160d783a20d842972ae8b262c5896625a89ca931424f01198fe173804663f8296808824e619804663f82961ba98be017849e13c851a148991264e994e0298cfe13b9946242927640da04611e87061b5993513bc0a601198fe1ba98be0178aba80588fe1b592761d299350a5c24e01198fe2ae8b262c5995a0a584ee12784f21468522644993a6538caa3c6867a931a016272896919ed94e33f9866029804663f99462428d3e471a04611e87061b4993513bc04663f809265698662c98b2a2c59fea1b7845e651993a336994e3d289663c684ee1e4429701198fe0a5993a146867a809994d19ed8be01198fe0a5993a1469fea6518ad209398660178aba2c98b1634b890a25996c219e83224cc99521b186a664d467b2c98b160938d2e25998662ae94865074297093986662f805e01198fe2ae8b2e2c5875e0c9835e0a5849e13c8522644994e0298cfe32a8f1a501994680588fe88c429709398660c9804663f8aba7fa99462b494f612f84ee644a386653424f0a5993a01198fe1478bbe2ca8baa2c5881e1ba995a0939a368d38c62339994e3d2993e3eb99523c68f9219e9675207c04663f85ce62f829664e804663f851e2ae8b2a2c59a368d39fea3188cee65399466568f4a2b48f1a599867b130a312644429701198fe14786e265686de62f824e68d9fea33986c6651995264f99363e49385093c04617398fd011dae663880460a5993a093853209c8691093c29664e80460d0867a625806a093994e64c84d201d825a704909a811878a644850e8dd478b33fa67119ec24e65399420a5993a01185ff08d846314c8691093dad609398bd10ccfb229780ad093c24e011829664e853e10c994a254881e04e443309380462aea29e651829664e853e118843219e9932177878a625821e4928ad26568f3290085fd1e2c046)) (q (ReplayFast.packedGroup 6 0x4b5a4c58a9e4c624e9ffd0c0c13204e8b8a0c0629313a84b675851e72b48f86479628f0889c6189fc3d6103626f67499be2b498cd89ae01a00262570859a293fbcfee53794db3fe94d93fbcfe23fb4fdf524948e3f7948964ec3867d840cf3448f3a03345ef64e85ee17a9b751cdc0ba01d82621cd623788d9a4213a9cfd88dc4d21339abd563d58e13384a2696623323f8aa54e9de8a4e99c69340ccfa3409d61886cfc6883cd22126620b06c87fd87acc0e0d961db5109d65874c8fe23261c308882166da61b708481f986cdc2a86bc3a60e68bd1869c42a7d7a479860e1827878e16788618f0c9a6b1860ce4a38c9eb585fdbc60e89c6985ec43e7a6615f4cfa15d85dcd9e858c5ba874615f254a11692c813a3ca8301851cb8a4d18eea8ea6133145949d849c0ba145a1155b1c6ca9314b7f24ea035253e6d22df96c51cdc33a04c892e2538735845c076098a329525ca7652560ff33985d268d60ef12ba0e71df909a10f54972988a6a52540cf3ca80cd832c6469a860c3500865a5674fcf3dd8fce44689fe2c78c3182cd7565c6846659160af2839f69588d622591864e5c660a75f397ea22c97b9508d42219d867259154235089489826c58a06d608f01da48d1a5c58a1a5607b2fd81d581de2a66038a5a608607329694b181be06e8c581c6076948181bd40257381ce567556703b94a14fcd3f203a9565817cd92886814216160572e29ae56b5ceea9a99ad5505d41658f5f135728db65775b2b0dda51560de21a81756cf5b39b2a60d56cf36e8db65b3569331a8c8637a52270398b5e4539a1e5a44e875e1978e3a1979145bcc1e404908645b9225798c00671a40df01d80dd5b0cdba36f97d55abc60676256938588e952d3dc6e1839c092a0dfd689f41ef1b5993505fc9822a081ee05f46a701b86a5244cb4e24496ad1e0c76a1e051c347090c52becafa4235687023969156bde6256b55972ee9685263d8be263513f3b1913d511ccae51147332cb87313dec0625b04ee73de95953a7cee63a753a709193a5329c08e3294257095a07d3d9c1823d956537c49651814c7b287040ff10080fd532ccce53256872eb96854a1ca424a149b726d8fa180ac0da9bf4f7f3dfa0290aec83e0ae6043072a5212bed1762be55a796595a607395f12bec9762be601356187665dd600b19f87fd651c8a622a9945800c31a12087555adc72a9114b9f2db8f3d2beca3684542d71ed8eca8298eca2e782d62be87b65ada28e2095fe37d7a0757f0caba966a0397e6cffe3fa9835614d9423fa98517e3ca220835f8b80c8de97d6c98a2a95f131098422150576f0b2976d7c0cfea5eb52ff3f288324bf585b3ff9859377cfea5374dd33778dd179cceae8fd4fef3fb94d5798c65619d944d761d5a620e95bd653ca46653587b2c78b2261e5d333dca69d738cfea6165cd37ef8dce80b561b6d0961a7625ccf2199f312cee1822198b3a8265cb309a895d72ac9ba2738bd1712dcaa71258971ba85df177989572ac89670a5c9f8a593796ffcc7a6ff4927249968d71ed67a5a35c477e78205710cfea536542319d866e5085c233fa97a9706dd6238e9d65704c8722ef8d0d700cb823cf5bff3218e0d6f4cffe6f452ff07692fd6f4cfea5805b5f3ff8fea5dc4f9f2fd969a3d78ebe8fea6ee3e787b24495b5b152a3321545b2b36f87fd320cc823238e0d6b9ceea6b5e29a8e659eb9148aa9433cbae2f18fa5246ca722d780e607290ce3888a72236a73245c917a453905a2468e5608b59e73418f4d656ce2678659571f48fa5654cc0a37881d5653c1da851594b3368cee3d2594728b820d065c01e43481dd05fc17e06559433f9a62d60bc5d61a2582b2fe83fe30f57cb5f2982e3fd982960bcfea46f982d64cc1721fb591312b9d4d4a2d28a64c859a644593364c9cf964fdb1e73585ea72e593b77386026ce59373da880964cd28a1649cd9644ddc21639e1563fd8e263f859a1699bfd63fdbd61649bd1638dbda702858e70a58bf22988aa287820d625c7fe5afd6be62598be16485ae73358bf73885a272c58975afa20e16c9e61619c52a8095807187a47a3ea57532c6a75d531cbe653155234128da23ea54273329441507d41e7399dae1639e01507d41e76185a672d541f16685927344f633008f623aa8fa517dc5f674d541b29688b226b4d6b3438d690bfc2fe1c6457315ca31135ed41a36d94251f6cc0a54847cb35e87da50787ca70055b72f18fbe28b55971af8e7920dd75256d883656f53d756593d6601884e21695b9601e60256c54eb58994ea1de876254c4f070de9aaa3c185e55d1e55a58ae0da80249172ca9f4e62047132d7914e687871224552a721992a5080c166080562758994f253a94f9589d62a5898776592562b1d994ea58a573733985d268d89c6174a0167fa852225a56c332c84de7bd569f318a3353a7ce9e39e566b023926d570d42e5709719599c42a994a379595d1f2398531f595971a3fd973d4c2d31e3ff9309) (ReplayFast.packedGroup 6 0x668466761da1ad081deae3859eb1057c15e06c819e1a38205057c20619985ce05784f21a1415f19982064cd8ffa08186661a2851a14785ce0229336108a5629aaa38e06d9f46054815e89d9d5a67a91429a9a6ae2458cf249b51437069b069c08e3a772860a6dc468b199820617393361a28ffb09b9d593c5ce2238e9eb5199c6660818f163fe826e9a994ce98d850284b4ffb1998206533850a7564fdf76b9e6e1679ce53e1d44e3fc9449199c206533866609b8ab23c58d5a9a9a1013c5e276355d1423559ce25fd4d573fd9f69199dd5a0818666099819a1ff9ade6f6a176707466789d8666354cd523fa8ffe4f64d534e08fe64e4466719982065338d463549ade14d868e06081a616e8f163818eea8eb8ac23248f6e35588413c5cd5a3518e0e428949a6a94d5735592f239e4d573cb8e72483993a21b837a6aaa73a2868a1286b83e1199c2064c79ade85d8d5608f819a1ff866623e91e6391860a7724d576b78d06081a17689d93de53385361a38fde06081a63fe8e063c58d563e186f210b967a865a02e3f292f32b0842e1bf86b61af83aa0e783a2753886d3e1cd564bc8c963e152f33418d566168e062baa19680b8e723f2920e64e886e0de9aaa43d92f20ea83a2753c16a8d1585b3db967a3e1d14a9124f173f79ade3419f1e4cb9ea279a9eaa3c58f8661697fd4cbca724cb4ffb6b78d063838ffa4289aa73dc8d65533c6860668691408d4ce4089d4d533daa612a94ce7395aa769084a66a95d5b7569ea238e9e9d756ce4674dce527ab5cf30cf83ad6b7dade7a98e167a84ffb2998ff96b7ce2e3919eb5080c0c608058276b7a655318cc62124531773c9e962439ab53fed31629497c63fe982573cc9022419abd6f4e31a12480360b295095b3d6ce7ab5b7709781396c9dbda6fb84ae719523b6909ac21679a7123ec8fa7a8461b7ac9dc61869b6d188ddba73c859e7a24617252861604286212d3cb4e48e46671999d655b3dcfe1679dc52d3cb4e12b84c669055ab3ae95a9479d1e66dc538704283ad479db1e1679b3904fc13e8924b4f73f9abe12a9d61188cb4e6fb4617188861675a8606773462376e9e8e1839d59185c6221859d3540cc8b26064d67670a1ae718494b2529d6a74d861a6c9494b25293861839b75252ddce1899b3923eddc21679cf9199dca21679d35134c39a7d3a321081c206134903278744d323e894a86082061348eea78786663418cda359a0268b891e62e0819a3d18ea650b8aaa6f4542f381a3ad23ec94a8608206134a27623e9e1d4dedf9a5f58fe65f348fb3ba90328cd84fe23e819a06787fe5b38ffe5b048fb74e8d5a762996682b81b206187fe4de86065b89e0e23e80c22cf8b8a89f9c294ded42e36e9741134d37a78784d20e18f7617c81b205699663919e16565a1b182bcd5a2ac9bd33919e15588e32a9d0a2e5252c206252a18140cce3a7864b3b12a9a89252de1e38e8e4689d9e1a7858d062ce903233684fe357892a2529d3a4f79966199931e8cd9d8a5b88606022962281f81527838fc29ce4b3b7878e3a7868d063919e164dea0ae6d0937a89d84d24c785f22ce819a06c8fde0719bd27c45c9f0a1801d588e33609096e1479e2e233691e54c1c21a6d04667108842a4de44d34de8d9e727420789d8205128c4d212884ba73f44d372884d27584207081819e1994fcf1b88f4d199c1b21ff865f19a8666943445b5238fda524420786082064c18fce6e7865e2fe9a5e48d8e4a8d899ca34196224de845a108839a476967a7d3a5128c556236e7a1662fe9a5e367a562056839a72795969c6a3761fb5307081a1823f3962250b8ffe3f9864e5934fcf3f393064de9b9e48d87b22fe9a5e0e68b7a3baa3fa3d38ea68de53073f3a1666e78bfa697a06a48d8d9e10aa562056839a17c9c9e56581a69c687ee2b18ac2015958a1ec93053f3cfce06687fe199864250b97193f3ce4a397a3628759ea1081c206860457b1628579081c2063f390328d8624f318a24d3f3e3863f3a3618e1d37a940820650891433ffa42d081e3623419142336852a13f8d5e8e18bfa7dd8b76944a562976820617d94f58e1ce4a79b889690b97f67dacfda5fe51434dea3863f3cbfa4de815a3678d067da9c9e94483867c78fce3f0a6521be83a284f8c3a2c581d13f3cf763f3914244663879408fde19694f5245c42220989163d356835a08f4d8dec4225629f4e8ddce4a672503333690318d8ce4a3959ead245ccee245635b1eda6758d1daaa250633f1e788258cdc5c217c63336aa83f18cac0de7cba2e58c8c3a68c54fef06687fd3f7cfee3f7631795aa1ad8bedc6612e9bed8bdd13602b45f717d9b3a1789b2517dc5ea17d5a0f68385ea69c628f8a39a29870e1c26ae821e68362e71518d1e9a662578959b0d037c0de1555ff701fa375479c6de47986e27fd9e11483d20e1d551e71b791e66ee62e306ca025479ccba01b86e21b19e264799dfd1b0c40a88742930a486c18b7cb2a86b62c3))))) (q (q (q (ReplayFast.packedGroup 6 0x52e92f212882460d291be52e92f20f2815e33984a201f845e17190cf17d931d1fce06247a434b0578192361834a35590ce17587f1433c34a0578d564338d0a5b1815e0d2819243dcd8695c81b24d250cf0d2815e37cc19e37c41a3361a5720689349424d0923ff9c41424db26522489b3548e0a50b47f337a87b2932434b057834a1759fda057834a17587f2097868d1fcc15e0d285d61a3815e064834a85d82664248996276889a3d7834a4248c0a3e9815e0648d061fc9c05424c15e0649092175a17647a94324738cde433a27a2c68b328a6931e9c08e5248750931758a1b09b868d226db0e7199c0a6fb9a2a717860a4ea43db2eb9c190d2cf5e0578192361834a3418e0a87f83da17d83de1529b5a98243df08da6bd0f6d31e1ec98bd0d2d0925b1834a3028f5e0578de21ff81923619d6a87f8b3a7bf9fee4248e0e3e9889a28690f60f7a50a4c79cf21969d3a76286067838fc203083da83da4ce2e19ad50f7ceea45a8f2e0f750f708e8681226c15e0648d863838f5e3028fa61fcdf3a3afa509150c25a1a0434b42496c605781923618e0e87f9c1e3d79d6a42487f2286889a942931e0d29346304837a05a991e65985e2000434b057a1fe28585424c2834a8b78fc90d2ca1a0548fc2030a27e43d834a807a2594c2dbee70a85e2702489b0548f5e3ba916a35680c2226854201d934686183f663aa145226cf323ce889a3e947f30578cce87f9c1e0648d863d79d6a42492c617d931e3ba8d5a1fc853e638a6764c287d11fcc15e87f85f64c78f5e1509a5a3cc87f23e94fbb7188fba70a5c1f42496c60649c1e0575d6b1088ce69828c0a3e98eae8eb5093057819236189d298290923418e0a8b58549424c15e27481923619d6a88b8ab287f85f64c781623baa6a6356a29a4c2909175ac15e0648d86274a60a0989c1e1525d63304837e2f45b5b3029b59756cdda8eb5d4f324a3ad73cdcf23fca63d73cd48a3fd94d5738d5561dd9755734dc0247a521f4879d5d112c44a37a5c1f06691cd706ca223e68b1a82f5c03337a1916f4c9d22ac5b5f3ba9c01696c54a8759305638c07604b803e31258bf185854526de55a26d58037a79aba2429e915b1d6c63978e527864e7b8368e7a7c556c77858e567a7562b600a075091c2468be9c294b1c8a622a9f8d064c15e06485ca057819205691dd3eec21e6c34ef700da1ed199ca0205c43ef274839a19992c608899c27fb4193064815e0fb8ce63bd8fb904dc07e04d5277176815285a4fbb6ba968e2ec8bce1769f89128d2761289d393bdd69a0644c4b1f49629185cc4a4cc419318581923bd8fb9064c1920fb815e544c52e4cc419306486163ee84a235592f23d78c126d64fbb7888e227864ef738c8e567ac44a349d8fb9064c3ee1858192544815e1288d564bc8f5e14a88727e982423bd5513057849e05b94ba31da49606892053bddfbe3bd8b322c78f5e10898be2579f1a5b1419305783ee176808a18584a235581527ef819206d8c122c78b32274895e54452c76599fed3eee2926964a1f4cc815d23cca1e3ee88f286843ef18583ee4b184a137cc19a37c468306886814b1c23a066868363887fd0fbd2c65a38f6e0578d8a5a686161a084a235483ee27498be562854615287ba01da18606c921a37a43ef3ba9ae6815a39a2e0a2260fb52c76ba861605784a2355815282e8f5e7ef8b324b18dca3759fee97ca2720f681fd4b1cd563d7a0ba18584a21a09b5e3048fa64b1839a7199c6e38a9c294b1c54a15187de4b19cf11f7e27e1f75b5f3559fbe3bfa0ba18584a21a0815e9429b5e049a27e6f45b5f0578d563d786161289aea6d78aaa280a1ae6f4dc6e38c9c296d7dfbe3bfa50a2cc8b1e3d7895e1b2a01d6b5e27e8a39c29185c61659b558f3f4a0ba355435f2cb835d37bce5238b9eb111fc9d267a8dee3048bc611f4def37b8d8e67a419380789da023819206d4d0b2749ad52ced906659858e00049571f48d091a0c682450969a4bc46831a084a2054815e2ce83ca3338076563a11662f8236906a48e2559b5e3549a2601582fa3439c7a05b5b5f0f2969a52e558f02c84a317d966d0f2c4a274e83ca7864b3b2ce958e74e494b3769cd11a0c15e25285d608f86816cec7d2853494b252966f4c7969a57052f34bc8ff63ff966d6c9cfe65245aa708e9aa56b7c5c28da561b344a26117bc5ee5865aa703183d692b593b88d9cd66a284de786585b7359a8a784a33a5b8de122429e194c1e1c24c19a8904dc1365a056733c0848d0c0c30247156477cb92ae1264bd71678bd5526db721659b394c1d306785544b8959c294f7c6060429e894f6c8fe2ac4bd71df909a2f5521f6da860a77040b702d921d3c9d33e0ce8d0d17dc5f65b843033c98f2e0c049333ca8f3a0ce830324c830149dd27612e84b66af4b3b5638b3a7354b4f2d382726c952f35918ff259251e76d7a64a5d551438bb8fea3ff96713fecd1e6f4491733688251e8ccda47642073c582051a2c7a2) (ReplayFast.packedGroup 5 0x31d847d123c16e1238d55124c386201448f0578d8604d81a2140816e932847f1758de9068c16e3558193068816f03c815e064982e057816e0648136586847e4bc419303c815e7e5815e87f816e03c813610981923618d1e3839cf23d7944a4c19d6a27f848e1ff8b3a86b448f3d79d5a2b0a1ad064c15e87f816e03c8136109994617b81923e1419b0669e190f6cd1e184416f04d815e05b842645a86121238f5e3618d1e38391ca1ce84929328e9e010887505bc16e4b18136109815e5a68f5e3048d86347995505bc16e03c8136109815e274a6ae2aa88a2338a01e3d8887505bc0f204d84260578d123338512356816e6f48d8638383da4b19b3911fd33264e41a303c815e4248d0a4c141934c1894a11f416f65181360578cce344842671e40f305780f205b85d61a1416f057a1fe05b85ee59b416f05780f24cc81363618d1e383a312124804205b993a4bc8d864508d1e1098192472916905bcd8633381a23478426900912617a873205b461359c9fbd125c0ba2e2849517aca8a4b68b824b18bae255416f05b91266e38f2a3cea0f503cc13605780f2142826e87f85ea59b861a37b8e227a945eb03c867e067815e734a47d171c066511419b6db85ea77140f306680f205795c2150e1fe17b44f79329c79066c0f26518136109815e5a6817f3d79fbe252a51a348931e12685ee00d91dd03cc15e03c817e1ec8d5505fcd86355a4ca4b0a2a103cc15e87f8136066850e13d85120578d863478e0e3d7849e10987b24c7834a03c8fca818a02d03cc136109815e3618d1e0d28f5e8aa82123f08726848803a02780d205f861264f8136347815e36184261629d5a2b08f622cfa01e6d9985a01c843e68390aa8ce903e23f80f20c88b8d066c15e361813634784260d2a1fe066434b31b9d4d066c19a171815e36181363478e0e3d7834a1fc8c0a7ce8fa6150a4a10d2cd1e36184260d245c7057a4ca36181363478426753815e9328d8604d8d1e1098c49128d8821f48e790f2dd6283e434b33989b632742472c68b328a641931f4882504dc34a0f281921a48135064c19209190f605743cb17181360d28246450815e1a185d22d341370918d563ba834a450815e0f284a243a813602c85f657045c7064815e06882470d282461a4815e0d2824617191be52e8b4e4bc45c71748685091cf5e0d2815e0648d8609191be52e92f20f284a2339807e11786ca37885c693190ce88b80b292381322e1942a25642470d291be)) (q (ReplayFast.packedGroup 4 0x4d815e1ce969a3d7886a3618e9e1cb965105bc15e04d80f205f80c613f882605b81923ba849a3d386d61d4886a92b417f057a4ca03c8136109817e93685561218ef20b29a9e08e86828e6916a5a6873a36191ce75384a105fc16e05f41939328c76112417f3ba815e932819e8e6416f04d84fe185815d03cc13603c816e05f85061a4417f05f816e03c8136064a3128c38d1e34981a26c185ee6baa65e9b689fa9b741a304d816e06480ba8c1a30e03c81a1066c1827d183a283a419305b813605f80f2057819206685426c1419b057813603c816e05f8192143851602e96465708eea5a38ede17ba65a3628ef6161419314384fa1459622355417f04d816e05f85064c4861105fc13605b817e0f6a31105fc19204d8426057819a651817d066c16e04d850e13e851606480ba03c84260578d1e8b98f023d7a2aa3f282ca4a09cf24c7879287f819a0a687fe196941e6d09d8a3c781c615795bd0a6c076361834a73c8de23769d5a39e8ac23e69efe0159f46758829a56583a23ee419304d816e02e80f2064a30e8c181a37cba111064c13605b8516143a18905bc16e35581a203c869206441a3068816e35541a304d81a2140815e932848e651816e10984f6) (ReplayFast.packedGroup 3 0x18440df04d80f203781920318d563d7934608296a605f4193037813603c80c6064a4ae3558f5e0828299064c0de355813603c80c63d78192068829b5a9a219068cf0296a419304d8f5e03c815e06480c610985569368d129468d863839b8e285834a0f24193022815e03c8152176813613f80de0318426064a4ae89281b62708d5673ca3d63c18f5e0fb419303c82425b1417f8839fbd05bd31660040df04d80f2031816e14584fa143964605f8ede037417f05b823603c416f1ec813603c80c6057a4ca05f816e9368192892a4ae543820a3db8899064d16a03c816e936817e))) (ReplayFast.packedGroup 2 0x5fc772589415f2fe83fe3d08c3504dda1668284ae68140f30428fc9037c0f205780de1759fd9037c13603c80de064817e35582368238426689807606883060c09f2d068c2368238426689a5a212592ad064c13603c80de031a30605f819264e9141064c0de287417f04d80f2037a2be)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,22859012653),(2,5378642594998538279),(4,16040145817797),(6,16317984118956),(7,7154040715702963204),(10,7048439057683078),(17,7433265167522312),(22,207685),(37,14595962014357),(42,2722085075703178204164),(43,22280832846357),(45,16934037426823),(48,13145724755594),(51,4493797643525902503),(55,114748),(60,17212933227151),(63,8774264967213713),(66,25682068111),(69,8777841881485974),(77,2142818482716334627848),(78,13766483845257),(79,4439156316495487119),(80,8811239545853579),(82,17349448419500),(83,7050432593597062),(85,4758653892645096452),(87,30253596302),(88,99886),(90,4512023838823888015),(91,8177094318133820),(92,27702433451),(94,6837678436328070),(95,8738253811282489),(101,263858040613585495544826884),(102,1792546836135089343620),(107,7226151118906502),(116,8670502059351739),(117,66443484),(119,10492441101620746),(121,3735817411837107844),(123,8918507553639066),(128,14179207291023),(129,32005804092),(130,65629855),(131,105667),(137,11565311005257),(145,33482459847),(147,43321900),(148,31321318032),(149,16452052925583),(158,16039736072329),(162,13357122403989),(164,16655125669527),(165,15971291318920),(171,31326310597),(174,1533514917451936273),(177,7507624615810182),(178,95927),(181,65383065),(184,1967268544432590345),(191,34019590816),(194,3501489495608205956),(195,93843),(202,3772200670762967172),(203,33610372250),(205,8669813247656601),(206,6520674013221508),(209,10103418664002056),(212,4492952599980487316),(213,8776878598490248),(215,7614348917024904),(216,28368253576),(217,15146515781258),(224,7189729393057837),(226,23932512403),(227,29584632453),(229,15490522104475),(237,31992922271),(238,19662099985430),(239,19662509981198),(240,19662099983374),(241,10066995192540174),(247,54075017),(249,49888921),(250,10066997341336081),(263,21035958691349),(268,11407787625294353),(269,20072003291652),(270,20079520534565),(271,20075359784997),(272,20079519484420),(273,13357122403985),(277,60115500),(278,17350631915536),(279,15691170269828),(280,24876753033),(283,10347922430381574),(284,10351840516657191),(285,10351220965264902),(286,3284535908946960935),(290,17140188532903),(292,33604335274),(294,30917873286),(308,4512023838824437921),(315,44386860),(344,10488935200347663),(345,10351841726713381),(346,10492233332577802),(347,10492234943190538),(348,7614278053735561),(349,25009673866),(350,31455794733),(351,31452124810),(352,16105367230090),(353,31455794826),(367,16385491443361),(369,22279225379337),(375,31721608356),(377,4564479745154684038),(379,8385998039316527),(380,62740651),(381,6204154116077615),(383,24876752521),(391,62223531),(392,4258094783273662509),(394,1750639122732821512),(404,2819222849467409),(407,37773869),(409,14389804357263),(414,10351840919839271),(418,7436566794369049),(421,23800651821),(422,33484810936),(423,21035958691346),(424,21043475934259),(425,2111524470667882517),(426,600638190227451559449),(428,1071787896534285455880),(429,33618519735),(432,59087505),(434,66450645),(451,100792313217928414344951014161656846),(452,7586881547922321928),(454,34016178336),(455,4439156315417570995),(459,26213949583),(461,7403105383698057),(463,7614282086575795),(464,10068167183053329),(465,20493313791503),(466,30913940105),(467,8636626986706594),(476,12527377609257),(479,13689750181400079),(480,3357092140101694521),(481,9859944751049745),(482,20217631886863),(486,3807240723739467801),(488,16455280185509),(491,8739489398686238),(498,13080635981883),(502,17419646114477),(503,1159049793539939514785935),(507,7755020111804075),(510,25550480554),(511,88108),(519,10316517630563850),(520,1178133293932367349105818),(521,33484296376),(525,4474127651742712383),(528,8776950940794018),(535,4902736579635454472),(540,65655527),(543,174879),(544,14319200804929),(557,11406618723912196),(558,11406619797654020),(559,7009926146103710212),(560,15696548434117),(561,14595962014340),(562,15695473642116),(563,15696547383940),(564,48849579),(567,59085472),(572,2199277160233087631010),(574,4258728101975980077),(580,293080321850639226738347076),(581,17143958958245),(582,5438644695569),(585,33482698393),(588,2300824393483376726660),(592,21516594318),(594,8918033234483874),(595,2111383731701033481),(600,15970888681608),(603,978832084474884268047),(604,2310281699182730030094),(610,16386830994574),(611,4294759441364491396),(612,16108059989642),(618,174925),(619,22829382801988),(620,3242263575798286),(629,4511354646806213776),(633,31319215759),(634,7257891174375951),(635,59091616),(636,1425851497592925201),(637,1016014860589587770385),(641,4439965969909390998),(642,8318034482592301),(646,54878892),(654,11759152459979334),(672,27295736679973),(691,261619953289292855430646852),(693,11970670340647492),(694,23376050819604),(695,11970670340647444),(698,8636626584839842),(699,17350645315649),(700,59091652),(701,127701),(702,19733113246222),(703,8600133716494996),(704,10105486972067342),(705,11547631627283976),(706,1126911498020117295633),(708,1018473647945519507741355025),(717,4547101271830858304),(728,64078549),(735,16039743163045),(742,27824827537),(743,17144231350485),(745,7786519121491432474),(757,1965085119556623881),(760,53839547),(767,16449639108261),(773,1750639675715887630),(777,24202299088921),(778,2143865151686605611144),(785,1551072688359951),(787,21041730053650),(788,7330535989878820),(789,4758338403678032390),(791,7011619336587609122),(792,30779985542),(800,62758051),(809,61186757),(810,16317441463973),(813,4294759097229713034),(817,4403690527253647421),(829,1876493624525727752),(832,15965227896380),(835,16042699105430),(845,59087561),(852,66175139),(853,66187488),(856,2162474519576435314850),(857,17207839465532),(858,2291601656901175169174),(859,33347178664),(860,41755271),(862,4546817600523620368),(863,49108127),(864,59093152),(872,33737496747),(873,53303467),(874,4295746193206367394),(880,17350254254764),(881,19662509981206),(884,4367838968524921506),(887,8883523555459600),(892,66181777),(894,30254932128),(903,16386966265905),(921,204605),(929,4548368742191759418),(931,19664387989023),(932,515273876609958972247558),(933,9856644067895313),(934,31854512684),(936,1016519721563463126084),(941,65389216),(942,8880637338467855),(944,17144227412181),(953,33081648827),(957,13764334261897),(958,14041896525444),(965,32005739068),(968,13237654558633497),(969,2153214412096681349764),(980,10102389892739120),(981,8774330187032606),(984,66447061),(985,16317172783243),(990,20080191621641),(991,34018796731),(999,34022474440),(1000,66447596),(1004,4403832719413408364),(1011,8777846585667749),(1012,65395902),(1015,4257883677040603181),(1019,74284),(1022,32122949799),(1024,7009925527627107332),(1025,30239437460),(1026,66447031),(1027,1750639123141246489),(1028,7516303143849202714),(1029,151333),(1030,1750639124755791386),(1031,5388629661773728772),(1032,6485353944873001),(1033,208749),(1034,4371124198607381),(1035,2069715631482452847113),(1036,2328332023962067573317),(1039,207625),(1041,204565),(1042,31858448555),(1045,217873),(1046,221969),(1048,201493),(1049,203541),(1050,204601),(1051,8174891275718697),(1053,23801450149),(1055,8282786502117537),(1056,7755017959331482),(1060,33881661456),(1061,221983),(1063,4403831274281687125),(1064,16451657373322),(1067,3523669570902053),(1068,66450668),(1070,203559),(1071,16040147130565),(1074,8777776389260450),(1077,4186670920545378345),(1079,217903),(1080,221999),(1081,7049610111819913),(1082,33885083301),(1083,8848415572717730),(1084,203571),(1086,211767),(1087,6561611423455139883),(1088,215863),(1089,17069843454016),(1090,208709),(1093,16934037429895),(1094,64584891),(1095,208745),(1096,16317849112744),(1097,16455825723560),(1098,2182315359256980497),(1100,201541),(1101,203589),(1103,17144227410089),(1104,33881673768),(1105,11792268654812168),(1106,8883537143515285),(1107,215881),(1108,64087730),(1109,38401764895),(1111,2784589848002070),(1112,5851778945556),(1113,170769),(1114,66450110),(1115,576978741138353678988305),(1117,217935),(1120,34022746337),(1122,7444104811786046486),(1123,59089041),(1124,66447585),(1125,20080728492565),(1126,10492441102145579),(1127,20217631100425),(1131,2310277970189191241247),(1132,19662509981209),(1134,31455797931),(1135,129785),(1136,5318266220830557223),(1137,33484271257),(1138,16449639108775),(1140,2309813579989415174276),(1141,66437791),(1142,16455287541928),(1143,31854777994),(1144,59093137),(1145,33881680950),(1146,16455824414892),(1148,217969),(1149,32939022533),(1150,1984368424414622225),(1151,4405617082800713),(1152,14311925769224),(1153,17349179200172),(1154,20493046666767),(1155,1163494810061402775557252),(1157,31328409797),(1158,17143019446473),(1160,3419216096809497),(1161,7586881547914192913),(1162,14311925762056),(1163,17138178675353),(1165,51191857),(1166,4257390679756397064),(1170,28491950096),(1171,17412108402321),(1178,4546678719538799113),(1179,30659676804),(1181,8353080739438212),(1185,1425851497190273553),(1186,7330466882428973),(1187,1626381770624710497321),(1192,59091651),(1193,49112223),(1201,54625934),(1205,28641948325),(1208,27968486544),(1210,33471413913),(1211,7984500744212),(1213,4186670233081126953),(1214,17144228196521),(1215,4512260422090112538),(1216,33999102603),(1217,7330463116982289),(1219,16386971754544),(1220,32124522121),(1222,27012670441993),(1223,65126446),(1224,1130752488695198783456410),(1225,17211863168158),(1227,7895345002488337),(1228,62214309),(1229,61170341),(1230,31322895015),(1231,16040811896969),(1233,41492105),(1234,17349448422060),(1236,6521293828852868),(1246,33881692236),(1249,7753711076583567),(1257,4257424421166283836),(1258,3699591022661129),(1263,15139665946769),(1265,16930135162511),(1269,25012288575),(1270,15421267845193),(1271,1116113932164714569946663),(1272,32132910735),(1274,2237308258629995012),(1275,34016172191),(1276,2069643573890423992329),(1279,15696548432516),(1281,4546183591935376943),(1285,7189176125521969),(1286,22829384112713),(1288,15415749165105),(1289,2002028710249897476),(1293,1443337372727779854),(1296,2003119425784651268),(1298,6203463698511889),(1300,22455853199),(1302,1317235756244677137),(1304,2327899046457281884681),(1307,1178105532474597809933474),(1313,8775229331048584),(1317,14045654598225),(1318,4257389157724477966),(1319,31316856463),(1323,16042560676517),(1327,15420849431117),(1329,23380213668425),(1330,8531073871233186),(1331,90792),(1332,16655125669509),(1334,4547519636016759312),(1338,8738253811253817),(1341,66187310),(1344,11840168157720),(1345,16383207118025),(1346,32126883466),(1348,31870765705),(1352,17415604361387),(1355,4041639283470139961),(1369,2069643289109526224905),(1378,4494115958587740834),(1379,62505150),(1380,6274522053375496),(1382,17333967938065),(1385,8739901728104975),(1386,4546887282076965903),(1387,33323806769),(1389,17276423732878),(1392,66175022),(1405,2328006287038678049295),(1410,16796599294612),(1411,2180467588098120782405),(1412,2111386003336866313),(1413,33999107225),(1417,8738253811249704),(1418,15420865220689),(1428,1178105532475147968399496),(1429,14960931803013168),(1433,310080955790626680631388362378),(1434,59882181),(1438,17279518606498),(1439,4511354647745732740),(1440,17144228196517),(1441,28104034969),(1442,7755018634352811),(1443,65663726),(1444,33886689964),(1445,2254708166550431815842),(1447,31870261420),(1448,2143357926889411850769),(1449,32125832847),(1450,14041903603844),(1451,3176519818316635687),(1452,32939020485),(1453,1102418217845595989962408),(1454,28509049029),(1455,16241463478317),(1456,17344717160493),(1458,4547983161795631258),(1459,4259572526912403501),(1460,34016178384),(1461,8319473819637774),(1462,17281662946454),(1463,114883),(1464,4186248695570784265),(1465,16240656597037),(1466,3753480931387678761),(1467,8601029356923560),(1468,2093335253306585617),(1470,2819224464277009),(1471,8738247345995295),(1483,4042479850026181135),(1485,2189837756013632381605),(1489,8917757425976482),(1491,8741142453056566),(1492,33484296391),(1497,2310277371435572538385),(1499,8741142571040822),(1522,28507678796),(1537,8916789433030282),(1545,4493762323862868616),(1546,59089055),(1549,8283473960326810),(1556,17347428526145),(1561,31321315493),(1566,29175136415),(1567,66447547),(1573,16867993408661),(1576,3808369102938468369),(1599,12117487992877),(1604,3320497155124253221),(1612,3970570573867480747),(1613,17411173078170),(1614,8174890999904297),(1616,33878491732),(1618,8777844433973413),(1619,22962927590943),(1620,66427565),(1622,8174883871946800),(1657,8777845780099256),(1658,4295322534408691854),(1671,215833),(1672,17144226350742),(1673,28362481289),(1677,15691842407049),(1679,66439877),(1682,33733826186),(1685,17073763371081),(1687,33479309472),(1689,4295746327951757392),(1694,1921998196476869644842),(1697,34022474427),(1704,30914203279),(1705,25679446671),(1706,6836922120737924),(1708,32808217236),(1719,48846501),(1720,2143575159334322085929),(1721,17350790590668),(1722,122067),(1727,8385997507206191),(1734,8741766837915785),(1738,2649308844859670951455),(1741,34022464173),(1751,33484296393),(1757,13767696003209),(1759,2143250051603105601063),(1763,16455825729186),(1766,14181890072719),(1767,65389201),(1785,17343520473624),(1788,16864779538629),(1789,17073763340453),(1791,63823566),(1792,66444005),(1793,32140283086),(1795,20080732949013),(1796,31333396630),(1800,8881879918871098),(1801,6274935718704688),(1807,16317982808109),(1809,2236369509552821444751),(1810,12668048015932),(1814,20218437193225),(1822,8777294815528098),(1823,64073941),(1824,1959109058080488333380),(1826,17138985554577),(1831,3662869445675231742980),(1834,17208109800090),(1836,3898195769643311752),(1843,62486175),(1847,32808217284),(1848,4041639283470139449),(1852,33344790544),(1868,33737496207),(1869,16248963375676),(1880,17419637200019),(1889,4474125997360578078),(1898,8316592448919611),(1908,4403828865601927213),(1944,16240655497261),(1948,66447035),(1981,10280714513697284),(1982,7085755747341444),(1983,33612211339),(1984,8883529192604218),(1985,59076255),(1986,14522532571272),(1987,16248964162108),(1988,8880501774647326),(1989,4566173758381447842),(1990,4566173758384342178),(1992,1792762621681473227908),(1993,31452124815),(1994,30255718605),(1996,62487739),(1997,16383207117454),(1998,27836912270),(1999,16383070510219),(2000,213845),(2001,13353362459780),(2002,7084723748284552),(2003,16455553885338),(2004,12674428250394664),(2005,171807),(2006,2199403296000600252558),(2007,8847113526539938),(2008,2125489689979423114394),(2009,2310277371435035669518),(2011,15489719176334),(2012,16935246204054),(2013,59085457),(2014,1107159247597303021520026),(2015,4088820295309897),(2016,1921456566119264700936),(2017,17209454072986),(2018,4547982818198247578),(2020,59088529),(2023,8531072656442530),(2024,8811239537989274),(2026,4439752590419635349),(2027,66431641),(2028,17344183439424),(2029,7331012052812296),(2030,1750639122602799633),(2031,66448622),(2032,4547982267906365594),(2033,13975077886396932),(2034,211743),(2035,147217),(2036,9856648229432337),(2037,203557),(2039,20563782562860),(2040,586208347883935445650588826),(2041,26671762928684),(2042,26486067365),(2043,17211733940890),(2044,32805857940),(2045,5922472849383561),(2046,66448574),(2047,59091664),(2048,8668024526164615),(2049,34016174281),(2050,23800914476),(2051,201523),(2052,2328763738135510155833),(2053,28506688165),(2054,199467),(2055,62236869),(2056,32929829029),(2057,31317905573),(2058,4186670233060135433),(2059,17005177570466),(2060,16318114931866),(2061,27432946341),(2062,4547982818198263962),(2063,20151465702444),(2064,1443935713211724817),(2065,199463),(2066,34006188180),(2067,34006188185),(2068,17419498771106),(2070,199475),(2071,8812409121240235),(2073,27287548348932),(2074,115353),(2075,14177456390159),(2076,4042412786540909072),(2078,66443489),(2079,16452047937679),(2080,8777846443307177),(2081,29039083673),(2082,66437845),(2084,66419895),(2085,8811239547181722),(2086,14038136850477),(2087,34022742221),(2088,65663678),(2089,4042698398648797760),(2090,211791),(2092,7893828866441255),(2093,16386971770940),(2094,66444478),(2095,33484288184),(2096,10877021479454),(2097,171793),(2098,19344417321),(2099,33201943710),(2100,2310277371435572538382),(2101,1750638641696484369),(2102,8918925657080994),(2103,14818675486108680),(2104,19662107328025),(2105,1244544569842616847),(2107,1893942594608318991),(2108,4402949244878872597),(2110,13353360106118),(2111,31856085641),(2113,66416287),(2114,5588619561984085017),(2115,34022474448),(2117,16039733695110),(2118,8424899991936154),(2119,21516592782),(2120,32125832838),(2121,31327604361),(2122,17414266910380),(2123,33481142456),(2124,31316582025),(2125,14536653850295825),(2126,19257708261896),(2127,59089056),(2128,33479303328),(2130,34016174240),(2132,55918746),(2133,29569659540),(2134,66431689),(2135,4204757958092988553),(2136,61432491),(2137,65389264),(2139,7568867561991580686),(2140,8777842685210793),(2141,62743211),(2142,2697482936376529801253),(2143,31703726100),(2145,7047339143139972),(2147,9714810557305348),(2149,4367733621030212258),(2150,32805857988),(2151,19661701529105),(2153,4529722125584520842),(2154,19661164658193),(2155,33609585825),(2157,10876906703889),(2158,9575653082669576),(2159,17143958958249),(2161,47270111824),(2162,33612203674),(2163,66450107),(2164,15695472822345),(2166,571397925437635027226861060),(2167,17419511885996),(2168,66441957),(2169,3500820990655270020),(2170,14458649925258),(2172,16248989605436),(2173,1750392832935080982),(2174,49903282),(2175,121515),(2176,8916789568812170),(2177,8736602387934743),(2178,105004),(2180,8883399703238846),(2181,29577003156),(2183,30252810385),(2184,30251761809),(2185,13764334263945),(2186,11759150178277902),(2188,14390073040969),(2190,34022726317),(2191,29569924756),(2192,13081841319566),(2193,27556658836),(2194,27686674054),(2195,62769870),(2196,16385888058530),(2199,32126884011),(2201,30255718093),(2202,7017952859361398823),(2203,8599512944781884),(2205,129772),(2207,7894446416928911),(2208,34022738637),(2209,8174891812573229),(2210,31863166629),(2213,61437099),(2215,31328406153),(2217,8213448012171941),(2219,14389802781321),(2220,10280714513697289),(2221,17144228180121),(2222,10316311472133642),(2224,27432153765),(2225,3418735867608593),(2226,10351839440555526),(2227,3500680253165605508),(2228,20218434833935),(2230,27690343953),(2234,10351839440555529),(2236,26678876468268),(2237,27297354648085),(2239,13694218962229291),(2240,4758337232224129540),(2242,31316856457),(2243,24471752329),(2246,32125833383),(2247,10492439491008010),(2248,8812201619593377),(2249,16036109831814),(2251,55932576),(2252,1792762621682010100868),(2253,62740133),(2255,33484296375),(2256,142089),(2257,3500504195612087428),(2258,15691170269833),(2259,31317904009),(2260,10312738058292742),(2261,31320527015),(2262,33484826777),(2263,66450145),(2265,30646816933),(2266,48847019),(2267,18224093612548),(2268,44912805),(2271,65631907),(2272,32123213455),(2274,4548368739775840296),(2275,27425579143),(2276,4530145099213014178),(2277,30254925972),(2278,17350387943628),(2281,66450073),(2283,8530729333014690),(2285,66422459),(2286,34012239035),(2288,33471426201),(2289,29046966420),(2290,129749),(2292,65355417),(2293,66422431),(2294,4088820294521361),(2296,4258728515105497133),(2297,66450156),(2302,33484292792),(2303,25009673871),(2306,2327141174671534258206),(2307,4263160532183048),(2308,7516303142908367898),(2309,2272847610314550177806),(2312,4402421487757457456),(2313,16929735394966),(2318,22962928639502),(2319,8878025998369329),(2322,48318100),(2323,3970570573867218586),(2325,7049060217328260),(2326,8917963847602824),(2327,2310277371435035669521),(2329,8883537142196428),(2330,1750392831999753745),(2331,16796194261652),(2332,8177645701632135),(2333,17350658479828),(2334,17273598334602),(2335,33885100209),(2339,5921439236297348),(2340,8177644760814215),(2341,33885114060),(2342,8883536067401928),(2343,49903274),(2346,31863167139),(2347,21244223110),(2349,33347719848),(2350,8315627944041001),(2351,25684423319),(2352,17414535352517),(2353,28507736741),(2354,33482459832),(2356,32929827465),(2362,4439965969907002511),(2363,4186954599251923601),(2364,2337664474165199592098),(2365,1425850945823847446),(2366,22962928639519),(2367,8918856801299117),(2372,30256766665),(2373,5174431337616544794),(2374,65658039),(2375,8389372021939873),(2376,1443336614530523662),(2377,62487675),(2379,6838367111687812),(2380,3875789103709713),(2382,17213216377032),(2383,9575450418356744),(2384,15489718126728),(2387,10453963255825),(2388,3589081871039508782596),(2390,8918513877615778),(2391,4547518257851814439),(2392,27425327760),(2395,20075359783428),(2396,17349179200204),(2397,9576824807895569),(2398,10103418794548232),(2399,17336668029489),(2400,8878989144768023),(2403,17349177596067),(2404,33885114028),(2405,8739896604500495),(2407,7895468466281024),(2409,15417749831738),(2411,17414535350916),(2413,34016165024),(2415,1197068967218923353506978),(2416,3573301278731210887),(2418,4475783660685052566),(2419,14183081222720),(2420,1015689508846934176782),(2421,4903334301642531342),(2422,59093151),(2425,8848419869525154),(2427,6733021361287822),(2429,8050397425685),(2430,2273262717743547364502),(2431,3718009644050841617),(2433,10068167992557078),(2435,19662099984910),(2438,1750498317336067606),(2439,8777707387441829),(2440,4511847916963993754),(2441,17142348886200),(2442,17344989545038),(2445,31319215760),(2446,17070110589518),(2447,17061789090320),(2448,21918982287),(2454,64609467),(2456,33616919735),(2457,7442766772962079761),(2458,34019063995),(2459,66443451),(2461,17144231325849),(2463,59093200),(2464,4511354510035203152),(2473,17140329846928),(2474,27431622800),(2476,18973426985476),(2484,20081801185813),(2486,11565311006345),(2488,4042487003575779345),(2491,33484296417),(2492,65389215),(2493,1921997983236976035849),(2494,2143576213353649967630),(2497,8213794830512817),(2499,65369759),(2500,17143951618217),(2502,65371323),(2503,7085412149961353),(2505,8599510254410288),(2506,3807524265697766960),(2509,1876070171072537096),(2510,1163698193149439382459524),(2511,13764334260870),(2515,8315629299851309),(2516,16241463476269),(2517,33885100077),(2518,5357938585176137),(2521,3772200457488108676)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31368,get4 s31368 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31368 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x894527700ca1a5483c032483526b00ca739499c0328d1525b00ca331493c03271e524700c9fe1374c032374494b00c894948dc0325d1485f00c885d43bc03243b484300c884148cc03281441e700c81e548bc032956522700ca71d487c0326aa40ff00c80fd47bc03249351cf00c946d358c03235851af00ca5e5462c0324c8516700ca0f9456c03259450fb00c9f790a2c0320a2417b00c8179179c03217950f700ca391433c032562444700c84450c2c0320c250cb00ca19541ec0327e7505300ca0d93eec03243242c700c82c53e6c03280b4f8700c96793d5c0327d14d5f00c9f5d327c0327c84c9b00c9f61324c0327c64c8b00c9f1531fc032327405700c805531bcc729634be368e9c9a12f9cb52bbc5b22bb9aae1299a692bbc4d612a9d552afcabe74b859a77d4abf16c85a27324a4729184da6444a4772884c273948ab97397ba29197dd229d96a83c98c1228cd1e701475b17384f28d9472f00ca59237a8c8e3619c79145c06a0ad449b52f849a2938a5652c449b52f94aa29d98210eec00672143533c0842610b886a0c587590c7cf768df415f08f826e057420f7e18c35074cf6a8df403700c849a00d80c68d1418306087fd06cc2ea9838b8e422889683741632fe83fe88f405300c842a879404f3da8da100cc0323228c923268c7e31b92a28eb40330148fea01480320138aed014c05200c9395014c04e3f6938d010cbf6944403300c8c7e3268c9231b8c8a8eb820e2299f920108a7e7db982a1cb404301393b23fd937100cc04e0838c8a3248c9a31f8c6e8eb8bf69448d5e7e4a06a0148c7e3268c9231b8c8a8eb820e2fda51281a80320109f9204ba3b601388a23fd939e496935a4a593ce29688b2039a3d66ad92ce223851646c405300c804204b804e228938e4df936249f924634c88b25a8404f5b7804e0838a8e4b1823a850404f01381b249f91be6f9404f06c820e22888aa01488a601096de2de8bfa0d4a5423ba9a5e68883fe859a2660b9831e28c92361cb8a2e37f804e3e09192075916a3d78e7e36b88321caa1ca84b836a34b8e6247b9fca0ee92324ae92be5bc8f55013d6de2fe9a5e0ff820e06c8eea1cb9236058a16628c8abe0748b7a89988a20d4a5426b9804e49193624ad93964dc80e60718db6686404f00c805201380422f88fea49a94069028f670718b8d2f8cfea4994b0b2409acd0d4cb7a06c820e00c804204a812e2a18d5a2c241fb22480dd06cc20e22988aa010804e4ba81fa48d92e21eda3c22af82ce81a8be206c8ab248b8f6656da1ae0d44f675338eea4468c7e010849a0588c8a01385864f59d8e74f860a6d14be34ba9236010804e07ea3a631fa3c212681623228c6e1ff857e37aa6aa2f8868e21b93d617d9d8e1689e313d0c9d27ca4f2b261a0322784f1f3b1994a1bf4f073dd838687e968a202482330188227fc4ef70de93bd3bcc37a0fd96153bbcebe87747d31ec87d108dc3fe219823537bc63237b8e793b7c6764924ea329391ad300cc0293f4e9f2a996d10edc3b67909e4e3869e510edc3b638f8e2679543b70ed9e4539eda6638d8e4e7bc4def38a8e5a7ba4de338c8e4a7bc4d2780a9ae27e09229348cd2216985b270e4d236f585ae6f84d0b0598da66928bd1255c956525a0725284c4b3bb99e52fac1c65cb4bd7300a4f12e5e6421cb9c452e3e57a9834b5b069a52d0d1c34686a42a30a982a20074b4f60d85852cecc1e6caa0e12ccce3e7864b13351a6252c2c8a622889592bfc11291c46f31bf828e1bc4adf3b2869a2098eee5bb4a8b5ea97422139771287ca5a6054a171b78afd123c1ca12349fb80b911900ecb522b7402b00e802926dcc0a96f49b319c865a58749af0738c1508bc65a073822d1cdc42e10886f10edce1279242370ed823635f46b32f986b1185ca36185468328f8681144d52e738450f1438735033c512033477b020a76513dca3613d429b1de8299269c4aa2f54957084932d250c24249d49132b19d61226e2a680d431b0c6a5c121dc4fa7fd485f3679665201c1863d947f35cda4c51f4cee65628f491e4cd5a60947730baa1f51d4c7b23b1a1bd1d0dbc278f8ad2796473b3b188411ccd9425fa47273f997911c4cc0e825a1191aac466750468319a81ca25d822a26c904e2e5a66514cc5323d3413707280e204d467f3f6948d186c83e1aa461722c8b4a236891113dc8b22f984f517ec46675241a30738a421dda13a41c907a43ea0aa41581a288a85fa08b4613196971517ac9762368a36462915a2694557017a18d150cdbe08a916626b45171c4908913dc8da3a844a34899052125c0e694f448f2368b5a30782f63b88b1285b447f3fa981d112d55a3f6955d02fc0be7db434b1d09fce0d243ef909a2ce48343db7819e7a3909e750f2c1b659f81522cb8941008c022010a73d008e73e3bd802200f80b28d1434b295885d0c1ca6629c97b10c0cbea0dd8b090a6c3221dc876e5d642378e0a241068cee2842419329c80e61a39a91) (ReplayFast.packedGroup 6 0x19bcd7a19b949158ccac62c98b1605e895e09a9631489d0b21088bc22b18b262ea8b1695883ae4899cb1590c4ee590417b0418179590caba5448fee492551319c867659050b388295122a48bbe274969a4c58d5a42c8d555a6d512274808a8828a961088ac62c98b1625996a257d815a5a680555a8c51e1a5569f67799fe3ec98da3e290295a6e4928dc55132ee8b262ea8b16278895e54489595a5c5223d356934a28e528a1568b693859a69f567f9579771599e032000859265c47eb20594651f9c7ea1f99fed568c1aa56855ef58a88f9568c1860154beb2fa95a207395ed591daf26af85a269f563363b98b62b498f9331dc16718859a6f74be34e38bd12bbcb2e2c98ac658c4a472c68b2203544c33318aee04e89522af8a461309665188d6461884aef33190222bb967a2f884be1689cad23ec8fa59f85a216c9cc559fddf21669d2559eda3a1689a5159ccce6024845d3c3e26e168909d368ccde47a428b0a281612b3ccde4644abf2af96cd17acace3c385e915dcbf67e196d1050cda6368814215d56671369cae1689c99596d6ae783564759185a21669d11591dcbe16c9ddd506cc120138fa926acada26a9419325c88e037469f325869d292cf72591422f295822d150c66a150448f292848d589e296177527f01ca56d306c42659c482310a8821250c08a2504a5f10b8e7231f45eb30685e9128ca5e12844d30e984d13c9c26285745432998541066c1a6066453f14f8f2524cc53e24c48f323c927d4e7c7364e74afb2bea60d37dd5a6530940a076944d0a6cc721088c8e37d96bd05fc17e53a829a58955f700095ab56a8592168997956ad96616599c90a6c29a5564ebb08495aa3ae95f558ec3a21be5633035805549dc9022439a761669a453f7d632596881258e4cc73f78cc672d85b276d4cc716685a273b45ab16a990264385ae64145ab16a85a616c997916ad9ca16a9965282ca0a00099ca1679905316d276275498f64a992e3e4991d1a8cbbe2ee966633199c500adf3600a898d1a7cfba3b9456f70c9c3a2679c2d0b6c56e79142c30b682c2015456f16c9cd9092c53a0928691005e01a816869e1a88016316856d59cc152031805559bce1665f566767c8bd1594d9762f4435f2c5835d208cd0620850a327f90a102fc66a23f82120c88a7e064a73e02c80bd591df4e5a35623492947a22c947d454cf9a9964dd395393e51caca5a5ee47171c5872a4549c1237442770d08276103561b2e08aa1585ca6229994890cdc336103559756597de2959489565ca762939481562dd4a3919d41503cfee503552f3678581548cce637a52bb54892ba78c859277752bb16b92b9548de8a76e8596783521f487952238f9d46766860678b552378a9d421819d95487de32752860676750ff339814939eccba43f4def1ec90ce20943e348783e10edc3b637b8e4239e550f1ba86d60e2550352593ed52fc9d260a52db12f9d39032c0ca015458b16292d94b1c58a4b152a3162980506dc58a06d4f0716292a1013c58a0134a1b1628a190f2c58a0f2414b16281491cbc58a1cb4c6f1628c6d342c58a3c14c031628d091ffcc021ff4b5b2d687fd2f5cbd61ff423716282353bbc58a3bb41af06b87fd3bec58a3be54bb162a591064c58a064419b06687fd52cc58a8e354ab162a349528c58a8d9549765487fd51bc58a5a45447162a1e949dc58a49d4dd337487fd50cc58a7e2542f6cd87fd252c94a1ff51df16291dd50ae23a1ff541f1629865501c58a54853cf162969d481c58a48153c7162a3694efc58a5b251d316291d1006c58a006534b162934947ac58a47a53b31629a35370c58a37049d716289d54e7c58a5a54c5331487fd473d1ce1ff539716293c54e3c58a91e4da31628da14dfc58a8ff4da71628da54dcc58a54053631629fa1412c58a412535b162a4a94cbc58a5aa5083162908105ec17a1ff5323162a34d09ec58a09e5317162a0254c2c58a89752f31629f2517cc58a17c52eb1629fe94b8c58a6924c8b32287fd373cdce1ff45db17687fd174c5d21ff45c317087fd173c5ce1ff45d717587fd172c5ca1ff41a706987fd16dc5b61ff45bb16e87fd062c18a1ff445f162845d1a1c58a1a1457716285751a3c58a1a34df71628df5160c58a160457f162857d376cdda1ff4deb1628de90d9c58a0d947db1f687fd3b3da3e3b39cdd079c1e626346ef10b84220b387b61bb40ff1ed80fd3d4c83e3d48dc54b6d87e99b8cde47a9aea84a52cf9c38d55163c0024b3859216399054b3d96616699014b1c0860e79fee59f52c33449bf54afde6e3c69ead4aec5a276352b74ae92b679352bb16485ae77d52b71689d9906dc2629b681b54abe04689a52a3056a1ea8e352977a89cfa16a9e15135c32613592838db80f9348cd2271a9bda16a9c29208cd9e31f403300c88212d6c0322d64bd700c8bd506bc03206b49b700c89b527ec03227e47d300c87d11cec0321ce43ef00c83ed066c03206648f300c88f149fc032)) (q (ReplayFast.packedGroup 6 0xacc09200386ea2ef8baa1768fad093c1de02482b20008e9a65e800e1b799b2672888a1ba99fe2ca8b2e1b4824e1d584ee2ae8ffa67e84768e284e64b099f111dc1de02482b20008e9a65e800e1b799b2672888a1b4824e2ca8b2e1d584ee1ba8b163d28d42527874a62b988a18084e258742b300386de1b4824e1c081de02486ea11d82b217699b111dd982659995e1f380168bc42b300386d209380920ac85da67244576748aba2ca8b163d2845667142b31c082b21769999115c4e68e242b322287ce0059fe5093c1de024845613b800e1b486ea1b784222f08bbe2ae824e000880a17699ca67f997a66c999a22287ce11d8e865e4974a67c8d421c18daa8c6898d093c1de02484ee00386d21b78e9a672997a66c999a222824e11e9929093cb262c5a3568c38965077c092173417b2ca8b2e1d58b163d299e2669998e64899da3e487063c6977502accda4e74093003809242c84222c98b1602a817a57da56205690da09082622bb896606dc4fe4c5417b003809242c8b262c59336259895a14782ce06d40ab0038b262c5967202a852283f896502ac00e59c86d21ba84222b080aa66f99d2659998a2278cc239a817a4c89b8e43284fe61d99ce35d991e4709c5905ec00e1b780aa66886ea6748b2a59ca082339809242c84222ef8bba2c98baa2c5896625699c60e89a2609891ea3c683ca6298a2e37d40ab00390b22c98b1602a896625683a2098a5620e040ab00396721b486de42c84222f08bbe2c98b2a2cb8b164c89faa6e384fe257a28a25080022028592657997e645a72a62687ce18996f5003cbc22ef8b262ca8b2e2c5800e33b86d61b880aa07789667d2817a09392264cd94a2000880a658995e13f8d5a1e687ce1d595421e09539093c00e0778b162c9896602a9966148a02105ec0aa05e84ee00386e22cb81de7d280aa1b58bc22ef922680880022029962630995e61a879a1f3953a53b87620938555077c1de176800e1b580aa077a0fe65799661b88cee42c84222f08b262ca8b2e52a932213e99161d5a72a47a997e34a8caa32680021f3860e5bd41df0038cee07793b248995f5077c1de4898001077c00e02a84ee05e807e1b584222b1841a8089a26630996a657997a626828601b889e1f3814607790d2007809e17b424f005905d05ec5ce65940ab00386e21b588fe1088bc22ef8ac618c824e48980022029a2602a95aa13b817a0ac895215898ce66f98a667299c201b8cba482899e7f190d1158c0021b886d642c85621f3998e666989e6649986267821e222947d158c00218c95aa13b8bbe2f086d620286e242c856222299a666a98a266c899e51a456358b946619297010acc63202a95aa0ac856263598ca63187ce11d45631089a26182841e6658e42666441f2c98b2a2cb8b161f3841e62a8476905441f1f3856243490f242e841e19b84761e2991919bd9ae1c19925182c42201f8ac602e85ef060805511dc88a139962d0acd9c639099c902ac422689841a1769332164932213e98ce66f99c666298a6647806e227828605180aa1e2424f489800e1b88b2e7d28b162c9895e2598632108824e1a282b257d9b8e25085ee4dc95150acd8761b899a2138868a2cb9f4a13b889653c424f000859209384ee2ef8bc200386d620286e22cb9f4a42c84222b18b2a1768fee0ac81523068056483809e11d860a138888a19b94f20c998d9182d91a66184b61f3860a504466f222817e5058ebe36d866d11dc59261b988a61c98621f385e212c87063a442b30038b162c989661b88002164842233b85da0938ac20608aee3448c7e35d82b239298890acc59239298ae66c8216138888a25b40af2f08baa0eb400f02b800e0ac90da09a98f90acc0ae00392260009982674859217699fe2ef8baa3eb84ee678889e637806e02290b22cb82b262384761b19f4a66e84e20c9888a53c447700099d22f08bbe2b1880a66787ce0a1847662c8c1a64b84b635e860b19d962d11dc41a051920a028901d0acc0ae00399e2489800266099d216485da67f8cba637806e23f842268998b248290d244d88b626799ee2548e4267d40af489800202290b223f8bc22c98baa2c593361738966256a0fe14781b60eb90060d080de168969d003d22642c88fe19c88a6630996a02b806e44b913a442a046411904239e95f6003933208490da1278122090986a8c09899003d8c2000808a57d8efa4cc989a12782b60ac800e0a1995e1b199621e6932213e99766458cfe182847539ed8c26598bbe2ae8baa1768fae65e8f925fc8ff640a4673489800242c84222ef8baa39e99be16485da13b8fae6778f92590963219be43e19b86725934e7b39ea26e40990da09a98e9436c4222b18b262c5895e256932205e50272ae924a409866218f9715409caba13b951139ed226000808a42c84222ef8baa16485da13b96423eb909e2b48f9258c969a689989248290da4098e7a2678e426348952635569b2b1985e19b82166248c1a62e84b690f964d) (ReplayFast.packedGroup 6 0x1088b7a3e781ae1778f426b941af2de8bfa4789a5e0e8a44a062c7b21a44113204861903cd3e603c8fea4fe40f346f93f63fd93e5035c0b201540af3af873648c4047011925602b91be49840af3fa9241011cff64904007173800614780170978695001c0f20d88006173933602284222ef8b2a0e8801601185a20009076056a1762bb810a3f5404700183a24cd80d601180f22ae800e80599de66c99f262298da2428326558401701180f22ae800e80599be61d868a671890a558400717380d602b86ea1b4801606b8112001417b13c8691035e0fe1748ce61088ac26ba907a47a88a21a3868608f844e0618aed011c0d62f08baa0eb8046174810f099868d035c0461ba8b2a1748bbe2ea8fa643f8fc5011c0461b48aba003a01601186d689b8bbe0358b2a17385a2000a17604487e23f540d70118aba003a0161b486d6427404703c84222f08bbe2ea808a0438016062880a200907605693862bb4017173933602280f200384222f08bbe2b18b262cb8baa1ba8fae20288020059076056a17631980564ec80d608f810a0b3829663d8b2a2c58f4a2ae800e805824e01181790a5cb2a2cb87562ef8baa3eb8bc21a89886665866e5189535011c0463849a023c699b5011cb2a2cb87560a5987261b986201182b10a5c90a36e981d093d9c638499cd043c5ce044800204386ea06b85a215841af2ca8b1603c93363d28bbe2ea8fae04480026668fb267299fe1f38f8a5eb410f04480024cd80f22ae800e805818a0d781ae67799b2636999a67c988a242832604387ce54f41af17385a2043418b93486f5044c5ce022842241d815a46e937e31993b22bb410f4cd80f22ae800e8058b2a2cb99a289b99be66299c633ba022934875a7c298761a28756647890a1c1952903ccaba003a016146808a4cc85ce808845e1b786c6319801615e80023c38baa2f086de0eb8bbe2ca80f20038baa1468bc217386de0eb8266439808a1178c661b1801615e80024cd93322aea01604399de636999a67c98ae622828602a410f173851a022845e31986c6005857a00086de80893362ae800e80585a289b99d266298ce67198a60a199be1a980aa0c89b7661d40ab227806e17188be44b40172f08bbe8588809003c00e005847a4ba852614a8295024d24a3b78611005c01600392ea11d40170038aba931801614886261a384ed005c10e003809a1088ac611e86720058552044815a0154017005809236e80aa65e410f13f84fa0a540bb95f959a52440172ae800e9318016882800e4ba809214880aa0939979005c0161b8800e0268aba93184222f08bbe2b18b262ca8b2e2c5860a25a864611a85ce68985c206b818a00080ba2bf810e1ba86d63af880a0fb817e66898ca661841e65846472c580161b8800e2ae8cf22b08b2a191460b00586e22ae800e33c8ac22ca8b1618286473d38ed9182caba003a4c62718bbe82740170038aba9318016192852a4baa20911dcaba11d4017005864911ac00e0268aba931842218240172ae800e8078015024cb262ae8b1600387f24ba86723528ca9005c01602486ae6b7800e4cd8aba93195f6882409311e80161b48b2e0038aba192a29e7d2893a2b0a4c633c88fe1088bbe2ca92ea127a08213f90ca352852235d89b6191846a19c8caa02446732aea01e57d446b2ae98c2660991661a879a10580a601780fa56195364a7957e40d8e8a3a08c5e11a951d191c646658464b003809a2aea4c6108847a182c60a4ba46476688aba16ba01e66c46272c98b162a5a4ed182cac62c581862728afe01546035d78776557447b2ae800e11de20a93140172ae800e931a20a00580aa00384572aea01d02ac00e4ba86320268aba9318cf21088ac22b18b1657d89ca05680562bf80932088e1d005c00e2ef8aba2c98b2a2cb8baa2c5809200592ea82084561fc80aa13c8fae66c999a3ec87560ac9929115c00e0248aba8079979005caba9318bc22ef87da1739962659995e65e8e9a000880a1f3979220a84ee44396361d88015024c09265885ce0038cf211540930038cf2024824e115c0aa4ec82950acc7065dd424f00392ea36b809a2aea4c633c84222b08ac62c595f6272815a65c80562bf8822077ce1a65f409336b80922ef8baa3eb8bc2173996665785c2000880a1f39791024c5ce2239965003cbc22ef800e1b786ea1b4809213b81de0ac824e11e8456659995e9c985c2000880a1f3979258d882a1d88016443445700386de1ba86d202484ee07782b2093847a36b8bc22ea845611d84e613884b21a8898e344874a011c046623447711582b2093809213b90b211d8db658f447700386de1ba86d202484ee07782b2093860211e445742c800e1b786ea1b4809213b81de0ac824e11e85c20008456180964d115c4e613886025f5845611d998e665986e2678952664445766f845661d899e25499c1180c88a158c3a263a447b668996266e99863e48476170800111dcbc22ef855a1f3880a5e4963620a86468bf910d))) (q (q (ReplayFast.packedGroup 6 0x48743333f4a0a200b916a354824611185463baa71a450845e5a08cee2e2a33e0cc461f099826a4ad823a394a3e10ccc69604e80e24ae83322a245473db8d9646b90ce1e8447700b916a35482468288f6e3f48d9611d84461ba86de37b882643b87a111dc02e45a80de35482463baa0a28828fee0e8937a4248a6611da6a62ac91ae0ea44777219c723e3887a5fe424718785d600b861e037824622484763259e063f4a0a23db916a354854678ba71a18888123ba8ffe1ec914234e981a6d7a20a88446233ff9c21091c61e176861e1758245151ccce43d424700b916a187a0a22f18fd2365854637c81a6379a5726b9937a925a6a693282464868b8a5858e0e288a1861889aa21e996a5188cd261529141187e0a23f48d9645a952218744473f4a71a4c2802e037916a9c685de188887a192844619b87265e2466f45a881657788565c84447111868d192d3422059391187e756151e20a9c6861e2748fd23618dea4d2819e1d486965a4444f1019aca7af890a7b144071019ac62439ec1101c9062c2429b10a8299100c7ee2f843d716a94450eedd961689e1507cc5ae1689ba907ac1f207a43171649a810c2dbb61649bc108ec23a4ad85ae1688e3e765423b08e8e4e2cc423b7a78e4278541eb77481ea79641f377485ae1649df907ac5a276841e331894a104fdb566d28ad26be40e34fc80e255941172e0811604f411b1008405040ca621ca405700b87b2040842211384ee3bb811a4c2866e07a81e207c805608e83d6543819e9c4a7562a8962a0ee423b108823a0c2411b13b84223ba88660e493964a98d7e0fc86d63678b221f441033fb81021ec8eee00b8d5208f8649040c7b23bb804a04085f2177410351b94ba4818c6e4569c06151810204681f20c5466f10886490c5e12221a8316327464b0fe8d728479165191ca1297e438b0e18c0e49140cb0e2925a0329269047c21202e97225fe8a764e48af65fc8b462f6a46a577a3d25578c267ee91a646d964e7d0905a19181ba07397e6047a5765f0411f1ec8eea2e0a0823569f3a239913e39f8ea641e8ad67cd99ea7cf88ae2ee8c2a0479269191d7fa29d8bda2d18c15189d2e2369a1ad186cfe65e2410f812810e175461331e8d61182c83299893d5174c42210a85dd0b6d2960b685a716b85a674945872958a725ed457b3618f99101d48e1018ff2522438f0eb838e3d545630228ef914cc3a680c9fee8c8452b48e967a16c859a6a045275f181ca572447b5ec8a425ed447721e80dd11ac3a6474441f72985b275e435f107835e1fa9491107c80e20694765e88a525ea43ef3e68fc50eacf4e1b98f3d0d8cc1299b92a10d7e6e229ba5fd00fc03e20d95da21497590d5deae4ea9e99024ca1a84f840a1a3403f20d978d00bcbfa697a1662dea5da0249b9e00f802e3b183563ee818a2de80926e78b121a443573ba8c763dc924e1a48256366868e06b87b23d38182069a1ae98d8aed0d0c51a5a5424f1eca17106bc53a14c40932fe824e00f802e2de8c3202481ae0d0804a1778ea63b1907a589a71a64c89ba1fb434309381ae177815a3baa65a5a38f7216142b34c38e5637841af2de803e3ba8fce00f802e33b8ea62de824e69780920ac8c7e21c8f762108d0606b8d0e43394a22d6886d0ccda9a3e39a890accf722928bca86b4093093803e00b8ac26ba80923348aea208804a57d84ee00387a1024c03e3ba8b7a3d386e22ef8bc22ee824e024965238e9979024cb7a6ba824e177804a05685860b28eea3d380921eca319024cb7a30c9aea09385de6e78bbe828804a0568586219a07e15f8eea3d3802e02481a62bb40936e78bbe8289aea09385de012815a161886615f875e2b09a5e00b80da0d0809247382b1024caba6e780922efa0a220c9aea2b0803e00ba0c237482ea2d4833241c9fca983a06e3b19079093c03e2de8f4209342b3832865619d940d0a5da8a4b69e01093cebe6b941ff012962500fdb9e00f413725d81da28fa0d100fe3fa1ec803d012cd9e36185dd00fc04a00fa6ee04da0a25a3824e44987a217787e21be83aa0e89a5d04dc04a00fa6ee3dd8f7204d8b7a2ec9a5e3dc8f762f38bbe012803e8fea6ee464802e3ef829606b81fd0a5dae63339432448871634383d221b424f5a391da44987a2319962507fd62621b8cda5ad41af0f496263438cda49341373f491261e89625012e3fa094a6ed00fc8de9bb802e46b8d5a8fe8d4e2108692350924e2de919234d9ae63ba803e177889a022800e24ca542134403f056885d00bcb7a10b842210a81ae34da35e6b985de00f802e58e88dd00fc266888402f9bc842a1088b7a06b8d368d79ae6177863281a8bfa0c788de94483a291287b200b92b24d0927a48f93764b980e20d2402f2dea35e06b8d3610a84226b988de0e8a44a3cc8eca47d803e177802e4d4835623587b29bc804a2fea51207f831e81a842609382964aa92724b781364d342973fa92d24ed929a4a193c1093e35e3fa925d06bc42a) (ReplayFast.packedGroup 6 0x1339eae4c59d010f2c8fe24288ca7a6439f1578642762904a78743838878bf64608da207542a72fda1fe07542632b0858e10a8d9231f420f163a1ae63f41e737380d21a38d920798dce3728382034cd9237381e6009826e63f8c8e083837e459802609082620e1837a0798dca3618d8a4cc82a60e780d2120898a21ba5b62a8439f3728c1229183ca23d839d0f2cd863728c12262839f30e8aa10a9ca9e18d420f304a032009820e090826e30481e60eb8dca3738d863648b26163898a00386ea4648aa1083cc1207983ae0218d8a3639f860098dca3738d863be8c3a67a41e70098dca3738d92304826a0e6a0320798a1a16341e72c98d86250800e7d640273638d8a0418025048c39e0e8820d041cc1230f839a15d40273638d8607995063738d923628c12856a01e009839a14c9f862c9800e163895a257826614e8695009cdca3738d8a3238c12041812247b837a52c83ca00985e5041c1e6856a01e3628d8e372891236195063738d923238c6652882a606381764599efa041948692da4590a9c49a1a59289048cd8e36181e65418dca3738d923628c8e304812252c849a9a08cc60228f55048c1e6856a01e3628d8e2448d86323818e05d81227be895e2c5a3ba18d41e73728d8e3618d8a32389120798d663238d8a3618dca0a98c123738d8e24481e614b837a0e186374c9958d14bcd9280c800659942a73728c8e3618d8a3638dce36489120799aea86b8cc5079c1e60638955079d62a0798955096c26a34841eb5269b4100fcd563b481ea576825a32197f63558f5e89d8d861b28fc600f97ed07ad38a5fd8d563d7971e07a955a3ab86ca47b8b565fb9cf256b8bda29d8c2646d905a305a57606e81ce5efa63a239907a26283ed096cd564e28f9a0a9825a3b597ed0a9c2ea07a9559096d7f62d18d563d78fca20c8fc64e28eae41e971e986a63907ad7f6355938a3d78c123e9a2763378ef27eb8eae57697ee2d1803e3f1907a5c78ea298e403f576938a3d78c123e9a2763378b2a3bf8f023e68c925d6a0323df97d20bd836a00f8a6287d419319c81923e88d563ba8649064cfa23558eea3f180de1a185de57d81ea0228f8a18d866e5fe825a2bd9942424866a0a987b2209a676820852e55797c29d481920e684690a9c5de02292ea4c582a64ad8e3a1d046371a18fa23558eea3f180de03295c221891e61a2a31a450928e18d84661689d491a2cfa2355868657d8eea3f18d521ec8ee62098dee3418d9a096a1ae0e187120e046873e88d563ba8fc6096868d19ccfa235580ca3548bb22ef8bc62f380e23ef8f763dc8f6e4208dee19c8696063819e099826e08f83ae28982a657b467317793160ac466f037880e188464b17c8fc50a9c45e1b78915096cfa2355825a09994ce0a996e5096cfa2067937a0328d563ef80de17795f69d4826a09683a286b84d291b8a1293194861929852224874216883ba2679d91192d6c2040a3e118ac6ee03f41432ed8bc20e18141187c7b21a540d701d815203540cb0328d55151cb4e5429ae911dcd9e27e4447785995a78843f331c8c8e37985d10e3c9ca023932d0b1c1820b1838d0d2c0e60d243c73648de90a9c52298742739bd9229091cd2609c92f5038d1ae6d740cb828916a00b8fd20328fe63ff80e209195de0a98ec66508fe63ff83e65578b5639f8d523db907a98a8a4e5708bda2ec92ee0a78ef642480ba26b42a73b280e1091cfd28288f6e00b916a35480e20a9a71a0328ffe3f997922f38bbe2ec8dfe3ba83760918ec22db907a570a62a97e885629381da0b98b020f142a733490f5091d16a032994200b82460fc82a63918e5229d8e5e7939c8e09990910fcc0ca3f98ffe45a99420fc97c2828802e35487b643b43f30328eea29a82a60ccc7b68ad42a72f6a71a3ff916a3f99792557900e5c840e39c680ca3ff916a3f9979200b8d528288bce3ba83326508bda03888266d78f3e1d797c22e28a6a55782a657783760baa1f618a885203b975e1e991410a9ca6a2c88bda61e83f20fe81ba871909246a91b683580e6453905a2c18e5697540e345a80ca00b8d520cc99420378ffe3f982468288f6e3f48d969c68d2e43d91ae43385463288cd65f091421118a6a03895de88283e64de955e2cd80ee33d82a63fb93ea2ac9d15038cfe63ff97c229a802e5e480e288293790cce0a22ec8eea3b088422e740e387191a27f28bde00b91565d791c6557900e57040cb00b916a354a0a22f38bb23f484760eb8332069a20a0608fee4de909229980ca1ce91ae15186fe2ac80e1032d16a00b90924de80de8288bb22f383ae2bd8d520328ab203888262208e7e5fe97ea5ee8f8e8f640e31ec87b6439914250880e25339a91032e0a22f38bbe00b8eea43b9b5e2e087b61b380ca103433300b916a35482468288fd211185460cc90ee1b89b5d0ccd16a00b8246037a71a82884762ec8bce0eb8bbe4208fd23548446151861e424866a0228f6e0cc84523e1907a1a395c23478aae)) (q (ReplayFast.packedGroup 6 0x59d6679b84be029800a7ada17677285ce740806a7ab807a6dc810a7a286061c2846e4c690b501ee0e60869e9a3299ea1014c52e094802a6b0852e0149d0271a800a7ada17677280167599eae1a3806b1318f7a426a0461df919e4f79b71014c51a01a402b0059d6614b868e00a9ea214b869214e9d3500ac5ce740800a7ada176772852e672802a6dc805201e813a5a19e9a09ea0e501ec95224f9eae83b9e99014dd021278c4500ac0b2283a249005c12a0059c6a0029eb64c49ac214b817a4f89b720289d0298d9eae3de90aa40f86921409e6e127a20a06983a26f18c5623f890a0ca9e99005c12a0029eb64c49ac2347852e7a8821a6dc9c6a5149aa26a9850279b852e88283a20f983fe40b9bc5002c0167a8807a00a852e1a580167a8800a1489f0d011c326055402b0059ea200285ce01e401715d800a005812a16d4017005800a772802a146851e14884f279b9ac27ab9d6634080a6183a2ea43090c640f911e01180527a68cae2428d3e31592be6f186ea7ae4053005800a0268cf20f28c566f186ea7d49eb9011c00a772802a1479ac213c9d66183852226589ca0d54017005849e00ac00a14b8069005c0166dc849e002852e787805279b802a6b080a2085848201185c21b79dca1b19bc610681461d19e5e017807d00ac00a0229e1e0059b72127842237f852e031887604e9d6612e9eae2549ea200a89e9031c00a127805279b86e27ae852e0c8833e6f180c6170a5624ba899697d9e99031c05279b834e127852e002808a0ce9e1e6729dca0319eae12e857275940c70149e6e0cf9bc60d3849e14b800a022833a1b89eba0059b726728cda4c5853e24c87466c68d6a4349e9a23fa2f5014de1e12784e613884b27ab9ac28c29d65005c00a00580526b0407f72790d1014c49e14b8052787806b1a585cd014c08a12784ea12d9eae75980c68c9830e3064017127800a14b807e923a06a037400b7408016002806a0149ac202c849e672a1167ab84ae136850e759405313784ce12a805101ac166759806a177801614b99ca053934692b9ac23c18131053c1667599c6a005806a05485de174800a67283ce0e9836688281321999ac202c814d059dc6a005806a05485de174800a14b99ca031945208083ce280814f86b92e274c87f6066413301a9e1e0029d027169016145406b01a9ac200280167408dfe04a851616e909a77292ae75989e63c59ead04ac52e1a34083272808e3be406b005824a7ab852e1a39d0232c801601a9e6e14b843a426a0461a4850675992ae15993a6772406b14b8461002c01637f83926b0800a020806a82d40837a8807b38d9e1d01ac52e02c933e01d9352163400b0059d0279b800a13284da12980537879eae2799d65002c0160e49ac279b80b2740852e672807a6f1806a002816687c812a9b484361109eba3288cca7a689468a780820538ae62b880520be8d0e0d6839a316412b0e49ac2005a1327599d02426a04615993a5002dd0201e9bc601a83926b08dfe82d85de14b800a14e909a1a5843501ede6e00583926b080b2740852e01e85e67ab8636426812a177853a04c8696251a17904ac3926b0807a00580b237fa1320149d660a0828e797870604a9e1e11c90b6135a00e313412b02c807a014852e14e82be04a46371799eae0e49ac201e801602ca046002a1320149d6601e9e6e005852e18d86da79782be19ea48e14e9e1d002e01a811801614b9dca17789e614e9d661a5800918dc7361bc80d5179ce267a844d701e9d0214b843a11080727a6815282682ce26fa22654183dd10dc436740439387c83921359e1e0059d022799d6617985ba77245e712a80624ab909a10d43937a884d6787a1f21928016672937e37f852e0598da632d839230092f231989e675980a674084aa018966a7a68cca241863679b85e64a0463714b8635192dd0200589e675984aa018852e77281561799e6e18dc5361a54157183a2ea430903e0298155179c32685f4017005857738c9e1d145cf7a10f9eae3299e99143c50e79b44d738d9ea1005db72740852e67284d66b0807600585ba77287464349fd642e8e2e7a885761459d66849a4561439eae24f9e6e32c9e9a13680727bd4577127850615d4517672a2d209ec4a612b9e6e3c99ead005cdfe1359ac2005827a14ea0b509ec4d66b09b72740852e09e80167ab849e1418cb275985e652c877a14545e71279b727599d0227285177a6807251044d70369b727409ac2179821a7a884d616e9dca1d190d27f58f7a7ab8ca649f9e99135dac26dc85e60869ea2740806214b8696135849e1428ca675994267a644d77409b726b085e60869c6a14b869612783a26f19ea201880a27ab8cb218d850279b832611084d642988fe24290467a685162b296b918ddd027ab8cb21279ac2018a1da6dc45e76dc9d0214b869214b80de81a80f2018849e71a83a26f1832679b85361409eae7598cb2510458f31080dd15de2d2759452f71a849b10280dd120c4ea) (ReplayFast.packedGroup 6 0x134827509fcd562c68b163ba8f3602e82fe0cd42773558b82091962a2a8827e3259c51091cd563ba809699682ca2e08d523818e0a1a78fba31f8dee450a31a0d3824693288260c88cda2ac86925ba42470d380ca02582ca3558eea9968e063548e0a3ee869e37ba31a4508c7e2198b1a2c58f3a02e83360c882763398246435434f3558b822558df20c8433f0428a210c8cd560258d523baa65a3818e0a0c2cfba0bf40973558b82354830a025895658a83220bf833b3b18ea641e968e2f188f10c8cd562e0809658a89562c88eea032a39a3338ec68cf8b9a21b40973558b822db80960c28eea4de80de0ce833e8e68ce63338ec61d4a33e450834e0c88f8a74a9ee612b84de75fa30e6bb434f7459ece12b84de75ca30e6b4433b3558b822db80960c2937a0378f8e0c8833a3259e7e3ce8e3a7b3433b3558b822db80960c2937a0378f8e0c89c762e28b420ce87310cfcd562e08b6e025830a4de80de7b483223e29eee3cd9e8222383290c8cd562db8b822cd985222c8321025e4c66fc88c2025801223186fa31aa33e534433b032883238e8db65fe979255797c287191a246a9fca453a0e224795de03983fa424427f3558b6e2e0937a09f9c860ca8e3a720432b8298fe62cd430b355a6a60c282410c8cffe60643173ff958109fcd563baa39a33780ba93242773558b822a88eea9968e0a38180ca21982ca9a98d521a78fba41e8dee450a31a0bfa4ca95c8ce602e827609f906d0c2cd562e08aa23548e063828fba9a98b220328fbe2e6886e1ada33e41e8cce0bfc1923fb424335580ca5a382fe2c6961a09095b50bfcd565a38bce2ec9ae605d8fee09b826a06492e262583ad0becd560328d522aa8ab20be82fe5a342fb3558eea3548e0638282fa3eea3590bfc8e62ec8bce03890ee56d87b61f742d73559ae635480320b58aaa2ac82fa5a391ae1a482b10becd563ba80ca3548e063828fba3cf8f4635380ba31f840e0f48ac228142d74508d566b9826e3fb826a5b0a4b90b3c2ce3fb82ca4798d563baa65a5709ae635481925b086423b18ea641e8aa209391428c685f90b3cd563baa65a5709ae6354828e1ec8fee1d4a0be3d396c21908ea63569e4641e88a90a3c2ca4798d563baa65a57091428c6864e1199589095c0de3e38fe6575818a3e28d5635482567bb8ec63a9907a5f781da08f9b89095c0de3e38fe6575818a3e28d56354825609f828d0afd656461428f7259b163b18ea6076907a5f7418b424840e071865a7219c3a0959b1503bcd566b98fe60378f8e3e28dfe3ba8d525e28af620587325c68fee424865a03b8e063828fba3d1818a79640ef3f9971a424865a3559ae60378f8e3ba937a2aa97de79191fe1a497ba1ec81ae1e440333558eea4de8d520378b8a6b982be00c8f8e3f9a3d203f82ce1ed90925858f1e82f8ea641e8bea0a3403300c82be03b8732355937a5fe8a620b5a3d257742d75e483765fe8dfe2f98d562e280ca20c8d52871a1f640691a20bda0aa4798a3a1ea91c65f98c4a3818fb90b4c0ca20c97fa98aa2c657742bf355803203282ce5a38bb2249a15621b40ef0b58d5500ccd562e28eea3548f76996838603b8aba0cb8c060b48d9a00c8e0a98840ef4de80ee58590920b291e657080ca21987320af97fa91a95dd0afd5c24de80ee42496163558eea99680ca2198b8a6b98d520378f8e3f995d6071828f2e28eea0b387b63c7a0be3a9907a2e58aaa6e240ef18a8d55033cb5657782ea98640bb02e8d5603b8cce1cb8f3a8829ae502ec19203380ee355879e47987b245080ca570933a1198fee53380ba6fa40cf35580ee0378f8a63e87b21e7914247980ce6fe846657040ef3558eea6d78b9e3cf8b8a1ec879e479914203b87320a38fe62f697c2488955d0a3c0de5ee97fa34e8f8a72440ef07e8fea3ff958260680ee34e9c366dd9a3109ec66a94c41f307c800a6eb85966ee425376b8596780424b09283166a6424b16885ae69b41f307c8309087c5568d08c55083c39a177808a57d82b24ad8fbe3958e5238e846a79141ef61f838607b42037a79dee1669d21066c19e05ec17a88289c23d7868e083412305889d2270812105ecc0a07541670599dea1669d1d059c5b21689cc1041c9d22708105053c9d2177413b3d7810504ccf5e0e082fd04bca56810412b20c87fa4f540c72699b6101fc426121922d01ec38680c915101dca3625d88da2ad8be622c85e9014d65a74e402b3b6914a8f140177d5a605002c0de2fe802a0758016002852e5244017005800a14b867d00acfea03780162fe800a14b8ff607594dd005c02e037400b037800a7ad99ca2fe801678780526dc9c6a0e6802a30b82166b0807681a852e01e89fe9448bd204b8fb602d407b0059e1e0149b7271a83fe00a800a7ad852e672a06e198888688281827a290a201acfbe86b405301483fe71a405300a800a7ad852e81f402b0059e1e7a8821e0889b726b09c6a03783fe4d1401714b9c6a00a9ac2014868e)))) (q (q (q (ReplayFast.packedGroup 6 0x9d440bb00c80ba20940af21b868e8cf8dc29d4409700c8012067909230380563ba95c23dda65a885863e17c868e9d398e64b1407b0629791015e20a004403f067801100cc01250b80128f9a1ce00c8dd630281aa11794060664013025803e01e8ff600498323d78c1289d8fa6337805657f80c63ab80ad031c03e01e8ff600480de162880e5e940af3d793d22528dce41e8f9a5cf984228f92fe25d81da0dda0d25e982f65db405700f807a004a2763d78c123e98cde3fd93d260c81fa015837a030973e47a8fee535a3ca3ab81a6299907a532a5ae6108aaa25881ce036914690e407b3ff803f0048c1201e8f5e3e980963fc803d01ed7ce4e0801230480563d7a2763e98cde02580ae575807a5f78a3e25d80c636191ea3e69ffa0338b86038a0863aba04e3fb8b9697b40e304681ca8348b0e0bd9f665d5837696940cf3048f5e3e9a27633793823618f9a25d8a3e57595560baa0d20769719031c0123048f5e3e9a27633793823f181e63e6407b02b80123048f5e3e9a2763379382031958e6ba807a4c940c73048f5e3e9a276337938203140af0048c123d78fa689d8cde4e0837a02b80c2031cd8601240c36ba8fc680c8f9902bd3820048c123d78fa689d8cde5c6820a5d580ae5e2884e02597f63b897ce03797de3808ef247b95561449cf20bb865a073a43a45c917a44090e21c340af733886611d8d7d015c09601580123d78c123e9803e3fc80560048f5e02b86ca5fa40af89d8f5e3048fa639f8dae5ee97ce0409f7d015cffe0048f5e3fd80ae1b2805502bc01246f8a1e60c40573fd80123d7805689d8c1236b8fa639f91be60c9f7e613409746f8011015cff600491be605404b382923500cc7b202b40130048a32025937a3558d5200c804a015833a298a59d015cd5602580320128ec64de8012299909228c9ae607e8c962bd818e03093fe58a856e0159c562679c4d015cf320978961012cd563ba80ba3d140334de801229880324de801229990920fe80963558eea0328d5228f8a5a3fa984660680c27228f3e3d180e2353879e5a3907a21b8e0618440334de801235580966b98eea03280de0408a3e2988e4609397de5fe80c23e28f3e3d1933a760879e82c4013355809600481fa32580321ed862a0be804a1a49e0900cc01207e809635580ca00c886621a866e47995c201580c23fb8aaa012914212286921aa40570258d563ba8f3e3d180ba09d83fa0be403300c80124de8ffe3fa831658082ea1888dc6423917601580c2611a4fa57040c33558ec63a98096354833a41e82420be405735580963ba80ca3d1879e21b40334de809635580123ff8fea5808eea35495c29968056423917693e98463818e0a3ee80323cf8f460be8275015c2ca47995c20048ffe3fa96023a3a1aa611909200ccd563baa65a3828e060259ae63548309004c0ee03397925fe803235580966b980ca20c8d522bd9942062886a479811e4248056090968e030811643b8012091405735580ee032883200c80ce5e497fa2bd9942062886a479811e42495c255780966b98056450a31a0b584661db9d5209d80c5062d55e5fe95de0dd8771033c0ee5fe803255780963558eea03288323548866570a65a03397e63818e0a3ee87d23cf8f460b5827503bc18a06b809635587b203b82d604541af3f98d560259ae63ba8d5282f8f4e334818a1a680ee5a3924e43b8d46004a0a60b581ad062c0de3e380323558eea99680ca21980966b995c23f995d606282560b342773558f320259ae6012811609f8276355879e02e8d5602580ca479886e0fe80ee047909109fcd563cc80ba03291ca45081fa3ff8fea09d879e21b83fa59f86925624277533828d045cd560258d525a3811646b8f320aba19a091cd560259ae64de81ae0ca8ffe3fa903261441af7b48e167b5411735580966b980c30308e3a3859ee1030deea3889edd012cd560258eea354804a5a38f723db90ce4be404b0258d563ba80ca030804a13f8bfe3d3404b3558eea02580c2045827e0128245045c50a1408f4d030cd561d480c1031dd7a38e9d75030c0ca3ef849e35580966b98eea3c280de0309d7a3e38e4a750834206b841e7299a628028cbe8ac9092429906a38e9d7635688729c19d52223811e1e340c30328fbe35580966b98eea35482760bf88fa177a00a06b80c60c8833605480c263c811693a43377219bde68b9c162699b110c8c40e04281a606083a60e683d22bb926a1918bd1031c0963558eea6b985de06b80ca00c87ba3259cea7a09fb67149db204280c50bfc27e367a176091cd560259ae603282da09196262198fee1039c3109fcd560259ae603785a65708fee196909109dc0ca3ef8d560259ae63ba8d520d082468cd808a09d82fe09f95c10bfc3a679199720eea1ae1349efe3fb8a1249a840d09dcd560259ae609d427f35580966b985e23929df109ddc863929c31091cd5600c87ba07e8c9678240973558eea0328b160258f76219a65a091a24e8e6827e) (ReplayFast.packedGroup 6 0x1dd82a605d81ee05e91e9057cf5e3f19aea4c98f7e3e641133fd80175239252062a06a03c80160449472057886a502944e0ba8dc642391763fa94de4648f5e4028ed2946907a530915e93e802234d94b5057c18a494948e04e8ddd044c2ca005c18a81a80f2494948e5178766005811256b815e537817781e894a3738dda46494960e18bfa06082a6175a20203186ce382996205d415f3fa948d044d45e51c815e502818a81a80f2523876649495ae21b811204e94dd057d48e005818a5408ddd005d48e0059472513868e4f1815d005c18a81a80f20bb8bfa494948e0e18f7608d940a3fa94de464a07a337858a34d944e030918a0088016530418b98f94d505dcde6264a3b9057c80e157863a762413b81e91923379ffa15ea0b904cc25e177412780497fd048caba003a015045cc060b1410f39b8e761bd40ef2588021033c12600840cb5418021005c01665340976ae9aca1f1920101ecf5e878a53900dc28a0044023004807a00880ca00b803621987ad00dc02e01e80ee032828a1eb4023008807a004802e3fd9795008c10e01e87c20458132004a06a00b816200880ce03b809605d868e4f1880e00d9e0103bc13200491d600b807a4e88fe24e640cf01e876a03b4097045813200483fe058808606092660b081f6033982900dc6de1774023048813200491d6045a06a0ff8022058808600b87c2025807a926a75692585d617683f205d8036152906e1ef94ea3f79e01048c13200494be1f0813200483fe8828186048938e01e880e798412301e8132004a20a20391d62fe802e048800a36e813904cc01201e80ca00b87ad045c7c202b801210280ca00b95e2025807a3f895e621ba5b502bc0ae004819e0578fee4fb829902bc0ae004410f0048096043807902bc0ae058410f00b8ff65d840cb01e80ca004802e3fd94a600b807a1028fee3fd813211f40cb01e80ca004a06a00b8ff655a40cb0328011040c84a0fa40cb0ba807a19d809600b810e04597965d891561d9908e0448f5245d981e2038f5e464942a040980a5c9a4fa032410f01e8ff60c783863dd8bfa00b807a19d82120ec80965d88846062981e46481d6337972603081c686a8dfe361908e437862e156993603186da39c8e0a0eb810e2e5989a14c418b3fa8079025c07a3fa809505dc07a19d865650f409705d80123d78f02841a0920b288329468dfe025802e01e87ae464802e3d7811652995ae5c9979604081c60dd80ca97492fe157942a602417701e801200b813b3fd981d047c02e00441173fd8079040c212304810201e8ebe5e5880e0758dae1a3839e5c941033048ebe4e6811607540f72c98bba63c99d60cf997101ec01200b80f6571a06a55181025ec811e032807a51e847a0ba8976072813a5f08f5e8348b1e3a7413b3f697bd01ed7be1028fda01e97c1047c1022fe935e00b97be3f697c289d91923d78cde047977a0e1858a0308dce38282a6031411f04080f65719f9251e970a071865a0c18376215a521045cdce2528e0a48b41030458102046ca7e2608139040c0f657186c251e8bfa4d780ca16181160758dd63728f9a7ef8dfe040411700b9fb25ef410309ea20903de6f203d40ff205800903dd7be2fe8fda5f081d63d781224fb40ef1d99569038c1a617b40cf8828aa5032c0ce0329811033cff65ed40cb032802e60340cb3088011031ca5e32640bb0e18c9902bcd7205d82c1025c40a01ec1323fb40570c99c2a0e89bb900fdbba90882861b59dfd00cc5de6a280a206e80f651283a26eea42231586e2780401300c801235580560668f5e3028fa61b5807a5258d0a00c801235580560668f5e3028fa61b580968a0a09e372803e3e69ffa0de81aa1b893323d5a00221b409701e803235580123d79fee827407b004803235580560668f5e8a0a09e372803e3e69fbe3028fa652580de2cb8bc21d3800200186d61b8993634785924c787569ca855e5d3405700c8d560048f5e87fa09d00fc42210a819900cc05602580323b18cce0644033025805600c8eea3548012037872e0648ea601e866e00f8816186407b30383863dda65a21c88224918c9a1b58a0900fc03202580561cb81923cb8f320328d52004803e01e9aea4938d463448d0e450819e5a390ee2f38bc66ba8af630396b242094a292f84c2278407b00c803e5e497fa2bd8732015872e0648ea60048c0e02580ca20c8d52341907a2088c7e57097e61578a4e0008a4a0de807a0b480fe424403f00c97fa2bd87320048c0e3ba8d524b395c20e182ca996803e577918a4799092565a469025ceea0cc805602580ae0649b5e5d488263cf8b1600c80561cb8ce60048c0e03280de061819e0e689c2274840e89f861e1008a224b3835e4a240af025801230380323ba833201580ca0378ec61cb8186067839a10392ce1a38546083409700c805602e8ec61cb80123038eea0328d52061819e02580c602b8f72261837a8919f860ea40af3b1872e0318c76493952e02b40c7160868e)) (q (ReplayFast.packedGroup 6 0x89d933200484520558f5e3ea80270418051006c962008801a009803e6a44027240890e6a3401b25880227909a962419e39001c006056836287f80070018a1a1a3825e0678056079801a03480263398131015c68e067825e286800623e8056037805d04cc03208089620089a7a1668271037c18e008a0360378031019c9ca4ff405f77b9ede1689e9d015d33623e40071a380560018d92099930215f4007001805606280220178cce338825e00c806604c8906746859a77941335a28031019d27600c405f0178055001c0560648ce670f8d8e4d693ce41491ea06294ae83f800680d802202ba3ba18293261014057064818a008941a04ca0360199316097805504cc02204c803214a89062438abe0ab8165019c522147805700c8056591806624185a277941af2038031064c6c2004418f4cd820e258418b0048a3280141572fd8011054c3ba8f8414b2a18021051cfee005410f2e1802103ec5de3628d8e31d8c660988bd1037da7a168808b5839ed1019daf22419ed9015c90e2409ada1689a75011c44e03b403f78d890a790403300f80320119336015403f00c803e85d80660229e62099868e00c408b333808900fc0321a3803e00ca1fe037800a099826e3869c61037c0320999c6d00fc03e03780321a3804605b8cce01740df286803100fc03e0118032002852a16780de286821e02ac192008403f00c9d0600f80aa28688f902ace1a00240670118032015ca1a05b403f0119cf6690803200f816e73f826e2748cfa1a580521278cde7429bda0e896126e8403f00f805673e403f333806602a9b1e08f89e61a5849e14d9bda73983a200f40ab086805e00540a3084868d022d1ea0668149011c0321a3808e011824208288c5011c03209b849a37e80dd00fdba272e8046728403300c803e33889da0144083259802100fc0de00c803e0178cde4648df1017c19e0348df100fc03e00580de2fe8c322dd824e008403f005803200f805619a81ae78480320159e1a7359a8a64e89d29d581e670f8cde789805e82680862539bb9017c032274a7560799c3e3379e263e080567868016054944a0e88f1240a9bb9015c9d2333805370f81e69d5403f00c89d2022a09a339801619a9966201403307b815608e805e01481b6095808206b802200f8032088a56100fc25608e805e01481b602081ae008815607b82221584033095808208e805e01481b606b802205582220959d8a07a81466a280a207b8016512841a020823a017805206d94b20e881f200f803212781e100cc2566a280a27628082784806608e805e01481b606b9e1a00c80fa02a80560a186c677f403f6a29e12019889e786903640e900244c803e17140830959a8a08e815607b801602089ca0e392ea51281ea80da4c68b0849e0e880a223f89367fc86d607e405f07b801619a9965014c2529d4825208e808a05581ee0e883a60e691d2095805e01489ca4baa2c215440537869d3a002823608e815607b9e1206b82e200885f6014856229e9b99017c00a08d825674e80a676281f2017823a05585d2329941e336818e091810e43d9e221838189095c1ee197425308e81ee0569446958423b177815a16a862634842232a480dd055c1ee0059306054825609a83a605585aa0d985dd055c1ee005825609a839a0e983a209488fe00285d2003825a08d81f2088805e762823a4c5941e13f818e780824674e80a605581fa3159e221b5903a7d39e2644c90ca10c810e2759e1108ec25a08e800909ada2a0889c29096c25207b80164c18562303800e0548365095c1ee0059306054800a78599c27188596095425307b825200842571899dc1094c016093c66a29c9e1507bc1ee46380dd091c00a08d81f20c98251090df7603742376a2859669c41ef03782362a78022067826a07b825908dc19e09a800a89d825a5b0941e71240570159e01087ddbe2419dc1083e15a931420b1b080dd07edbba77f821e78041f7944802107be03668a9c662429c5d06bd6e26a241a71b88a15064cb7699f418f0a5933640840d33fb80d270f402733889da3fb8df20099c3d062dd3a788a2ca42d90629ac82b677f86d6908417b21b93d64ae416f258816e008415f63998ea16b98f5046d55e205953901edb7e75b404380f927d005c15e046801601e80423fd923d057dcf2046d1be01e4043010813901ec11e005807a0478459044c8e6008407b3c281123f88079044cfe2536407b497807a04e8112524407b0058ff601e40f32dd802101ec45a010e06a03c91d604494020ba811a464a07a3378f5e20c8bfa005815e50e8642525947e395817a519818a520804241e807a2b08eaa39ca05e93096227a59de61f39e6505ed19281e8cde39f82ca5158f2279c921241ea0aa93e9481046d19281e8cde36b8e7e475883281a80f2005815e37f8112500943a0ba817a519818a520804241e811a0088eaa51f8d324928a5a0af94c5062c376457a4f60088d3651f417b464a07a337801681a80f20b29456) (ReplayFast.packedGroup 6 0x59b997901ac00643a4053274806a01481ae00d838657d8f7672a405301a824a57d803206780b2004a06a0149caa039838604640b301a824a00c819e004a06a01480e63dd811901ac9d201a815e01a818651189d29d4406b0b989d2174806a56881fa57d80b205e8f0202d8c2e00440b326e8f7686b406b06183a202c81fe27481fa57d839a17489ba06a806a081820a3ef9ca9082c6ba1fe42070c3817901ac39a01a925902cc1aa303819e0f780b24d1820a855821107fc9d206181ee4c882b107ec18607b932227485f20ac41ef0a3814d06dcd0670141a73ce9f29066cb662dc82bd064cce233583b504ae66e00d403f00f845604a8012014803e05281b62fe819230e40d382e8f5e0fb81d24c9403f004812a06da5da034814a080803e81e8067081a2da019807a5b59b9501eceba3f6802e56940678b68e1638e8f8e3ae9b9100fc12a0808012014814a2fe806606d8c3a03481ee07e8016320a24e6ff84d23e18f763ed96da34781fe0b0854e01e803e0a4407b04a801206da5da052802e89d80160148bfa30e820201984d23dd819a07f80368938c823e18d1e3ef94f6034a2da16e9daa38e807a776419b00d94f620e88565778fda09e40672ae9aea8938065064e01e0e8839a0a29ff23e59fc105fc386913417380785dd04ac12a004404f0138e0a041412b04a8cea023c08e0bf412b2d88123023a20a08741170d384463968e367ac40eb05c83861fba44d026c14a0044017004a06a004801613b809a9318bee0698add026c0169318cf2026a1d2066812249b80ea0458b7e05281ee30e82de71f8eb21b592d613b816210885da17085ce0e682b208884d22cf8b5a05f8fbe04a83d9045c0ea33c809a49b8016931a1d20668c3103ac0169318cf2026a1d20669c7e3ac926e03a84ee0488422045837a54385da17380e20608312064926a088a5ca0ac42237d38d1631f4117005a4c633c809a874819a71f86d604884220af81168cb85c2173803609583028ab82228339115088dc2656482165129b021f39b0903ac0169318cf2026a1d200480d27ff40170268cf20048bf20d080160d6835d005c0122fc82d60048cf202684ee08880162b78219005ccf202680120d08bf20058cf202682220d88eca3b5800e13b82260b0836609b80ea03994fa3f694fd09bc26e6a5436734e8d3259d8fea592436333c809a0888b6200440170058c310d7c2220b5435b1b886de58240bb02e80350d5e2da0a5435314882c10d3c4467a78e2a7a9434303c8b66088433f06381ea02041df65c81de65e433b6a180350b2c2ca00d433719d865a5c4433333290ad0cac53a0b043270248011049c602049432392780350c5cbfa03c8c350c0e13e00442fb3608011095c7ca1fe803504dc29600441332fe82960be4037004802e04c8ff604c801200d95be4759f0100dc13200d80124d583b23fa830a5eb403709597060c0803609595be0ba83225e693563c080120c597ae3d7a07a9469c020798136012979d0c8c05e0c582565eb43173fa8131095cff604c403721a835200d41335e3831604c8fda5e4413304c97860049f0656e8bfa3c093420c0813a0178f5e7ef88325df970237f83220958c3a30f90a22c580f22f486160da978251682990c8c0125c0805e5dfa07a4648cde4d0813a20c8f027ef83027c195ba0ba829607183c2402908e41e917693e978104cc0127c195ba3c0934227b82963f697920178f5e7ef83063d88ece5df970241e8d1a071978225d81310c5d78e00493423f69792475830b21b81390bec0f20be43073b3804d0c0c00e004953a00b8ff655042ff882a1d1044c11228a42fb0348c350bbc0f297642e70ff80110b8c11228842d703c805230c42d33d68301084c2129d642cf084a2310b1c2124f6422708482250b0c2121a442bf084840d0abc2121a540172a680150a6ca8e005419f06780150a5c40a00540af02b801501dcb4a01d428f47783d50a2c39a14c4143050936109fe6fa03b427b76195d9046c006046424b092803109dc00625240572ea8055019c08e019427300183c509bc67626c426b00190fd099c00654842630019205097c006322425b001a755095c00606042530018c6d091c0061ff424300194b908fc00651b423723f88c1088c8fe233421f23f88c5086c8fe35b402325a8021083c95e008420b29e8021080c93a00841fb24f802107cc92e00841ef248802107acd4a00841e324a8021075c95200841b724d8021066cb6a008419323b8021063c8ea008418b2fe8011059c0064ef4157001814504cdffe7dc8a320b9a0d1041c00625281d5037d0d27f5927d034c0222a78015017c00652540532a48021013c0062f5403f1c8871d009d2b60029e1a1659dc5003e06a00440034c88b2600380026898a220088026198859216199c1009cbc22ef996a65c8902594400700f800605580263ea804e1774027004803e0558026501819a2b38051009c0120558f6a3e98cde00940572ee8122278403f))) (q (q (ReplayFast.packedGroup 6 0x2ef844a30e8c320a58a3202a807a5f98fda5f840ab020802257680933f695dd01ec03225d82ea5d9406700c806a04c829e458402b0048bfa0be829602e802a05e80ea07f828a020802200480ce01e94f60199b3e6e5865a92d860e6d4850a6cc402b00480820be80ba0e8839a0a580222fe8c3209380aa02480660808cd28e5802a91d8e6e08f409300880820be80120a580ce02a8bfa30c824e81a844a02e83a26ac80b202d81f207580920ac40b76ac8c3201981de02d40cf00c8a663928db60838e1694c97e502ecfbe08640b730c824e01981e2024874238c9af60859b95024c09217386fa1cf80fd02ac01281a802211282fa0e8839a0a580822fea0320598ce205f80d607a828a0698fbe02c807a02a40b300c95d25fc82d25f640ab04f8e323959b91020c0120ff80ae2fe8c3e09382ed008c006004a06a02c83fe0a5a07a3d79c0207980d23838dfe32081b63bf8d1a04e883202080aa55380ce03680e600840ab00c8a6681a897602a81ca83482ea0bd952502ac03281a95da56c94e256781a219691fa02a402303c8021020c03200480b20ffa07a70081e60348c8204e88323838d1a3bf81b637f8f5e0a580062fea06a0b280ba30c803e093808203680ce03e959e02d822e831a43903ec03225d8a660dd89f62c3a45d033c03229995ce55397120cd8f6502ecb1607f40b300180121c6a14a03c824e05140ab03c8097036802101fc10e0338023008803e020405f0948301015c29a0c0403b052831500cc03200e8152055805d00ec03a00c81520178053475801100ec01200c800e01580fa054805e01f802e04e803a02c88325b4805203c403b00c800e01580fa054805e01f802e04e80b220c803a05280530398d329cd805100ec03201f8152017813a30481063f0919239f883200b80b23d7800e01580ba0458b5203e80260ba800602580aa08e8142093a136834907245f8ba22e4897e1e18ad6917803a056833223882a213b91128b6882e6c740bb00c800e01580fa00982ea054805e304800601f80122d996d23b38f5e0c1804e3bf803e02e823a25c814100cc01205480323fd8156054802e04641533fa815101ac2962fe81460eb821e01a814d05dc3762159459054c01200b8241035ccde0678aba06a40bf14782c102ec9ee0e5832d00dc22a06e83e100cc01200b803200d8ff6035403700b91d602e403300c802e00d80bb3fd811900dc02e81a80361c086760018ff602e817600b80ba0ec828d00dc7661da80bd00cc0323ff800e054802e3fd80bd00cc01200b8031000c00200d40eb00080e9096c002485425300082c5093c0020b342370008235090c002441423f000a62108ec002149421f0008259086c00213442130008211083c0027c441ff000a32107ac0027f041df00090bd06ac00280e41a7000a571067c002919417f000a47d05ac00205a41670008de5056c00258f4153000956d050c0025f1411b0009839045c0025f240fb00095c9035c00257a40bf000957102ec0024eb40b300097d102ac0024db4097000936501fc0024da405f00097d5015c0025524053000970d00cc0020048ff65da82ca000983a84195ea00193ae00991b2423a08a40290565f282ba59784ee1e58f5e81e9192079825e5ca807e21ca1ba036854d009c01229c8a3202a401b00088da12388460bd89f255c4003882819e028805200c8002067866a00680263948151006c002014803217c83b5000e1fe01480325a48052067866a00c89da00689c2277823e0948242017826609a933233980023ca811613e907e09e837e205880e0359afe5c8403306780328828096015941e08e409714d82ad015e20a09080123338c0e00c80520699a560b5403300480b230382d6014a166086853a30c8b1a067982a81a8c3e18c8056025810a7db803288240970678a7201780520258882039844902ccc0e015805e014819e00482d681a982a882824e205880e04680be02c4057882816602e817e07f805203e823a33680562088c0e050821d03ec15a07f819e19a8052077944502ec19e29c80fa0c995f617485de336931607a80ba050827903ec326333825209081aa09889c227789da0678a72014814e02e824a03e9f8609b93222c9820d07fccce09c41678828052067866a05f99720048bf230c814e2c7816607f85f2054417f028819d00cc7c200c403705f803503ac0ea00d428f1f08309046c7c2046427b0e2803505dc17600d40c7031803509bc7e600d42571f08b4d092c49200d42277cc8035088c31e00d421f3428035074c1d200d42139138035082c7c2833420799a803507fe65a00d41fb8df803507bd0fa00d41cf446803506bc7c223441ab3578035061cf6a00d417b3dd8035057c80a00d414f0e18035050c6be00d40ff1f0886d014c05288240b707381c6573403300c800600d81ae20595de046834a5f940b35f995de246955d01acdba03f405306780a2014814e05681ed014c052067866a01a815a27385f24b88142) (ReplayFast.packedGroup 6 0x841a36f8c1e0dd87d6011901207081be421a31e37190d20bc801d016c00a08785d9011c00230783760ef87d6945400b002805a0c985d5002c00200c8a660c0805a0c9800a010867601883a201180662f1806a06e810a948837201c406700c8002018804629983020e8805a0c9800a19d807601981ba042a5220dd8249019c1120198a2901dc0320008a660c0806219d804603da1ae01682c20e683a20c9800a0ec8a1201d81fa057807e0669ff233a8e7241e407f0e9825a048807e020407700c800201586762998042018804603d805a0c083a60e8800a0c983b20dda52206f807208280fe89d932a2d68b3e066812201d40737b29dd67a19d0e6f2881e703406b0b88a22019c08e0488b1a33a9ff1018c05a0c985b9016c03201580020028a660c086767859972736808a0188032299808a17280323388a660228172301808e01d400b015800200c8042299830219d8c1e0029e1678d9cda022889e332841201c806601a9d960e89bbe49f909a42990aa8069046399805a20a883e0dd87d694881be954856a0bc897a3719086423a41241588ba12582b501ac032299808a172406700c80560008a6619d800a736808a65c9e160c0806379185de06083a20e683a66ef9c0e4298e660958829002c32601885d60024047000883220f8321008cbfa07d400b00c8a660c980420089e9273e9b6a00281be36c85ba77080de15a402300c8a660c0832601080227459b827b481be00c8db20e885ba6f39de28ae9195008c3260108022015882a444910e7f5a01a49f8045008c00200c8a6619d883e0dda52201a80320008a667498072104889e0c9927e426a5520bc8dc642391f2415a01a19d823216e80da01980221d18e6101ac1ae00c8002268899a06f837620f8a660c083260108c1e0e880668c787d64349fd6419927e6429ba62e98b3a01b90960aa82f2371406700c800229983020e88326010883e019889e19d83b27319bb2104807249f909a95482820bc82863719da6423842e41580e208c88f603682c20c680fd019c03229983266de9d0e7b281be49f909a80685ba8c79dd5018c00200c8a6606e8676018883e50d406300c8002299830204280420189e9273e9e86211806605b9aba2799d5e12a80a68d4843d019c00200c8a660c0810a17f8881018c05600c80022998302042804220a91124439fd6806804649f887a7af404700c8a6631485ba4669cc5010c032000805629983022128066018806a01180420b080a2042849e7439ebe7a1a03e10f404300c80020158a6619d9e1678d9cda010808b08782d9011c00200c884a299830219d8046022821e36f9e45011c10a0d480be011408b00c800201a884a299830219d83b278a9e36227865206083a21769aa617083720dba1b66ef9e467509d96027806e1058195018c066071808a01a800200c8a6619d9b4e0288061022c03200086762999b4e0d480be09f408307d82bd019c0320008a665be806501ac00200c8a665be406700c81c622b85420058066018c032000805619d8a666d382c26c89b6a018882a0ca85064449b862a09b2d019c0320008a660c0884a19d80f6019806a947801101acbae30180ca08982360428191019c17a05380122fe8169018c00200c805629986766da9b4e6c89a1220a82c20189112127a065015cfea000403b00e8161000c11e000403b00c829e0e889aa00e402334b808a03b4003019814e00080122fe8222008919281e810670081e638282a60314023015800200880122fe81f634c80660b2a06a3f6844a5d7806a5c8829621680e69cd4067019a27600c8066001814636b8082296800e00880124648e7e7df80aa27b809102ac0320208a5a36b806600880124648e7e7df8006700808e051800e0e8a396024d55205d9715020c066304800201dc1f6004406b00c805600880020048fda112a582049a13e27b829a5fc88b244a4067003805600880020048bfa3f6844a07d80665c84057015802200080120b2a06a2fe81f65c7955a019c17600a405700c80020048bfa07d8a5a81a955a008975a00a80e60d1971d00ac29601540230048bfa00080222d9a5da57692b23f695de3d78246013402300c80022fe81f600a95da5fb8162475829e00897fd00acbfa07d8fda00a806a039806657491d65fc406b81a94e2475955d019c03234c8a5a90386b20a78e7e0589192577402b02b82960a6a14a577402336d89a9000c0aa00c800201d801200880b200a8bfa81a8fda1128c3a0ba829601997f22ad8be601a836a0dd8092084406b00c897628f89f645b8dfe949406700c8bfa30c8c3a0a5868200f8af1000c02a0048082008a06a57697fe5f8955a000806a01982de5fb400300c8bfa0b48002024cb2a073402b0208022004a06a00a8b6603c807657697fe5f8955a5fb891a019407702080220248032004802202c80f22d9a06a3f6844a5fc82ea1858e1601d40b33f697e500ac0b200a80120208bfa0d58c3902cc0120088bfa81a8b2a)) (q (ReplayFast.packedGroup 5 0x1f800e061814e0748206700802a0b280c296581b60299c062e38033063809500ac0120ce8019003c18a00180120068002002813201d80f230c803e0098022005802e81e9c02079800e2d480aa00a93ba5989236965833e03680c500ac37601d807e04b400f000801a004a07a0799c0200b8f5e00281320098022005800e01e8f9a82293c9003c01a0048016822983d002c01a0018012464a07a39f8dae003800a051800202c908a68780762d7806e0ba80e605d80c63a59fd20a7875e9128012062801a81e9c0200b8016965804e5ce400b0048006000802e01b8016051800a24680e60159731003c06e026400b006800a05381d2304812a0419c0207989fe38281ed000c01e0038002005801200b94e5007c0520064003004801a0018bf681a8016464802e81e8e7e4a49c0207982763e6801e00081460068dfe4a48f5e03e9576013951a55ea19e21f80b5000c006006801e81e9c0281a801600b92924648e7e2fd81460b2951a54ca1aa000908655d9f4201380b655e401f006a07a81a801600b929209d8dfe0799c023e68f5e0ec8132008802655d808a072a0d203ea2060b29531001c006006c012034801a0b9801a0dea15200a801a00c8eb6007402b00680ae01080320c0824e05880860a7802a0de805a01b803a02380a201c80be4618182020905600d403302b805e010402b02b804281a83f6017401b004a06a010804600a801a005806200b806a01981da00c4047010806e01180e6027405701681c6015409f027a1ba006409f4139fca0328019015c0622e34043004813203c8042005a5da01580ce00680d2032908e45d809e00b8069034c02e53d40cf004804781a801600b8065006c01600b8045000c01a00040cb0408001015c0563ae40332be8031031c1b200040bf128803102ec4f600c40b7531803102cd1b200040ab0ae8001029d6fe00040a32b68031027e43a00c409b7df8031024e22a00c408f22c8031022c97600c4083015929901fc676000407720f800101ccdbe00c406f296803101ac05661240670159585018c84a000405b1958001011c0565814043026800b0028012010a10e011830200592ca5b4919281e85be3ab8e0a097404760a8011010c01260a80560028012005802e581401f01580023fd9855002c00a04d8301005cff6000400b0c083a2016800a01080160c985cd005c00200c80562998676785996e7919bbe36f801678d889e26689a201b85c2765801e7f79199007c032) (ReplayFast.packedGroup 2 0x801600ba07a4b29c020798106012818a00680120018002005802e4b2810637fa07a36b95f202e95fa27b9ffe0938295001c18a00680120018002005802e4b2810637fa07a00880f204c95f206d95a6701803201f80264518091000c012006818a0008006005800a00880f204c8026))))) (ReplayFast.packedGroup 0 0x7818a004801a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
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
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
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
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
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
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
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
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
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
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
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
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  intro h16 h56 h64 h70 h78 h87 h90 h94 h96 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31368 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 0 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u78 Z814 78),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1515 u94 94),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z173,(zb 26 2 (by decide)),Z173,Z173⟩,⟨Z1020,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1020,Z1020⟩,⟨Z1849,(zp false [17,23] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 57 2 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1158,(zp true [14,47,61] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2026,(zp false [54,57] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2797 56),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1360,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 3 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z907 u26 26),(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1577,(zp true [38,47,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z194,(zb 33 5 (by decide)),Z194,Z194⟩,⟨Z1036,(zp true [11,28,59] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1877,(zp false [20,30] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨Z2662,(zp false [18,23,39] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1205 56),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2053,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,⟨(R u56 Z2853 56),(zp false [23,39,51] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z608,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z608,Z608⟩,⟨Z1399,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z1399,Z1399⟩,⟨Z2242,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 14 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z970,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z970,Z970⟩,⟨(R u64 Z1632 64),(zp false [3,39] [46] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 41 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1093,(zp true [11,47,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk109.1.1.2.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.2.1,(zp false [18,53,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z406,(zp true [11,35] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R (R Z1248 u87 87) u96 96),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2079,(zp false [3,20,53] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2949,(zp false [27,39,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1432,Z1432⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z998,(zp true [7,38,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1778,(zp false [9,23] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z305,(zb 48 5 (by decide)),Z305,Z305⟩,⟨(R u70 Z1127 70),(zp true [14,28,61] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1979 70),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2754,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,41] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1306,(zp true [21,35,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2986,(zp false [30,33,51] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z749 u16 16),(zp true [38,61] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 0 2 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1523,(zp true [35,38,59] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z177,(zb 29 2 (by decide)),Z177,Z177⟩,⟨Z1024,(zp true [11,21,61] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1858,(zp false [18,20] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z353,(zb 59 0 (by decide)),Z353,Z353⟩,⟨Z1162,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1162,Z1162⟩,⟨Z2034,(zp false [3,6,39] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨(R u56 Z2841 56),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1385,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 7 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u90 Z924 90),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1584,(zp true [41,47,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 35 3 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1040,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1040,Z1040⟩,⟨Z1882,(zp false [20,53] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2669,(zp false [18,27,39] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z388,(zp true [7,59] [16] 1 0 (by decide)),Z388,Z388⟩,⟨Z1209,(zp true [19,35,41] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2058,(zp false [3,17,53] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [23,51,54] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z612,(zp true [28,47] [32] 0 1 (by decide)),Z612,Z612⟩,⟨Z1409,(zp true [26,28,59] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.2.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 14 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z985 u87 87),(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1640 64),(zp false [6,9] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z285 70),(zb 44 0 (by decide)),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1097,(zp true [14,21,61] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1939,(zp false [24,39] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.1.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,59] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(zp true [21,26,59] [] 0 0 (by decide)),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2086,(zp false [3,23,39] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R Z2970 u26 26),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1439 u26 26),(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.1.2.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1002,(zp true [7,41,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1782,(zp false [9,39] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z315,(zb 51 4 (by decide)),Z315,Z315⟩,⟨Z1134,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1134,Z1134⟩,⟨(R u70 Z1985 70),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2770,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,61] [16] 1 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1341 90),(zp true [21,37,59] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,(zp false [3,33,39] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u90 Z2990 90),(zp false [33,39,53] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z756,(zp true [47,59] [16] 1 0 (by decide)),Z756,Z756⟩,⟨Z1474,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1474,Z1474⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,19,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1541 u26 26),(zp true [37,38,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2435,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨Z186,(zb 31 0 (by decide)),Z186,Z186⟩,⟨Z1028,(zp true [11,26,28] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1864,(zp false [18,33] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z372,(m.conC 1 (by decide)),Z372,Z372⟩,⟨Z1166,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨(R Z2044 u111 111),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z565,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z565,Z565⟩,⟨Z1390,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96),Z1390,Z1390⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 9 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z936,(zp true [7,26,61] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u127 Z1611 127),(zp false [3,18] [40] 1 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 37 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1063,(zp true [11,35,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1886,(zp false [23,27] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2676 u120 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u70 Z392 70),(zp true [7,61] [32] 0 0 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1215,(zp true [19,38,59] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R u56 Z2063 56),(zp false [3,18,39] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2863 56),(zp false [24,30,53] [] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z616,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z616,Z616⟩,⟨Z1418,(zp true [26,35,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.2.1.1.1,(zp false [6,27,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z990,(zp true [7,35,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,27] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u70 Z289 70),(zb 47 0 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1104,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1104,Z1104⟩,⟨Z1960,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1960,Z1960⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z463,(zp true [11,61] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R Z1276 u26 26),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2096 u120 120),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2975,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [35,61] [16] 1 0 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1447,(zp true [28,38,61] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩⟩,⟨⟨⟨Z158,(zb 22 5 (by decide)),Z158,Z158⟩,⟨Z1006,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1006,Z1006⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 53 2 (by decide)),Z328,Z328⟩,⟨Z1149,(zp true [14,35,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1990,(zp false [33,57] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2780,(zp false [20,33,39] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R u90 Z505 90),(zp true [19,28] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1348 90),(zp true [21,41,59] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2195,(zp false [3,39,51] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.2.1.2.1,(zp false [39,51,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u111 111),(zp true [59,61] [32] 0 1 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1503,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 6 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z883,(zp true [7,21,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1572,(zp true [37,47,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z190,(zb 33 1 (by decide)),Z190,Z190⟩,⟨Z1032,(zp true [11,26,59] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1873,(zp false [20,23] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2645 56),(zp false [18,20,23] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zp true [7,14] [32] 0 1 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1201,(zp true [19,28,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2049,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [23,30,53] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1394,Z1394⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [57,51,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 11 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z958,(zp true [7,28,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1626,(zp false [3,27] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1068,(zp true [11,37,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1890,(zp false [23,39] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2680 u120 120),(zp false [18,33,39] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z396,(zp true [11,28] [16] 1 0 (by decide)),Z396,Z396⟩,⟨(R u56 Z1220 56),(zp true [19,47,61] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2068 56),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk113.2.2.2.1.2.1,(zp false [27,30,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1422,(zp true [26,47,61] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z994,(zp true [7,37,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1742,(zp false [6,57] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(m.conC 10 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1113,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1113,Z1113⟩,⟨(R Z1967 u6 6),(zp false [27,53] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2737 56),(zp false [20,27,39] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2101 u120 120),(zp false [3,27,57] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2982 90),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z724,(zp true [37,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u90 Z1454 90),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.2.1.1.1.1,(zp false [9,20,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩⟩,⟨⟨⟨Z162,(zb 24 2 (by decide)),Z162,Z162⟩,⟨Z1016,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1016,Z1016⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z335,(zb 55 3 (by decide)),Z335,Z335⟩,⟨Z1153,(zp true [14,38,59] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2018,(zp false [51,53] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2784 u120 120),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [21,59,61] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,(zp false [3,51,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.1.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z776 u111 111),(zp true [7,11,47] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u78 Z816 78),(zp true [7,14,41] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1516 u94 94),(zp true [35,37,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z174,(zb 27 1 (by decide)),Z174,Z174⟩,⟨Z1021,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1021,Z1021⟩,⟨Z1850,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z350 u87 87),(zb 57 3 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1159,(zp true [14,59,61] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2028,(zp false [3,6,17] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u127 Z2827 127),(zp false [23,27,30] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1362,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 4 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z908 u26 26),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,(zp true [38,47,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 35 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1037,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1037,Z1037⟩,⟨Z1879,(zp false [20,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2663,(zp false [18,23,51] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z384,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z384,Z384⟩,⟨Z1206,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1206,Z1206⟩,⟨(R u56 Z2055 56),(zp false [3,17,33] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [23,39,53] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z609,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z609,Z609⟩,⟨Z1400,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z1400,Z1400⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 14 1 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z971,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨(R u64 Z1634 64),(zp false [3,51] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 41 3 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1094 u87 87),(zp true [11,59,61] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk109.1.1.2.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2080,(zp false [3,23,27] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2958,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1433,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z999,(zp true [7,38,61] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1779,(zp false [9,24] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z308,(zb 51 0 (by decide)),Z308,Z308⟩,⟨Z1128,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1128,Z1128⟩,⟨Z1981,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨Z2759,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1335 90),(zp true [21,35,59] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2987 90),(zp false [30,39,51] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z750,(zp true [38,61] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1467,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1467,Z1467⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1528,(zp true [35,47,59] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z178,(zb 29 3 (by decide)),Z178,Z178⟩,⟨Z1025,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1025,Z1025⟩,⟨Z1859,(zp false [18,23] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z359,(zb 59 2 (by decide)),Z359,Z359⟩,⟨Z1163,(zp true [19,21,59] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2038,(zp false [3,6,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1387,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1387,Z1387⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 7 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z926 90),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1586,(zp true [41,59,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 35 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1041,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1041,Z1041⟩,⟨Z1883,(zp false [20,54] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2670,(zp false [18,27,53] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z389,(zp true [7,59] [32] 0 0 (by decide)),Z389,Z389⟩,⟨(R u56 Z1210 56),(zp true [19,35,59] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2059 56),(zp false [3,18,23] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [23,53,54] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z613,(zp true [28,59] [16] 1 0 (by decide)),Z613,Z613⟩,⟨Z1410,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,23,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 14 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z986,(zp true [7,35,37] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u64 Z1643 64),(zp false [6,20] [40] 1 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z286 70),(zb 44 1 (by decide)),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1099,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1099,Z1099⟩,⟨Z1943,(zp false [24,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.2.1.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1253 u96 96) u120 120),(zp true [21,26,61] [] 0 0 (by decide)),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2088,(zp false [3,23,51] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R Z2971 u26 26),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 Z1441 90),(zp true [28,35,59] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 20 4 (by decide)),Z139,Z139⟩,⟨Z1003,(zp true [7,47,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1784,(zp false [9,51] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z318,(zb 51 5 (by decide)),Z318,Z318⟩,⟨(R u70 Z1137 70),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1987 70),(zp false [30,39] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2777,(zp false [20,30,39] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,61] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1342 90),(zp true [21,37,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,(zp false [3,33,51] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u90 Z2991 90),(zp false [33,39,54] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z758,(zp true [47,59] [32] 0 1 (by decide)),Z758,Z758⟩,⟨Z1475,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),Z1475,Z1475⟩,⟨Z2329,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,19,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [37,38,59] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R Z2457 u16 16),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,(zb 31 4 (by decide)),Z187,Z187⟩,⟨Z1029,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1029,Z1029⟩,⟨Z1866,(zp false [18,51] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(m.conC 7 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1167,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1167,Z1167⟩,⟨(R Z2046 u111 111),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2846 56),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z579,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z579,Z579⟩,⟨Z1391,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1391,Z1391⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 9 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z941,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z941,Z941⟩,⟨(R u127 Z1614 127),(zp false [3,20] [40] 1 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 37 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1064,(zp true [11,35,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1887,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨(R Z2677 u120 120),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u70 Z393 70),(zp true [7,61] [32] 0 1 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u56 Z1216 56),(zp true [19,41,59] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2065 56),(zp false [3,18,51] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2893,(zp false [24,33,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z617,(R (zp true [31,37] [16] 0 0 (by decide)) u96 96),Z617,Z617⟩,⟨Z1419,(zp true [26,35,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z991,(zp true [7,35,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 47 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1106,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1106,Z1106⟩,⟨Z1964,(zp false [27,33] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z474,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z474,Z474⟩,⟨(R Z1278 u26 26),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2098 u120 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u90 Z2976 90),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [35,61] [32] 0 1 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1448,(zp true [28,47,59] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨(R u45 Z2312 45),(zp false [9,17,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩⟩,⟨⟨⟨Z159,(zb 23 1 (by decide)),Z159,Z159⟩,⟨Z1007,(zp true [11,14,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z330,(zb 53 5 (by decide)),Z330,Z330⟩,⟨Z1150,(zp true [14,35,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1996,(zp false [39,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2781 u120 120),(zp false [20,33,51] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z512,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z512,Z512⟩,⟨(R u90 Z1349 90),(zp true [21,41,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2198,(zp false [3,39,53] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨bk107.2.2.2.2.1.1,(zp false [39,51,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u111 111),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1504,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),Z1504,Z1504⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u64 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z904 u26 26),(zp true [7,21,61] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1573,(zp true [37,47,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R Z2483 u111 111),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z191,(zb 33 2 (by decide)),Z191,Z191⟩,⟨Z1033,(zp true [11,26,61] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1874,(zp false [20,24] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨(R u56 Z2646 56),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1202,(zp true [19,28,61] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2050,(zp false [3,17,18] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u56 Z2850 56),(zp false [23,33,39] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z597,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z597,Z597⟩,⟨Z1395,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1395,Z1395⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 1 [57,43,27] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 11 2 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z959,(zp true [7,28,61] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1627,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1627,Z1627⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 38 3 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1089 u87 87),(zp true [11,38,59] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨bk45.1.1.2.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(zp false [18,39,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z397,(zp true [11,28] [32] 0 1 (by decide)),Z397,Z397⟩,⟨(R u56 Z1221 56),(zp true [19,59,61] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2069 56),(zp false [3,20,33] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [27,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1423,(zp true [26,59,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 18 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z995,(zp true [7,37,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1754,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk49.1.2.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zb 47 5 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1122,(zp true [14,26,59] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R Z1969 u6 6),(zp false [27,54] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2748 56),(zp false [20,27,53] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1284 90),(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2983,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R Z746 u16 16),(zp true [37,61] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u90 Z1455 90),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.1.2.2.1.2,(zp false [9,20,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u127 (zu 62 1 [60,58,54] (by decide)) 127)⟩⟩,⟨⟨⟨Z164,(zb 24 3 (by decide)),Z164,Z164⟩,⟨Z1017,(zp true [11,19,41] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2575,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z344,(m.conC 9 (by decide)),Z344,Z344⟩,⟨Z1154,(zp true [14,38,61] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2020,(zp false [51,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2785,(zp false [20,51,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,(zp false [3,53,54] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨(R u78 Z804 78),(zp true [7,11,59] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1510,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1510,Z1510⟩,⟨bk109.2.2.1.1.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u78 Z818 78),(zp true [7,14,59] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1517 u94 94),(zp true [35,37,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z175,(zb 27 3 (by decide)),Z175,Z175⟩,⟨Z1022,(zp true [11,21,35] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1853,(zp false [17,39] [40] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z351 u87 87),(zb 57 4 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1160,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1160,Z1160⟩,⟨Z2029,(zp false [3,6,18] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u127 Z2830 127),(zp false [23,27,39] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1365,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z1365,Z1365⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 6 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u90 Z920 90),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1580,(zp true [38,59,61] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 35 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1038,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨Z1880,(zp false [20,39] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2664,(zp false [18,23,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z385,(zp true [7,41] [16] 1 0 (by decide)),Z385,Z385⟩,⟨Z1207,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨Z2056,(zp false [3,17,39] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [23,39,54] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z610,(zp true [28,35] [32] 0 1 (by decide)),Z610,Z610⟩,⟨Z1403,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1403,Z1403⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,23,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 14 2 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z983 u87 87),(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1636,(zp false [3,53] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z283 70),(zb 42 0 (by decide)),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1095,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2082,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨Z2960,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1434 u26 26),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.2.1.1.1,(zp false [6,39,53] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 20 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1000,(zp true [7,41,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1780,(zp false [9,27] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z309,(zb 51 1 (by decide)),Z309,Z309⟩,⟨(R u70 Z1131 70),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1982 70),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2768,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,59] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1336 90),(zp true [21,35,61] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(zp false [3,30,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2988 90),(zp false [30,39,53] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z752,(zp true [41,59] [16] 1 0 (by decide)),Z752,Z752⟩,⟨Z1468,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk109.1.2.1.1.2,(zp false [9,30,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,19,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1534,(zp true [35,47,61] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z179,(zb 30 0 (by decide)),Z179,Z179⟩,⟨Z1026,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1026,Z1026⟩,⟨Z1862,(zp false [18,27] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z360,(m.conC 8 (by decide)),Z360,Z360⟩,⟨Z1164,(zp true [19,21,61] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2041,(zp false [3,6,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2843 56),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1388,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 7 5 (by decide)),Z35,Z35⟩,⟨(R u90 Z927 90),(zp true [7,26,41] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1589,(zp true [47,59,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 37 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1042,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨Z1884,(zp false [20,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2674,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u70 Z390 70),(zp true [7,59] [32] 0 1 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u56 Z1211 56),(zp true [19,35,61] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2061 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(zp false [23,53,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z614,(zp true [28,59] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1412,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,24,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z988 u87 87),(zp true [7,35,38] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1646 u16 16),(zp false [6,23] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 44 5 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1100,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1100,Z1100⟩,⟨Z1949,(zp false [24,53] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z455,(zp true [11,61] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1254,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2090,(zp false [3,23,53] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨(R Z2972 u26 26),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [35,59] [16] 1 0 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1442 90),(zp true [28,37,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.1.2.2.1.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 20 5 (by decide)),Z141,Z141⟩,⟨Z1004,(zp true [7,47,61] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 53 0 (by decide)),Z320,Z320⟩,⟨(R u70 Z1140 70),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1988 70),(zp false [33,51] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2778,(zp false [20,30,51] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1343 90),(zp true [21,38,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,(zp false [3,33,53] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2993,(zp false [33,51,53] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z764,(zp true [47,61] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1477,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u64 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 7 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [37,41,59] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨Z2476,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z2476,Z2476⟩⟩,⟨⟨Z188,(m.conC 11 (by decide)),Z188,Z188⟩,⟨Z1030,(zp true [11,26,35] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1869,(zp false [18,53] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2626,(zp false [17,39,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(m.conC 6 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1168,(zp true [19,26,59] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R Z2047 u111 111),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u56 Z2847 56),(zp false [23,30,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1392,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1392,Z1392⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,18,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 59 1 [58,51,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 9 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z954,(zp true [7,28,37] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R u127 Z1617 127),(zp false [3,23] [40] 1 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1065,(zp true [11,35,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1888,(zp false [23,33] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2678,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u70 Z394 70),(zp true [11,14] [32] 0 1 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u56 Z1217 56),(zp true [19,41,61] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2066 56),(zp false [3,18,53] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk49.2.2.2.1.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z618,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z618,Z618⟩,⟨Z1420,(zp true [26,37,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z992,(zp true [7,37,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 47 2 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1108,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1108,Z1108⟩,⟨(R Z1965 u6 6),(zp false [27,39] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,(zp false [20,24,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,28] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2099 u120 120),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2978,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [37,47] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1449,(zp true [28,47,61] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩⟩,⟨⟨⟨Z160,(zb 24 0 (by decide)),Z160,Z160⟩,⟨Z1008,(zp true [11,19,26] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(zp false [17,27,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z331,(m.conC 3 (by decide)),Z331,Z331⟩,⟨Z1151,(zp true [14,37,59] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2006,(zp false [39,54] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2782 u120 120),(zp false [20,33,53] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [19,61] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1353 90),(zp true [21,47,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,(zp false [3,39,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [39,53,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [7,11,37] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1505,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1505,Z1505⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u64 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 3 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z905 u26 26),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1574,(zp true [37,59,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R (R Z2484 u111 111) u128 128),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z192,(zb 33 3 (by decide)),Z192,Z192⟩,⟨Z1034,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1034,Z1034⟩,⟨Z1875,(zp false [20,27] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2647 56),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u70 Z381 70),(zp true [7,28] [32] 0 1 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1203,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨Z2051,(zp false [3,17,20] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [23,33,51] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z599,(zp true [26,47] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1397,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 1 [51,43,27] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 11 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z960,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z960,Z960⟩,⟨(R u64 Z1629 64),(zp false [3,39] [40] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zb 38 5 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1090 u87 87),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨bk45.1.1.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,39,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z398,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z398,Z398⟩,⟨Z1222,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1222,Z1222⟩,⟨Z2076,(zp false [3,20,39] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2942,(zp false [27,30,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1430,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1430,Z1430⟩,⟨bk107.2.1.2.2.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z996,(zp true [7,38,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1755,(zp false [9,18] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z300,(zb 48 0 (by decide)),Z300,Z300⟩,⟨(R u70 Z1124 70),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1973 70),(zp false [27,57] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u56 Z2749 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,35] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1286 90),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2984,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z747 u16 16),(zp true [38,59] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1459,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1459,Z1459⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩⟩,⟨⟨⟨Z165,(zb 26 0 (by decide)),Z165,Z165⟩,⟨Z1018,(zp true [11,19,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1833,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1833,Z1833⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(zb 57 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1155,(zp true [14,41,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2021,(zp false [53,54] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2786 u120 120),(zp false [20,53,57] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,(zp false [6,9,23] [] 0 0 (by decide)),Z2205,Z2205⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u78 Z805 78),(zp true [7,11,61] [] 0 0 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1513 u94 94),(R (zp true [31,47,61] [] 0 0 (by decide)) u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z828 u96 96),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1521,(zp true [35,38,47] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z176,(zb 29 0 (by decide)),Z176,Z176⟩,⟨Z1023,(zp true [11,21,59] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1856,(zp false [17,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(m.conC 2 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1161,(zp true [19,21,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2032,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1383,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1383,Z1383⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 7 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u90 Z923 90),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1583,(zp true [41,47,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z218 u6 6),(zb 35 2 (by decide)),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1039,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1039,Z1039⟩,⟨Z1881,(zp false [20,51] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨Z2668,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z387,(zp true [7,41] [32] 0 1 (by decide)),Z387,Z387⟩,⟨(R u56 Z1208 56),(R (zp true [19,31,61] [] 0 0 (by decide)) u96 96),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2057 56),(zp false [3,17,51] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2856 56),(zp false [23,51,53] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z611,(zp true [28,38] [16] 1 0 (by decide)),Z611,Z611⟩,⟨Z1404,(zp true [26,28,47] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 14 3 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R Z984 u87 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1638 64),(zp false [3,57] [40] 1 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 42 2 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1096,(zp true [14,21,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk109.1.1.2.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2084,(zp false [3,23,33] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R Z2968 u26 26),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1435 u26 26),(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2294,(zp false [6,51,53] [] 0 0 (by decide)),Z2294,Z2294⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1001,(zp true [7,41,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1781,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z310,(zb 51 3 (by decide)),Z310,Z310⟩,⟨(R u70 Z1133 70),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1984 70),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2769,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [14,59] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1337 90),(zp true [21,37,47] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2174,(zp false [3,30,51] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨Z2989,(zp false [33,39,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z755,(zp true [41,59] [32] 0 1 (by decide)),Z755,Z755⟩,⟨Z1471,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨bk109.2.1.2.1.1,(zp false [9,33,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 0 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,19,41] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [35,59,61] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z183,(m.conC 5 (by decide)),Z183,Z183⟩,⟨Z1027,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1027,Z1027⟩,⟨Z1863,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z363,(m.conC 0 (by decide)),Z363,Z363⟩,⟨Z1165,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1165,Z1165⟩,⟨(R Z2043 u111 111),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u56 Z2844 56),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z559,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z559,Z559⟩,⟨Z1389,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z1389,Z1389⟩,⟨bk107.2.1.1.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 9 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z932,(zp true [7,26,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R Z1594 u63 63),(zp false [3,9] [40] 1 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2505 49),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 37 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1044,(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨Z1885,(zp false [23,24] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R Z2675 u120 120),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u70 Z391 70),(zp true [7,61] [16] 1 0 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u56 Z1214 56),(zp true [19,37,59] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2062,(zp false [3,18,33] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z615,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z615,Z615⟩,⟨Z1413,(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),Z1413,Z1413⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩⟩,⟨⟨⟨Z88,(zb 17 1 (by decide)),Z88,Z88⟩,⟨Z989,(zp true [7,35,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,24] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 Z2521 113),(zp false [17,18,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(m.conC 4 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1102,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1102,Z1102⟩,⟨Z1955,(zp false [24,57] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z459,(zp true [11,61] [32] 0 0 (by decide)),Z459,Z459⟩,⟨(R Z1275 u26 26),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2093,(zp false [3,23,54] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2973,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [35,59] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 Z1443 90),(zp true [28,38,59] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z152,(zb 22 3 (by decide)),Z152,Z152⟩,⟨Z1005,(zp true [7,59,61] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk43.1.1.2.2.2.2,(zp false [9,57] [40] 1 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z326,(zb 53 1 (by decide)),Z326,Z326⟩,⟨(R Z1143 u94 94),(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u70 Z1989 70),(zp false [33,53] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2779,(zp false [20,30,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [19,28] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1347 90),(zp true [21,38,61] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,(zp false [3,33,54] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2999,(zp false [39,51,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z767,(zp true [47,61] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1484,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1484,Z1484⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 11 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,21,41] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [37,41,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨Z2479,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨Z189,(zb 33 0 (by decide)),Z189,Z189⟩,⟨Z1031,(zp true [11,26,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1870,(zp false [18,57] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2628,(zp false [17,51,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z378 u16 16),(zp true [7,11] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1172,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1172,Z1172⟩,⟨(R Z2048 u111 111),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [23,30,51] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1393,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1393,Z1393⟩,⟨bk107.1.2.2.1.1,(zp false [6,18,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 9 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z957,(zp true [7,28,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [3,24] [40] 1 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1067,(zp true [11,37,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1889,(zp false [23,39] [40] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2679 u120 120),(zp false [18,30,51] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u70 Z395 70),(zp true [11,26] [32] 0 1 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u56 Z1219 56),(zp true [19,47,59] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2067,(zp false [3,20,23] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [31,37] [32] 0 0 (by decide)) u96 96),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1421,(zp true [26,47,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 17 5 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z993,(zp true [7,37,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1731,(zp false [6,53] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z292 70),(zb 47 3 (by decide)),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1110,(zp true [14,26,28] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R Z1966 u6 6),(zp false [27,51] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,28] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1281 90),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2100 u120 120),(zp false [3,27,53] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u90 Z2979 90),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [37,59] [16] 1 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u90 Z1453 90),(zp true [28,59,61] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z161,(zb 24 1 (by decide)),Z161,Z161⟩,⟨Z1009,(zp true [11,19,28] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z333,(zb 55 0 (by decide)),Z333,Z333⟩,⟨Z1152,(zp true [14,38,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2017,(zp false [39,57] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2783 u120 120),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [21,47,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,(zp false [3,39,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.2.2,(zp false [39,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z775 u111 111),(zp true [7,11,41] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1506,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1506,Z1506⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 3 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z906,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z906,Z906⟩,⟨Z1575,(zp true [38,41,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z193,(zb 33 4 (by decide)),Z193,Z193⟩,⟨Z1035,(zp true [11,28,35] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1876,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1876,Z1876⟩,⟨Z2652,(zp false [18,23,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u70 Z382 70),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1204,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1204,Z1204⟩,⟨(R u56 Z2052 56),(zp false [3,17,23] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),(zp false [23,33,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z605,(zp true [26,59] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1398,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,20,53] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 11 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z962,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z962,Z962⟩,⟨Z1630,(zp false [3,39] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z277 70),(zb 41 0 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1091 u87 87),(zp true [11,41,61] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk45.1.2.1.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [18,39,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z399,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z399,Z399⟩,⟨Z1239,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1239,Z1239⟩,⟨Z2077,(zp false [3,20,51] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2946,(zp false [27,33,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1431,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1431,Z1431⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,30,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z997,(zp true [7,38,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1756,(zp false [9,20] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z302,(zb 48 3 (by decide)),Z302,Z302⟩,⟨Z1125,(zp true [14,28,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R u70 Z1976 70),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u56 Z2750 56),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [14,37] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1287 90),(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2985 90),(zp false [30,33,39] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1464 u96 96),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨bk109.1.2.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨Z172,(zb 26 1 (by decide)),Z172,Z172⟩,⟨Z1019,(zp true [11,19,61] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1837,(zp false [17,20] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z348,(zb 57 1 (by decide)),Z348,Z348⟩,⟨Z1156,(zp true [14,47,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2025,(zp false [53,57] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2787,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,59] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2206,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R u78 Z807 78),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1514 u94 94),(R (zp true [31,59,61] [] 0 0 (by decide)) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
