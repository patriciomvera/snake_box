import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s29637 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207161) (lf 3589) (lf 3589)) (node (lf 25946305169) (lf 6415119933788176) (lf 25946305169) (lf 25946305169)) (node (lf 25954184863) (lf 8950049647657018) (lf 25954184863) (lf 25954184863)) (node (lf 26511909) (lf 16789063919628) (lf 26511909) (lf 26511909))) (node (node (lf 5509489161) (lf 205711) (lf 5509489161) (lf 5509489161)) (node (lf 31319216807) (lf 8948670694709272) (lf 31319216807) (lf 31319216807)) (node (lf 14114132549) (lf 16383592160268) (lf 14114132549) (lf 14114132549)) (node (lf 33349227) (lf 12113702576142) (lf 33349227) (lf 33349227))) (node (node (lf 9505142734590982) (lf 22591328284) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62738063) (lf 17069305270300) (lf 62738063) (lf 62738063)) (node (lf 21274185) (lf 28366108720) (lf 21274185) (lf 21274185)) (node (lf 31779433) (lf 11704337454116) (lf 31779433) (lf 31779433))) (node (node (lf 77335) (lf 13219146793018) (lf 77335) (lf 77335)) (node (lf 8668436843023510) (lf 8738940997632040) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65385173) (lf 5851894024521736) (lf 65385173) (lf 65385173)) (node (lf 213265) (lf 14316489177130) (lf 213265) (lf 213265)))) (node (node (node (lf 99975) (lf 200005) (lf 99975) (lf 99975)) (node (lf 10280714513697314) (lf 7190138198191120) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 98881) (lf 7262025213843520) (lf 98881) (lf 98881)) (node (lf 62771943) (lf 11426239368204) (lf 62771943) (lf 62771943))) (node (node (lf 27022140041) (lf 201607) (lf 27022140041) (lf 27022140041)) (node (lf 10492234942923786) (lf 8950594840072216) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 7614145052117128) (lf 14523739169812) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 53841) (lf 14315164835860) (lf 53841) (lf 53841))) (node (node (lf 6581132813) (lf 33337176092) (lf 6581132813) (lf 6581132813)) (node (lf 10700453749739536) (lf 8737290388000798) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 54891153) (lf 28371355704) (lf 54891153) (lf 54891153)) (node (lf 128747) (lf 8175028430464036) (lf 128747) (lf 128747))) (node (node (lf 9855475836790792) (lf 14182435036224) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8471737899) (lf 8738254339730476) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 6696731277808648) (lf 108235) (lf 108235)) (node (lf 218393) (lf 15966568216624) (lf 218393) (lf 218393)))) (node (node (node (lf 18098693) (lf 221517) (lf 18098693) (lf 18098693)) (node (lf 44387975) (lf 8739899849088016) (lf 44387975) (lf 44387975)) (node (lf 25953919136) (lf 8951426453121100) (lf 25953919136) (lf 25953919136)) (node (lf 6489412817325690920) (lf 8174887770284044) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 53287563) (lf 13424763366416) (lf 53287563) (lf 53287563)) (node (lf 8200149517) (lf 11842310131740) (lf 8200149517) (lf 8200149517)) (node (lf 10891856397) (lf 14522669618212) (lf 10891856397) (lf 10891856397)) (node (lf 25579378755668) (lf 22053681188) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 23798817423) (lf 17476666063902) (lf 23798817423) (lf 23798817423)) (node (lf 10770410849977362) (lf 8949633572697118) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 14872050501780) (lf 15971293122640) (lf 14872050501780) (lf 14872050501780)) (node (lf 17557085609150) (lf 8600951750447140) (lf 17557085609150) (lf 17557085609150))) (node (node (lf 15482395) (lf 17482178690124) (lf 15482395) (lf 15482395)) (node (lf 17205419664554) (lf 8739766168229932) (lf 17205419664554) (lf 17205419664554)) (node (lf 110752) (lf 16785836371976) (lf 110752) (lf 110752)) (node (lf 202021) (lf 31972685880) (lf 202021) (lf 202021)))) (node (node (node (lf 10231303) (lf 210267) (lf 10231303) (lf 10231303)) (node (lf 14107824679) (lf 6063277284020248) (lf 14107824679) (lf 14107824679)) (node (lf 8036632798268098) (lf 14525346642952) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 128747) (lf 16786373244940) (lf 128747) (lf 128747))) (node (node (lf 4829408839209325572) (lf 11841667356696) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 46487183) (lf 17477865592860) (lf 46487183) (lf 46487183)) (node (lf 10622897679) (lf 14527770435622) (lf 10622897679) (lf 10622897679)) (node (lf 31780407) (lf 26348652604) (lf 31780407) (lf 31780407))) (node (node (lf 40708755) (lf 13767023562796) (lf 40708755) (lf 40708755)) (node (lf 64047252) (lf 6556135522326568) (lf 64047252) (lf 64047252)) (node (lf 108231) (lf 11014210853896) (lf 108231) (lf 108231)) (node (lf 222127) (lf 15965226039334) (lf 222127) (lf 222127))) (node (node (lf 10069198377858062) (lf 7258445358575632) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740697631) (lf 8950049110786102) (lf 8740697631) (lf 8740697631)) (node (lf 117443) (lf 11015017211916) (lf 117443) (lf 117443)) (node (lf 211245) (lf 8599306777960516) (lf 211245) (lf 211245))))) (node (node (node (node (lf 5639) (lf 203069) (lf 5639) (lf 5639)) (node (lf 13215790084240) (lf 7189176125509648) (lf 13215790084240) (lf 13215790084240)) (node (lf 34276212383) (lf 8739768047278138) (lf 34276212383) (lf 34276212383)) (node (lf 61196965) (lf 6274107029604364) (lf 61196965) (lf 61196965))) (node (node (lf 4757210232804084740) (lf 200053) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31317117577) (lf 8949357889481752) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877872708) (lf 14521858541582) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33349199) (lf 13488094214158) (lf 33349199) (lf 33349199))) (node (node (lf 27821153931) (lf 26220194844) (lf 27821153931) (lf 27821153931)) (node (lf 16380783056014) (lf 17482160576540) (lf 16380783056014) (lf 16380783056014)) (node (lf 10891858449) (lf 15971284734000) (lf 10891858449) (lf 10891858449)) (node (lf 6777679273082794040) (lf 8174478674646052) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 40185491) (lf 14182433463354) (lf 40185491) (lf 40185491)) (node (lf 7664849433) (lf 8950596987555880) (lf 7664849433) (lf 7664849433)) (node (lf 111257) (lf 11288263542792) (lf 111257) (lf 111257)) (node (lf 220433) (lf 8175853869497386) (lf 220433) (lf 220433)))) (node (node (node (lf 83603) (lf 209221) (lf 83603) (lf 83603)) (node (lf 44386949) (lf 8738525459543056) (lf 44386949) (lf 44386949)) (node (lf 8740696625) (lf 7473268886903872) (lf 8740696625) (lf 8740696625)) (node (lf 64872167) (lf 11701117277196) (lf 64872167) (lf 64872167))) (node (node (lf 7048438653193348) (lf 213375) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 49108619) (lf 8739900922829848) (lf 49108619) (lf 49108619)) (node (lf 8177645701662856) (lf 14526155098132) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 25303558692912) (lf 11427313110036) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 6581131785) (lf 11840973985822) (lf 6581131785) (lf 6581131785)) (node (lf 50684585) (lf 6767240414255134) (lf 50684585) (lf 50684585)) (node (lf 109267) (lf 32804497464) (lf 109267) (lf 109267)) (node (lf 66975419) (lf 16789594468388) (lf 66975419) (lf 66975419))) (node (node (lf 9857679021583368) (lf 17068653080640) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16524801587) (lf 8738529217639468) (lf 16524801587) (lf 16524801587)) (node (lf 104091) (lf 12112896221192) (lf 104091) (lf 104091)) (node (lf 215325) (lf 8176266991667248) (lf 215325) (lf 215325)))) (node (node (node (lf 43324037) (lf 216399) (lf 43324037) (lf 43324037)) (node (lf 48057991) (lf 11565283686424) (lf 48057991) (lf 48057991)) (node (lf 101059) (lf 8953900622737486) (lf 101059) (lf 101059)) (node (lf 33481411273) (lf 12250873095180) (lf 33481411273) (lf 33481411273))) (node (node (lf 44906123) (lf 13770105589776) (lf 44906123) (lf 44906123)) (node (lf 23801976461) (lf 13766462820380) (lf 23801976461) (lf 23801976461)) (node (lf 11687544482993164) (lf 22033496100) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 125683) (lf 12117486886954) (lf 125683) (lf 125683))) (node (node (lf 23794621065) (lf 13216730873896) (lf 23794621065) (lf 23794621065)) (node (lf 49114803) (lf 8738939655454750) (lf 49114803) (lf 49114803)) (node (lf 48729) (lf 16798746208360) (lf 48729) (lf 48729)) (node (lf 62017) (lf 12116922753062) (lf 62017) (lf 62017))) (node (node (lf 49100435) (lf 17482447125582) (lf 49100435) (lf 49100435)) (node (lf 8809174868251802) (lf 8951009841290284) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 54885) (lf 15961199507464) (lf 54885) (lf 54885)) (node (lf 200999) (lf 16793084132412) (lf 200999) (lf 200999)))) (node (node (node (lf 43848327) (lf 207763) (lf 43848327) (lf 43848327)) (node (lf 14105727525) (lf 7048439709847576) (lf 14105727525) (lf 14105727525)) (node (lf 8036632797480068) (lf 16383591111688) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62772939) (lf 8177086793555980) (lf 62772939) (lf 62772939))) (node (node (lf 27552717451) (lf 13216056901656) (lf 27552717451) (lf 27552717451)) (node (lf 62743207) (lf 14592978742300) (lf 62743207) (lf 62743207)) (node (lf 6020685853485730830) (lf 14523476500522) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66974455) (lf 32791128124) (lf 66974455) (lf 66974455))) (node (node (lf 76309) (lf 17065558470700) (lf 76309) (lf 76309)) (node (lf 8470687271) (lf 8737566608087080) (lf 8470687271) (lf 8470687271)) (node (lf 102039) (lf 5991532002289672) (lf 102039) (lf 102039)) (node (lf 208137) (lf 12117459623978) (lf 208137) (lf 208137))) (node (node (lf 25677872795) (lf 11564209944592) (lf 25677872795) (lf 25677872795)) (node (lf 17062723103) (lf 8950873744513078) (lf 17062723103) (lf 17062723103)) (node (lf 118435) (lf 6273007517968396) (lf 118435) (lf 118435)) (lf 207153)))) (node (node (node (node (lf 69253) (lf 203071) (lf 69253) (lf 69253)) (node (lf 26147) (lf 8948394743058448) (lf 26147) (lf 26147)) (node (lf 50165407) (lf 8740317803096122) (lf 50165407) (lf 50165407)) (node (lf 64342725) (lf 6907425731921932) (lf 64342725) (lf 64342725))) (node (node (lf 27015844487) (lf 205175) (lf 27015844487) (lf 27015844487)) (node (lf 15966585310344) (lf 8738526533284888) (lf 15966585310344) (lf 15966585310344)) (node (lf 5912387943877871624) (lf 28357193742) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 66969319) (lf 16786641680398) (lf 66969319) (lf 66969319))) (node (node (lf 27824824975) (lf 26222821404) (lf 27824824975) (lf 27824824975)) (node (lf 6588486161) (lf 17070915889180) (lf 6588486161) (lf 6588486161)) (node (lf 54894285) (lf 28366633010) (lf 54894285) (lf 54894285)) (node (lf 33484826840) (lf 12116655366180) (lf 33484826840) (lf 33484826840))) (node (node (lf 41758355) (lf 17068651507770) (lf 41758355) (lf 41758355)) (node (lf 16257413673) (lf 8951421621282856) (lf 16257413673) (lf 16257413673)) (node (lf 48733) (lf 6203875186985992) (lf 48733) (lf 48733)) (node (lf 202005) (lf 12255704933424) (lf 202005) (lf 202005)))) (node (node (node (lf 3412485) (lf 214345) (lf 3412485) (lf 3412485)) (node (lf 8033879178167428) (lf 8738937776406544) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17070641) (lf 8951424842508352) (lf 17070641) (lf 17070641)) (node (lf 60657319) (lf 8174475453420556) (lf 60657319) (lf 60657319))) (node (node (lf 71179) (lf 221567) (lf 71179) (lf 71179)) (node (lf 6588487205) (lf 8953893374980120) (lf 6588487205) (lf 6588487205)) (node (lf 5948486421909898250) (lf 16795911120916) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 64349875) (lf 13076581087252) (lf 64349875) (lf 64349875))) (node (node (lf 9575649051678728) (lf 13426109218846) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 23801975441) (lf 8948671500015646) (lf 23801975441) (lf 23801975441)) (node (lf 109141) (lf 31193878588) (lf 109141) (lf 109141)) (node (lf 33353279) (lf 15964957603876) (lf 33353279) (lf 33353279))) (node (node (lf 29167530645) (lf 14595415386184) (lf 29167530645) (lf 29167530645)) (node (lf 5660817894048289818) (lf 7261197895761964) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24422941) (lf 7330462296989704) (lf 24422941) (lf 24422941)) (node (lf 210207) (lf 8600953361059888) (lf 210207) (lf 210207)))) (node (node (node (lf 51714693) (lf 214357) (lf 51714693) (lf 51714693)) (node (lf 6587436581) (lf 14039194286104) (lf 6587436581) (lf 6587436581)) (node (lf 11428729413) (lf 14519709476872) (lf 11428729413) (lf 11428729413)) (node (lf 17073763371208) (lf 15961736376332) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 3896777227) (lf 17064345530384) (lf 3896777227) (lf 3896777227)) (node (lf 45438605) (lf 12530044393500) (lf 45438605) (lf 45438605)) (node (lf 53843597) (lf 16383598451748) (lf 53843597) (lf 53843597)) (node (lf 33484557013) (lf 13491876431914) (lf 33484557013) (lf 33484557013))) (node (node (lf 28097979021) (lf 17068646789160) (lf 28097979021) (lf 28097979021)) (node (lf 47008405) (lf 8950595645378590) (lf 47008405) (lf 47008405)) (node (lf 60999) (lf 5990982246471688) (lf 60999) (lf 60999)) (node (lf 199939) (lf 12254361707558) (lf 199939) (lf 199939))) (node (node (lf 9996488740972556) (lf 17483252431956) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8740166173) (lf 6768205708162102) (lf 8740166173) (lf 8740166173)) (node (lf 58983) (lf 7331836686534664) (lf 58983) (lf 58983)) (node (lf 208167) (lf 15970863194172) (lf 208167) (lf 208167)))) (node (node (node (lf 52240007) (lf 204131) (lf 52240007) (lf 52240007)) (node (lf 7663276553) (lf 6415395885439000) (lf 7663276553) (lf 7663276553)) (node (lf 54366919) (lf 14522126453772) (lf 54366919) (lf 54366919)) (node (lf 120525) (lf 21512091662) (lf 120525) (lf 120525))) (node (node (lf 14038137640068) (lf 14182424550424) (lf 14038137640068) (lf 14038137640068)) (node (lf 50157223) (lf 17067426214940) (lf 50157223) (lf 50157223)) (node (lf 14321487285390) (lf 14525355555882) (lf 14321487285390) (lf 14321487285390)) (node (lf 64874167) (lf 16386415975528) (lf 64874167) (lf 64874167))) (node (node (lf 9716662896174084) (lf 12806293058614) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 5588619561984091158) (lf 7471616398224424) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374409) (lf 8172963088050184) (lf 23374409) (lf 23374409)) (node (lf 204045) (lf 8174891796815914) (lf 204045) (lf 204045))) (node (node (lf 13078217176214) (lf 17061789054992) (lf 13078217176214) (lf 13078217176214)) (node (lf 17062194719) (lf 8740317266225206) (lf 17062194719) (lf 17062194719)) (node (lf 124611) (lf 11291505739788) (lf 124611) (lf 124611)) (lf 205107)))) (node (node (node (node (lf 99973) (lf 215361) (lf 99973) (lf 99973)) (node (lf 91811) (lf 8737563386861584) (lf 91811) (lf 91811)) (node (lf 66944695) (lf 7261750335934528) (lf 66944695) (lf 66944695)) (node (lf 29151847) (lf 8596275604768780) (lf 29151847) (lf 29151847))) (node (node (lf 22720877189) (lf 215971) (lf 22720877189) (lf 22720877189)) (node (lf 10488934528992266) (lf 8738938850148376) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31325522569) (lf 14521860114452) (lf 31325522569) (lf 31325522569)) (node (lf 29151825) (lf 8389842563551246) (lf 29151825) (lf 29151825))) (node (node (lf 54345359) (lf 27700010012) (lf 54345359) (lf 54345359)) (node (lf 8737018385) (lf 6415121812836382) (lf 8737018385) (lf 8737018385)) (node (lf 54894225) (lf 15971285258290) (lf 54894225) (lf 54894225)) (node (lf 128635) (lf 8385997225615396) (lf 128635) (lf 128635))) (node (node (lf 48049799) (lf 13770118172736) (lf 48049799) (lf 48049799)) (node (lf 10985779033828392) (lf 7049404466883628) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 42523) (lf 8174200038640648) (lf 42523) (lf 42523)) (node (lf 211225) (lf 16791205081136) (lf 211225) (lf 211225)))) (node (node (node (lf 5511685) (lf 211277) (lf 5511685) (lf 5511685)) (node (lf 10351220159693830) (lf 8739487532224528) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 25953919136) (lf 8951425916250184) (lf 25953919136) (lf 25953919136)) (node (lf 31773257) (lf 12113433092108) (lf 31773257) (lf 31773257))) (node (node (lf 11279883) (lf 26210220048) (lf 11279883) (lf 11279883)) (node (lf 6051088909) (lf 14177439071260) (lf 6051088909) (lf 6051088909)) (node (lf 54367883) (lf 55394364) (lf 54367883) (lf 54367883)) (node (lf 125557) (lf 16375128553492) (lf 125557) (lf 125557))) (node (node (lf 21647138445) (lf 14590448019486) (lf 21647138445) (lf 21647138445)) (node (lf 91699) (lf 8949358694788126) (lf 91699) (lf 91699)) (node (lf 6128983214411523092) (lf 15971288404030) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34291182830) (lf 8175853064191012) (lf 34291182830) (lf 34291182830))) (node (node (lf 79387) (lf 14595952257100) (lf 79387) (lf 79387)) (node (lf 33738815147) (lf 7472853885685804) (lf 33738815147) (lf 33738815147)) (node (lf 48671) (lf 7330599735944200) (lf 48671) (lf 48671)) (node (lf 218399) (lf 8175854943239218) (lf 218399) (lf 218399)))) (node (node (node (lf 69127) (lf 210263) (lf 69127) (lf 69127)) (node (lf 7663276583) (lf 6062590089247768) (lf 7663276583) (lf 7663276583)) (node (lf 28642218693) (lf 14523467587592) (lf 28642218693) (lf 28642218693)) (node (lf 17073762832552) (lf 13487825778700) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 6047408653) (lf 21917349912) (lf 6047408653) (lf 6047408653)) (node (lf 45435533) (lf 14041878648860) (lf 45435533) (lf 45435533)) (node (lf 53840525) (lf 28363485222) (lf 53840525) (lf 53840525)) (node (lf 125669) (lf 15966582919216) (lf 125669) (lf 125669))) (node (node (lf 7329364009621640) (lf 13217241782307) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 46745748) (lf 8740314044999710) (lf 46745748) (lf 46745748)) (node (lf 111315) (lf 6694669693491208) (lf 111315) (lf 111315)) (node (lf 205711) (lf 15965226037286) (lf 205711) (lf 205711))) (node (node (lf 9998691925764108) (lf 5921439209238544) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 21723557156892) (lf 7190830493237302) (lf 21723557156892) (lf 21723557156892)) (node (lf 6381115388755739682) (lf 11014211902476) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203051) (lf 16798721298492) (lf 203051) (lf 203051)))) (node (node (node (lf 70153) (lf 201065) (lf 70153) (lf 70153)) (node (lf 5335924988247820296) (lf 7189452077160472) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 102985) (lf 18812268556) (lf 102985) (lf 102985)) (node (lf 117421) (lf 11701384664078) (lf 117421) (lf 117421))) (node (node (lf 14041896524420) (lf 17068642594840) (lf 14041896524420) (lf 14041896524420)) (node (lf 62750379) (lf 14594320924700) (lf 62750379) (lf 62750379)) (node (lf 107089) (lf 16383600024618) (lf 107089) (lf 107089)) (node (lf 8953906156129462) (lf 11429460593700) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 40184453) (lf 17066900647990) (lf 40184453) (lf 40184453)) (node (lf 16930540709030) (lf 7050091124785192) (lf 16930540709030) (lf 16930540709030)) (node (lf 23368217) (lf 21510518792) (lf 23368217) (lf 23368217)) (node (lf 200975) (lf 8175029235770410) (lf 200975) (lf 200975))) (node (node (lf 42286745) (lf 6766276462525456) (lf 42286745) (lf 42286745)) (node (lf 50691771) (lf 7190831030108218) (lf 50691771) (lf 50691771)) (node (lf 27576901) (lf 21511567372) (lf 27576901) (lf 27576901)) (lf 198969))))) (node (node (node (node (node (lf 5637) (lf 212283) (lf 5637) (lf 5637)) (node (lf 42283665) (lf 6555857423192080) (lf 42283665) (lf 42283665)) (node (lf 34276212407) (lf 7472855764734010) (lf 34276212407) (lf 34276212407)) (node (lf 119525) (lf 5851894561392652) (lf 119525) (lf 119525))) (node (node (lf 9804456457) (lf 218023) (lf 9804456457) (lf 9804456457)) (node (lf 31317118601) (lf 6556820569615384) (lf 31317118601) (lf 31317118601)) (node (lf 10890807817) (lf 16795909023756) (lf 10890807817) (lf 10890807817)) (node (lf 29152847) (lf 6697144399978510) (lf 29152847) (lf 29152847))) (node (node (lf 9505144613903882) (lf 26216517660) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 62750351) (lf 17481623703580) (lf 62750351) (lf 62750351)) (node (lf 10892382737) (lf 14525357128752) (lf 10892382737) (lf 10892382737)) (node (lf 31779385) (lf 11704338502692) (lf 31779385) (lf 31779385))) (node (node (lf 8139287) (lf 13426116558906) (lf 8139287) (lf 8139287)) (node (lf 8739122729) (lf 8950047231737896) (lf 8739122729) (lf 8739122729)) (node (lf 56994457) (lf 5992631513925640) (lf 56994457) (lf 56994457)) (node (lf 215313) (lf 15965762910250) (lf 215313) (lf 215313)))) (node (node (node (lf 75403) (lf 202053) (lf 75403) (lf 75403)) (node (lf 10280713976038404) (lf 8738250581634064) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740698681) (lf 7473131447949376) (lf 8740698681) (lf 8740698681)) (node (lf 64869095) (lf 6204150601765900) (lf 64869095) (lf 64869095))) (node (node (lf 27022144137) (lf 213919) (lf 27022144137) (lf 27022144137)) (node (lf 49109675) (lf 8739763483875352) (lf 49109675) (lf 49109675)) (node (lf 8177095005538440) (lf 28358766612) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 53809) (lf 15964432289812) (lf 53809) (lf 53809))) (node (node (lf 6581132809) (lf 34142485532) (lf 6581132809) (lf 6581132809)) (node (lf 46488233) (lf 8948396622106654) (lf 46488233) (lf 46488233)) (node (lf 14390073069712) (lf 28374507576) (lf 14390073069712) (lf 14390073069712)) (node (lf 128699) (lf 22027464740) (lf 128699) (lf 128699))) (node (node (lf 9857674860046344) (lf 14594341644352) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16525326907) (lf 8949360573836332) (lf 16525326907) (lf 16525326907)) (node (lf 128723) (lf 6907837511914504) (lf 128723) (lf 128723)) (node (lf 220441) (lf 16378886649904) (lf 220441) (lf 220441)))) (node (node (node (lf 18106885) (lf 210255) (lf 18106885) (lf 18106885)) (node (lf 60641959) (lf 8740312165951504) (lf 60641959) (lf 60641959)) (node (lf 50684064) (lf 8953900354302028) (lf 50684064) (lf 50684064)) (node (lf 33481412297) (lf 8385994004389900) (lf 33481412297) (lf 33481412297))) (node (node (lf 40705675) (lf 13425300239376) (lf 40705675) (lf 40705675)) (node (lf 8199096845) (lf 12529507520540) (lf 8199096845) (lf 8199096845)) (node (lf 11687544482993220) (lf 14523474927652) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 25579782195284) (lf 15964972306468) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 28093784719) (lf 17480961031198) (lf 28093784719) (lf 28093784719)) (node (lf 10774259678340642) (lf 7050089782607902) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 16796599297172) (lf 16383609986128) (lf 16796599297172) (lf 16796599297172)) (node (lf 65145) (lf 11704606938150) (lf 65145) (lf 65145))) (node (node (lf 41760403) (lf 14596220692558) (lf 41760403) (lf 41760403)) (node (lf 17205419664538) (lf 8950872402335788) (lf 17205419664538) (lf 17205419664538)) (node (lf 106656) (lf 13074970474504) (lf 106656) (lf 106656)) (node (lf 204069) (lf 32779565112) (lf 204069) (lf 204069)))) (node (node (node (lf 18632199) (lf 212315) (lf 18632199) (lf 18632199)) (node (lf 14103629321) (lf 6415121007530008) (lf 14103629321) (lf 14103629321)) (node (lf 7473132551373956) (lf 14527762571272) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120523) (lf 6909212438330380) (lf 120523) (lf 120523))) (node (node (lf 4830534739116168196) (lf 13423423281176) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 62743211) (lf 12806265531420) (lf 62743211) (lf 62743211)) (node (lf 6020685853485732934) (lf 15971282112550) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33353271) (lf 27959271484) (lf 33353271) (lf 33353271))) (node (node (lf 47000211) (lf 14041901471788) (lf 47000211) (lf 47000211)) (node (lf 93751) (lf 6767241756432424) (lf 93751) (lf 93751)) (node (lf 126675) (lf 9776435043336) (lf 126675) (lf 126675)) (node (lf 198921) (lf 16377544472614) (lf 198921) (lf 198921))) (node (node (lf 10069198377856014) (lf 7469551592681488) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062723131) (lf 8739492632498230) (lf 17062723131) (lf 17062723131)) (node (lf 117411) (lf 5850795049756684) (lf 117411) (lf 117411)) (lf 219437)))) (node (node (node (node (lf 9735) (lf 205117) (lf 9735) (lf 9735)) (node (lf 18979) (lf 7259544870211600) (lf 18979) (lf 18979)) (node (lf 50165431) (lf 8950874281383994) (lf 50165431) (lf 50165431)) (node (lf 125669) (lf 11288799365132) (lf 125669) (lf 125669))) (node (node (lf 4758336132710927364) (lf 202101) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 12117354301576) (lf 6768201681630232) (lf 12117354301576) (lf 12117354301576)) (node (lf 5911824443228325896) (lf 14522663851022) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 34288293583) (lf 14312731080718) (lf 34288293583) (lf 34288293583))) (node (node (lf 38084231) (lf 25007256604) (lf 38084231) (lf 38084231)) (node (lf 16380783053966) (lf 14596199980060) (lf 16380783053966) (lf 16380783053966)) (node (lf 21273105) (lf 16383601597488) (lf 21273105) (lf 21273105)) (node (lf 33485089513) (lf 8385584908751908) (lf 33485089513) (lf 33485089513))) (node (node (lf 41759383) (lf 14593536337978) (lf 41759383) (lf 41759383)) (node (lf 16255315497) (lf 8739765631359016) (lf 16255315497) (lf 16255315497)) (node (lf 65385161) (lf 6907425195051016) (lf 65385161) (lf 65385161)) (node (lf 212243) (lf 7331841249937450) (lf 212243) (lf 212243)))) (node (node (node (lf 99987) (lf 202055) (lf 99987) (lf 99987)) (node (lf 60117669) (lf 8949631693648912) (lf 60117669) (lf 60117669)) (node (lf 17071673) (lf 8739906291539008) (lf 17071673) (lf 17071673)) (node (lf 62770887) (lf 6696731814679564) (lf 62770887) (lf 62770887))) (node (node (lf 7048439726935172) (lf 215423) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 61699755) (lf 8951007156935704) (lf 61699755) (lf 61699755)) (node (lf 104011) (lf 14527765717012) (lf 104011) (lf 104011)) (node (lf 124531) (lf 6204151675507732) (lf 124531) (lf 124531))) (node (node (lf 10876099081) (lf 13423424854046) (lf 10876099081) (lf 10876099081)) (node (lf 46486161) (lf 7048715393062942) (lf 46486161) (lf 46486161)) (node (lf 108227) (lf 28369779772) (lf 108227) (lf 108227)) (node (lf 128757) (lf 13078728570916) (lf 128757) (lf 128757))) (node (node (lf 9857679021582344) (lf 17480559688768) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8471209515) (lf 8949635451745324) (lf 8471209515) (lf 8471209515)) (node (lf 128667) (lf 12112897269768) (lf 128667) (lf 128667)) (node (lf 217373) (lf 8387373225773104) (lf 217373) (lf 217373)))) (node (node (node (lf 51712645) (lf 221519) (lf 51712645) (lf 51712645)) (node (lf 60649127) (lf 11840162641944) (lf 60649127) (lf 60649127)) (node (lf 102083) (lf 8953901428043860) (lf 102083) (lf 102083)) (node (lf 33481411241) (lf 8175025209238540) (lf 33481411241) (lf 33481411241))) (node (node (lf 53302923) (lf 14044983498768) (lf 53302923) (lf 53302923)) (node (lf 46488235) (lf 14591099686940) (lf 46488235) (lf 46488235)) (node (lf 11687544482990092) (lf 28362962980) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 65399525) (lf 12254925841450) (lf 65399525) (lf 65399525))) (node (node (lf 28089588361) (lf 13426111840296) (lf 28089588361) (lf 28089588361)) (node (lf 63794867) (lf 8950045889560606) (lf 63794867) (lf 63794867)) (node (lf 61017) (lf 5216926054750216) (lf 61017) (lf 61017)) (node (lf 51572699200) (lf 12116923801638) (lf 51572699200) (lf 51572699200))) (node (node (lf 49100427) (lf 17070927179860) (lf 49100427) (lf 49100427)) (node (lf 8740173357) (lf 8740315924047916) (lf 8740173357) (lf 8740173357)) (node (lf 58981) (lf 16373517940744) (lf 58981) (lf 58981)) (node (lf 202023) (lf 14319978842172) (lf 202023) (lf 202023)))) (node (node (node (lf 52236935) (lf 220075) (lf 52236935) (lf 52236935)) (node (lf 7661177353) (lf 7470652178059288) (lf 7661177353) (lf 7661177353)) (node (lf 101959) (lf 14519710525452) (lf 101959) (lf 101959)) (node (lf 62772907) (lf 8600948529221644) (lf 62772907) (lf 62772907))) (node (node (lf 27552717445) (lf 13426107645976) (lf 27552717445) (lf 27552717445)) (node (lf 50160271) (lf 17066889341980) (lf 50160271) (lf 50160271)) (node (lf 32132931215) (lf 14523744937002) (lf 32132931215) (lf 32132931215)) (node (lf 65400551) (lf 15969267273796) (lf 65400551) (lf 65400551))) (node (node (lf 11416121877) (lf 17068647837740) (lf 11416121877) (lf 11416121877)) (node (lf 15988453943) (lf 8948672842192936) (lf 15988453943) (lf 15988453943)) (node (lf 126615) (lf 10188751906824) (lf 126615) (lf 126615)) (node (lf 198925) (lf 12117460672554) (lf 198925) (lf 198925))) (node (node (lf 21650812559) (lf 11839088900112) (lf 21650812559) (lf 21650812559)) (node (lf 8471211551) (lf 7473267544726582) (lf 8471211551) (lf 8471211551)) (node (lf 124651) (lf 10189288777740) (lf 124651) (lf 124651)) (lf 197939)))) (node (node (node (node (lf 71301) (lf 209815) (lf 71301) (lf 71301)) (node (lf 84643) (lf 6415394811697168) (lf 84643) (lf 84643)) (node (lf 66944699) (lf 8951424037201978) (lf 66944699) (lf 66944699)) (node (lf 64342693) (lf 7329638200133644) (lf 64342693) (lf 64342693))) (node (node (lf 22722974343) (lf 211321) (lf 22722974343) (lf 22722974343)) (node (lf 15966585309320) (lf 8949632767390744) (lf 15966585309320) (lf 15966585309320)) (node (lf 31327621831) (lf 28357195790) (lf 31327621831) (lf 31327621831)) (node (lf 66969295) (lf 7331425174977550) (lf 66969295) (lf 66969295))) (node (node (lf 54338191) (lf 26894700572) (lf 54338191) (lf 54338191)) (node (lf 12868137) (lf 17483234322460) (lf 12868137) (lf 12868137)) (node (lf 28105874065) (lf 14525357653042) (lf 28105874065) (lf 28105874065)) (node (lf 17144231350488) (lf 6908253586874404) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48049811) (lf 17479754382394) (lf 48049811) (lf 48049811)) (node (lf 16257413657) (lf 8953895522463784) (lf 16257413657) (lf 16257413657)) (node (lf 47691) (lf 11425701448712) (lf 47691) (lf 47691)) (node (lf 205077) (lf 8175030041076784) (lf 205077) (lf 205077)))) (node (node (node (lf 5509637) (lf 216393) (lf 5509637) (lf 5509637)) (node (lf 85543) (lf 8950044010512400) (lf 85543) (lf 85543)) (node (lf 17068593) (lf 8953898743689280) (lf 17068593) (lf 17068593)) (node (lf 8671741968485542) (lf 8385581687526412) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 3938827) (lf 199041) (lf 3938827) (lf 3938827)) (node (lf 8200149547) (lf 11840967949340) (lf 8200149547) (lf 8200149547)) (node (lf 54368971) (lf 28364587050) (lf 54368971) (lf 54368971)) (node (lf 64874163) (lf 13488899520532) (lf 64874163) (lf 64874163))) (node (node (lf 9575653213215756) (lf 13770109259806) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 25950509713) (lf 6556821374921758) (lf 25950509713) (lf 25950509713)) (node (lf 15725791765) (lf 31999188028) (lf 15725791765) (lf 15725791765)) (node (lf 33349183) (lf 16377276037156) (lf 33349183) (lf 33349183))) (node (node (lf 11015690987656) (lf 14595423774792) (lf 11015690987656) (lf 11015690987656)) (node (lf 25684698795) (lf 7472304129867820) (lf 25684698795) (lf 25684698795)) (node (lf 24418845) (lf 8174887233413128) (lf 24418845) (lf 24418845)) (node (lf 213279) (lf 13080607617074) (lf 213279) (lf 213279)))) (node (node (node (lf 43330181) (lf 217429) (lf 43330181) (lf 43330181)) (node (lf 7661178405) (lf 14588952197144) (lf 7661178405) (lf 7661178405)) (node (lf 5840188786643076100) (lf 28361953288) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17073763371176) (lf 16374054809612) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 6044260875) (lf 17068640497680) (lf 6044260875) (lf 6044260875)) (node (lf 23801973389) (lf 12804923349020) (lf 23801973389) (lf 23801973389)) (node (lf 54893253) (lf 14522670142502) (lf 54893253) (lf 54893253)) (node (lf 65399525) (lf 15965777612842) (lf 65399525) (lf 65399525))) (node (node (lf 28093784713) (lf 17480963652648) (lf 28093784713) (lf 28093784713)) (node (lf 64317093) (lf 8739764289181726) (lf 64317093) (lf 64317093)) (node (lf 36375) (lf 6202088480577544) (lf 36375) (lf 36375)) (node (lf 201607) (lf 12254362756134) (lf 201607) (lf 201607))) (node (node (lf 9998687764228108) (lf 17488075881592) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 11122667829090332) (lf 8738530559816758) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 58987) (lf 8177086256685064) (lf 58987) (lf 58987)) (node (lf 216361) (lf 16383181627452) (lf 216361) (lf 216361)))) (node (node (node (lf 43855495) (lf 207203) (lf 43855495) (lf 43855495)) (node (lf 14107828777) (lf 6556133374842904) (lf 14107828777) (lf 14107828777)) (node (lf 60658375) (lf 14522663326732) (lf 60658375) (lf 60658375)) (node (lf 120493) (lf 5992632319232014) (lf 120493) (lf 120493))) (node (node (lf 7189451020506244) (lf 14590446446616) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 44912271) (lf 17479744648220) (lf 44912271) (lf 44912271)) (node (lf 16383207117966) (lf 14526160865322) (lf 16383207117966) (lf 16383207117966)) (node (lf 66973415) (lf 5992772710976548) (lf 66973415) (lf 66973415))) (node (node (lf 9716662896962052) (lf 13425310200886) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 5588619561984085014) (lf 8738253802859560) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765077) (lf 8384069322156040) (lf 31765077) (lf 31765077)) (node (lf 206093) (lf 8385998030921770) (lf 206093) (lf 206093))) (node (node (lf 13078217176206) (lf 17474107488272) (lf 13078217176206) (lf 13078217176206)) (node (lf 11197297584796726) (lf 8951423500331062) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 8530729332999330) (lf 11703822603276) (lf 8530729332999330) (lf 8530729332999330)) (lf 207155)))) (node (node (node (node (lf 71303) (lf 219457) (lf 71303) (lf 71303)) (node (lf 84517) (lf 8948669620967440) (lf 84517) (lf 84517)) (node (lf 34275683999) (lf 7472856570040384) (lf 34275683999) (lf 34275683999)) (node (lf 27577895) (lf 5992769489751052) (lf 27577895) (lf 27577895))) (node (node (lf 22722974341) (lf 219513) (lf 22722974341) (lf 22722974341)) (node (lf 10492234943190562) (lf 8950045084254232) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31329723081) (lf 14522128550932) (lf 31329723081) (lf 31329723081)) (node (lf 29151793) (lf 11703824700436) (lf 29151793) (lf 29151793))) (node (node (lf 7258857692533894) (lf 28496930844) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 17064489) (lf 6555859302240286) (lf 17064489) (lf 17064489)) (node (lf 54893257) (lf 16383602121778) (lf 54893257) (lf 54893257)) (node (lf 33355323) (lf 8597103459721252) (lf 33355323) (lf 33355323))) (node (node (lf 6414433838244998) (lf 14044585826368) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10985779033821208) (lf 7190141956287532) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 63051) (lf 6204150064894984) (lf 63051) (lf 63051)) (node (lf 213273) (lf 13080339183664) (lf 213273) (lf 213273)))) (node (node (node (lf 9705989) (lf 212301) (lf 9705989) (lf 9705989)) (node (lf 5299825683971458054) (lf 8950593766330384) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50691248) (lf 8953899817431112) (lf 50691248) (lf 50691248)) (node (lf 31773225) (lf 12113434140684) (lf 31773225) (lf 31773225))) (node (node (lf 37558923) (lf 13421542128656) (lf 37558923) (lf 37558923)) (node (lf 8199099917) (lf 14589757504540) (lf 8199099917) (lf 8199099917)) (node (lf 8247326714725514) (lf 31193907304) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16271074901) (lf 16787446986772) (lf 16271074901) (lf 16271074901))) (node (node (lf 28089589389) (lf 14594742986782) (lf 28089589389) (lf 28089589389)) (node (lf 7933290003) (lf 7049677465744414) (lf 7933290003) (lf 7933290003)) (node (lf 6128982939130169364) (lf 16383605267518) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 34291182782) (lf 7331840444631076) (lf 34291182782) (lf 34291182782))) (node (node (lf 8141339) (lf 14595960645708) (lf 8141339) (lf 8141339)) (node (lf 25145726619) (lf 8739491290320940) (lf 25145726619) (lf 25145726619)) (node (lf 56992417) (lf 18269368328) (lf 56992417) (lf 56992417)) (node (lf 220447) (lf 26324531256) (lf 220447) (lf 220447)))) (node (node (node (lf 3936775) (lf 214359) (lf 3936775) (lf 3936775)) (node (lf 6587436553) (lf 7469964983286808) (lf 6587436553) (lf 6587436553)) (node (lf 28641168005) (lf 14523736024072) (lf 28641168005) (lf 28641168005)) (node (lf 120427) (lf 14312462645260) (lf 120427) (lf 120427))) (node (node (lf 10342375949) (lf 26212317208) (lf 10342375949) (lf 10342375949)) (node (lf 12117892221068) (lf 14179318126620) (lf 12117892221068) (lf 12117892221068)) (node (lf 14321218848908) (lf 28363487270) (lf 14321218848908) (lf 14321218848908)) (node (lf 125653) (lf 23932729394) (lf 125653) (lf 125653))) (node (node (lf 7330463521249416) (lf 13217267744812) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 64054436) (lf 8951420279105566) (lf 64054436) (lf 64054436)) (node (lf 111303) (lf 6905775927597064) (lf 111303) (lf 111303)) (node (lf 206083) (lf 13078997006374) (lf 206083) (lf 206083))) (node (node (lf 81439) (lf 6062176698642448) (lf 81439) (lf 81439)) (node (lf 21723960596508) (lf 7261199237939254) (lf 21723960596508) (lf 21723960596508)) (node (lf 118501) (lf 5780013988191244) (lf 118501) (lf 118501)) (node (lf 204075) (lf 16799526607932) (lf 204075) (lf 204075)))) (node (node (node (lf 3359904263) (lf 204137) (lf 3359904263) (lf 3359904263)) (node (lf 23800925861) (lf 7259820821862424) (lf 23800925861) (lf 23800925861)) (node (lf 14112034373) (lf 28356669452) (lf 14112034373) (lf 14112034373)) (node (lf 105133) (lf 11701385712654) (lf 105133) (lf 105133))) (node (node (lf 73231) (lf 17476664491032) (lf 73231) (lf 73231)) (node (lf 62740111) (lf 17068231524380) (lf 62740111) (lf 62740111)) (node (lf 10892384841) (lf 16795916888106) (lf 10892384841) (lf 10892384841)) (node (lf 127609) (lf 8174203796737060) (lf 127609) (lf 127609))) (node (node (lf 55915157) (lf 17068650459190) (lf 55915157) (lf 55915157)) (node (lf 16930540709014) (lf 7190828614189096) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765017) (lf 14315161690120) (lf 31765017) (lf 31765017)) (node (lf 203023) (lf 22832771114) (lf 203023) (lf 203023))) (node (node (lf 25946308241) (lf 8736601314180112) (lf 25946308241) (lf 25946308241)) (node (lf 25954186911) (lf 7261199774810170) (lf 25954186911) (lf 25954186911)) (node (lf 27576869) (lf 13490529011724) (lf 27576869) (lf 27576869)) (lf 201017))))) (node (node (node (node (node (lf 9733) (lf 198973) (lf 9733) (lf 9733)) (node (lf 50676377) (lf 6766963657297936) (lf 50676377) (lf 50676377)) (node (lf 50691743) (lf 8950599403475002) (lf 50691743) (lf 50691743)) (node (lf 64344805) (lf 5992632050796556) (lf 64344805) (lf 64344805))) (node (node (lf 9808650761) (lf 221553) (lf 9808650761) (lf 9808650761)) (node (lf 23800924809) (lf 6767926803721240) (lf 23800924809) (lf 23800924809)) (node (lf 14112033289) (lf 14519711049742) (lf 14112033289) (lf 14112033289)) (node (lf 33349223) (lf 19074674702) (lf 33349223) (lf 33349223))) (node (node (lf 9505144613903878) (lf 23128201244) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 16380783056038) (lf 14183613110300) (lf 16380783056038) (lf 16380783056038)) (node (lf 21274129) (lf 14526162438192) (lf 21274129) (lf 21274129)) (node (lf 16271069753) (lf 6696735035905060) (lf 16271069753) (lf 16271069753))) (node (node (lf 14430743) (lf 13770116599866) (lf 14430743) (lf 14430743)) (node (lf 8739122713) (lf 7472853348814888) (lf 8739122713) (lf 8739122713)) (node (lf 111305) (lf 6203737748031496) (lf 111305) (lf 111305)) (node (lf 216337) (lf 16378081343530) (lf 216337) (lf 216337)))) (node (node (node (lf 83595) (lf 204101) (lf 83595) (lf 83595)) (node (lf 10280714512909316) (lf 8949356815739920) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740698673) (lf 8739768852584512) (lf 8740698673) (lf 8740698673)) (node (lf 61198023) (lf 6274519346467852) (lf 61198023) (lf 61198023))) (node (node (lf 5921439234722948) (lf 210303) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 45438603) (lf 8950869717981208) (lf 45438603) (lf 45438603)) (node (lf 8177644761352328) (lf 28358768660) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 27566641) (lf 16376749153300) (lf 27566641) (lf 27566641))) (node (node (lf 10876100105) (lf 11840967951902) (lf 10876100105) (lf 10876100105)) (node (lf 50684589) (lf 6415396690745374) (lf 50684589) (lf 50684589)) (node (lf 43603) (lf 31193878584) (lf 43603) (lf 43603)) (node (lf 66975475) (lf 13078728568868) (lf 66975475) (lf 66975475))) (node (node (lf 9857679021583380) (lf 14594751899712) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8202774059) (lf 6768204365984812) (lf 8202774059) (lf 8202774059)) (node (lf 108187) (lf 7330049980126216) (lf 108187) (lf 108187)) (node (lf 211229) (lf 16791205083184) (lf 211229) (lf 211229)))) (node (node (node (lf 37032581) (lf 213327) (lf 37032581) (lf 37032581)) (node (lf 24606232199) (lf 8951418400057360) (lf 24606232199) (lf 24606232199)) (node (lf 35395) (lf 8740320487450702) (lf 35395) (lf 35395)) (node (lf 33481412265) (lf 8597100238495756) (lf 33481412265) (lf 33481412265))) (node (node (lf 44899979) (lf 13216054804496) (lf 44899979) (lf 44899979)) (node (lf 10558616212359180) (lf 12804386476060) (lf 10558616212359180) (lf 10558616212359180)) (node (lf 5984022775292528652) (lf 14523743364132) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65399539) (lf 11704633152550) (lf 65399539) (lf 65399539))) (node (node (lf 28097979023) (lf 12804414010408) (lf 28097979023) (lf 28097979023)) (node (lf 10774259140674578) (lf 7261196016713758) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8599858840176788) (lf 16795926849616) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33354305) (lf 6696735304340518) (lf 33354305) (lf 33354305))) (node (node (lf 41760395) (lf 14596229081166) (lf 41760395) (lf 41760395)) (node (lf 17205419660442) (lf 7473266202549292) (lf 17205419660442) (lf 17205419660442)) (node (lf 56729760) (lf 13487288907784) (lf 56729760) (lf 56729760)) (node (lf 207141) (lf 13494536666172) (lf 207141) (lf 207141)))) (node (node (node (lf 37556871) (lf 215387) (lf 37556871) (lf 37556871)) (node (lf 7663276581) (lf 6555858496933912) (lf 7663276581) (lf 7663276581)) (node (lf 8036082504795268) (lf 15961199519240) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120491) (lf 7331837223405580) (lf 120491) (lf 120491))) (node (node (lf 4830535838627795972) (lf 13424765463576) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 50160295) (lf 14043220831260) (lf 50160295) (lf 50160295)) (node (lf 6020121941324106766) (lf 16383598976038) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6741826535768509494) (lf 31180509244) (lf 6741826535768509494) (lf 6741826535768509494))) (node (node (lf 47003283) (lf 14591657289772) (lf 47003283) (lf 47003283)) (node (lf 8470687283) (lf 7259822969346088) (lf 8470687283) (lf 8470687283)) (node (lf 108183) (lf 7328125834763272) (lf 108183) (lf 108183)) (node (lf 201993) (lf 16789862905894) (lf 201993) (lf 201993))) (node (node (lf 5155429569463331854) (lf 8736188997316624) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740695583) (lf 8950598866604086) (lf 8740695583) (lf 8740695583)) (node (lf 120551) (lf 5991532539160588) (lf 120551) (lf 120551)) (lf 198961)))) (node (node (node (node (lf 9739) (lf 197951) (lf 9739) (lf 9739)) (node (lf 20003) (lf 7470651104317456) (lf 20003) (lf 20003)) (node (lf 25684700831) (lf 8739905486232634) (lf 25684700831) (lf 25684700831)) (node (lf 117445) (lf 11288800413708) (lf 117445) (lf 117445))) (node (node (lf 4758337232222555140) (lf 205173) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15966585310372) (lf 7049676660438040) (lf 15966585310372) (lf 15966585310372)) (node (lf 5912387942937561096) (lf 14523469160462) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 66969323) (lf 15962004813838) (lf 66969323) (lf 66969323))) (node (node (lf 27821153927) (lf 26221245468) (lf 27821153927) (lf 27821153927)) (node (lf 16380781481102) (lf 17070110579740) (lf 16380781481102) (lf 16380781481102)) (node (lf 21271057) (lf 16795918460976) (lf 21271057) (lf 21271057)) (node (lf 17144231350488) (lf 6274934884556836) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 40185479) (lf 14594750326842) (lf 40185479) (lf 40185479)) (node (lf 16255315481) (lf 8739903070313512) (lf 16255315481) (lf 16255315481)) (node (lf 56988313) (lf 7329637663262728) (lf 56988313) (lf 56988313)) (node (lf 198933) (lf 8176266186360874) (lf 198933) (lf 198933)))) (node (node (node (lf 6836920372497540) (lf 211273) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 45435525) (lf 7190825392963600) (lf 45435525) (lf 45435525)) (node (lf 8740172337) (lf 8951012525644864) (lf 8740172337) (lf 8740172337)) (node (lf 62770855) (lf 6907838048785420) (lf 62770855) (lf 62770855))) (node (node (lf 7048439728771718) (lf 217471) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8245948021818506) (lf 8740313239693336) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20748875) (lf 15971277393940) (lf 20748875) (lf 20748875)) (node (lf 30729779) (lf 11702191019028) (lf 30729779) (lf 30729779))) (node (node (lf 10884489741) (lf 13425303909406) (lf 10884489741) (lf 10884489741)) (node (lf 50684561) (lf 7470927861274654) (lf 50684561) (lf 50684561)) (node (lf 124627) (lf 28371355708) (lf 124627) (lf 124627)) (node (lf 128244) (lf 13491047004196) (lf 128244) (lf 128244))) (node (node (lf 21649239701) (lf 17480969944128) (lf 21649239701) (lf 21649239701)) (node (lf 16525325875) (lf 7050091661656108) (lf 16525325875) (lf 16525325875)) (node (lf 33609585818) (lf 6697143594672136) (lf 33609585818) (lf 33609585818)) (node (lf 218397) (lf 8177091625394224) (lf 218397) (lf 218397)))) (node (node (node (lf 39131781) (lf 211285) (lf 39131781) (lf 39131781)) (node (lf 8104935117636742) (lf 12802238986264) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 104131) (lf 14518635730952) (lf 104131) (lf 104131)) (node (lf 31332864681) (lf 18806239244) (lf 31332864681) (lf 31332864681))) (node (node (lf 7118946179815563) (lf 14590444349456) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23264578189) (lf 17065010286620) (lf 23264578189) (lf 23264578189)) (node (lf 54893259) (lf 14525353983012) (lf 54893259) (lf 54893259)) (node (lf 65399509) (lf 22858985514) (lf 65399509) (lf 65399509))) (node (node (lf 23798817421) (lf 14594745608232) (lf 23798817421) (lf 23798817421)) (node (lf 49112723) (lf 7472852006637598) (lf 49112723) (lf 49112723)) (node (lf 45591) (lf 11013942417416) (lf 45591) (lf 45591)) (node (lf 197891) (lf 7330466323521574) (lf 197891) (lf 197891))) (node (node (lf 12803069781130) (lf 17070935568468) (lf 12803069781130) (lf 12803069781130)) (node (lf 8740173341) (lf 8951422158153772) (lf 8740173341) (lf 8740173341)) (node (lf 51747) (lf 16785836374024) (lf 51747) (lf 51747)) (node (lf 204071) (lf 15969252575292) (lf 204071) (lf 204071)))) (node (node (node (lf 39657095) (lf 200035) (lf 39657095) (lf 39657095)) (node (lf 14107824677) (lf 8737289582694424) (lf 14107824677) (lf 14107824677)) (node (lf 20746823) (lf 28361955340) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 10189557213198) (lf 65918635) (lf 65918635))) (node (node (lf 27560059533) (lf 13770107686936) (lf 27560059533) (lf 27560059533)) (node (lf 62750385) (lf 17479207775260) (lf 62750385) (lf 62750385)) (node (lf 32132404879) (lf 28364533802) (lf 32132404879) (lf 32132404879)) (node (lf 65400503) (lf 16381584137284) (lf 65400503) (lf 65400503))) (node (node (lf 9712814068605956) (lf 17477875334188) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 15986880039) (lf 6556822717099048) (lf 15986880039) (lf 15986880039)) (node (lf 16934037458070) (lf 6906325683415048) (lf 16934037458070) (lf 16934037458070)) (node (lf 199949) (lf 6908254392180778) (lf 199949) (lf 199949))) (node (node (lf 25677872791) (lf 12526286288912) (lf 25677872791) (lf 25677872791)) (node (lf 17062196791) (lf 8739904949361718) (lf 17062196791) (lf 17062196791)) (node (lf 120515) (lf 6906326220285964) (lf 120515) (lf 120515)) (lf 199987)))) (node (node (node (node (lf 75397) (lf 211265) (lf 75397) (lf 75397)) (node (lf 85667) (lf 6767238535206928) (lf 85667) (lf 85667)) (node (lf 34275686047) (lf 8953897938382906) (lf 34275686047) (lf 34275686047)) (node (lf 60132005) (lf 8174063136557068) (lf 60132005) (lf 60132005))) (node (node (lf 27017941639) (lf 213369) (lf 27017941639) (lf 27017941639)) (node (lf 87595) (lf 7190826466705432) (lf 87595) (lf 87595)) (node (lf 31327621829) (lf 14525348215822) (lf 31327621829) (lf 31327621829)) (node (lf 17486886587598) (lf 8387368662370318) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 41754251) (lf 27423184924) (lf 41754251) (lf 41754251)) (node (lf 8737020433) (lf 17488066179100) (lf 8737020433) (lf 8737020433)) (node (lf 54894281) (lf 14526162962482) (lf 54894281) (lf 54894281)) (node (lf 33484820696) (lf 7330466055086116) (lf 33484820696) (lf 33484820696))) (node (node (lf 41758343) (lf 17480968371258) (lf 41758343) (lf 41758343)) (node (lf 16255308313) (lf 6556823253969964) (lf 16255308313) (lf 16255308313)) (node (lf 47643) (lf 11425702497288) (lf 47643) (lf 47643)) (node (lf 206101) (lf 23638077488) (lf 206101) (lf 206101)))) (node (node (node (lf 9703941) (lf 221513) (lf 9703941) (lf 9703941)) (node (lf 10347921624810502) (lf 7261743893483536) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 11263474171670576) (lf 7473269960645704) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 119401) (lf 8596687921632268) (lf 119401) (lf 119401))) (node (node (lf 11278859) (lf 13420736819216) (lf 11278859) (lf 11278859)) (node (lf 6588487181) (lf 12528165338140) (lf 6588487181) (lf 6588487181)) (node (lf 53843595) (lf 28366159920) (lf 53843595) (lf 53843595)) (node (lf 65922739) (lf 14313536387092) (lf 65922739) (lf 65922739))) (node (node (lf 9575653213215752) (lf 14044987168798) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25950507665) (lf 6767927609027614) (lf 25950507665) (lf 25950507665)) (node (lf 6128983214411523140) (lf 32804497468) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6885977045520137278) (lf 16789594470436) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14863981684872) (lf 17069324955720) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684698779) (lf 8738941534502956) (lf 25684698779) (lf 25684698779)) (node (lf 48719) (lf 8385993467518984) (lf 48719) (lf 48719)) (node (lf 215327) (lf 13492926052402) (lf 215327) (lf 215327)))) (node (node (node (lf 51718789) (lf 218453) (lf 51718789) (lf 51718789)) (node (lf 5513169417) (lf 17062862796824) (lf 5513169417) (lf 5513169417)) (node (lf 5840189336398889988) (lf 14522125405192) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16042568028328) (lf 16786373242892) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 10342373899) (lf 17476662393872) (lf 10342373899) (lf 10342373899)) (node (lf 46488229) (lf 13217241782300) (lf 46488229) (lf 46488229)) (node (lf 28105345677) (lf 14523475451942) (lf 28105345677) (lf 28105345677)) (node (lf 65399509) (lf 16790411339818) (lf 65399509) (lf 65399509))) (node (node (lf 28097987217) (lf 12804950881324) (lf 28097987217) (lf 28097987217)) (node (lf 64317077) (lf 8950870523287582) (lf 64317077) (lf 64317077)) (node (lf 60951) (lf 6272457225279496) (lf 60951) (lf 60951)) (node (lf 201987) (lf 8175028698899494) (lf 201987) (lf 201987))) (node (node (lf 9998691925767188) (lf 17488084270200) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 21723960603692) (lf 8949636793922614) (lf 21723960603692) (lf 21723960603692)) (node (lf 58947) (lf 8388192490790920) (lf 58947) (lf 58947)) (node (lf 197931) (lf 16795500060732) (lf 197931) (lf 197931)))) (node (node (node (lf 52252295) (lf 209251) (lf 52252295) (lf 52252295)) (node (lf 14105727497) (lf 6767239608948760) (lf 14105727497) (lf 14105727497)) (node (lf 52792967) (lf 14523468636172) (lf 52792967) (lf 52792967)) (node (lf 61708973) (lf 11289068849166) (lf 61708973) (lf 61708973))) (node (node (lf 14041896524426) (lf 14594741413912) (lf 14041896524426) (lf 14041896524426)) (node (lf 62740135) (lf 13769684058140) (lf 62740135) (lf 62740135)) (node (lf 16383207115918) (lf 14527771484202) (lf 16383207115918) (lf 16383207115918)) (node (lf 66973367) (lf 6203878945082404) (lf 66973367) (lf 66973367))) (node (node (lf 40184467) (lf 13426115510326) (lf 40184467) (lf 40184467)) (node (lf 25683650215) (lf 8949360036965416) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 11703821554696) (lf 23374361) (lf 23374361)) (node (lf 208141) (lf 8597104265027626) (lf 208141) (lf 208141))) (node (node (lf 13078217174158) (lf 5921851526102032) (lf 13078217174158) (lf 13078217174158)) (node (lf 11197297584794654) (lf 8953897401511990) (lf 11197297584794654) (lf 11197297584794654)) (node (lf 117349) (lf 12116139466764) (lf 117349) (lf 117349)) (lf 210231)))) (node (node (node (node (lf 75399) (lf 222127) (lf 75399) (lf 75399)) (node (lf 13567808037) (lf 6556819495873552) (lf 13567808037) (lf 13567808037)) (node (lf 66944671) (lf 8739493974675520) (lf 66944671) (lf 66944671)) (node (lf 29150759) (lf 6203875723856908) (lf 29150759) (lf 29150759))) (node (node (lf 27017941637) (lf 221561) (lf 27017941637) (lf 27017941637)) (node (lf 10492233063875594) (lf 7472851201331224) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31327621769) (lf 14522665423892) (lf 31327621769) (lf 31327621769)) (node (lf 56913) (lf 21513664532) (lf 56913) (lf 56913))) (node (node (lf 74257) (lf 28505319452) (lf 74257) (lf 74257)) (node (lf 12866065) (lf 6766965536346142) (lf 12866065) (lf 12866065)) (node (lf 28105347729) (lf 55343160) (lf 28105347729) (lf 28105347729)) (node (lf 130811) (lf 12254094320676) (lf 130811) (lf 130811))) (node (node (lf 78361) (lf 14044996081728) (lf 78361) (lf 78361)) (node (lf 95803) (lf 7260510700989484) (lf 95803) (lf 95803)) (node (lf 38427) (lf 11700579357704) (lf 38427) (lf 38427)) (node (lf 214297) (lf 13492657616944) (lf 214297) (lf 214297)))) (node (node (node (lf 18094597) (lf 215373) (lf 18094597) (lf 18094597)) (node (lf 10351222038742022) (lf 8739762410133520) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50691232) (lf 8739907902151756) (lf 50691232) (lf 50691232)) (node (lf 27562537) (lf 6908250365648908) (lf 27562537) (lf 27562537))) (node (node (lf 40704651) (lf 11841665259536) (lf 40704651) (lf 40704651)) (node (lf 8200149541) (lf 17063668104220) (lf 8200149541) (lf 8200149541)) (node (lf 105037) (lf 31999213678) (lf 105037) (lf 105037)) (node (lf 25579782202468) (lf 8176263233570836) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 21647138441) (lf 17064349200414) (lf 21647138441) (lf 21647138441)) (node (lf 15450533427) (lf 7471889933956126) (lf 15450533427) (lf 15450533427)) (node (lf 32939281045) (lf 16795922131006) (lf 32939281045) (lf 32939281045)) (node (lf 34291178686) (lf 8176265381054500) (lf 34291178686) (lf 34291178686))) (node (node (lf 15481371) (lf 17069853438028) (lf 15481371) (lf 15481371)) (node (lf 33737762475) (lf 8950597524426796) (lf 33737762475) (lf 33737762475)) (node (lf 110800) (lf 14311925772296) (lf 110800) (lf 110800)) (node (lf 198949) (lf 27938289720) (lf 198949) (lf 198949)))) (node (node (node (lf 10228231) (lf 217431) (lf 10228231) (lf 10228231)) (node (lf 14105727527) (lf 8736602387921944) (lf 14105727527) (lf 14105727527)) (node (lf 30788651653) (lf 28355620872) (lf 30788651653) (lf 30788651653)) (node (lf 29152811) (lf 15961736378380) (lf 29152811) (lf 29152811))) (node (node (lf 10346570253) (lf 13421544225816) (lf 10346570253) (lf 10346570253)) (node (lf 46487207) (lf 14591636559900) (lf 46487207) (lf 46487207)) (node (lf 106063) (lf 14525354507302) (lf 106063) (lf 106063)) (node (lf 126583) (lf 41973816) (lf 126583) (lf 126583))) (node (node (lf 13380115) (lf 13217242578988) (lf 13380115) (lf 13380115)) (node (lf 64054420) (lf 8953894180286494) (lf 64054420) (lf 64054420)) (node (lf 126681) (lf 7327988395808776) (lf 126681) (lf 126681)) (node (lf 207763) (lf 13491315439654) (lf 207763) (lf 207763))) (node (node (lf 10069194215795726) (lf 6765864145661968) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 97855) (lf 7472305472045110) (lf 97855) (lf 97855)) (node (lf 120549) (lf 5991120222297100) (lf 120549) (lf 120549)) (node (lf 207147) (lf 8176268870715454) (lf 207147) (lf 207147)))) (node (node (node (lf 9804452359) (lf 207209) (lf 9804452359) (lf 9804452359)) (node (lf 22726658697) (lf 7470927055968280) (lf 22726658697) (lf 22726658697)) (node (lf 9816541705) (lf 28356671500) (lf 9816541705) (lf 9816541705)) (node (lf 31466821804) (lf 6696732083115022) (lf 31466821804) (lf 31466821804))) (node (node (lf 10611335695) (lf 17480959458328) (lf 10611335695) (lf 10611335695)) (node (lf 50155151) (lf 17480549957660) (lf 50155151) (lf 50155151)) (node (lf 21274189) (lf 14523746509872) (lf 21274189) (lf 21274189)) (node (lf 31780469) (lf 6204153822991396) (lf 31780469) (lf 31780469))) (node (node (lf 55913093) (lf 17479217511478) (lf 55913093) (lf 55913093)) (node (lf 16929599868054) (lf 7261197358891048) (lf 16929599868054) (lf 16929599868054)) (node (lf 111317) (lf 15964429144072) (lf 111317) (lf 111317)) (node (lf 206095) (lf 13079533877290) (lf 206095) (lf 206095))) (node (node (lf 42286737) (lf 8947707548285968) (lf 42286737) (lf 42286737)) (node (lf 34276212411) (lf 7472306008916026) (lf 34276212411) (lf 34276212411)) (node (lf 30722629) (lf 15964430192652) (lf 30722629) (lf 30722629)) (lf 202041))))) (node (node (node (node (node (lf 17925) (lf 199997) (lf 17925) (lf 17925)) (node (lf 50676369) (lf 7048438636105744) (lf 50676369) (lf 50676369)) (node (lf 66945727) (lf 7262024408537146) (lf 66945727) (lf 66945727)) (node (lf 61196997) (lf 6203738284902412) (lf 61196997) (lf 61196997))) (node (node (lf 9808654857) (lf 199029) (lf 9808654857) (lf 9808654857)) (node (lf 31319216805) (lf 8738251655375896) (lf 31319216805) (lf 31319216805)) (node (lf 14114132489) (lf 28361956366) (lf 14114132489) (lf 14114132489)) (node (lf 29150799) (lf 13075775780878) (lf 29150799) (lf 29150799))) (node (node (lf 38084235) (lf 26217568284) (lf 38084235) (lf 38084235)) (node (lf 16378902432910) (lf 17069842143260) (lf 16378902432910) (lf 16378902432910)) (node (lf 21273161) (lf 14527773057072) (lf 21273161) (lf 21273161)) (node (lf 31773241) (lf 7330053738222628) (lf 31773241) (lf 31773241))) (node (node (lf 14433815) (lf 14044994508858) (lf 14433815) (lf 14433815)) (node (lf 16257413687) (lf 8739490753450024) (lf 16257413687) (lf 16257413687)) (node (lf 127705) (lf 11288262494216) (lf 127705) (lf 127705)) (node (lf 218385) (lf 16790399776810) (lf 218385) (lf 218385)))) (node (node (node (lf 99979) (lf 206149) (lf 99979) (lf 99979)) (node (lf 45437605) (lf 6768200607888400) (lf 45437605) (lf 45437605)) (node (lf 17071677) (lf 8950875086690368) (lf 17071677) (lf 17071677)) (node (lf 61197991) (lf 11701116228620) (lf 61197991) (lf 61197991))) (node (node (lf 7047339141565572) (lf 211867) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 61692587) (lf 7473263518194712) (lf 61692587) (lf 61692587)) (node (lf 8177645701663880) (lf 14525349788692) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 41521) (lf 11289874155540) (lf 41521) (lf 41521))) (node (node (lf 10884489743) (lf 11841668929566) (lf 10884489743) (lf 10884489743)) (node (lf 46488209) (lf 6556134180149278) (lf 46488209) (lf 46488209)) (node (lf 42515) (lf 31999188024) (lf 42515) (lf 42515)) (node (lf 66975467) (lf 15964957601828) (lf 66975467) (lf 66975467))) (node (node (lf 5047131659050690568) (lf 17068242825280) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8202774043) (lf 7471891813004332) (lf 8202774043) (lf 8202774043)) (node (lf 128715) (lf 8174474916549640) (lf 128715) (lf 128715)) (node (lf 212253) (lf 7331842055243824) (lf 212253) (lf 212253)))) (node (node (node (lf 39129733) (lf 215375) (lf 39129733) (lf 39129733)) (node (lf 31052354215) (lf 8953892301238288) (lf 31052354215) (lf 31052354215)) (node (lf 36419) (lf 8951426721556558) (lf 36419) (lf 36419)) (node (lf 31333388969) (lf 12250872046604) (lf 31333388969) (lf 31333388969))) (node (node (lf 53288587) (lf 13426105548816) (lf 53288587) (lf 53288587)) (node (lf 10559441249519628) (lf 13216704909340) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 11686719445829644) (lf 28362960932) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 64349909) (lf 22322116646) (lf 64349909) (lf 64349909))) (node (node (lf 21647137417) (lf 13425306530856) (lf 21647137417) (lf 21647137417)) (node (lf 10774259677545490) (lf 7472302250819614) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 16796195850388) (lf 16386429344872) (lf 16796195850388) (lf 16796195850388)) (node (lf 65089) (lf 8174478943081510) (lf 65089) (lf 65089))) (node (node (lf 49102491) (lf 17070130262094) (lf 49102491) (lf 49102491)) (node (lf 17205014647962) (lf 8739903607184428) (lf 17205014647962) (lf 17205014647962)) (node (lf 52837) (lf 14311925774344) (lf 52837) (lf 52837)) (node (lf 197927) (lf 15968447265852) (lf 197927) (lf 197927)))) (node (node (node (lf 39654023) (lf 221531) (lf 39654023) (lf 39654023)) (node (lf 6587435529) (lf 6766964731039768) (lf 6587435529) (lf 6587435529)) (node (lf 8036632260609156) (lf 15971274248200) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65920747) (lf 8176262159829004) (lf 65920747) (lf 65920747))) (node (node (lf 4830535840238408708) (lf 13425302336536) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 46485135) (lf 14180660309020) (lf 46485135) (lf 46485135)) (node (lf 6020685853485732878) (lf 16795915839526) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65400563) (lf 31985818684) (lf 65400563) (lf 65400563))) (node (node (lf 7400970914441363) (lf 14594746656812) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664854567) (lf 7470929203451944) (lf 7664854567) (lf 7664854567)) (node (lf 126663) (lf 8383657005292552) (lf 126663) (lf 126663)) (node (lf 206089) (lf 6274935689863210) (lf 206089) (lf 206089))) (node (node (lf 21650814607) (lf 8947295231422480) (lf 21650814607) (lf 21650814607)) (node (lf 17062723127) (lf 8739767510407222) (lf 17062723127) (lf 17062723127)) (node (lf 118467) (lf 6202638773266444) (lf 118467) (lf 118467)) (lf 201009)))) (node (node (node (node (lf 4650039322884967428) (lf 201023) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 22051) (lf 8737288508952592) (lf 22051) (lf 22051)) (node (lf 34275686071) (lf 8951011720338490) (lf 34275686071) (lf 34275686071)) (node (lf 117413) (lf 6696319497816076) (lf 117413) (lf 117413))) (node (node (lf 4758337233296296964) (lf 203659) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8174891678910600) (lf 7471889128649752) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5912387943877872648) (lf 14523737596942) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 34288291535) (lf 16374323247118) (lf 34288291535) (lf 34288291535))) (node (node (lf 41755279) (lf 25812566044) (lf 41755279) (lf 41755279)) (node (lf 90673) (lf 17482429013020) (lf 90673) (lf 90673)) (node (lf 28105874121) (lf 28366630962) (lf 28105874121) (lf 28105874121)) (node (lf 33484826856) (lf 12116654317604) (lf 33484826856) (lf 33484826856))) (node (node (lf 48050839) (lf 17067437518906) (lf 48050839) (lf 48050839)) (node (lf 8739115545) (lf 8740315387177000) (lf 8739115545) (lf 8739115545)) (node (lf 65385113) (lf 8174062599686152) (lf 65385113) (lf 65385113)) (node (lf 199957) (lf 8177090820087850) (lf 199957) (lf 199957)))) (node (node (node (lf 68101) (lf 213321) (lf 68101) (lf 68101)) (node (lf 60119717) (lf 7472300371771408) (lf 60119717) (lf 60119717)) (node (lf 17070649) (lf 8740318608402496) (lf 17070649) (lf 17070649)) (node (lf 64868007) (lf 7330050516997132) (lf 64868007) (lf 64868007))) (node (node (lf 7048439728771716) (lf 219519) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 88621) (lf 8951419473799192) (lf 88621) (lf 88621)) (node (lf 20747787) (lf 16383594257428) (lf 20747787) (lf 20747787)) (node (lf 32304755) (lf 12114507882516) (lf 32304755) (lf 32304755))) (node (node (lf 10884489737) (lf 13216058474526) (lf 10884489737) (lf 10884489737)) (node (lf 25950509737) (lf 8737565265909790) (lf 25950509737) (lf 25950509737)) (node (lf 108179) (lf 28374507580) (lf 108179) (lf 108179)) (node (lf 130687) (lf 14315683870756) (lf 130687) (lf 130687))) (node (node (lf 21649238665) (lf 14183106911304) (lf 21649238665) (lf 21649238665)) (node (lf 5660817894048293914) (lf 7190829151060012) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 24422989) (lf 6908249828777992) (lf 24422989) (lf 24422989)) (node (lf 220445) (lf 8389847126954032) (lf 220445) (lf 220445)))) (node (node (node (lf 43326085) (lf 212309) (lf 43326085) (lf 43326085)) (node (lf 86569) (lf 13214557419544) (lf 86569) (lf 86569)) (node (lf 100933) (lf 14518904167432) (lf 100933) (lf 100933)) (node (lf 33481396905) (lf 13075507343372) (lf 33481396905) (lf 33481396905))) (node (node (lf 72205) (lf 14594739316752) (lf 72205) (lf 72205)) (node (lf 45438629) (lf 17477328719900) (lf 45438629) (lf 45438629)) (node (lf 53843653) (lf 15971281588260) (lf 53843653) (lf 53843653)) (node (lf 127733) (lf 22858987562) (lf 127733) (lf 127733))) (node (node (lf 28093784717) (lf 17065021599784) (lf 28093784717) (lf 28093784717)) (node (lf 8527424342803602) (lf 8739489411272734) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 42567) (lf 5779876012365832) (lf 42567) (lf 42567)) (node (lf 199555) (lf 8174891259944998) (lf 199555) (lf 199555))) (node (node (lf 8194894349) (lf 17483244043348) (lf 8194894349) (lf 8194894349)) (node (lf 8202770973) (lf 8953896059334700) (lf 8202770973) (lf 8202770973)) (node (lf 54887) (lf 7331424369671176) (lf 54887) (lf 54887)) (node (lf 207143) (lf 16381571008572) (lf 207143) (lf 207143)))) (node (node (node (lf 43851399) (lf 202083) (lf 43851399) (lf 43851399)) (node (lf 14103628297) (lf 8948395816800280) (lf 14103628297) (lf 14103628297)) (node (lf 5876288089845695494) (lf 14521858017292) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61707947) (lf 12116139991054) (lf 61707947) (lf 61707947))) (node (node (lf 11839114384516) (lf 14044985595928) (lf 11839114384516) (lf 11839114384516)) (node (lf 62743183) (lf 13219120837660) (lf 62743183) (lf 62743183)) (node (lf 16383207118022) (lf 28364535850) (lf 16383207118022) (lf 16383207118022)) (node (lf 66973427) (lf 15970877886544) (lf 66973427) (lf 66973427))) (node (node (lf 9716662359303172) (lf 17480964701228) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8470160935) (lf 6767928951204904) (lf 8470160935) (lf 8470160935)) (node (lf 111193) (lf 7328538151626760) (lf 111193) (lf 111193)) (node (lf 203021) (lf 7330466860392490) (lf 203021) (lf 203021))) (node (node (lf 11016497343630) (lf 13213483677712) (lf 11016497343630) (lf 11016497343630)) (node (lf 17062196767) (lf 8951011183467574) (lf 17062196767) (lf 17062196767)) (node (lf 120483) (lf 8172963624921100) (lf 120483) (lf 120483)) (lf 202035)))) (node (node (node (node (lf 83589) (lf 213313) (lf 83589) (lf 83589)) (node (lf 87715) (lf 7470925982226448) (lf 87715) (lf 87715)) (node (lf 50163359) (lf 7191381591232576) (lf 50163359) (lf 50163359)) (node (lf 118375) (lf 8385169370662924) (lf 118375) (lf 118375))) (node (node (lf 27022135943) (lf 214393) (lf 27022135943) (lf 27022135943)) (node (lf 14376786475) (lf 7472301445513240) (lf 14376786475) (lf 14376786475)) (node (lf 28104297097) (lf 16383592684558) (lf 28104297097) (lf 28104297097)) (node (lf 56937) (lf 8388193296097294) (lf 56937) (lf 56937))) (node (node (lf 41754247) (lf 27431573532) (lf 41754247) (lf 41754247)) (node (lf 12868113) (lf 6063278089326622) (lf 12868113) (lf 12868113)) (node (lf 28105872017) (lf 14527773581362) (lf 28105872017) (lf 28105872017)) (node (lf 33484296408) (lf 8174890991509540) (lf 33484296408) (lf 33484296408))) (node (node (lf 48053911) (lf 13769707917376) (lf 48053911) (lf 48053911)) (node (lf 10981929802813464) (lf 6767929488075820) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 42571) (lf 7329775102217224) (lf 42571) (lf 42571)) (node (lf 208149) (lf 15966568214576) (lf 208149) (lf 208149)))) (node (node (node (lf 18092549) (lf 203083) (lf 18092549) (lf 18092549)) (node (lf 10351222039006754) (lf 7472850127589392) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 25954181793) (lf 8740319682144328) (lf 25954181793) (lf 25954181793)) (node (lf 27576905) (lf 6274931663331340) (lf 27576905) (lf 27576905))) (node (node (lf 19667467) (lf 21915252752) (lf 19667467) (lf 19667467)) (node (lf 8199099941) (lf 13765120637980) (lf 8199099941) (lf 8199099941)) (node (lf 61710027) (lf 28366684210) (lf 61710027) (lf 61710027)) (node (lf 8813030826419378) (lf 15962810120212) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9575653213214728) (lf 14182426123294) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 13217941246096) (lf 8738252460682270) (lf 13217941246096) (lf 13217941246096)) (node (lf 6128138514200037396) (lf 14526166108222) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34291441343) (lf 7331428127767588) (lf 34291441343) (lf 34291441343))) (node (node (lf 14864921995400) (lf 17481641819208) (lf 14864921995400) (lf 14864921995400)) (node (lf 25684694683) (lf 8950047768608812) (lf 25684694683) (lf 25684694683)) (node (lf 65119) (lf 12250336224264) (lf 65119) (lf 65119)) (node (lf 217375) (lf 15966836652082) (lf 217375) (lf 217375)))) (node (node (node (lf 51726981) (lf 221525) (lf 51726981) (lf 51726981)) (node (lf 14103629349) (lf 17475181230104) (lf 14103629349) (lf 14103629349)) (node (lf 5840189336935760900) (lf 14522662278152) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 17073763356840) (lf 13075507345420) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 3896777221) (lf 17480957361168) (lf 3896777221) (lf 3896777221)) (node (lf 46488205) (lf 13766999693340) (lf 46488205) (lf 46488205)) (node (lf 54893197) (lf 14523743888422) (lf 54893197) (lf 54893197)) (node (lf 64342741) (lf 23664293936) (lf 64342741) (lf 64342741))) (node (node (lf 6203464102779016) (lf 13425307579436) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 64309909) (lf 8739901728136222) (lf 64309909) (lf 64309909)) (node (lf 6165082517612825622) (lf 9638996088840) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 203659) (lf 22295900198) (lf 203659) (lf 203659))) (node (node (lf 9998691925767180) (lf 10464695169040) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 21723960603676) (lf 7050093003833398) (lf 21723960603676) (lf 21723960603676)) (node (lf 58915) (lf 8599298724896776) (lf 58915) (lf 58915)) (node (lf 199979) (lf 16386402865212) (lf 199979) (lf 199979)))) (node (node (node (lf 6977933276680327) (lf 199017) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14107824649) (lf 7048714587756568) (lf 14107824649) (lf 14107824649)) (node (lf 8106588688450694) (lf 14523737072652) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 117453) (lf 11426507803662) (lf 117453) (lf 117453))) (node (node (lf 14041895736452) (lf 17064347627544) (lf 14041895736452) (lf 14041895736452)) (node (lf 50157199) (lf 14044563013660) (lf 50157199) (lf 50157199)) (node (lf 16383071587470) (lf 15971283161130) (lf 16383071587470) (lf 16383071587470)) (node (lf 64868023) (lf 11429459545124) (lf 64868023) (lf 64868023))) (node (node (lf 55913107) (lf 14182432414774) (lf 55913107) (lf 55913107)) (node (lf 13081309170838) (lf 6768203829113896) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765065) (lf 12116138418184) (lf 31765065) (lf 31765065)) (node (lf 197903) (lf 12254899627050) (lf 197903) (lf 197903))) (node (node (lf 13078081645710) (lf 6062589015505936) (lf 13078081645710) (lf 13078081645710)) (node (lf 25954186935) (lf 7050093540704314) (lf 25954186935) (lf 25954186935)) (node (lf 30724709) (lf 21511565324) (lf 30724709) (lf 30724709)) (lf 214327)))) (node (node (node (node (lf 83591) (lf 198981) (lf 83591) (lf 83591)) (node (lf 10276865685341188) (lf 6767925729979408) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8950050334534814) (lf 8950600208781376) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27037223) (lf 11426238319628) (lf 27037223) (lf 27037223))) (node (node (lf 27022135941) (lf 199555) (lf 27022135941) (lf 27022135941)) (node (lf 5372024290913567754) (lf 8739488605966360) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177645701663940) (lf 14523470733332) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 56881) (lf 13490531108884) (lf 56881) (lf 56881))) (node (node (lf 2285640201) (lf 33328787484) (lf 2285640201) (lf 2285640201)) (node (lf 17064465) (lf 7048440515153950) (lf 17064465) (lf 17064465)) (node (lf 54893201) (lf 28369779768) (lf 54893201) (lf 54893201)) (node (lf 128755) (lf 6697284791723044) (lf 128755) (lf 128755))) (node (node (lf 7656974857) (lf 14182024780864) (lf 7656974857) (lf 7656974857)) (node (lf 8471737907) (lf 7471616935095340) (lf 8471737907) (lf 8471737907)) (node (lf 6237280849675981850) (lf 11700580406280) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 217369) (lf 14317294483504) (lf 217369) (lf 217369)))) (node (node (node (lf 9710085) (lf 216397) (lf 9710085) (lf 9710085)) (node (lf 48059047) (lf 8950868644239376) (lf 48059047) (lf 48059047)) (node (lf 25953919136) (lf 8740320219015244) (lf 25953919136) (lf 25953919136)) (node (lf 16267907625) (lf 7330462833860620) (lf 16267907625) (lf 16267907625))) (node (node (lf 44898955) (lf 13423421184016) (lf 44898955) (lf 44898955)) (node (lf 6588484109) (lf 17475986537500) (lf 6588484109) (lf 6588484109)) (node (lf 10354461197) (lf 14522132745252) (lf 10354461197) (lf 10354461197)) (node (lf 13096848487663700) (lf 11704364717092) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 28089589385) (lf 17068644167710) (lf 28089589385) (lf 28089589385)) (node (lf 15450531347) (lf 8738527338591262) (lf 15450531347) (lf 15450531347)) (node (lf 16796599297220) (lf 15971289976900) (lf 16796599297220) (lf 16796599297220)) (node (lf 34290130110) (lf 8177090014781476) (lf 34290130110) (lf 34290130110))) (node (node (lf 8140307) (lf 17069861826636) (lf 8140307) (lf 8140307)) (node (lf 13081846043802) (lf 7473128763594796) (lf 13081846043802) (lf 13081846043802)) (node (lf 56729760) (lf 15961199505416) (lf 56729760) (lf 56729760)) (node (lf 199973) (lf 31165806648) (lf 199973) (lf 199973)))) (node (node (node (lf 18616839) (lf 221527) (lf 18616839) (lf 18616839)) (node (lf 7661178377) (lf 8947708622027800) (lf 7661178377) (lf 7661178377)) (node (lf 30791801541) (lf 28355622920) (lf 30791801541) (lf 30791801541)) (node (lf 122603) (lf 16374054811660) (lf 122603) (lf 122603))) (node (node (lf 10346576397) (lf 13422886408216) (lf 10346576397) (lf 10346576397)) (node (lf 50160299) (lf 17065547159580) (lf 50160299) (lf 50160299)) (node (lf 14919441935) (lf 14526159816742) (lf 14919441935) (lf 14919441935)) (node (lf 33354359) (lf 31180509240) (lf 33354359) (lf 33354359))) (node (node (lf 4938833749578622995) (lf 13426112888876) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32795871380) (lf 6415398032922664) (lf 32795871380) (lf 32795871380)) (node (lf 111255) (lf 8172413332232200) (lf 111255) (lf 111255)) (node (lf 209815) (lf 14315952306214) (lf 209815) (lf 209815))) (node (node (lf 10069198377858070) (lf 7188076613873680) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8740697655) (lf 8738942876680246) (lf 8740697655) (lf 8740697655)) (node (lf 124645) (lf 9776971914252) (lf 124645) (lf 124645)) (node (lf 208171) (lf 8177094309748804) (lf 208171) (lf 208171)))) (node (node (node (lf 9804452357) (lf 209257) (lf 9804452357) (lf 9804452357)) (node (lf 31317118629) (lf 8737564460603416) (lf 31317118629) (lf 31317118629)) (node (lf 14112034313) (lf 15971275296780) (lf 14112034313) (lf 14112034313)) (node (lf 122479) (lf 8174475721856014) (lf 122479) (lf 122479))) (node (node (lf 9501844199707654) (lf 26213891100) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 62750375) (lf 14595394670620) (lf 62750375) (lf 62750375)) (node (lf 10892384785) (lf 28366106672) (lf 10892384785) (lf 10892384785)) (node (lf 16271600185) (lf 6274522567693348) (lf 16271600185) (lf 16271600185))) (node (node (lf 14588969297028) (lf 17480967322678) (lf 14588969297028) (lf 14588969297028)) (node (lf 16930540702870) (lf 7472303592996904) (lf 16930540702870) (lf 16930540702870)) (node (lf 56994505) (lf 16376746007560) (lf 56994505) (lf 56994505)) (node (lf 211217) (lf 13491852310570) (lf 211217) (lf 211217))) (node (node (lf 50676383) (lf 6063276210278416) (lf 50676383) (lf 50676383)) (node (lf 50691767) (lf 8738943413551162) (lf 50691767) (lf 50691767)) (node (lf 30722597) (lf 16376747056140) (lf 30722597) (lf 30722597)) (lf 205113))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29987b64048eae4458e06361604f82d9b72813895202986b9813c4221eb9b626e3885a167a04e6d260e703a8ad9838cc4232a60df3108ca582ed04a446d102446604f1d2a0ba81387a9836c09e16c8951834c5fe6e74953109895182ddb8e82d859e83460d74508fcd834e0b630987ae6d8842611886ae1a98026017809e6b79b7a6dc9aba0e7885a83484261ce90f5834c4220ae87a640290123a78eae3f58f2235f82da1b287126e796c21fc96c582dcc261eb9b621099b4a107a0b611886ae1a9809e6b79b7a6dc9b8e6ae885a1d2a09d82ddb4a6e3a0d21d2a0b5834c5b26ae9b8e6d2841e1eb9b621ab9ade218a09d833d13e3e360cb3ab8f9543acfbe3afcbb23af90e9831ccc23318b5982ec7ae82e9b61830cf8e44f8fc982ee0ba16c9ab982ec16a15a8531823cf92355d1423eb47af355a08e355a0c282e87ad830c41e44460bb4449af71d09b8d1ebc5aa35584f610987ae009895330784611ebc95216a8d5613da0766e8a0ba6eb9b7a10987ae02784623049ba63829ade2998bfa020888a361911a3ac904a22b9af625e829a078607381c87a91ebdaba2549ade16a8d5613da0766e8a0ba6eb8a662fe9b7a6e388460e78c1e1eb90123ab91163618df63829ba682fcc4e32960bb35584f62549ade16a9b7a1098c26118809e1a99aba6dc9b8e0e782ba1cf86ca21186823f58e9e40287a615d911316e9b49355cd566e34d7f0ae8681355cd7e6e78d566eb91121cfa0b71a99b71444db2e35f9b9e4449b4a6de88461b4841a17185c26ea9aca30e80c211e8f963ab902282ace661f960a73ac8fe1444c5aa6de8d7e6e788466cb86d23559bae309841a2549ade10987428279aba0278462127850e1a99ba66dc8c360ae9111827c39e05a85761e9a07314ca04f8289009444c6823f68ea63e4846d35fdb8e3559bae3099b2e10689526b785aa6de842635f85be6d285766ae809e118850e1a99ba66dc8c360ae86ce1d286823f68ea63e4849e8198f2b1759ac935fe04e82aa0723559bae6cb85aa6de86a66dc86ce1d2972e2059749355db2e2549ade16a84263ca9b8e3559ba61438c1281d84626e8805e0278a668279ab935ae0a23b54d576de8e0a2fb89526b784c230d8d5632088f24448d864468eb241291163ab901235f9b7235c8d6a82960b322480ae30a88c9829c5aa3078cfa32f8d2e6ea4d6b2549ade25e8d6a6e8888a02088ad35ac5aa2549ade109a0a635a8e59444ca622999ba2403c89202b8c2a2334d5716a9b7a3828bee35f9b722549ade10990f23a9900e4448d8635e8a622998d566e8889202b8c2a82988d182ac5be6d260a76e386c626c9aba0e7a04e1eb87b61ce85761a79b4a01190f733285593cadb2e2549ade6de8f2a127850e6e98bee3828c368298a622999ba222480ae30a88ce23c8c8243d8eb23ffa04e1cc60a76cb8f2a1439ba630d9b7a382849e106a0aa82960af2c08a89829cbee4438d853cac9526b785aa6dea0766e88bfa299a0a66e98e0a82b8d853aeceba3ca60af1308c36106910e82ace9e3e3846d829c9526b785aa81d9ba229980821098c12118809e6ae9b8e827c39e82760a344f8fa9827db8e2fe888a6dea04e3818d86445911a3ab8eb2404904a1ed88ae15d897a6d2a09b3328cf935fc41a2549ade16a9b7a0ae8d5a1b3868a3f58e9e443a09a81d9ba22fe8a663818d7d826db7a1b3841a35689526b782ba1a28fda3a98f92127850e6e98c3611b495316a84260298c1e118850e1a886ae6e99b726eb8bee25460973e4a0934508fd9823c5ca6e7608b108801602c868a1b18499254cd5a10889526de60870a69af5254c49e13d850e6cb9ba61b38e0a35e910e3a78f8e3f58952820c0161a2607f16e9b2d3b9d0d23b9607b3b79047447904581dc42602b8c2a118607321b9af581bc6ce6de4cdf4478f81065ccde0658559437ceae4378bb181acafa2df606710780c211c60633bfa05f4538f61816cc427f960573108ca1814caae3da913242d54c71c8870e1c994c5542c7161ca9509813db8e2179b79812c0ba30d8471811d6d231e9775810c5221458c123285b833838e026e0603f80a8cf980ecb7639c8b4e2774cb332c963e31d969d80dd1064194cb331e8c725904caf32c8bb632b603312e84a26c7602f2c38b8180aca2225989e10e2ccd234a43870e183ee0e28059809c85a1cb495330d8475251c9522ad8945334ccd23338b59808cb1a0da601f451909d806c38a06660172d88a6e0e9a013428a00f44c8f51802c95a26260072c28a2a2de6003238896628789e17ffce4615187897fec8e227a5ff72388a2a2785ff33948e797fbca362de5feb0d487833d8914e3cc436f3dc90d645743670db8abe0d9477f1e08b561df43870c883860fb5fe73028ca17f8cce27f7ccee2f95fdb2dc83762c85fd73398cf22f95fd30e383e12c8c7ca7f34a932928a922c88a717f3c30e0ef5fcb05e81822d65fc7107874214d5ab77f1807601a9ab57f1dc220189b15) (ReplayFast.packedGroup 6 0x6e3a0fe44f8f7a830e0c210f88d26eb613f1aaa13d80ecab62aea039405d102405616338e8e59857c17214e608330ea081856c416129846d855c00e6c685ba16f9b2e6e784a6844615344f8f7a11160ff3e38faa83f5fc70039b1a15b84167f185326ea81721779ac9853cb9e11e614b3128941851e0a23de504f434904d850c00e6c685866e3613f2ff9bad84ee0ce3de61370039b1a10585da840853584cc1ee84ac9a22d645930039b1a16185926ae6127161856e6ae9b4a164c17e3328591846c0c211e60ff1d0853614c8b9e0048479164c59215660eb2228a6622a4ea705c8ea57f1ccba7f160d30e79af53a9c00e6c6857a105853a3a98cba1d0a0d26ea48d3305800e6c6805e021807e01d9ba26b79aba2248a7a23460c31058bfe1105af7059824207050f73e0911e40487a93a9c41615885313a7c4a66de4e2f6d884ca6de4b9b1a187af1b29b79003c00e2e684fe6e987ae3519b61387ce1e2ae8e2d0e5c3960e4805939bc41e1d0884a8274d8302c8059003d0f66cb9b4a107800e2e6849e6de8d8239b9b721b3846e3e48ea63eb8fda6e3874a8478ba614d4e6f2e6849e43d9b4a1079b2e1eb8d826de8e6e6e786d211b8f8e3a7900a6d888520039af68494e6f1a984262e687ae1488c128308c4232f8e5a2d38e3e39b8be634a889618189e1830dbaa1eb8d3e6d860831078f8e3ea847281bc01214e4edb4508ed9360cb9a1138b9a1149b8e6cb8c3a6ea8b9e43d9b4a107800e360853614e9af605ca0fe6e74eaf3a18731360c7ae6d89b7a2168d822e69b2e43d9b4a107849e3ea8fae3a78ea63fc8f921cc846a0048eae6dc86a63819bad360d0f66de8b9e6cb8c3a6ea86d26e79b4a107800e3608e9e3ea853a05ca0fd360c7ae6d89b7a2e69b2e6e3885a8309ade360800e1278fca402864283a823a0e781de6ae604f3a7900a1ea4d838208ba281b9b7200987ae6cb800e2e6849e6d89b7a1488c121a886a66b79b8e6eb885a8468faa3a78fca402910e190a0822e38c3a6eaa04e6b282423609ab983ac7ae6d8885a00387b5813d0f66d2800e1eb9b6205d86066ae9b9e0e7a04d820c7ae6d89b7a81b9b722e69b8e21690f6003849e8468faa3a7900a1a89ade8209b2e6d2a0666b2817683a611b820816243d9b2e6d2841e0038b9a127853214e9af62e78cba6e7a066843dbaa83fc6066b2608381b9b72058802643d87ae6d2841e0039b623e38f923a78ea6402910e3eb853a2e48ba630786a21a99b7a6b79b8e6eb885a83a8d8383f8d8181bc16243d9b4a107800e81b8f923a98fae14c874a6e3606f0588eae43da06d3abd0f66cb9b4a107800e2e6849e2e78ba214e8fae3ec8ea63ab9b7a3e48fde1b3a08211a606f6cb9b4a1078b9a127a06e11b610332e9ba9830c6a281b9b713a6ce9a00750f71eb9b626de90f62169b8d43de10e6e7a1028439b9e8469b7a109a12a1b39b721d990f66de841a0038b9a12787ae6d8817e0629aba6b28242190a0c23f5612b8439b9e846800e1eb9b6284a817e0629aba0ad9aca090942a1ff942584ac41a8439b9e6de8b9a12785ee6b28fd63e38e9e84a610f6de8b9a127a1323a78f8e84361333f2a12a0038b9a12787ae6d8817e0629aba6b2a12f090864184ad00a8468426332855a003873a849c7aa6e361230e48785847c41a1b38685846c44e2e64fd784480c26e78fd611c61173e3913e3f286413a8cea2007610b4479011841c41a11b84721b780c26e785ee6b2400f1578b9a1eb9b621099b8e16085666ae9b4a05f8cca156873a0039bae1ab86a66b79b7a6dc82ba841a10a6cb61071088b9a12786ce1a08fda3a98f92844846e6e78fd730e85f26ea400f1579b8e1eb9b621599b4a1609aba6de817e3328426156873a2e6849e0038e9e3e38fd68419b721d99b9e843e1128439b2d844c41a1b4846e11a8c3a0309baa17d9ac9843cb9a1eb9b62842c4fe17a9ba634d9ba9841c422356a1061a1400f1eb9b6221698c605f8cca8429ba22fe888a109809e156873a0038b9a1278ff240f81ee25e89a283d88ae6b78a621a88e466dc8b5a0b0876e0bf9b9e0ce86ca1cb400f2e6849e000800a00380826b786ae1a89bae6dc9b7a2fe8d5a1a38fd63f68e9e3a9910e3e48d7a3829ba613f9b2e1b38469842c09e26c81ed841c6ca1b39b9e840c5e26cb60ff2988a666e8a0fb22488d326c88d183dc88a2fe8a6622b60f32bf8a85267c99e2d64b9b1eb9b621098b9a1578c1e118809e6ae85826e360b744f8fd5813c84a1d087a53b0c3523accec23d14b9b6de9b8e82d9bae1eb9b62216a0da6ae8eb22e48b9a2fe9ba281d859e6d2816a14e8faa3a7900a83a9ade1a8a04d83adaba6e3839e1ed40e30388ad93accc1e8369aba1eb9b626e3885a82d9bae813a0ea254859e1a89b4a6b7841e05a839e01c87b640290124058e9e3ab8eb23ea91163b8853a0738ba625e8d822988a666e8a0ef22488d183ae0da6ae87ae6d89b8e216a0b66eb80ae0299ba26b7839e)) (q (ReplayFast.packedGroup 6 0x39b1a1058b9e1eb8bea2e38c026e88ea617085ba1658cca6b29b2e33e86de03089b211e9aba6e38f8e161873e213a04d3a9cb9e1eb85926e780e66dc800e6c69b4a1d58ea66b285ce6cb8f961b78fb24478f813e5c5926e780e66dc87564084f832e584163e04ea71649b9e0399b726d287563ea9baa0039b1a2e7841605c85423ec8fae44791426de8f964078e663a94fab2e787ae2e385926e780e66dc800e6c6841617185d21779b4a6cb9aca1d586de030817211ea08e1504b9f1649b9e0399b720039b1a1058b9e2349b2e1b78faa6ea85c61779b4a6b28756030847a3e491423eb90237f19b8d3eac0e66dc85926e78faa3f5c73e6e34fab0039b1a10588d26cb8b9e0399b721649b9e1b78cba6d285c26b280c211e8f924508fda2e98685234c5ba174a1026d247af1649b9e0399b7223487ae1649b9e0399b720039b1a1058faa6ea85c617485de6d29b2e6b2875603081721508fb24478f963a784693eacba21649b9e0399b720039b1a1058c3a6cb85ba1739b4a6b2875605c85423ec911e3e0cfde1a14ea71649b9e0399b721b2a1562159b4a1d587e5234c8d21649b9e0399b720039b1a1059b8e1cf8ea615b85866d29aba17085ba1719aca6cb9baa03086de11e8f8e3e5913e4478f7a408855e111a0866e9849e19b4ea70399b720039b1a1649b9e1cf84161128f7a44f8f8e3ea85365399b4a6cb85c21b7a11a6b24e2f11e801215045933a9800e6c68e2e1648ea70039b1a1058ea66cb85ca17885fe17e9b626d29baa6b285628578fb24478f828304ea76e38ea66d2800e6c6856e3a99b4a0039b1a830a1663de9aca44f86068209ba93a9c0e66dc800e6c685be17c9b626ea8c3a8418f8e44f8f7a43da0c1039c00e6c684166de80e66d884ca44498c63de913e3e38ea66cba06e6e7a0aa6d285ee3f59ac982ae06e6e78ea66cb91126318f7a44f9b7a0039b1a0399b62132a082859a10d81bcea66cb91126318f7a44f8faa3e39b7a0039b1a0399b6213284161b4a11211b846a6d28b9e81b4ea73a99b9e44498c63de913e3ea800e6c6841617885fe17ea16a6d251130399b620039b1a43dc57a6e34ea76de80e66d8885243d84323a99b4a1799aca44485a26ae51136de800e6c680e66d884ca44445a3332817e16885593a9c0e66d8800e6c685626318f7a44f8faa82a86026b28ea66e360ab6d88d3e6ea511315f824263186428358f7d43ddb7a0039b1a0399b621ce91126e788526e3857a43d98c581cc6d230ea159631db7a0039b1a0399b62132a0c1444c73a1d99b7a0039b1a6e380e66d89b4a158885a13291113cac1922d640e710c98c6039a1266e340e703985be6d28f2a0039b1a17285d66cba1666b258c73ca80e60039b1a1ce87666d29b8e15ba0c23de913e3eaa1353cac0e6164db7a0039b1a12985ca6cb41f33058e59039db8e16480e68509aba0039b1a631856e6d287761dea12a82180e68509aba3ca9b7a0039b1a105817e079805e0289ba230085ba8559b2e3e384a685441eb07a802607c40e716486920395ba7210a0a9539c5ba7f19b4903ae10a3e040e703986520398842164873a03a9b8e444d0f683040eb1ce8f2a6de84320039b1a12984da6cb9ba6313849a16e865a00880366d2a0723ec8faa447913e3e0900a210873a0039b1a1059b8e1e981de6ae80760e7844a84f9add039db9e3ca9b7a10c800e6c698c644494e66e388465cb96c61c486d21c584da53a9b2e5da9ba62c78c4e12685d203a80e66ea8ada3748e665db607f2c7836981cdb7a0039b1a10584a66cb85ce6b2817214c54e71a48591444c5926e78f2a6de91126cb86d21a49b7a215972d444c49e83f9b4a164873a0039b1a10585026e98bf61749baa32e85363ec911e3e08441164db9e3ca9b7a10c85921279b8e211a1268308f7a44f8f8e194974a1d0a071164d1126e78f2a6de84320039b1a1058592129a07e6cb9b4a1739aca05c9b8e211a1261d094e614c87123eb85d24509baa407a0a9164db9e3ca84321649b4a6e3a1261d096c1164c43283f85926e351136e784326e3a126444a1766d2a0fe81fdb7a0039b1a129a07d85dc4328499b7a2118f2a0039b1a10598c61d096c212984da6cb9ba631385ce6b2817214c85d23eb9baa450901e85d86c682a61775b084325ca849a1c5803a03a80e65d4869e2c78d673598ad9444c65210c9b8e8499b7a6e788463ca974a1d09b4a444849e83fe0c23de913e3e3a0fd444db7a3ca8432444a127003a1266c65113211800e6c696c65d284a61d091126cb61733018c4e1408ca585bc8561cb60ff8559b7981ce1566d24f2b3ca85966d24f2b6de800e6c6855e81c9b2e129a0fe8598f29820ccba82060736de800e6c69b8e157841617385ca6b29b9e05ca07185adbaa6b2a15f32ea15d830c00e6c684168306073211874281c6167030841685984722e38b9e110a14685761671058f8e3e4913e4508f7a3eb84422e4a15d83fc00e6c684a615784166e786d2) (ReplayFast.packedGroup 6 0x2bda1a23cc8f3e45391063d890660ef87ba53a8af631da1e22ae8e76879ce865db61e353a8b822de841227c8a4228c975a5d8810e877c8da24747178638715876c9f22dc9fee28a975e5d88d1207e895a860a1d6273505b4168efe247826a09b88d623681f606d976280a975d875d0863bf4717393976a31d8b12874976e2e0881e101972e1c5a13f393942a18e866e7cb8cae7fba13e5d761d33a197691bccb661bc61cf376a1cb3678e21871c4261ad61c33748e21853c8a22445fcf2dca1aa7f3976e1eea14d869c6b686986b93adc01e4348eb586fcdb65b061bb3018be586dc3060d261b3040835186bd43606d97855cdd42606d973586acb721f89fcd869c0a611861a30c1872a83c43578638355867ce9e3c043570d5a19942ad0d642a619b5978e925944f1340e8f110d5e18e0d561978418f05421d14e421618f3919b533678e590d5c3560e38e4e6d487221c197422069ac96d4c35686188226d483fa86361933108d296b2ce466b2618f863866e7f4ce4e18c9fd1863ce9250c5fd32758b0a7fb81ea71c81b63a497816d4dfd23d1cabe2e049d7393815a6d4810204294ed1ebc08a07743571eb976a2c392b64af838e3918d9e27543430d58a9a0d049d73888e1e2b18dd63738c062d68cc62f947af0e38e46393a18653a8af61ca88223a1976e39d8e7a1eb8aba2b58ac633f972e2de83ee2d6830a27c89d607d895683c97623d18b6a273903a425618b0fe9429861c3f25604a872948a85860c1b627f826585fcc7e2bb810a2368a06247617b2af8ad6388614f3748e7583cc34a0d482d20b5810e5d9975a2948db683c4a873668a853d3caea3d3613f07a81b671c4beb3678be95b5c83239d56c3294a13d393ce4e85396d65af96c185dcb6606da00f3cea00e0e9616b35c8e59859c2fa0bb8059857c32e856c38e0fb615731c891d854cad22b386f51bcc1b60e946ef1bb8ad61bc60d72d882d60c18fe16dccdea6c64faf3eba0d619056d32948db62a156cf80791295afce3a37a880639d5007451900558bca4a2288a693fad14e3fa55832c48b81530cd1a4ff50b345390b22ab53ff3778de62f9509319c86e13dcd1064244e4f5af958239396c20ff962e10393fe10294c23dc96d21c68af60c383762dca14e5b58e3a5b3834a3cc914e3d89fce0ee87ba07e9b7239e614f3dc8e865b4614304183515b3c2d65b396c736d8e595b0d6c63dc8e925b44e4f56096be3dc96d2393962e2dc83760c38b822b78b122be94c25b3871a0b58b620d28fe23cc8d724538f627f3a0fe1f596c13d3c2d60d24e4f5608f725b48b822ae8abe2b78b122be94c25b38b620b58f4e3938e865b54f4f5af94c20c28f725b4871a0d28f364518f4e5b1a06e5b0a1423a296d5850c82a7f4613f0bd8a85843cc4e32a5ba738f8e595b2cdda3884f736e996d62dba02e367a10e2c38e2237696be56083fe58b83761f89fce3dc90d64578dd636e8e1e2dea0fe5b08e3639a8d125b28a2a6e761372a98345849c1060d1611b1fd9fd12faca522fa4f7740e8f75844ca3e2df610f5b19ba63a396d5842cb563964fef44c8fed841d1323ce61033758dce2f960ff3918e59830caae3cc914e42c51174479115393c8120f88b5639d4e4b3938e4a2f960af2968e4a35b5ba73748d9e38e9ba639c60ab294a0ad825ca522a160872948a7d820ccbe2e6606f0de879a0ea604f0ea9fc73a78f35318c3760c18c620ef5baf1e083496eac306428415f0ca88ea2b6415b05680220575ba73888e1e2c59ba33109b9f3018ca96decd1a3488be56dccd265b24f970b58a4a3e55b2f3749b1b38e8e756b2c6921e14fe32ba8a4a3f858c74539149539c23e0e95113206832e7f447031258701207c81e1eb50f7238894d428cb721f083820ef48831968881427c92240dd09e408d146417501f44c90a13f8ca720d28fdb42791463cd4fd71fe8e753ead09e4518f653e5ca7242891323d483a93e3cc4239c4f8307e82693d0cd8a3658be53abd0362c88ea74358f713a7d1463d34e2f0dd9fda318c3aa317cf624538f490c5c3167f44beb2c08a8525cc9727fd48d30468f8e44f8ec51f9cc623178ad91ebce52039cdea39d400f1eb9b620039b1a43d80e5164d0d63d040e723487ae6d885926e780e66dc800e6c69b7a1b284ca214a0c23de8f7e44f91424068ff63ab87e52e7cc063294b9b3018cf9234c5926e780e63f59b711ebc5926e780e66dc800e6c684161eb9bae2ff8d5a23487566d285c216e85c66b29b2e6ea80c21b78c3a11e8f8e3e4913e4508f7a3f6868a0028e9e11148d30399b721eb9bae356800e6c685926e784162e79b4a2fa9b2e17388d26b281721508fb24478fde2e64beb2e79b4a0399b721eb9bae356800e6c685926e784161b786863f891023e68fb62fa9aca1779baa32e8c3a38b4beb05c80c285385412e7c0e66dc87ae6eb8d5a0039b1a1649b9e10585c216e85c66b29b2e6ea86de0308c3a1a1a09611e47af1649b9e0399b72))) (q (q (ReplayFast.packedGroup 6 0x42690ae8178f5e0fe96520dd83062ecc3ba0e981f60678bb11b5c89e22886d65d6510328f8d0d372c99a2d64d0f2c38b79341cd122714bb319582b51b5cc9e251437f3438d123418bb237290be1b58eb60df9ba1275c9d656a50ff02380962a050e70358ad922fc8be82143270c98059438cb6a86650db345a03d435ca0685f4c632dc8c613e5cb623e550d310aa089433c41e82750cb292a015431c7225424d7f12da031108c42235f4a77131a0490f0cb720f0446b10684691a2c4221a2468710886851a3c4221a34683108868111cc41a11c447b106847911bc41a11b453b107853914cc41e14c453f107853d14dc41e14d45431078541229c88a22948ab22288a922bc88a22b44432928a75105c416110444b1058449272cb6a2724a732928a7129aca4a29a43cb2dc83c90eecb720ee43c72dc83c539acb6e39a49d32da89d1271cb6a27149cf2da89cd111c416111443f105843d3c3d0d63c34f5b4358f59237d11e237401f447801d3c8d11e3c84ecb4478ec93fed11e3fe50bb45090b93a8d1423a8504345090413c7d1423c74f7f4508f7d41fd10641f4f0b4418f093e9d1063e94eab44c8ea9430d13244b505745190550afd1460af5077451907541bd14e41b502740990fd414d0264144efb4348ef93b3d0d23b34dcb4408dc93ffd1023ff4f274408f253a6d13e3a6501b44f90193bbd13e3bb4dcb4488dc92ecd0e22ec50bf4398bb142ed0da2ec4b3f4338b3d42dd0ca2cf506f4308b3d415d0c62cf4aaf42e8aad3c5d0be2ab4eab42d8aad258d06e25848df41588dd0afcf160af401f3aa801d885cc3611dc41a11d62070c383bf2dc83bd2c8cb722c860f7020a0f5230c89223048cf22488cd35bca5a35b42cf29782cd118c426118449b10a84992a3ca522a34a832948a812a2ca522a249772268975231c89223148cb22488c923bc89623b455b10b85591a7c4321a75b532c29b51857c81a85760af377a0ad168c42e168419710b81957fbcb0a7fb62030568cae6d961e3089a029876c02608d61a32398ad9866c3ba2ce89c928bc8e228b894d862c2a605660f30c286e53e3cde63e3606f38e80e5811d0063d95fd31c4830a3f85b5328d8b7d5b3d05e3cd83462a983062479652286a189419cd72387502340890753d8ce528814f3b40d89113abd6ce384463781383410c5c3f20c543573ab8e3a6d48f622758356393a2023ce86364198e922c28afa83c50673a494fd18dc9d639386363d88e9253f8b822de90661048a420a982aa32b9776811810e6d950670fe866e4195ba32dc83060ef506739389d63d8a2020fe9fd250c505b2d882d681b4f632c48eae8748eae38e89d63938f621c890653d8c9d66e8879a3ab8e3a39386362e083f286687c221a902a4538f627f68e924165ba30d589d63cece925d44eaf275a2262c38e4e2758eae889a1e22758eae3938356889a22e1e68e8e54086363cea1da21a4f3b2e0902a40c914e44c8f623cea1ce5d19fda59883fa50d81026e8a2160d04eaf2c489d6393a22a3ab87063a3a1a13abc9d60d5a22a88b879a0de8e4e88c863686196622dc87c2873886a3ab974588cce8e275622f3a3975588ac9d6889ce8e3a4979d888ce4238f8be5885c2d2885506344c906129bca4a0b5a06e8048a6d887c10e1c79ba1885ca865e661e31c1871e87394e1876c7be868e1ce5d1503b87a88693d7d03a3d760f35dd97960439ba32d882d60d09fc681b50671c1905b5b597413f7d11e3f749d739389d641694ea2c38b7a27c90667fb8a4228a975e50a97622d981b6256810218e826e3c0914b451907626450672758b0e4198e3a3748e723679ba23865067393975a41689d62c38b7a0d5974a5db90662d88b665d9975e29fca5236689a629f506780b8b0e8688e362db8c7a53a810e2bc8b7a27c837a1f68712371830a83c8f323ce8f3e453913244190c24528f064198e6a878891e2488d3e34483fa2a7976250a8b3e288826e25f975d416d05a275a1d33749b5b2c7a1c9416c9d62c78356393976e80b8b7a8618406594942a19b863a876975a0428c7a873974a5dba18659487de80b840650a8b1e2de89f20de883e5cb9b5a86a835e3d88a8645397662b89059868e1ce5cb613f3678e1d275ce4e5daa21653a872a31da1d25db8e3a8689652887942a19ba13e18e8b0a275621f0fe8b822aea21b20e8e75885e186594976a3938c762c48b822de840627c942a18ea21a5d881fa85f975a7fb975e2d9a1823c0914641da21585fc10a85f621b393942a18e866e28a8a2232b975e07a81b672056d737a96d5885c1b62568991884c8a224861bf5d988372c1a1bd039c836039620f2928a6d882c1b60eb62072098e75880c7221c794fd87fcb6287ec2d63f84357863835587dc10a09b61eb3a7902d0d5c3563918e8e87a92d64b4979e3968db287cc82639da1ef5309ff187ace920d5617f85f826a1c5d06244c8f050d5c3563918e4e1c5a1a28639769868d4ea0c183762dc83b6) (ReplayFast.packedGroup 6 0x1f583828814f432ce83b929fcd223468f4106accbe33e40fb06a80fa50a8a7e2868a165d69b525d74a7f06aa22a06aa02e5daa24a53a80fa50a95aa5d982d6897975a0418c72427975e2e18a225d888da247905e41aa01e3ac8a7d897c1aa40d625b3a783a5895cace27b625306d8de15b5ce3a5b5624f0c2871a3d3624b06a94ea2bda02e5da509f2288b5e427a20d891c7de6e861e702888c984dd0fe149608b0c181fa0d196cf8418919542c8da07e950a246514f4538a71542d0622475147248891e299a13540dcb0a2e049d7025814d06ad03627c80fa50a94ea2dd81aa5d789d65da8af6451976629495aa2d981b6542a08a3d58e9e41fa1e65d88a2a5d6810631c96cd879e00a227a015451d4ea275976a2bd81aa5d780fa50a8b5e4518ac656a81b60b5a08a3d4901e29c8d72275976a858a1e588cc992886d07e3d5514745189d65daa1e6419ce3a88649d706a90362dd89d641997662fa8d9a82180aa44bce1e3278c96232506703e942a06a975e56a81b62d990362dd94ea0b5912e38a8ac64198f52822c3a60dc837a88c8e465d2506753a8aea407906629c512f56a94ea0b58aea03e942a06a975e06d903627c89d631a8c9e5d681062288de25b341ab40d8b7627c80fa50a94ea28d8a225d697620418af223681aa5da8c72247905e41aa01e3ac95aa29f97662eccdb68224a7f0b58b6228bd12e0d041ab40d8b7606a8a7e5d941ab53a95aa06a903628d975a28897622368b6a2bc80fa50a81062928a2e36e8dda5cb830a2ec4a2f56a8b6253a81aa40d8a365d680fa50a81062dd8a2d438c1fa438624320aa23f3948e7528bcaf23888e2a35c8c6a28b8a7188ece7639c87ba33f83c6273a2373dc8f6d88cce5a2d68c163318cf94afc9ae07952b731a891d451c0fa104503753a8d0e5da80fa56a84123a1913e5db976638e8b620b580e65cb830a37fc71a85a8fe1378cb663a790760e98b3a2624cd302681dd1a5cde21a58d6d2abcaae80d891d2ece0c20d14a2f80796cd276c08a26d4977248897340d8a69246cf6a42390e1122d3fe39c433302281e600d814d086ccd22768975084c30a1c6835104cc09623140fb03e89f22e181325d795aa2d994ea0fe96520c180fa27c89d64ad92be28389fa5d697622c281422388a2e327976a2bd821237f97665428bb20d2871a5cb8db6825a1660cc848a08680ed0c9c3320c94213084897104cc0fa27c8b8653a83fa594830603e89f2275a2325d889667fb975a2bc8d0e5da8c7245180f209e828e04ca02a26d8ab62358c1a227891a233906a5428eb20d1514703e89f2343976a37f914588cc0fa2809fee5d64dff53a8af60fe96520c195aa03e89f22758b6237f82d62ec834588bc3060dd83b985fc3a6812cc5e0ee41ab0b581aa5d950b7228a20e2618f3b41f90a503ec0fa8128a3e5d78a425d68a325d894ea2bca17e5da8c7242d88da56a8b6688b88a23cea20d42dc2d242d95a988bd76688acafa2e0619b2449022261617f03ea02d855c8da85543230c88059827c83a6cb608b269a08574fc8a274f604b03e8b8580fe01e3aa88fa883603331a8e257f3cc2223251038888e59245cb3a272474740d891503ec74656a94ea03e976a2bd89d67f3871a5cb83fa28f8a4228c8b76594975e5d697620dd8c7223691026e88f6a418891222788a25d9a01736da0851d4c75241b5fcf1d195aa53a80fa5da8af60fe8a3e2908a322dd96525d7975a5d883760c1895a23680fe5d9950a0d28f3281790860ef89c61ee8cfe344976e5b4ce3a39e550b0b496d103fcb660b58f4e22880fd42fceb642f474756a94ea03e976a2bd89d654283fa59483760c187461c6972e4409ba23daa1060d182d242dc2d65d98ee32be96d11d1d5aa54280fa5da91460fe96520dd94ea0c18af60d48f3281783be0ee8f368078e9e8418b7208e89d62928b620b5a20e18d8bb20e9889e01e828e05081665d688a25d781ca26d8ee2255901642d87461ea550b56a80fa5da83fa594914637fd4ea0c183762dc80f22bd89d62928b620b58bb23d3871a5cb92ba5d691026e88f663dda01e8838a7223e8dfe3c551031ee91026dc976d4aecb0a2de51031ee87de44097492ecc3763cc8f368178e9e2ec52b330388c9453cfda0d1514744f9765450c47e1bf513f2be8b7944ccc72248512f3818a71448ce3a39c511f25689c5357c6a213f86f903ec9d603e8d5e03e8b022de510311f86921bb4d5f28f8a4231bcd9a2c08e1e821a096325837d2a1dfce86a8e3a5db46d7821a0960be88c90dfc0aa23241ab2c082d22a140fb56a94ea5d98aea2d882d603e8d0e440975e0fe8a42594975a0c188a20d180ff3f6a20d03ed5aa53a97660b58b622ba8a4a37d92ba4ac80f2440975e1b583fa2908a32594975a5d88b720dd830603e80fe22888da25690ca88381aa42690a642ba05e421906e42ca0363ac89c635789123d38c6e0df51072c58c9e2528ace38946d756a94ea0b58b622ba89d61b5a20e)) (q (ReplayFast.packedGroup 6 0xff965a4b292ce34086765e5974e084878253a46e70dd8b0a7fb8b7a5df8a2a2d981b6452978919dce3a1fe976a83f40c7009814d02fc0fa0ff840e44d80be1b98e86031888e53f40c7031888e59740c72ba82d62d88306237816e35ca0fe19d97523fa8a865dd80c63da48df50c888f2c3a1cd1b9c0be5af8b6229283fe103950250d96620b58aea05b8b720dd83062588d725e78e5a38c8e0637e8f4e3cc8f36817906e42c8e9e0ee88d627083a607d979280aa1ad19dcb0e5b2416f0c183762ba82d62d8914e29c909a42ba05e3d794e60ee40c7841a12502fcb6229283fe10380be53893b652c830e2dc816e5408dc68a78f663da90760318e8653b94fe2868ae23438eaa23694f628894f206d88a226541a32b890b505bc3fe02f94b20dd94e20c3840e4ed91c64708b6234094fe2b98dc203194ee2868e3a47191c22928e5a35c8d9236c816e4268a6a22894f27f88de62039b1905bcb720c3a05e42190b288183ba43888d61ee81f653d90da39e40c70dd8b0a7fb8b7a53c8a2a06d914a53d40bf2d883fe10382d62ba86763a180be59293ee597830a2c380c64539fd20418e4e0689655031e18e593925249292564938aea35c80c61c48e223878e4e3758c9644040bf2ba82d62d883760c180be5098d965d097322c38106237a00e0d140bf0c183762db8aea0b58b622928dc61f8a1aa3d98f6a3a98f763a7a01e8418eaa45783a629ca20e0d1888e35ca03e02f8e5a38c8b3e39a816e25f86e519dc2d62d883fe19d924e495964a598830a38e8d0237f965d19dcaea0b58b6210383063428df619d8fe25d18d9638e9732041a16a4534fe30c182d62d8871a8938fe23cc8d72817a0fe53aa1625d546770b58b6219d94363f890bf38ea169365c3060dd8b0a2de88de28a83a63659739342c3062ba82d62d88d0a25897423fa9776041914e0d18d723cca0fe81794ea5d44feb0dd8b0a7fb8b7a5e08a2a06da17e5e34d9707ea049258c3060dd8aea0b58b621038b0e3438d96258a1ae5e183a643288a23d2977a8178a2a50a83b9365db2e85887ba35c83be3ea8a71342c40e45e917e50c9436340cb0e36548df5cd9fee2de973227c8a2204188de5ce49637fb8b7a5de89f228881065e488df236a0891b9cd123428d02237896119ec09e0774677509871a50c41af1ff8875068cc9e84f40c71f68e360de8dc62db830a0b58b62292834a3cc8f363fa98c642c8e9e80786e21b98e6a0e9a20e19d867a0318c3e34081ae0688bfa42f62af19a88758aae23627462a784183458a8c0f2119852186cc72a86c6213025a0ed56ec89a2d648f723d8e1156cc10a09a55af1fc887544dc0fa10383fe4f5956652595ba2baa21256f95b256b810631c91368a895a144dc71a37082123cc8592817913653a8e1256995b735ca0fd56ce21256f83fe559840e4f58b0a7fb8b7a27c8a2a56d81fa56c62a35afa23956cd5b288ece8657055b356c895a0c1920e4828e3a88e8e5a36c93fe32f880e39e62130ff9566483920a10393d62c38d96570a21287395a1884cd0e27c8aea37187e286395a62a18e363da8ea6418915e39a8d2e34495b628a8a2256b95b2041a211365ce3a3748e728708e2a3658d8a310974989bce5a3258c8a8886247174887586fcad60fb44931248059302cc423028be56b2c38e6b2576f11f85195dacc165d8db1a530d4c239e575f8178a855d6cc165d2ccbe2f9572f1948875594c5ba1df4f4307e8f4227355ab3278e2950ac1fa5e44d1f07e83b9201c8063928e752a1c38289140fb03e8b122e080fa101942a56a8a865d781b60fc96522c48a165d8975a5cb976a3a18aee31c976e5d2a1bd345cd1e3458be55d9cc1a232574b38e8b660dd88a243282d25d28f6641789122488aa603c83be0da87ba2b58e755d2e01e85a8a695cbd7622a195aa0d58c6e5d8975a2a180fa10195aa0d5942a5d781b607a83f25948b125d988a284fa18e367a1ce325974a870972e23087d620f9cc55d8c0fa2c48b7a2a1840656a835650a975e28581b62d983f2594837628a81465d8895a07e914a0c08aa680889ca0b4908b8969089452ca1625681fa450c3ba4528f652a1c0fa56a83f259483762dc840650a8b127fb8b7a5d689f2288976223681fa2a1976a2bb8e865db8e3a8a48dba37aa2a25cb4a8703e95aa0d583f2594840650a8b122de8a225d881fa7fb975a23689f20dda26e27490963dd8a860f083ba5cb87ba0c08dda45062a30c3891a0ee8eaa3db8b2e3dc89c98a4ce7239d8cfe1eea292274629f0dda1a98a6c3760ef48ef23b8ad985fc1fa85f629729a8f3a26562934258f760f0628f3d2a05e421a24b89283b9876c022876603f2928b720c3a1aa3d9a03e3da628b05d81dd8a1ce523a0628323889dd89fc95a41b627b02888c589dc1fa0f0511f236911d89ccc1a233422f0fb822b08a822e01650e323690e189bccfe344976e89ace3a899cdd239c62633258be530acc2a83b625f051a021892caa627254eb) (ReplayFast.packedGroup 6 0x1df8426001800a19786de7909f6e7dc9ef215b87424aa465f10b842600b804a19785b633d81e11b7c42e109802e01284320019b2e1b781e6704917a4b492c648281b65d346df10b842610c80066cb86de70492d231c9fee4b046df00b804a077400b10b842600b804a10c8006002855e0779c11002c00679c8d460019e7210b84321df84264a286de7869e3a002864a4aa528b10b84321df80064a28e4e4a79e8a1929f214a7db2e4a784320018e0e7d95e8b10b84321d0864a7b346df79c842a10c84ae1b75e7310b84321df842610a9e427aa9f6e7dc9ef215b87424aa928a128864a7c95e4b31d95916c8cc7256457575d584d212e84ea6c057575d584de12b9b215d5d7566c25e3f78d85867225dff77f9f0679885627d05dff77f856615e9e1177fde2e15b9ee1717dc5e7989cba15f9f41717dc5e720857a70a5c5f161858278b5c4b5df8b91704dc127179eee1619c49717c56e15c9c91704ddfe78e8576704573b5ce9e5e15c9cb55dfce3a07c573b15d856e70954e77c09c5e1619e0d530c6c24a3c2c61a74d1b299971d2e4db1a38e94c11b7c4da7a8400b78f874277f40076c68de638e8e7a5af9eea32f8d1a5cb8b9200185ea12686de008803633b85d207b90e1001ce3a39e977e6cb8e3a39e9b1a379972e2e79eea32f8b920028d1a00186721df94e64a38c764c7932207c93fd4a3db1a7ba8e3a39e8cbe5cb8b9200286724a3928a7f793fd539dec277d856e7a3400b38e8e7a0019eea6c6873a5399e6e8918009539c67236c8c1e1ad52e300980460bf52af008803a0bf4d1b38e8e7a00188761718d1a19c8e3a39e9eea32f8876171877e6c68de637792ae07c8cf9346c5d2002c00a7a2873e7a146df379849a3469fb9001db1a3799b2e00183b35cb8b9d001ce3a39e8cbe00186de7ba86726c68de63779b2e5af92e221da00e1718cfa1df83b21d5873e7259ef638392f24bd94e54b8ce3a39e8cbe00186de7ba86726c68de637796be2e488761ad85c636c877e33e83b21d5873e5ce9e050ecd2e24b994e5001c876792800638e8e7a32f9eea6c68de66cb85c679c83b21949ed579ccc063079e71001ce3a39e884221d85c67e38c063078c1a0019f117e3db1a38e8e7a32f86721df9eea3798dde6cb8cfa4ab9c961948b9d4abd2aa4ab94e57b5cb9e1189e737c49e7215b9f8d79bc42e3359ed61565e4b79b8e3a39e9eea21d8cbe6c686522e48e4e13084ae7925e6f38e8e7a7ba887632f85c66c6973a194865a2e49e5678285767078d4279b89ae07a600f1159fdf36c86b55cec43638e8e7a32f86726c68aba1ac86b636c8db60ec973a6ec82fd7eec03e01093fd2e4cc1e0ec8461254c09225440070019e71002c74a1d59eb5001df8e7ee8c021d287aa00290124028cde828844a001853d002cba62e4874a1ea90123378fde112800a1a35eeb19288757b5c04e4ff5dfb3839c99737ce0e7bd5c9772587561cf9f05725df8e1d29f11711c1b609b5c0f1998875702c55e21f90e20fd9fca0e6a1316f8ca222de5bb31028b816ebdbe615b9be1631de5e72d857e7cf544306f81b2510578b38e8e7a1df977f1718875258c9623d9577317d83ed5dacdae306a0855d5c4c677a574f7238e0e725573f84a81de4b283995cec05201593fd0ecc02e00c93fd0e8c3a22ca83b15cdc42a109851d5ccc0a602b8a812cbcf6e3dc8f6a2dc81fa2368eaa2cb89c95b2cf6606d8b6689656632bd8349596cb520fb56572bf894d593cbca32854f7301851d083c20e08580593f5ce523f543e70e383e553ccabe2b489493bcc8a64108ef153bc7f60f954e732f9fdd538cece43e54b3151877d50bce461e14d0b2d38e790cac30a34243230ca8321341ca0e25688da34150b7283895a42d51030b58aea0dd910150aca322e154272b98aee54e53ef3a194ad4edc30a0c195694b3cdc236f95d94b2c80a08783e92e2cb0a2908b892abcb6a2368aad3abcae63ab8a71495cb620c2a1f9494c3766e8524f28f8b85492caf604182112f5cbd633e515f8aa83c944dcb5e228a295440c30e6eba2053fac8da3fa50e343891264409ed61619c45449c56215f857a714510315b857271d50e34369e22703857677e50db4369c0a1609e05436c56a1599c1923fdf4a72285767ba4443292844242690ae80790b23ac912a0d388fe3844a930c19bae6e848fb3a1951123dce8655744432928a9211088fa0d38f323ac90b244e88f523ec8fa24290b24498e113fac1068224fe30c3830a52e492724d89262b64c4b3128c462b64ea70c19bad1edcb5e2648f3a29c40eb10580ea1ed4dff36f8dc25124dfb0c28349365c8a28834d0b0c1966d2cfcd563f349c36ec9ac20949cdd25fe21224f49633a783ad237c3062a18f6a381a1063d346e7813834519dc72a040834102fd13603e80be53e86765cf96be5e68e86223979519dc3fe5968306103942e4b292ce1b997722bc810619d979a8a78e863da979684183521c48d9e393a26e3874677)))) (q (q (q (ReplayFast.packedGroup 6 0x4a8636731d8c725bc61a32288a697e3cf1242b4a6b2b98b5e29a459b37ba1a1079c59a079497f36c9f8d238c8e228a8b0a8d9897d8dfe0ca3b7614f283a14d8dcca1606ea3728d8600b27fa0098decafa82563772c288e228a89418dcc2663c490818dbce461e29ffe1558cf98dacefe09a509f041909d43dc2d28bd4d8f8888d8d25fca2a2388b0a25f90f58d9cc1a301893d8d8ca1606e89918c5e06209956531919651792c6467924a9f2dc895a07e89fe8c583ba2a790563d9635f3018ca1234ca7602e88d1792c47e792635b36c8d926de63573ad8f9d363ce5a3639fd58d4c10e0d4634f10a842e35f9dfe3934bc72f18bd2328634b2f08bce32863473128ca14f1d4d604293c530ac0ae30a48c723188c282c809630385258d0cc1a230633f2ee8bca329633b30585958cdc93a32b54c311386c143fd4c21ad4bdf2f18bde33e4bd724b90fe2324bbf2ef8bd58ccccca1564997109842e16d498f2638b2626552b324a92b18cbd72218e9489896caba2af86f523ac8ea04b894950ee25a1f787e250e632b03281498c9d55e22895418c8cc26169a17d8c7c6ea1a7576f0c18d1d079c17e07946131fe9ff1124c6161248611594c44e5db47ef51581fa60746ef1fb869221d96521bb631b10986b11f3c7ca1f097a91f1c7ce1f1968143dcb0a28a90f58c5c95a07e83ba88d89c98c4e19609b630f3708dbe5f05e4b11385152b6c8962958ad96c8de4a31f9b218c2cb9e301a03d8c1c5d21728e810b3c69a0b35c8b7228a666f342cf0c482cd884c8ea8845f9310c842a1be5d5f7ce9f4a2999d5d758dd627e28a667e447c71f087c58c0ca4a2d790558bfd23648e805925cc972244509f2838c724274d631b086b2358869d0f9c8220f962fb2e08aba4194f473d183e98b8ce3a39d97622ae9769882c32e20b83e986ccab62df49eb0898d2627a43df28c8b7e2ad8abe2788b520f74d972d78d95534cc7631c94d11f1c7be1f196714a8cb6688251272bda1b1427cae242750db2bda2e1165ccca1654c2315a92a1293d12643642132bd82110afca4e0af4a7b3088a79509cc422e7465f05f865d4b2caf650943f70fd92c96b2cb0e870481b2069ac98bdcafa2a05bb32c49bb1086ce465b1418f2d6818e08662e3370871a3845b330e3a2e55d5cafa821414322488962f38bc22c28a4224f89420508ca55cec50a1184d7f5d5a2e235f9df61339b31539d73a53962f319281ad199c666221575f5d790991dbc76e2d662ef28490d58bace0e78462cf37aa2cd8b9ce462d662771f7a2758b8d7566d99e2e12a9e9d8b7cb1e87362db143a1a586bc50e86b62d70de8f958b4cb1e2958896376a2cf0c78ad9204c81200162cb22491bd165c59633e62c72c7a1c18b0c7fe1a762bf1438e1d8aec80e00162b74ce88a24d262b311386b542dcb662bc82d642d4a7b29e88cd898cc8a8984f972ba8f95333cc423338be5592d74659287de5ca62af0a9815183ec0a2306a0f98a5c9a682c626f1e795f9896d4561f59449891c50e1184a771068a75884c48203b613b84e8445881c0d205261fb00b81ed86bcc1285fc09e118616b1458e4d84cc3826e860d33048512822c0921185f231419f21812cf8a3b3811180fcbca33e600f01ca0d17f7c93a0545fbb17888757e3cd922f95f731c491017d9cc4e1265f2703480ca183449315284917c8cc4e03484997c4d0628775eab01c839e7aa5ef308f80b60445eef0db8e697b5c6a63965ecf1b395851d4e13a786474f1d387511f3c7d21f387c65995eab3b981c17a8c0ba7025e8f1d586ca1a15e8b1b4846d79cc0ba11d5e6f32e8539790c23a0785e1b0309c09712c0d20165c0f0308471702cc3a11c578b32e8b3d5d3c0c230d84715cfd0263e852c703282352cfcb3e19052c301d843d4aac07a229a07a0714b3f2cf85393b4d0523b452a305a85394a7cb12101a1114a6d3764dc80594a2c23285751bf2c08d9a821518324c8c0e02588cd44dca7280486f1435cae244d46df356a11d1afccca307859e33e465f166809e07b400b1a786bd001c0060029c4a2f68bc221d864a33e43b30ec9e4e77d84be6c743b30ec84a61359b310ecdb7e12a9eb1001ce3a0029c4a2269b1a2b18b5a2f08e7a33d800679b87765e2400733d800a71280322f080065cb8461001ccf60029c4a00c804e001887a077829a21d400738e800a712889a6c68ac62d683723968d7222480560018dde2ae9b2e5af89b60ec9c12438869e187887a5b1838e0aa9fee2889bb2194865e43591be460920647f923245c86de48951bf4a6927646793661b79389460caf62d882d629c90ae3ac8f5e89383a606c9181435d1be46e91e2476916a1b7c1fa435465f4bd91f24e692423f892a21c4a1fd0ecdb1a38e8aba210887a5b19bb202f400b0029c0e0eca2ae6cb92d20019b1a3798b9e3938c7679c43b310b84321df8bde109805200b804a2f180066c68ac62b58e3a7048cfa702829a5cf400b6c68de66cb83b210b8432) (ReplayFast.packedGroup 6 0x2bfcdb62bf512f383a4a92bfe4a21578afe44b947b51e81b206e960d44bcb028af8a8a81d80ae44b62bf30780a68af84612bfe4a22bf855e0298c1e118850e92aa4ae3829daa15d9dd192bdda615d9dc992add9a15d9db9928e49e92aa4a151ed47a06f93e192adbe6160a4a715a9d9d6f9dbf21599be5928e49e7649bea15d9dad927c55e07a4f273c982e5926d3ae06e94a1870c1fa0dd81b218a82662c9cefe3c0a2123a78b25446c3fa44655ab2c58dda56a511b087a209440c7ca1c29101412cb620b587c21e68c613a6cdd2870a26a3628e2a32fa2612ebc8da28189d10afc88a2fe88a640f904a4468d7a2eb8d5a0af8e99925d9fe67e86ce66a431720883151a5ce3e1a5620f0b5a20d924cd9e6b2648f103a02d922cb628f4609736aa09682182fa4ac4b3b2ce87b5895cdb65d54d0b342a25537ac2d62ba8de9921c2d23b8611b0ffa11a2afa479920ca2226d647f2d882d60e943e320283e191ec3fe2e052b34ac8e1d802cb6606da00991dc40680b645b101a3818a3c62287d4b0736a8b05875cd9a9165f17209a1ed74cc37606d89fe8a343e708783e5607cbf26075d2b0e38e5220a8789272c95a87589c96b3dd3274a890a6b35b4b7c5890a6d25ab701b9ab591cd0e216d80f93cac1963328f2a156646f36d913e5d58e5a30689a63908cf935bc67235b646b1f287c25e9646710c842e1e464631d29a350f2cdc20c387d62bb81fa0e08b2e0f2645f18e94596bbdbea08f9aed81ee07a073603310a842e183514f2368b6a2bc8a4a0b58b62453834635c8f323cf90b280d8dba80ca1dd916cb02912645700a869d8b1ce0e3819fb125dc8a225d515f2368a0607e915d53bca0a368548b0fca38143cc0662fb890a29988aa43c8c81521c3fe53b47fb1fe8005467d46e1e3519b467919a914545f8b1945e521a2ba5225487466919e9148e8652164532c38d9e369a449913c3fe80b5fff0e39ffd8b1e44e2108e8e5228e92521a02e8b1841187be162305a1ee6c6644f9138e925215fff2089ffd913e09e3a394898b1e2c6467919a29fcdd229f9121912ce5a3878e22311a221911c30a1c683498f5d3fe44860bb2b28ab20da4da73698c06387546f1fc8559506c79a8f553c72fea0b9324cc923a04c0f303941a043810251b4c0f4f19539233cc0e23364431578cf982eca6683aa0ba36149272498cad1d4c752111643f27b8a4590ec59e834643700d8026052643390c807e0219d6590cdd4e0209e5990bc026152846190acbf6111641b1b3a419909c4a611164232d583ed37ec70a37e641f29092b98f6c40656061432bca141262d08681783768f648af2d9a37a5d582d2227898a0e842df0b78f2622b623f0ae82d925bc96e27b577320a838e88f9ff22b59771906e0ce82d9e72905cba21a24ed33b488a5904c532823846d903da4a3819a91902c3820c387d60f2640702d806208f811986fcbf229d975f22990423e4418f063a1bd5b0ca9a2a9891d2c1cb065b048df2ba8b62237975e8f45e8b12c9e89336ccda15648032008879900c0720e781c18c9c166072624b7879e4e12e9ded23bc7e623b6213421a05e89261d7875a1810f7e326552422308883dd450c95a27f81fa2d981b60dd9141607c90a22955b30b58a91392c2d63184c933248c86392514745187de1f09859451d7f61f4981d3d0cd126004da3421a05e3d048bf18c95b11f3cda22c088bd04bc12e88447c71f387c50f7c3fa0f74d972b88d95110caf211051372bc914537acb6244d4b2f2818b2d25dcae225d40ff2ba80fd201cdea201514f2ba914d8ffc62e09a62578958e7d8fee3de056800d8fdcaa239a63f332789498e8c7ca1f497e5273c1fa8e889cd5c2c8268a1541b50681065c263ef12185218fad41e041970d800cd260894a1f30484fe843491780085de28743c704087120d443c3421a05e07e83c60f08aa624551332289131079c09e07963e72c694f20da63c38f08d922f98db28f055bb29595b98c6c4328c6412b04aa021089c226289896627955071c995053c9cf2641263e32978a5a1a750f341090f13d0c1fa3d08aa62746283041800d287c966287a2818f7c7fe5cb63db256a24b07ea2490dbc36e0f263d71e780f91c0c8161c063d30b58a718f3d7fa1f597b98f2dfca07b638f1e7a38d2bfe0962a38afe82c60ef306a0ed8f1cf8e8d74a7b02a8a797f3ca827f3a0958f0c6967f842cf0ba82cd1f3c7d21f363bf209a3bb2e08aba6c663b712d9ea18ecc43210b877d8ebc7a28e363ab2099ff18e9c09a0bf63a34258f760ee604733f88317fac3067fa83b91d8e0461d8639f032805987ae1ea0eb639b06d88a243242cf0e482cd8e5e27226d4b272c983ad89ec9aa89e639328fa0698e3cb6606f83ad1d7c6721d763178c583c18e2cbf611254b320994b189dc38289d6387525844e524511f06c83ad20cc9f6447447f11f8dea20c86fd262c95a88689892dfca222df63832c48b7d8a3c1fa256a28e0eb623306da232)) (q (ReplayFast.packedGroup 6 0x56adf2e3819f6151fc1be06c947d542dcaa3839cd5540d5023808e067cb9e4e15f9ca1540d5025428e0e794857e72a550b7a0857e73555037d894ff3839f310afcc162f940f703d82bd50de4ae6fe52db41b8f4a4a8434f2b8834e365520b0909a99470c37a2bc88a206d82d6432517b871a1a53afc41a30e8ebd427db1212d9df1417c1b64354fdb38ea3c529fc4a67cb4697364869528bc2d650c49cb07e863e4508aa6272435741c89910d0c3563a183420d58a7e5de90363a480fa6eca4b5244c30645043430d58df629fa2263f6833a92c83425608a2d0d0cb860d58e8688a83420d58a7e570979a5e482d628c8a2250d909e45e47470418aee0c1950a38392d90d0c8da0d08fda2448a06041833a0d58df629f905e1d1a4ba88aa4b6482505f0d58a7e88e49133f6834223683562bb8a7e47095c250d8e9231c8a0203e8912103905e88a924e807979a5e182d636551c33a1835528bc35629f8a2d3f6c3563a18a7e3f695010d0c89e895835629f8fda0d0a2393f6c35637d8a7e560840a48243430d58a7e0d08a2f3a195010d0c35629fa4ba0d58a7e22883420418a2e02f8b8645e8a3e3a1943528bc35637d8a7e889434328083560b58b622bb8a2e8778e0e38083423f6a3d128bd05e41aa01e3ac8a2d45ec35629fa4bd0d5ca7e45e835647083fe482e22603e47472d88af21d1a20d470d17a0d58a7e889917a03e880a21e43570d5a44e891517b45e920945fc8da34481fa8aa8d1d2ccc10607e950a2468c6a38a8dba2cbcb2e3aa8b32347517b47094fe03ea48e45f917a91454ff3a38355470d1c20ce823a80ba46e104884202f51c707da315470c3563a380fa6ec91c6470a451482d65e482a46e5e554332bca125482ca7e5e78a623a380fa6ec94fe02f920a0c18aea40d89f25dd95aa5e08a3e28894325e381065428d12351a36956aca7e5e78a623a380fa6ec80be40d977648294fe56f88a22ba83760b590b6432978e06d8a3250c52df42c909a86852db07e8a0623683065b3a1414b4c30603f520f28ca45929fca7e931520b44f80be2e151032bc81065424a7f397835629f49632d981b60dd89622c84a7f38e8e9256f8a7e597a18603994fe5d0870a4408afa9269795440ce9229f965e38e95be4b592d244097965da883a5d8510386194fe38e80e65d08c971c28c6f0c290be87f4a7f3a495be21083b629f8c965e58c6e1ee87ca6dc9741325cb7a2e08db620d8ee20bea08610489a6290976531bce9229f8b7a27c8b824b592d238e884231b9b725d0910253f840650c8c96506a1ee5d44c6f3a48a7e2de89f22e08e3a31b8e4a53f840650c8c965b59741325c3762c8830e3d98e9e4a897827fb9be25dd978e2b88b2e23681fa36ea29131bce92210941a209975129fcaba2be8b126c6979653f87ba27dd5b22178e490d5c3569369aca483920a29f435784fa49231b97862c3a4de0d592da4b78c8a3678e223739fe123be0e623b49732b888a227d88da25c4c6f25ea4de325a49250d8d0e0d5a47628c8a4254097925de90b631b9799325e4de03e897a2c3823a18f8a163258dd238a8d0e0d5a26a3278d262914c9725ea4de2c38d0e0d58c9654095aa825979956ae4de03e9cc65de8c9e56a8e1e5d18d721c29255731c2d60418d967e39c45325e4de0d5897a08e81ea06d80fa8618b065e6a2de367a13e83f87c63258c9e20f977a23088a273164df6eca4de80b64e30dd8f95937e4de2108d9a02f64df6b2a4db4b792da91462473a380f94a3d28e1a786c200aa2458b6e2da1ad64d710093d5934c71a49564cf1c2830a932d05a7f18f4d607c06e60764c78ae80f97acc04201583362b65e937ac84d27a455b30dd8aea56c43c70c283c5930c04e015839a56e64bf3a1978592ece865e664b7210a4b391b80bd50ac40e50a636b07e8da28da434f3f6834d92ac1027fac3827fa4e4b2d88e4974ccb6674c514f041914d2a4c3762a4649b0c292563d38d723cd8e9e416a0fe5d4641b2bb8b2d8afcb5a38e8389843c33e019811d83ac33a0455e731ce869d76dc6ce11b53c738280824f15d9f020a0e9766cec60475d970aea419443e0ce4434f2783d80822998f25762c0360775d83140a10d75fc33e766573f17691212bfd12e2bfa4a21578c1e5ce9aea15d9af15cec0925ce4aff2bf912f44b9d7e1619d9d44bc57615c9d812bfe4a21578afe30a912e37d9d8a15d9dc23079d9602986ae1189dd21a8849e13d850e2fe9db692a9d8e5cfa4ad765dd8a15d80f274ea4aa0d9a2bd538cc82538811d762cafe30a9da279c9daa2fe8c1e44b8df6928855e92aa49a02984621a8849e13d850e7659d8a769973f30d86ce242973d926e4aa76780f274d83669265e7376780f292c512f03c912e7679e7276aa4b31ab9d360d9a4aa926c39e0cfa49979cd12e766855e928912e92c9da6382947944bc576157a4a292c947a44b9dc95cfde725cf8c8192cc50e8c262bf0cf93bf4ef81ba06f93ad4efd3be06c94a1) (ReplayFast.packedGroup 6 0x4698b1211081fa010804e08d80f64c88bda29588962f391ba34a8a0a272a2ce209937e4bd830e1f2915e3a99d2546ed24246981fa224863e28289ca53b9d2e4df8efe28d826a4daa34a03c9acd3a9ca364da475b03d83164c840f711080f63a9875a46e927e20493aa3448bda2f38d2a6eca47a0ff8b0a8d2936a88a939a22480320109dda77888a2242937e6bf924e05351bb03d8ea6490804e01583b61ce839a1d680f63a9844200c889a2958bce6ec978e23791f24e682fe8af93aa0b58d122a19d4a274840e469519b07e9ac1465c40e4934ea71d680f61109bb21ce8e863a988de4914ea75e38e861ce803201582fe23791fa4e882d63a990368d2936e31c9d453a9c2d62bd873a23783fe103919646b816e28b8e063a943f72af83f5465c7da4a151937c09ede15e9e0d45ac892805475b03d875a464916a3a4873a224924247c8e3a93080e64bd870a0c2a4ca8959399464c75a03d91923a393a9464ce921d651770fe924d41bc95a2d9a2312f8caf61caa4a91d6c0f64d4873a1d68e861f693591d6c75a46380f64d4821e2f883fa3d14be320e90552abe2f61ab97551d6c0f64d4873a1108032010823a282906e45a91d62bd8e3a93080e64ba8dc20c2875a7fba34a4cc814e0418c726328aad1d6d3524758e3a1cea4c203992ea1c680562f8869e488889a2958b5a0dc823a2da8032013933a078895a06d9c8e63c875a6fb83d2727475b2d9875a1cf92d945ac73a453ce3a861a4c141bc0f64d490573a193592a7c1062a78b164cc4a9f224889603c81068fc9331274c1fa38d8a0a2744a2f0e0976d1d3c89246f936503dd1ca11080f61d38a2e91d918d28bca2e4c4926128be2d24ba873a0ed81fa9028d0e93089f238c8e3a27493591d3dbb203dcb0e472844203d874e8b28a2e91e927528bc44203d91ca1d38a2e415895a1ce8b6a2928b5e80b83fe10391fe45d837a0b586f23d2906e38ca4c128bc44247280f61d3a2ca2a78a2e415e44e46e4a9f913927528bc44203d91ca1d3a2ca923803201582fe1ce889a295804e2f3804228b9fee80b814e0ff839a47f917693092660b58e3a041a2be4a18d126b94a2f2c3a47a49a474f2c39262475977a8b292224ba934a1d3933a28b918e0fea11128bc30a2828b0e3438a3645393311d3c73a8b2934a29291d648882d62d8837a2c3977a0158be21a780320bf8b6a013897a25689ce46381e227f81b61bc9bd23d2874e88c49cf0fea02d03dd1ca110889203d91be34389f228b91d64d289ce463a41e48890b64cc49cf22491be4d28b5e0c1895a0e0895e2738e3238d8cfe899935928be02e22491be0e083b61ce840e9308e3238e8a2e2a791e24668b662574a9f25683822da8b5e8c0895e3d98a8646b4a2f25683822da91ea45a91fa8c08f6689d495f0c18a9d03dc3b62c391ca1ce84422da889246fa02e34380f62578a3e7fb916a464945e0c18af22368a4a9308e3a46b8a863da8eaa36ea1c9257d33a103919503dcd0e27c889246f83820ed8df61ce84422da8032015804e0108a2e477929a0c18a4a2ba8d1e930922e3d98f6a38c8b6205b82d6807a106415a20e3fa8346257806e03d4a2f7fb91da34389f20e083063478f6a84181fa0ed873a9308e3238e89d2491926e28b936d274cf764588f6e3dc8d121f7a3f627451db7fb81fa34389f20ed873a47688da9308e3a47e8d128aaa275472d2322c392a64bba1ce47252ef4a993421cea2d29308e3a3a392fd4a9c44248c93424bb935e1b18382210873a4e28d0e91da4c227c8b2238e8f6e20f8f0a1cea4c238e804201382361f084423a3938249191ae7fb879a07e863e870936e22f9d060d086464a9538b0e0873a3a3895a2da8b223d9a4c238c8e3a8c0926d4d7c6c62c39eb23748e8e47e534348c93123a383da47e53130fca02d48cd3128b293424d78e8e0f692462c092314d7ce8e4e883db37483da5e153430c0830a5e18dd23a392314c4ce8e1ce92ee9308e3a49b904a49152ef3a3928638e873a930526f22491be4e852335dd92fd478c89200c8056013804246fa2fd2c0c70a93243db6cb83da80b4adb39191e12a2cb0236a8a89110d23211093423a48e8e4e393922c3a02e38e8dd26cb8ada49b83da930526f207a2427ac5233110934248c8e8e4e4523348ca1d24e352331108e924d051e30e395b9110c44239197824e39bb247893124bb871a4d7938a5d48d7256e92320e3a0d649b575383f84414d7c21a11053131bb84431109392237c8121f6ce3a93044435e0938e6ec91e22bd88de4bb830a1c68dc20158be21a7931200c8b6e1f692325d48a9249b83fe88a90364e282fe4d7844235c86b9237dbb247893125e0938e48c978e4e296be4e488de49b83fe200578f224a2555e1cb0e2b65783223a18e8b280322f880561a78d9e1ae9bb20bf57773768b0e5dd577b37697770cb8ad95d4c8920b482d68bd93895b2c3765b2a2995d1c79e44756cf07e8efe860565f73f8e0e73c51030c19101))) (q (q (ReplayFast.packedGroup 6 0x3e190164bb99d2216857a1ea52ef12992de23399e602199161d499f21768b8d472d2de3dea0ce2e384a647252e762b99e62b08ab267a8942241825e50352ab08e8276046890667a51cb11b846a30e80c267c860664540eb65991ca10d80ea29786c20238a524aa40eb10d84a647299de16192e667586aa64e839e21780e94b9c4662d28b462948a5e2b18aca19c86fa1e392e664e808e4bac2fe0d799654b9ca5e0b48d61498ca52297808e4aa51cb4b788ce67980863e28ece3b98b8e129846662b80ba47f811a65998ae24199ea47f819e021843629499de16191ca0aa85d65179916228a325472c5b685a48cf3e28ece4b998e64728a52233926262b892e2698131498c0762e384a62948a5e02e91fe498811264e833a0bf51ff08f91fd472cb8e129809602a98ae64e80ba0cf926247291ff094991617599d1233d2e6639807612999ea233809602a98ae64e80ba0959261233d9ea6398f8a3b388ce35099ed233ca5246088ce62b88f202e91fd4b9ca5283e52df4b784a629492e92e3c4a62948b8e3e48f7e4b992eb30099e683e98e64b0858667752e72e38f923df92df909807f017806a01f98ae64e92db4b299652e3d9e21b484a629492da82d8f7a4b7a21611d99ee2e3a426021806a679918262b52df1298a5200080ba909a42a62b8c0267b918267952db67799e21b48ac62b284661bf84a62d28b462968a5e1e2869e675846e1cf8ba21a152d70228a5629781768e752cb2948a5e4aac35e0bf52a7653833e630529b652833e62f526f62a833e64d526b64f833e62c52672ac8b59498c4aa01a833e812a425496dd963b14efb26f9e1a3e78efa080521b486984d491e40e3839a5148ccae258b521b3a498851dcccba7a8a08e14e476f1dc876d47fc25604642c70b182fd478dc8a71e47db18b87d922ac90a22a51df1cc87aa1b19e71476ce5287c51cf01ba1bd447ca0e44750cb10990c9472c0627bc51bb2bda445237c7fa23749732d78971050caf2050518703c9ab5453caea92251332fe9d9d169c5a686b449380c8491447cae644c50cb5cda34d415c62e8dc41a32d781a11c0cdee1c04feb1ff9f213ebc4961bf4e8b1e8911d37ec33e04742df2fe8a664aa801a0b74d0b028a0fa26c96565d9453732e8fae14d4a7f79384c677b488329f888289284b21309e2d29fca7e7a484ca1369e9d29fddee77a84e677d488312884ae29f481f20e8d2608c8d09110c7f222041db2b98a4a2da88da4b741432818fe903dcb862de8b1210440e705081da2f68bce2078d2a43280e63a19245039c0f603981da110958200c80565e382fe37e935a475934a34482d67524dfb5e3a0fe1bb8d723a192fe47e93a231bc71a8354adb3a39245207c1428ef80f51c9caba4484143432872603d80e607684424159222453837237d8b6a20792ea370830e2b6918e8f681425e391d64cc934a4b288da292a0c28934adb34791424ce9fee90693311f6c1b2099472703d87fa39180e61c99bb21039246396978e47e91ae35c816e4e847273a181d903dc0e60ed81da03d87264c18e8a1f693291c9c0f607688de1c940e707680f637e91862b680e61c9ce864ca40e748691ce20493061c9978e38e80e64c68c6e4b94adb2b68df9466c71a87f51878618df92a0e0861ab8a81457c6a21a98a8d37ecdfa49890cb3a481d937ec0f649681da1fe8e864a141db37e80f607690ca49651131038b89076c1da86391120768b0e37e80f6110930648683766ec91ce8b2931a2ba8b620b5a48e9308b7a4618e3227c895e3fa930e7fb9309444c1da2239111453c89a295a2e5444cdfa07690ca44480f63a39329444cb0e374914e7ac50f71e8a1c1432e18e0764ea71f88dc67bba29d37ec1da37e80f60f68e8e2b6932937ec1da2c3a47a03d8ada4c147d31eea2991d6cc7a87746130b58df9076c0f62268a564c881da6cc927d076d2420768ea647c83061d68612224803222680560dd8a3e844a3926d48ade26d939a0bf936a06782d6432a47e7508f52241a2a5076cea647c875a18492421f48376224889a28f840e26d935206781da4b587a243d8f4a8179fda5b592f543dc89291f90f51f4d3aa3a991f21d68612224889a0dd8a3e10389b64d4819e07687d24b59ba21e88f663928e9e43dd39a43d83a11d6c75a3a9e3da184475b110861249091f24df81424da90b65e39399184c0f64c8844200c804e469875a47c924218493522828ea6457937e07889ca06d927e44492f61c29bed457cea611080f64c8875a46991f200c804e0109b524da814e0418ada49f82364664ea71d6861210480f62b69321184c042013861208d80f68469321184c44203d932246991ba1d691f2490915e49f83060dd83ba3db8f723a991424ea937e7fb86124da8cfe2eb4ea739792420dd875a47c830646984422f68bce34a8a0a4508d1245f9d2e3a9937d46ec1f607e927e457c38e521475b560844203d93221d68cfe344a3aa4ea475b1d6927e49083761029352) (ReplayFast.packedGroup 6 0x88f8ba20008475124c2de1278162675993a6768736674807e66084fa13f98ae67b806688f8eba4008515058c2de01f9982113993a6778b462d2878e67599da0448aca2ac83421e784921b399a613e84fe62b836a67b8a7a0cf8162546449301f9982113849e67688426778736674842282d8ff21cca026383833e67ba0d262b42df01f99828368113233807e660811202485261cd99d267798e616084262958a522978ac62b299da2fd845e37e918210599e601e8ec612c99a63139f223fa8caa1bd849221c88f224e86a61a8827a67a99f664e833a09689820e782dd3b1c1122948dfa46099e667688ce14998e6677807e6608b4a2d18ac62b28f4264e839e5658a6667d86a6675878e562873e3b199e13d0c07e660811202492d93b1cfea66986fa7b34dfb01f998204480922948a5e4ba873667499da67b84e623398e66778ac62ac993a0e78e2a38395992fdc736674807e660a0d239384e667b48cf044873667499de639858201f99822b18ab211384fa14499da67b88ce64e839e2fd86a667d8e2638295bd2fdd9a66768ac62b299d61be86ce56848cf67b99a6676807e6608ac62b28ab21ab86a267d8e2667586fa38286ce5d041131cd99d267798e6160807e6608112100c44e0d0411363998ae018873667482521498842677858201f99822948a5e2b18ab2233845a67684e22fd86ae1a899f6675811267b8e26382996650784020bf41131cd99d2138807e660845e1098dfa37d841667c81126698c4e1cd99d21388dfa37d8d5a32a88f23d08ec63fc811a1cc80b21b19f653d0e0b6434811a3b38fd21904bf762b873667499da13899de639858201f99822b28ab264e836a0e7833e8e141131cd99d2044a0ce8ed411302e873667484e201f99823b18ff204487320cf86ce2fd993937ec736674942682f99f2669a1168ed4bef8ed84b684548cf1cd99d239384e2676427b09ea329149d9de6398bee64e839e1cd99d2160807e6608426676885a03e844e56384e612c99ee6698c4e23385252fbc07e6608b8f2d186ae3964a7b2948ac22ac894a25389aa30a473701f998216a8a7a62b807e6608b4a2d18aca2ac87361ab8c2664e8b8e118a32200899de63986a60e799d61e399da0da833e525949252684be13b87961cf99a667b949e67887fe7d94b8f29e98ae01f99821cd86ae64e806612784f614399a667699ee02e8c362e399e62428dfa3b1a0ce11d86ce1a999d52e3c0ba01f99821ab993a0198a5240388f21a98dfa49699d51cdca7a01f99822948ac22ac99f62e3873612784f614399a667699ee2fb8e0a3d08c2a40389a62534f4367b8c3662b80ba01f9982679890a32090ee83384761b38bf71a899d51cdc07e66080a667d98ae2b08ac62aca07611899e66768c1267b8e262528e0a13b87352e3d9da29e98ae64e806601f99822948aca2ac833e0da8b8e12784f614399a667b80ba30d8bee38290f2679900e23c94e12e3ca7a62b833e01f99822d18b422948ac22b1a0766798a6653584be66985ce174a30667c89ee5578d125534a7b01f998229e8c1e5ce4a7b01f85aa66047ef2ac8b79105cc4223341632948b8d03ac90a473407f67680ea66999de1fb99d2216857a132816201f8f7e3f3841619048cf2968a563019749105d9d21059916180852734f99f1105c23a090824609398e662b99ea02280d21419fdd01fc7ee67484ca677857a01f843d058c07e65980ea669852662b80d21fb99d213299de15e99ee2fd84163e28ee610a8a562948a5e29e8096233892e83ba0fa01699ea25e98e6058825a0724a7b14998ae1fb99d2677857a67b84366798a7a2ffc5b60d04a7b03a99a603487ee67484ca677857a2fd84163e18ffe022828e4b2993a29e88f2053833a1454a7b1fb99d213299de15e8bf61058f8a41380ea669842a2968a5634d913267c99f63169759149d9ee1fb99d213299de15e843629480f21498e4e29e8b8e16d484783e99e51fbc0ea6698b4a2d18b422b08ac62b285d28c185ce17299f227b991667883ee1e288461968f421fb8bfe5a047ef39987ed3d0cb4a2d180ea66985ca1e299e217499f26778a5a2978ab21cf99d61a78d2e67ba1ce85c4bff03a99a617499f21728e66678484767780ea66985ca67888462d28b461e28aca17383ee6458ac22d085d227b99f22b1a3062ff8f4239996953d0d1461f7996626f81fa67a82aa5194bff3d097f52e3c8f2242890e679a27a67a4a7b01a84ca10f8f8a3b380ea6698d3629e99f2180991529ec0b60918119233c096294a2711cdc90a5c3451738388661cd40eb2e384a629492de3e28ece03a8c022ff8bf667999f667ba0fa46098e662b807602e91fe046811223c833e29e993903acb8e4bb85d612992de3e28ece23399e602180ea63991ca1b399d610c92ee4b598ae02e92aa05d8b8e29686c6297869e677846610d8aca2ac99d2145885a4b989ae078809a64e836a1fc833e53352ef4b791ca1b399d629686c6297869e677873a)) (q (ReplayFast.packedGroup 6 0x76d427b05a856a79b8fba007875609e845e116833231382e50ccc42605a852a107819e2d28b422968a562948a5e2f98cea83b994a6959a5a01c82ba2228eb602c8476016427b09e856a39384e61389a6283498bd09ec4fe0b9401f68e856a05a852a107819e2d28b422958a5e09e844a3de82da65280720ae83321a384222ea8ba61b186ce1b2853e3ec801e02c99b610a8c5a180849a06685fe0168452666444b828853109ec27a69943338298fb614c427b15a816a79b8fb28288fca21982e609e99490b6c076132843d09ecfde337856a05a841e01c82ba108868e1b186ce1b28b962ea844a00780b20b6849e09e42db84b82da644997e17e99990b9cd3669842db09e84fe66d427b7d999b5058c85a2b28ab20da816243398a1058c56a09484e253285360cf995d046c56a0d04017000856a01f8bfa222816a1098a522b28ab2105801612784fe113811a05882d2299836a53e833e49b98d26298c3a79b80be3ec870a832846d058c4fe127800215a816a0588cba79b8fbe09e98a262a86a23af8d5a62d427b15a816a0948279058c44e13f80022d28b462b18aca6579a666728d5e1a8878e68d874a058427b1dc978a21699b5046d8ba693877266c40171098416000856a01f8bfa01e888a05a8c121078a52297827a04698ba6519a3a693825202986a232e9e6e6878fb21d28d5a3f78eca437868e30b801632a88f283a82fd046c07e000856a109841609e816a0b682de094811a1a8994a657885a5e2411b01f8426105800209e856a0b682de094807a05a8b4a2d1878e0b9885a6999a2279b87723568fb266d8fde3b28c4e4349b9e23c81190b9cc121098a5a2958ac62b2978a6999a361d28b3e32d8be631386fa67286ce5b642df000856a05a98d262898be32e9e6e1a8885a2cf8fb262d82423f7874a356989e7a3a11e63085fa62a42db109841615a8bfa05a8c1213884b263498a262a9e6e1a88c4e3ec98b632991163568df635e427b35c8a662ac8aca0b4836a15a816a29486ba09e839e39b959652982da62e9a4e0949e6e35aa4010b6ca5213892a612c871262a86ea574427b2ac8aca0da8a5268e98be4a684e2535407f2fe800205a8426024a0d2144855e16a841601f8a660b682de26081526999a5e79ba3363ec8df64458d85054ca6601e800205a839e09e905244c88f2054a4023b78ed63c8a0a20b99e6e0ce9a868629979054c23a7c9815109ec16a3ba8f2e3ef9af60b99e6e65e992e0ce82790b7c07a05aa0f640f90528288eea79b81ce0e79a650b6cd7201e9a020e782da81ea0f50b6cac62ac89820b69a0d01fc426105a0d216a855e1448bfa222800205a841e01f89820b79a16680993e6838cba1a8893a67e9b9e1d28d5a30b90ea14f42df834855e1448d72000816a10782de32e9e6e3ec83326529a5e1a8893a6889b9e3568c2e4374333000816a834855e79b8fb64058fb23fe851202484262968a5e0cc86a26519956216893a8cd9b9e37d8c4e64d84b24774333000816a0678b4a2d08a562978ac62b283320349f2201686f611dc5fa066433379b8fb28328fbe32e841e0cc8ba23569a1e66b9a2e21684b224e8b3e11c823a02c81510ccd0de3af8c2e670893a6e742df10984161448ac62ac9a860b6ce228cd407f109841683485aa15785120248bfa01e889e000816a0678b420b682de1a8807e26d893a6e78c4e0cc8ede3b58fde8289e6e6939a36672874a1b74333072823a05681520d780ca65a824264342df01e816a657993e32e853a3ec8fba4118ee622981ca23c823a0908152032990901fc426105a0d215785122fe807a000816a2d28b461a8878e01f874a68d8cba14e8fb23ee90463b988a607288f208e815a0d7996d01fc55e2fe8d7201e816a2d08ac201f88f224e88a6277903e414980e8288eea14f81ca32e8a0a6a1407f2b18ab201f42db10984161578bfa2228c12107994a69986a232e9a2214e8d5a3ec904643788a630b88f232a407f3888cad000c07e6608b8e000424f2d18e59058c6ce5ca411325e8c29000c11201f998283685b200099de1cd99d22b18aca676885a05886a6675824e83484fa67b99a61be86ce3678e0e5ef424f64e807e66081621a999d60ae8b462d2878e000811216c99de1cd99d2676885a03e8a5283e99e6020a0da1278aca2ac98ae0da833e545879e36782da54c8f1a3839d9667b84fe6694163677873667499da2168112294a0fa679807e660a0da16c800264e8aca2ac99f60588a662fe952e0938369000c07e6608b467b58001093c49e044807e66084264b5a0d213e991667b99a6382974e4438d85058d9da0448a5221199f61cd99d201f998210981120cf98ae4b59916659828e2948a66517824e67a833a16c89ae834833267b88f24f1400364e99d60b7800212799da210811201f9982109833e62b92d613e851264599a667b86ce5d38f9a3ff8e0e1cc40030b7849e058993a67582ba676884212499a61b3872e3fc8ff6833a0b63c7868a) (ReplayFast.packedGroup 6 0x667815312e974d02fc01e68e407f05982420309c0e6bd81ca84b846a07f820230f9fda25689fa88d89c501dc01e68e801e01d9a3e6518016000861e29485820e7884a16785f603e992221c824293580bd01dc01617c8001007c016000842e335801e01f80761608d46698407f2968a563108c122f94077005800217a801e0058002335842e2968a5601d8be6115845e304807e393407701d834200585460004077005800217c801600085f63108c2e2ed801e10b8b4a2968a562978ac62b286fe0fb869e01d844e6de815266b99b666e86ca1cf9729054ca5a297869e05486d259241536899a5665386ce0e795a101dca5a2978ac62b286fe1a786ba35c807e0058002393845a0548e4e10b8a5629780761528d81054ca5a2978ac62b286fe1a799ae66d99ba1b2873e5b6407f12c84e667140772b28b4a0fb8a5211c8f923e6a0ce3b68ffe3f2807621486d219095865b8872e05b963101dda56653a00e64a401f0058002335842e1878a5e007855e1b0807e09e8c2e316851a220815201d8d61054c6b200580021ce86921d981520b6999664c997e666839e1b49585054cf7a3e1a0ce40581627a29a56054994d058d9b664d8153216839e1e940772b18aca01d401f0058002335842e18786c217a807e007811b15f8582665407f2968a56302407717a85f21bf401f14688823934017007843200580761058d4665640770cc807601f801e10c80162968a5629486a6046844e1178cbe1058be631681520e781626a499c612c9596299811269f41632ac8ac638984e65668e0a49141532ac8ac63898a5269a81526989a5a38284e6346415329481132698c2901dc01e10c80161058d46692407301d807264c40972948ac22ac809502cc4e6663407f0078432005807e65584163529959025e0ee8d08096253407f0078432005856a14a8ac62ac841601f9a5e6a0839e0b986a66918e266a284e638295be113959901fc01e10c8016105807e0e780b101fc432105807e02ccd4a698407f05a8072096856a0708ee63f4819e0d084321058cbe14a861e2968a5616d845e2f98c5a3529a4a671885a12c8641007c016007856a14a861e067807e68b834216d84261058d4a68c407f00799420059a2239b9a260e7807215a816a06780b29008ede411852a044807e25e89a668a815268c981e62d82a665b41538c6841501fc52a187807e68c841610985b62f7407f8328cde01fa38a662407f32f8a5a29584263078be631699ae12e974e01f411332f861e2968a564f5916e16d844e11784162f993d268c8c5a12e99ad02cc24201fc6066474017007801634f9a35005c33201f856a05a852a1878a521a9811a113845a05880166519a4e66c9a5201c839e79b8fb23eea0ca3b9a3b690081ce62e825a25e815230a9a41005c07e0cc8162046844e2968a5e216801665799ca39b839e12c9a764338492563401701f833205886a615a816a14a8a5279b8fba3b98d3602c993667399c601c839e005811207340b315a807e0cc8162216816a79b8d363eca0ca046845a11386a614a8a5a2978c3a12ca3b611b978a70286c608e825a02c869e1ce90ce658995a0b79fde65541631a9856a05a852a29499b66999a6a68e84b2058877269898be005918269644931cea2c10ccc56a14a82e7187819e2ff407f007807e68882e60cc856a05a9a6668e999679ba1460b643331a99a690b9c07e10a852a2968a5629481620b99a6231384fe30480162f99a5a30a8cea81d42e735c86c1058cd36699407f007807e2169946687885a693839e01c884a216856a05a852a1878a5279b8fb23ee8cde3b9a4026bd81ce096825218c897a4b081621a98c2a62e9a5269084fa0248151058d99a17e991101fc01e0588c4e01f995e34d995901fce6e433873a0b9807e34d9a310b9ca5a2978331058c01e05882e61ce90cd0ccda368c79a750b9c39e39b807215a816a01f9a366899e6e3ee8ee66bd85fa647407f0e78e6e01c856a05a852a2968a52297869e1ba9a3e69d9e6e3ec8fba3378ee60b6a4020738d36666825225e9a721a998c230a9a7a01f9a6d058c01e15a816a2968a5e650995e79ba0a23f282e61a781621ba874265342e714a8b4a2d1878a1fc801e650869214a8b4a2d1878a15a861e06780fa91c844e126994617e80d264298a2138a12d058c16a15a995e79b8fb2337801e650852a29499460b68d3664c995a1a984fe65881620059182654401f14a8b4a2d18672007874a1e382e60cc842334f995d0ccc01e1d28b4a2d1852a19c878e0b999468c686ba15a816a09e8c2e3108c5a656993613986ce90442e715a852a187819e0e795a616d844e562856a05a85324338fba18c9ea9007c01e10d86721ac427b2968a565d6401f665801e1d5827a0b99a5617f9a650b9da3a09e99b61b384262968a563079a6632f8be630b82e63e4a0923558c222e9868a0ae994909eda3a15a816a79b8fb2832827a0cc99b5044c11266f433312c86ce30e846d0b9c4b2))))) (q (q (ReplayFast.packedGroup 4 0x1fc55e00284b612884b2127998e25498b9002c00a01f858266d407f01f801600080b3167834101fc00a65f84ca66c407710b8a5a2958075002c0be0028c4e01f80b2667407f13284d2692400b02f811a2d2807e127801e00580022d18ac62b285e61788e820fb81fe12680d209e800a0af839e0739995002ca5a297854607280090afd5a257087e2559427b66684ce63041ff2b2801600085e62d285e20fb801e2b18b463a080be01f86c207286b21a481fe160839e56995c255987de66684ca68f41ff66584ca68e41cf13398bd072c42e2968a5615382bd02fc01600080be058c42e2968a563328c1e2f940bf31380be13884ea69240bf31380be63384e662e40bf12780160008bb602484622958a5e10b80d2152805901fc016000807e12780be62884e265140bf10b8a562978092034805a307a42d01fc42e2968a5664c84d26568c4e01dccca86e401f01d801e651407701d801617d800101dc0be0e7807e0588076005800210b84161b0827a316997e13499c5058c58201d807200799226bd8ede33792c2663407f0078cfe01d80721608016000842e05884a210f8f7e3f38f8a3b98f7a8338eee01f9921070c5820d0416316099126bd8ede8328416) (ReplayFast.packedGroup 2 0x1c81c210f8f7a8338f864058f7e3f383422968a5e151a12e3518d3e64b9a8e69985e617b80760e799ca69d8c2e1e9846e1cf86c61a79a3504cc92e04c41c302f801e34f99a1046c0be04640d3030a35502fc016000859e070801e01fcd3e699400b005800201f80b200284a212c998d)) (ReplayFast.packedGroup 1 0x1cc4de77c401f208822d005cac62b286f5002c01e002886201f400b00784220058002007800a04680be)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,66945726),(2,28358763021),(3,27952979976),(5,28369841842),(7,1792708578486483756164),(28,2996167613205466121),(37,15971293173957),(44,44911148),(49,7047339142091398),(52,2722085075703178204164),(56,8670227165945479),(57,105667),(58,7225763712521),(61,27967700112),(62,25814925356),(63,1533938094002418198),(68,28509047461),(74,13833189533831),(75,13835337014407),(76,14596634151561),(80,2784586084132881),(84,20217631886863),(86,13766483845257),(87,8670227179323015),(88,30925477541),(91,4087232486191633),(99,2310300989168985652890),(101,27295045803),(104,2996179539890708),(106,32137910444),(107,50687664),(118,1118157802722487996950),(121,14041767813261),(122,27425579149),(124,128229),(131,6836920374337156),(132,19257708261896),(134,109243),(136,54345361),(137,31998188177),(138,6836922119429764),(139,1792762621682012202116),(147,125139),(177,14592593963652),(179,49099411),(197,49102489),(200,6836922120737924),(201,6838365632402564),(202,8738252460667415),(208,88108),(211,785376304128700459016),(213,14502294250099724),(217,21515020424),(219,13479879285156878),(223,15695473642133),(225,1792762621681473227908),(226,8953285390736538),(229,6838640511356036),(232,19524392069132),(236,8174203805159465),(238,19657937923086),(239,19662099985430),(240,14536653850295825),(241,9857678891561489),(242,2182526809497419281),(246,34290894495),(247,2346562741221358864920),(248,13284375606422),(249,25140739729),(253,29175922321),(256,44386860),(261,32139224738),(272,25953124497),(273,20079519484420),(274,26739672634890),(280,15691170269828),(283,20217230544935),(284,20217226874374),(285,3645640418750175371),(286,20217230544390),(287,34273579670),(290,4602484099642393762),(294,15829951401606),(335,10492234943190538),(336,20492646372874),(342,16105367230090),(356,219929),(357,30655210155),(358,8142461598002838),(360,48846477),(361,31319214733),(388,5047133657292880409),(397,849633063622406318088),(407,27425327757),(409,25949454481),(413,9859944751048721),(414,11841933744778),(416,21035958691346),(417,21043475934259),(421,124599),(423,16655125669522),(431,53565093),(437,8600683877341384),(439,10774465837557287),(441,435270455049298007042056),(443,50689719),(444,9997656972077073),(448,15899345904790),(453,168721),(457,66968793),(465,2182562408059122193),(467,17138044414024),(468,2003119425784651268),(470,5911824444034404872),(471,5662827526694663706),(472,5174429134292276250),(475,14458252261035),(476,2001149307240846345),(479,25550480554),(480,147225),(491,11839114384521),(493,1071499419523528271884),(497,8949636802314815),(499,33480354509),(500,19679414073878),(502,9575652813709838),(505,15903245291158),(507,108240),(510,66945723),(512,25952075935),(513,4601779719627959970),(516,66945695),(518,49114783),(519,66952863),(524,22967089928777),(525,109209),(544,15966584522793),(547,127671),(553,11406618723912196),(554,5840366359381545476),(555,2254342664064041237004),(559,4902736169602916878),(560,15696548434117),(561,7473132551364777),(562,15695473642116),(564,1894047872303763972),(567,66946753),(568,15971427129545),(570,8177644760814215),(571,4439156316495236758),(573,8951419472488472),(574,8949357888171032),(575,4401717386933198893),(580,2784860963090961),(581,27836912305),(582,7568867561991580686),(585,4476242225764061334),(593,15970888681608),(599,1126911498020117295633),(600,1389399799974607377),(603,16386830994574),(604,4088545417140809),(605,1071787896534285455880),(607,16867739141282),(610,7442766773364734481),(611,22825623914508),(613,23667754636),(615,17208108747418),(624,3176173414194881038),(625,11759150178276422),(626,1443936746285578769),(627,65355409),(628,10106652781723153),(629,7050432593597062),(630,7332464050639493),(634,17551438220433),(637,2995146723179033),(647,31325245093),(651,10068167183053329),(659,11704359477805),(666,11971017158466116),(667,850138489812765391385),(668,11970670340647444),(669,39487557129),(671,4185192337487710217),(672,29046966437),(673,19670831480345),(674,33476151444),(675,32805062804),(676,1587452352362983956),(679,2300139211907817284105),(683,55937189),(694,34142454300),(703,7189315729775117),(704,1533514919330460182),(705,65383065),(712,19662508932634),(713,1289945344837040302727692),(715,1018473647945519507741355025),(716,158090122471261836142235707780113),(718,1071499419523515951116),(735,29045398176),(738,52773009),(739,55397013),(740,17554119163042),(742,31468132524),(743,33347194024),(747,11759150042456590),(748,29046973133),(751,63805612),(753,33347178659),(757,4114897349886708361),(759,53565603),(760,2181820919266419214),(762,65383060),(763,2001853407536357385),(771,3826100923738925065),(778,28507736741),(786,16042699105430),(791,147229),(792,1659510221278818836),(795,2183829455355263513),(804,1206504512700888925174946),(805,8977864776759833),(811,33347178664),(812,8739490763428382),(819,4530145099213014178),(820,11839786261130),(822,17273598334602),(832,34290893986),(833,22969371630153),(834,8177094602594952),(835,127696),(837,4602202692574348450),(839,10068163423644689),(853,201515),(856,12806293366930),(857,8564674062280342),(859,17212950832691),(863,8174891275718697),(867,8108102260447906),(869,23376050819604),(872,14538715573272081),(873,127717),(882,17208109800090),(888,7514824228755220492),(890,2092666194026312209),(895,8949356814462480),(903,65399016),(907,1659615777616837140),(914,2994940296313369),(922,13449173917031486),(930,5119330611738457105),(934,8989155074331298),(935,213789),(936,7081983121665035268),(937,4476813809827357),(938,7588219999861902358),(939,1118157804029904973844),(940,221977),(941,7298155903778819076),(943,7335878853892539431),(944,15240887951174664),(946,203529),(947,207625),(948,9330740770671108),(952,109204),(955,199439),(956,9541847003204100),(958,1025254872427242722310),(962,217873),(963,219921),(964,221969),(965,7786378383466204182),(969,4121803483000853),(970,17208103753899),(974,174925),(977,25543392910),(979,9857472864203286),(982,219933),(983,221981),(984,66972859),(988,217935),(989,221983),(992,4902736579635454472),(995,34291176167),(997,4087236378506265),(1001,217897),(1002,174879),(1003,16936045473430),(1013,34290107067),(1014,34290651848),(1015,203571),(1016,8736602387934743),(1019,215863),(1023,204601),(1025,213819),(1027,28506688165),(1030,199487),(1031,215893),(1032,170825),(1033,208745),(1037,103072),(1038,10032021148561456),(1040,201541),(1041,203589),(1042,2995146320525849),(1043,207685),(1045,3242263575798286),(1046,9998211568384537),(1047,2092666406639516177),(1048,215881),(1049,66972831),(1051,1443936745613964305),(1053,213837),(1055,217933),(1057,211791),(1058,11793090740758540),(1060,5590769657777778198),(1063,2996169743511343652),(1064,19662509981206),(1066,219989),(1068,7444104811786046486),(1069,2996110820129305),(1070,7083676930625537058),(1071,130677),(1072,215929),(1073,6767926818665001),(1074,8174892080762984),(1077,4087239075467788),(1078,13237654558633497),(1079,7155734524663464994),(1080,12117487982637),(1081,8670227165942407),(1085,1443935918967503377),(1087,16800081865892),(1088,1876317633397928465),(1089,8777703231672968),(1092,52789905),(1094,48053905),(1095,11548800530551304),(1096,66972910),(1097,9859944751049745),(1099,11704364718605),(1100,22280832846357),(1101,1551520861901215186039304),(1103,109264),(1104,2784860963089425),(1105,4582918421183233567),(1106,849976076203338506764),(1107,23380213643801),(1111,28639848101),(1114,56732355),(1117,53821073),(1118,16798200715432),(1119,1172812185147399482385),(1121,13491065852421),(1124,3753199043803634218),(1125,53838481),(1126,2183829455354737174),(1127,1182753373286037198025866),(1134,19257708261908),(1135,65383108),(1136,1533938094405071377),(1137,1320385537884763464204),(1142,17554119161506),(1144,2254039801739206746124),(1154,2887238926039522824),(1155,54342289),(1158,8953900371606604),(1164,11970670339856969),(1170,9859949053882897),(1171,53821585),(1172,19662099986969),(1173,4087235848452633),(1176,28362222217),(1177,33611420826),(1178,3807240723739467801),(1186,27832184479),(1187,1154493683242808130757292),(1190,7434091262669337),(1191,53818001),(1192,9997661133616145),(1195,28494080647),(1196,8777704307526276),(1197,5916926727877331976),(1198,106697),(1199,7365372880950404),(1201,7258857692533897),(1203,17479206497820),(1204,1533938094002944537),(1205,14521590422153),(1208,28494080651),(1261,12528158519831),(1263,7188076605747213),(1275,17475179919384),(1279,8989020060222626),(1286,13217241003549),(1290,54362769),(1291,25550480538),(1292,9856644067895313),(1293,8174478147244077),(1294,4582214040905596432),(1296,3681350754518710797),(1303,28491950096),(1307,8246431608559242),(1310,8739762410117645),(1311,4582844745842440717),(1314,54607513),(1324,34274632877),(1328,32794563220),(1329,6415121025106489),(1332,7048439722725912),(1337,7330053753970733),(1338,38401764895),(1340,15969947823752),(1341,8069338562644104),(1343,8597097688388144),(1344,4403688127314588205),(1345,1718831175732067594806),(1346,8600948530538508),(1376,82073),(1386,8600953362370608),(1387,50689712),(1388,2994939759442457),(1389,95861),(1427,17074032593096),(1428,31186573993),(1430,13975596903566),(1431,8174475726312462),(1432,9859946764315668),(1455,66945719),(1456,11547631627283976),(1457,128213),(1458,1389292250501490705),(1459,7424717049151896081),(1460,66968766),(1461,130743),(1474,34290130107),(1483,50691241),(1484,29046950533),(1486,15691842407049),(1487,34290106033),(1489,5119330199421596689),(1493,64072388),(1495,10386271933336068),(1496,8989225404431522),(1497,27432946308),(1498,60141781),(1499,10068163423646225),(1500,34274629279),(1502,17140191948447),(1503,130789),(1507,109251),(1543,22279223282185),(1585,3753198628265556013),(1723,3176173276195987983),(1734,66972862),(1736,13766475698716),(1740,28238771871),(1746,1921998196476869644842),(1748,53842592),(1750,65399961),(1756,66944183),(1758,8988677133927586),(1760,16785837707784),(1767,31333126312),(1768,19662099985433),(1769,125171),(1770,19662509981209),(1771,3068228997557279244),(1772,98969),(1784,56729293),(1785,5992357174729228),(1794,20218434833926),(1796,6274522591290413),(1809,4902736442195976712),(1810,3500680253165605508),(1815,8174891000975405),(1829,8175853869495859),(1841,785430489233037210129),(1847,11698578946090),(1866,34274628767),(1868,2784864855931409),(1871,3536461789303968276),(1879,4402421487757457456),(1880,4402422449830132796),(1887,5992344015088137),(1888,16042292241063),(1890,11839114382980),(1893,7009610039469812233),(1894,6992122648472062980),(1918,9636994643980),(1919,8174891812573229),(1926,20218434833935),(1935,2253679091003568709677),(1936,14037734197265),(1938,24607281800),(1955,10774260350215723),(1960,20218434833929),(1973,65627813),(1978,50691245),(1988,7587727005261271560),(1989,34276472482),(1992,31320526473),(1993,16378902418055),(2009,16036109831814),(2012,1533409089457764889),(2020,33065617046),(2030,25950246567),(2033,146201),(2034,33609554571),(2035,7614489052653700),(2036,2092913037880341012),(2037,16661034392226),(2038,19662508932637),(2040,16661037286562),(2041,17075374771400),(2042,1587346799245663240),(2043,105161),(2044,34288008379),(2045,27836125838),(2046,16383207117454),(2047,49109663),(2048,34279889553),(2049,106185),(2050,11686650724760081),(2052,174877),(2054,7118946850904203),(2055,213845),(2056,13833189533832),(2058,27836910734),(2059,127648),(2061,217929),(2062,17555467378337),(2063,31064168620),(2064,4475677003494018184),(2065,22984404015689),(2067,9893138809500692),(2068,5174290599591316502),(2069,17074569464008),(2070,17075376345800),(2071,211743),(2072,147217),(2073,10351220562611727),(2074,55943328),(2075,66940575),(2076,10351841726713381),(2077,26486067365),(2079,17131724417160),(2080,32139221164),(2081,32805857988),(2082,15691170269833),(2084,201523),(2086,30655207595),(2087,66974367),(2088,199467),(2089,204595),(2090,17143954770068),(2091,34289608370),(2092,27432946341),(2093,199475),(2094,28360124552),(2097,61711514),(2098,203559),(2099,199463),(2100,31317904009),(2102,44124813),(2103,17074569463976),(2104,16455287541928),(2108,5588619561984085017),(2109,22280833894933),(2110,55675533),(2111,125115),(2112,8777913827689634),(2113,215833),(2114,125083),(2115,4758338403678032390),(2116,29044850833),(2118,50689695),(2120,17205419664531),(2122,17208108725389),(2124,19662107328025),(2125,4186954939486259333),(2126,20285677914628),(2127,127720),(2128,9856648229432337),(2130,4205497314038876296),(2131,5912387944550011462),(2132,26759229106),(2133,5912986078204957192),(2134,13081841052814),(2135,25146769038),(2136,130804),(2137,7507624615810182),(2139,10981861083336728),(2140,33347166887),(2141,9892103855810577),(2142,65398935),(2143,15691170269837),(2145,81561),(2147,127675),(2148,17486886589134),(2149,144145),(2150,491976252532953694112836),(2151,146193),(2154,19670830431770),(2156,54628000),(2157,9857679023157780),(2160,739295191544033458705),(2161,64054435),(2163,65384631),(2164,66974361),(2165,17141807285410),(2166,14177456430725),(2167,5912387943879447048),(2168,27836910737),(2169,15695473642125),(2170,11300513693053964),(2173,4902736167321215500),(2174,14041901505162),(2176,1172994738614619863015432),(2177,5922471102452356),(2178,24603868814),(2180,7442766772962079761),(2182,170781),(2183,1533796807164049945),(2184,17279518606498),(2186,109216),(2187,19657938711054),(2191,9714395154229764),(2192,34290103967),(2195,9859950664497689),(2196,7514824228755220497),(2198,29175148210),(2199,13835337804948),(2200,4494115958587740834),(2203,4582421288109504045),(2205,10071468409634321),(2207,3811453721503374023194),(2208,7327705999880721),(2209,17556546616507),(2210,11839114910340),(2211,4902736166918562316),(2212,1206513730503194565161998),(2213,28104034981),(2214,19662099986966),(2215,19670830431773),(2216,15966585245193),(2219,3772057729416629380),(2220,32795876009),(2221,3826243522003241536),(2222,130753),(2225,16798722586681),(2226,65383107),(2228,33471426201),(2229,4087236386372121),(2230,4403726886988241058),(2231,65367705),(2232,17552105897122),(2234,4185333083704415268),(2235,4087238671737356),(2236,50687661),(2238,66928799),(2239,3824198903642761244),(2242,17073756526760),(2243,8950049109503552),(2244,9892312562014216),(2245,738988346639628114956),(2246,83604),(2248,16860072462989),(2251,4583127872523774001),(2252,25009673866),(2254,32936911531),(2255,33347719848),(2256,28507738309),(2257,4475784486135107734),(2260,5047132831447527958),(2262,17556412662946),(2263,33347194056),(2264,11687544079538705),(2265,7050091137651264),(2267,15695471015578),(2269,27835861128),(2270,64072340),(2271,151309),(2272,54608025),(2275,9997661003594266),(2277,3826384948061870212),(2278,813190677333598021649),(2280,4583128826527383071),(2281,14588969297037),(2282,66968763),(2283,9997661808900634),(2284,49903267),(2286,66944160),(2287,66942624),(2288,4511848603484516002),(2290,8810551537900164),(2291,1958820193138477399583),(2293,8988401584932002),(2294,78481),(2295,50687657),(2296,28368792755),(2297,8176613286291592),(2298,2291005065728112996873),(2299,15973969121928),(2301,13449173914914366),(2302,1922071066547606036488),(2303,9575652810562568),(2305,9293627406424585),(2309,21041998489106),(2311,103057),(2312,17274131786894),(2315,15691036052107),(2316,13491067975685),(2317,11565311006345),(2318,31317641865),(2319,2198934745580054323342),(2320,31466821677),(2322,8777706860807330),(2324,65373346),(2325,16655125669509),(2327,3681702601197380137),(2328,4294862994614285867),(2329,17205419656858),(2330,4474127646628019743),(2331,109228),(2333,65352337),(2334,56722079),(2335,9998206727893516),(2336,14252499372172),(2337,109077),(2339,65372817),(2340,130809),(2341,7436158243466800),(2343,27418237485),(2344,7189729393057837),(2345,5992346437310989),(2347,8174478137776653),(2352,33605645470),(2354,1533514919464677910),(2355,2995146326817305),(2356,4265291904989721),(2360,4087236379032089)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29637,get4 s29637 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29637 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d38e865c7863a31e9b666af864a07a474f51798962349721110e18e24443f71038441084c2120ff90362e1836e0fd8ade29143f70fda479098cf6e3c28261084c2124c5931a8ae98263a1a452608421308491e647aa2ba91488f5084c8020db87d2212945e8ae821226aa0061d3927249da4511d3cd0e27c892e38d87de2a18f6a3db8f764188f0a458895e4d8874e914495f2bc81067118d4634fa3f6247492f4e8939e9144213244a0060848b95244cad26224213084881361c8e8661b42131f4945e2858b6604182126258e362a18f663db8e9e3c28816711834234fa2f23a997e1084d45e04187d228581b63a189125f988121e08211244c306517898e8f788d3449a196234484b103a48e2e2942a61a988a31c8ad25af8fda5f5871a76f48030db87d2200951e59e8306450945e92398223a18849200c80252da2ba23d955e9238baa517480326e80e6200836e1f48b66196945e8ae891238d892e2578b31196c40e19688852b7c3fe20282323d149ab0398ba124bce36257892d244c9125ad492f3a196b1204d6b653a97e5200c3760de96791e1cb4e2d487851d1cb4e396450b0dea38d0eecd9e33ba4490dbdbb20db9fee493a02e2e08b865178ab227c8a2220083ba2cf81061d18cf626b899a0d081b26fc9a9a056887a221876e1429bad0eedfee0dba02e493945e2e18a2220089f20ee8745200e2ba23d474758895fe3a18c72589881224b43bb0db8b8628889f22e08ade493945e80b9fee0eea2ba1d188023a1986e622810634489aa07d880a3d1480361c9896623810631ca1de41a8eb249288025f9474780b8b950eec36e493945e2e18a2280b9fee0eea2ba1d1982262298962748a2d0eed8062fd98690dbc36e0ee8bfe12e8b3d2ffc3ba0db9fee10383fe57f953a61a945e5a681fa88b8f6e3c28b3e34389f22f84b3f7fb986e3a187fa61c43bb0db8bfe0ee83fe12e8b3d0eecbfe259836e10384ba6f8945e2ad8aba80a8fd607d88f60c181063918cf649983420dc83ba3db8f0a286a3fd2ffcbfe863836d2ffc3fe0db8bfe2cfd6b21fe8b3d2ffc36e2ff87fa23d4bff103945e0db83061fe8746588988a6258a020dd917d1d1c7462b4436f7fb840e0ff945e0db95fe601953a5a68bf661a84ba61b8e868ae98712fdc1fa28b8a0a3db8f0a2f8c7da295ccf60d0436f0ff840e7fb8a56288896612e9be22ad8ade80a81f68ae88f60db8b972cf96b123dc8f6556436f51781060c18b962f8836e3a198210dbc38238d87de0db4be3517810636f8dc65f88a1a8fe4b9760998967fa8be21c6898e5f94a570ff80e62e58d0e27c8a562ccd2729144a57103945e2958b32547955e5538bab274a2752cccb0e0398b322e8d3869144b330c18af22dc88da2cc4a57039840e5178d0229591e52e5c40e51783fe2e5955a5ac988a29eca1a2bc810607e8a7a4404b97103945e0ffa2ba23d8ad21d18b3f3a196b52b4ce866234a8307e88da281a29129ecd2e26a4a570398dd22c38e2a31a91024e18d0126aca1a2368bae42390964188f122478d4609a498f8f797211c0c31e1c043a30e88953867826d253ce86588492f529957657f910258548ff8ae962523bcb4e26d48d351797228cba1f5205c37a5d1470339188161a487021df85568f046ff367a17a1bf48cf2b4a15921cc54674a48635dc9d29214c1b20e8484b8ae9825211d55e1fe951d1bfcdda8738d9e38788761bf8b163699d811f9ce521f9474728187451f4c7d262093764dc8e86914987d1f4c7d28ae98451f9c38e20aa2420639ff11f4c7d23a4987d1f4ce8e62093764dc8d011e9c4ae6c9476382c8a811d6c8ee1f98df11d0d73284d473f2bc810e1d6473726a913d1ccc4ae7ab46eb1ba873215e857e730473378f9f491bade6a78d858270c46c746486ea15b86c51bac6ea797472f2ad8aba31947276f39aa60cf9c711bddf3a71e85767b646eb464856678a46c77c085627cf469b1a6a1211add4ea8a795251a3c306453909a21da05e1f4468b2d7923119ccc021d4464300b80520bfa31918cc04a87e460b551987e58396a64538faa49446071e7a2d5180c8fe1809cc215a9f0d180c5821599c6917eca522d6459f28388a2263454f1f78e490b2c2ca0e6454b011802a077453b0e0876253a45373048ca514cc7262e04527041963d146c38e1e2451716a90fd144ce86508431b3a1964504ac31a04a436f27789e233f81f60db8e69134c2d685d8f4d132c1b28a344bb2c39be1124e1ea21a448f40e8e8911ae46a59b87be59f42c70b186b5117d5861c895d5116c422531871e1c1950d063cac6063443f8988e1d0dfd7560dfa379108c42253394c6536442310896de1c69701108c70a53196e50fbc57215d99950cccbb680f42e7131806223442df304850e32942db2c589410afdb866cf87566db427b10a842e182407301c9b2907fc48e1bf41cf0419c45072c3f25ac407301c9ec1070dc967db411b907841102fc5b601fd0e20d0407730794f5) (ReplayFast.packedGroup 6 0x86191ae46a94561d79fd63d983423a7848a7f8947d03fe18e22380fe515944a93393cd03fcd0e27c8b0e2d88a6206389ce2908a321f1884603f904a55295120f795561ad895a3d9907626140ff52f96aa03f9671211d52627d968120ad6827f697a91c5ca162b8810a31e88a2711871624848132828ae204288be31e88037c48f051f9c13e21483411d7d44a7f693f9184cc06760445b3718b6e8a7830e81443cb2ba86110ebd6d6116a4922c495820fc84061f983ca0eb97a659b94460de875e5f39d324a897da3d5907e06da492801859e5f1475f2de89f26f88cf65f6a1c20d043af924845a56083f210187e60eb83cb38ea4c21e6813e858931e59f945233d8db236487a2604835634598190ebc45a56083f292487e638ea4c22d883ae0f288027f689623d998124de8e9e205875d200ce3a9308b6249e967e5a9837a06d92a23d5907e1d7a362167895a5a7a0065ab43cb38ea4c233d83420f2846b0dd9fda3178e890f2d27a1b643af11695820fca4921f9846a38ea4c21018b122d891a24fd94520dd9fda0c38f663da8f6e3a790063dc83ae0f2947a1d7c34220aa1610f2cb724688b7a27c8a4a33b9fee6f894725208ae22368eaa36e912233f83ca8d689c682b8b361d747e7924a0fe36c87e64bc92f647647e711695820fca4921f9884e217813e2049fda0c38f6a3fb8f6252c8dba42447e783f8db21168b1256084060fca4921f9880220489624de937e7c5481349f927a7c548036f880e6209a3b247647e746891a67c5474f2b8a3991b6ce3a33b8e5a338a35a8f5445b5b5a4921f9950e20495221d394ba210811a3f6953e38e9fda817902a1e68f762dc8fe21ef837a200886a11686da10493ca2e085322ae8d262a095511b6d53e2b88a6229286561b6954623188a27ce46db38e818e28fa0022ae95526c68e722368a0217f8f161b69e99200d1ee47c8d4634f880120acdb28d687a11d3e4921f991ee47c874d204e4921f991ee47c9f151f9c812211a4920ca846a20a8e4a1f9484792488324bd92f27c548331c295b6495482b924879a32597a5204e492218883a38e9b1a8ee8e7a2ae8dde37983fa3498b7a03989f232592f25e994465f6837a1e69fe241b97cd1f9d66e2c0967d1f2dd3a7708a6677447a34488ce64ff4793890882a2b5a1591cfc82a0e387910d5c9fe0d546e359996360b59fd10f2cd260399b79072c6460d0418f28f8b7903fc30a1c280fe932967503ec2120f280fa06381ca560418f61786e2617818e5f88b124e693962e08406517873e7c598211cfcb7a27c9fda3d98e9e0dd879a4a887d26f8988a43d8a55063c18e61743cb3a483c9122c37a1e683ad0f2c2121e880fa0848b1256083f2101945e5a383762de8e3a4d293465b597ba0c3873e5fe94ea3d98e9e5df83ca1f492a2450941a6148d2633984890f2ca366f898360f298511e8ce86618473f20983767fc8cfe349985245081fa34787d23db9fee3dc8bae60d413f1e88341046c11a40d40fb03e87e603e813e1cf939a4e58e8e625874f38e883a5df97611cfc0fa1cf813e5ac83762c88f6e3dc82121f298223a398968ef88263d884127fc8aba907874e33f8b7a61b988a28f88321f447cb0dd8b22817902a1f2939a4e5870a1e6886a3a3863e3518d3e625945e9078fda200e1628d69fad1f9ce92556473f03e813e06397e11b8ce8e625418f3a396d6625413f3a480f904bc2325969ff503ec21254b985e20097ba3a1986203e87d204b87e65a3818e517841204f903660d418f0c2a41e60d8c720638f6a423a29a1ee874e7fca046614418f43095b6436412f03e87d2084985e3a1986220097ba54b8af6063945e285813e60d812e5bf81020f1863a3cf8f0a711413f31c924a3ac913a04f418f5fe985e907983631c818e110c3fa8be418f617968e53a8f6a430813f42f90d903ec2126178e8661888025ee952e7fb98363f6813e33d80fa063945e492810628681b218ba311063ca3e1cf413f6179fee60d8c7238e97ba2bd97fa04f945e49281062868f323cfa05e80d94ea110891e5a398522358a22259a02a2e19a820f38b5904fd7fa38e985e5ee871a370830a4d2934628f924e2de83fa2ae968e448a3ce53a8d228d68f6a3fb9fe235b86e104bcb0a084897a4d293462e0841238e906620e97622b58ace39e8c9a06383ce04b838604f88ba2524803084985e3a196d6618474f2098a3234989ea2b3a2850f9c3fa0f9473f3d88aba2de436f0db89e1110caf6041a1550fdc73e0438ec241a42136ec821223f821248d923a914894d0dbc1f6817a22d084c21284683f60db87d208494b61ce8846110945e2858356553a00654e87f25cb94d618e8c0e31e9c463bf8f063c4a05e418910a5b08d52399a2990d5c1b62d9895a2628355110e48e3a195590fdc2120fd87fa11096b63a1a18e5ac44430db87d251782121fc972e3918e5a305a36e0dc81b61fe8b660c1914a110a006303815a863836e1f4945e28581b632b8812)) (q (ReplayFast.packedGroup 6 0x6d547d31f49c75254cc12837425f097825272d494f024a2050c9c3261be40630598061038c23603680e124bc00a63e49237b29eba2999d51247cc2a24a913d091d4164f0810e51a42430919aae0909ac5091c2460949bbd13ac4fe18340db0368235133c4ce6e484e27df44cf13a84e66dd44a342784ce1289b29071c33e88f4063018823e0714913300808612a80ba241975e70248ff02d824a08041c7786a37e07145af5b18c2907ac2a216b81e923dcef63b28115235cc1e16a9739234cc1a87948cf4f494920419591231e01e1a2466f157866d149c10214948bf4f981ba58448bb192888522be45e5bd48ab6f09bf62999c0121fd756269a06921ac0fe612983a42d9855215cd2a3108521214dc9a79185727bd48471578845213c0fe06c81be516484b7999cbe15c9f09211d0e25daa09920fe0c633e47cf1f3a1d50f2c63a0f241ff1ee81fd20cc80a0ff887d20ac1b65bd481737b8fad204df2a15f9e4507fcdee07f47e76d59f3e2419f391f4db5608f9d011f1ddfa72e473f009873d1efcd72530479b1c395051d7c82639e8d26039a3b27c5473f25aa39507dca2225981f5198c10604294dd124cbf222a448327f898911ace521cf43e708495f10e4cdd2324426b12f9d95083c9c26bb824648241cf07ea31504fc3920e5820e120861503fce9203f813e03e883609a821a44f89f204f875e36d8ee25d582d22278316198a2523c081ce80184920f9879a1f141cf3a381cd0bece8e558426b20da22a2be813e45a87be0be83fa11a91a209a47c73a398290bec8420be47bf2be916a88a913e04f884228f846a468826a104432320e8b91007c322007475f2be8b7a36d89a65d546633a398850f9c1b62be8b7a27c83e5124ce8e624446b3a3948d073c13e61d956218f8a1607343f72be8db65da86d50f9cdb622b42fb36d97563b882fa04697650e8c6620d0431738e96c509ac83a8b8413f04f8b0604f826a36aa37a0be97562c3884288a913e104818e4ac413f223826a03f83e60c58b0e874a18e0fd879a04f93164c68d9e0e843f791d945e34389f22c38e8e6d693a25f9939e3758dce2589fd61f483426f8a1c262343e7343a02e2c3826a03f8842104811a0638a321f483160dd8d0e27c8e8e924a3a25f9955e61c988e0c39fda1c28af20fd8f662a497223a782d28eb8d9e0ebd4c20d043179248e8e5ad426b03f89ce09a831634343ab10ca1c50c5cbea46f80aa36692b226991bd09ae18e827a186223945e3438e8e5f9955e609863e1ef870a0c2837a1e6886a40b90323a7a1064a8a1421f48a3661c41f7208823223389e1007c38e208a466007412f27880e503fce8e0eb80fe04b8b122de81f6861848e0f9982a5ae948e0c5826a62143171e680fe0eb81b674c92a26248f5628a907e167987509ac1f60eb80fe04ba1862c48b7a0f9948e0c5863e5ae982a1f0879a27c9fee288987662481fa0f0a1c22048efe5e7972609a80f279243170eb80fe5ae982a1e68b625fa846a258979e33d988504bc1f60ea8e8e07d83160cb882e0f983ae03f884260a9562523837a1e6812e124987504bcb0a04b9fee2de989248689f241b44930eb81f603f982a4168f563c28f52841906218f879a0de8f96041a21e286913609b972631a81b2594979d0f9e3da07d831644683ab3a380fe0eb982a558904a5ae43173a380fe0eb982a124956107dce8e03f83ae07da3da5238b122de89f20c596ba210a0fe35c83aa48681b627290d66248a2a61d43ab03f83ae07da3da52383165ae93a64ea8b621c08cf65fa846a5e741f703f83ae55880fe0eb83aa5ae83e652382d67ff88325e787e65fa8f564a2a15e3c2989207d8a0a1f646b72849cc5145cb6a89f449393397e9123c3760de967d0eac2d60ea43cb284810a711438b31583890e8ccf291240ff0eb80fe18f8e8e0f283a1122c95220543cb367a18e6d6a13e37583ca1e68e5a301932a4c9a2210f2db5a373a186863888e1f1884220f8d9e0f283421459f350f2db5a3738dd6367a17a861a18e22387c684f8d0e27c8b6206c83ca0de88161248f4a3d48f56817901e3c2826e03ca07e0b4848a59c90a28708a9a5f78a2228a97d28e697c9122cb6238b87064a092865918c9e7f896a236596a90f2c82a5a08f660dd8e9e3a243a33a3863e36783a21e6813e3968e3e12243a32238d9e2c3863e0e88e5a33d8cf238f848a12383ca4bf92fa912448f0de905a4a895490f2cf5284183ca47e91f6912448b339a18e12295250e8e18e2238d9e34389f218f8b620d081b212395125ea82d62ba8a6e0e8889e03c810204196ea44197c9123c34206ca18e3678b0e18f8b621ad91fa47d95260de88161ef8f56123907e1c18e2238794de3758dce3279fe2550859e55246b70b583ca7f187e5122ccf233da18e3678d0e27c8b0e4ca93266059fd68409cc63868c8660240ff0eb8e8e03f43ab27d884e0dd8b620ea8f528418aea318885686d40ff2d880fe8b79b5a3758dce863a476) (ReplayFast.packedGroup 6 0xd4848e0d8832a13496a659b96425ab8b6606d871263c8b2d134d2525b2981262189d261e43476ec8d1652393f64f294465078712354431b19288761eea2f28ae9bb204c8bd60848cf60d184f2123831a35c860a06d8dea3398a168018b710c6c48e33d87be11385b230a85120c6832a5a9966e59087121344513543954652e94da0c381b65b2863a0b491e113cd5e255e95d6346960e84c8aea13c8f6a35ca1061ef83c61138d010d1c64a21d87ba8bca2ba6ec81322f58d164fd93ca51183467dc8d7229a941d13cd5e255e8d1a0d4a1328018f6623196010d8d50e52e95625548d123a94353578962a55e8d1a58689d284c434734593f61a393c90c6c2d649483063da96ca84183465c541330d4a2ba2f59bb2192a2f220c8ca630881320c6844e1ef8db61178d8a08441336ec83528ae864a20c8c22247a2f22f5872a04084f20848afa44f8db682187be3068cf623481320d844f36ec83528ae864a20c8c2224781021ca8af6329a2f22f58b620b586763cd8f3e8078fa61178a721ef8e0210d863a13c43df2d88c6a37f8d7a0b58c763ab43b71ca9b7d0d8db826df43536eca2ba2f5864a8bc88761ee836211387be35c8db608483521a383de31a43533478d164b393ee357a1320c1871a0d48f690d8c64a21d87ba8bc9bb28ae83b63408cfe2bd83621c68e865ba43b78ae864a21d87ba144a2f26ec83b62f58a2e0dd87820f7c8fa3a183dd144cd1631a85122bd872a0d84d4f56a8e0253f4a937ca8e0e7d0436356c8d4e2a4435b11394c28ac90fe0d8835a8f88d65366cb8640d8a452cec2d62ce8de9362d0ae3aca24e3a1967131adbb233a491f3a193f90d4caf6430a1063fb8e1244983522478c6a8a88d0133cccf236783aa84fa4521ef8bce039844e8018ca929ac44e1efdba643f445f35c8db611743df0c3952652b94ea3d98f6a807906233d954a5b291420b495563b8a00608483de550911e29a87be1984d87225889224f4d83537942205b96450d1c1020d14d7b1ca87125114d6f0c18f6a841834535ad4563a194511e0c30644987820ef4d5f3a195d9354d45238d94463a98d523448af2520a00651c4d5350e8a927dc8d4f0b48ee20844d2334795e1346d3ee52a4a2f4fb8d163478e86040849e346957e31d8a2e587a0068804d1f3a195e5346c63a4f94d174f98e864f84d035668e865674cff5368e865374ceb3a193cd339d5464f295520d594b9246c1fa2464cdf144941d335caea29c4c233a194bd2f5c7f27ba4baf27a928d2cfcace44849fb36783a91e4c21e1e448cf08e88cd25dcb5e25d426727e82652b8c17a2cf494f2b8a14d04ccbd604c491f1c68bad09dc71e308417709d8175234c91e82c471713e894d09ec9b2234413f09e813d0bcc63a1c5423303f82f108ac23203982292cae3324384b1b31a96c11f6c1be33585091f5ca0a1f6413b2c681391c3d57e03f9695122c62e0418a1a122446b10c842e11a930114ec7d614e445f4538211099c62e06e81fa25682664158efe2caa2110bcc45e1c1870e566413b0c782f204e8369076c30a37081d9335e21a1674ccf1c4a351071d89a00298b1019c06607148cf0ce810223342fb0be95312dcd0d654f4b2f14590728024b275b5943d1f6c1fa0dd81b22c987d9246c8da2bb8b720c38dc22cb8919329ce8655f447f1c2959a11f95d5326d83e3a198390f0cda239983c1325c37607e8d1e81887d9324ce865494c6331e9ae1276ce8e58a49d727589d9035c0d680a4a2f28ba06231843277e49c4a0c943472ba82d60d14c632828f81122c1b21224c5f4cd80fe48a4c575a180fe55b4c3f07e9669308c33a43187125ef4c0f58a95e21f79579302cbba5934bf72fd94b92ffc3060dd8b620b5a04e3d34bf755887de5484baf370a0f12eaca1a8a04ba343184210f9c0fa0f94b972e58102042953d2e5d47204393c92e2e3ea5364b371989711014c04a01449872618b352dadcf615c9ce92cccb326ab449301b84912cfc54a0e64b377e89b8e2429f952ccdb3e15c9b112c8dc4272e9aae03a9cb12c1c56a72d412f225889a04b40c700d80c52c0cd3e72f4adf1db86152b4ce561b0498b6659a0215f98f9097c98a6b1425b2b4825a7cf825e6e3425b095825a6d54ad371d825e6ab4a9b6e484be7df4a870409b5505dc5b205d92bd2a0c74626d492f24b9a0129bdbd672c8a6673040530148399284cd3a3539f450fbc0020fb98f927dcd3a77149eb3629ba5273de6272e85727c149cb7959efa15c9cad07ac9ae07a495f44b9bf1128c95e1289e951e8ccf21e844cf1339f427ca84ee6d549c32709af11f4c022762424309087d1270dbf208f9ce1033c0ce43949ab15781dd257c4a22579e21263d29a68e498b73a84aa73b49872619f9a2439b89261c9022419b91131c4c67989b1213b9e45131c4c613584da6e444c77df84de6dd4073131807125acace25b44c725a84ae1319b1125ade626e484aa7b0496338f8c0633347632be8761257c4aa))) (q (q (ReplayFast.packedGroup 6 0xd6c3b66ec81320d085760c6830200c8d9e1ab83de21b90360d68cae52a9b2276943df0ed9bb200c8d9e001865a34683c7340810234543b704c834215d831a0c08032309a08a36786a61ab9aea6ce9ad221b83fe0e780066d0877e3038e0e2499b4d0d6dd7e74d431b04ca07600c8c2685f8462009a33236d8d9e1a987f21e183023328cfa26d89f21f2837219987fa196a11a1bb9bb214a861e08484360d0831a1628fc23f1a05e3d685923c3835a0ed959a34695d63458aea0f143b791f8cfe4f284ca54f435b0d6a47e33f8c2233a88fa132a1aa550435b3468d0234593b6449431b1969bb204c803236d82123098462009a17e8228d9e1a98d7281d83421bba11a3328cfa1f28602199868e1b8831a0f78d1a0d683b50c6c31a57594aa0d687126df431b06c948e4fd93ca51187e20c646e334081b2337468f00c8db60848d9e35c868e3408cfe3608e868fa468f2e583de345810234643df04c834206c83dd144ded20cf9d55133dc8215d9ee1125c4966a9430322183fe04c834200c8c2685f846200995ae8cc888621d8db6084a08a36786ae35ca2ba1ff840a196830214486021338cfe1a3a2d658d460332b9fee8c245133408d1634686262a1430304c8342196888610283023408d1634686260408726125c5766cd430304c83421e78b62254868e1b8403304ca0760d08c1e836846245e80260298a8e00c887608484d21d9a331078cb962e2403304c834281da0da3078462029802683fa3322a3821218083fe21b8006196840a3968e3e01584261e08b4645e88aa008a08a0cc897a2a08a3612588160788a220c082361449d621b98c0e6c8803234046e704c8c1e11880a681d89228368a6e04c834206c8b6235a837a25882d62ba86e675b8262759496331a8bf5144c96215d85121e781b235a45131448d16340823e0d69b4d258c95e2588d1a3458d02233835a6af49631e782d6254495f6f69bc66a580ea6f74953324952122ac86e04ca13e1bf8bad1f2ce4604c919e50b46031f288aa15d9da274d8a6676a44d318084d27578a6e15a9d5a2999efd249ccae8cf84f37fb8cf9134c4d213c91e1010ce4601040332a68921007c032007491f00c8d8d0c9c0320c9491700c89611f3c0321f3432300c832104fc03204f46db00c86d91e8c0321e843bb00c83b91c0c0321c048df00ca10110fc03210f422f00c822d234c0322e448c700c8e9922ec03225f489b00c91d9225c032914439300c8391224c032875480700ca3590e5c0320e547f700c88051e0c032888476300ca1651ccc0324ff438700c8385191c0327f845b700c9fd5151c0322f9405b00c8059146cd2e6e444af534953e31e94d9113c40e22143f31309c050f6c4da12b9c3d0f5c3d613687310f5ddf21309e450d6c49e6c88c7a580434f7858586719426324282e5078c95285c8b9e32b861a311891608d83d6249414b7b89c621609f0501fc42e109899601f412f07e82625db40e71619e11015d0fe45ea456118404f00c8da62c3a44900cd78e00c40431fd851900cc056039803201380423a181e205287622888cf6077812e2e141e30398032013813250a88de07787624e0404301080e600c88964df92421d88a2280a8cf603f8b868a2840e4d4414b010937e3a49339015cbc22f38042039a00632881e20d680fe4d493323a18c72283935a01580fa858920e35c905e0524057010889200c80560bf834e03e82d62289d790d6c0424908e9248841e325e8bda2f0813233e412f0a7827204b404301080e628c8d0d010c35a07880420d3d1d603f91b5010c35a05280420d39222078a02e10483da2b6434f0b4889203f82d62a29349052d17203f918d010c1e2039889200c80562f38bc2010834e05283f248181028b2a3760bf922632a8c610fcc04200c81e20d3814a0d680fe4a581020fc434f07880e600c80420d3814e2c58c9e28a8d850d3c35a0d380fe2a783f30d681e2039889200c80568b2a3760bf93326b68a1a8ad8a226b7434f0d681e2039889200c8056013804248883f2104a2ca2c3a3765de82fe8bf92264848106286870a0c29ade0d38a2248b43f307880e62248032015804e010a2ca2c38b7e8dd82fe8bf922e74f92250d6c13200c804e0778bda2f0876233e41e380b83f207887620398bda2f38bc23438a2a33e864611385469308e561e0a2d22258359113c1e216d844e2f38bc21e046472f080e60788d0e1d88bda33e8a2a2f386461e0ccaa84f47630398892226a481078cb1e03980320139be2078469f1a786b919dc9ae2de46672d48a3626d401f154801d192c0fe582463b5ff80fe578460b4a480fe480451373e965e30344f31599bca2999c59134c58215d9d562999ed9123cc12815436344b9bae25743532cd94210d1caf2333413304c840e199432b4b88d610c6cd6e494413304ca18e2238cf104cc1320ff88b904cdbb204c8bd68ae864a8bc88761ee831a36d8ee25b197561ef82d238c889e33d844e16c87628018346) (ReplayFast.packedGroup 6 0x19a8afe6ff8d2e50d49ef04c8a060d8434f0d3857615b9c2d275c56e70146c71b18d4277f491f1daa129131c0e6131891e136856e2a2491f24785760fc84ee6a7491f2a284ee6c148932479dc90fcc89272643db243890673343d70f583da16185762a284c277943db22483da0fc49cf1648b5903bcaca2b08a5e03b49972da89d1258cc1e0298461247e4ae7699bfa15ba0da761444f281891e37d8132258865a275844d258c00621b89ed039c9ce0398576265444f29a891e11381322a28a862588d2e0ff8a7217688792a2de0271385867bd496304c844e29a891e6ec8a8634b8a7206a83de19489620844a8727385767284a737e085767294a6b04c9bb224785968ce83de83f85b628bd2e21b049633a18df63808c76258491f04c891e281c132196a49d1cacc1606a444f04c872a281844e9274a071ca8132247c07e02f83321568cca1518c06247472b196872927bc5da14c472b37d81321ca89d71948525274dbba6ed856e6ef48cf51095ce55a93da09995c91cac13292787468ce87291d1c1321d18e0e273474704c8746233499715b9c291d1c13216185768ba472b04c874621b80069279bb237d89524ef872a19486e11d1c13221e8b8236685da2ad85d627b896e1d1897f305a441258cd8234049532549cd63819ca1254ce02542493331f9b65249dcbe70b857a72149237139c721599c99247cc1654048df4998b791f1c7c6133c8de16085761338e0e7b447c72a487c615a9cde7c148df2379c721599c4d237c8de383891b1599c8123ee49e63e898e4ef48df3839c61233ce0e70a856e7184893713856e70548838b19f7e3809f85039c0e67184873332859920fc9ae92748333658f3a167401f10b801d205ca0624643470c2834505dc09e05d459b166813104fc65604f45ab0ea85a91c3d5fa381913e45d83e6938870d108d13e0f9427710882322e8827654c47cf1f39b5d1fed83a03f960103bc0ee01647231c8871e52a47d315e9e791f3c57a6c5468715e9e7514fc5b602c401b828a0b61a086860068ba614f47cb32e817215047b30e5878d1ead89a2d647276848b59035c6ae1448725032c8f208e833a2598a222ea80ca275814d032c0ca035415723c8155157c7325c2432f1ec80fe1ea422f0cb882e842822d077c55e07744f315784f1180c55e180405715780550d0c91e0d0413304c83411ebc55e1eb47a3157a0891d9c55e85f473f1578ae11c4c55e82046e71578cd11a3c7a20d0467b21c8341199c55e8f2463315786310ccc55e0cc464f1578679152c55e15246271578f2916dc55e8cc45b31578b9906ac55e06a45ab157a2d9166c55e51b45931578cd9162c55e43245635948341156c55e2ef453b1578bdd149c55e8c24513157a0d1134c55e81d41971578195132c5b60d044bf16c834112ec5aa0d04463157846112bc64e0d041ef15781ed129c55e156449703c92b5116c32e166437f36d837d0f7cc1a36b97550edc13291b435b1a986a213441df1f481de0e5817e1e242471eea25906bc00206b8566158999506bda0215b9985067c19e06b81320d0a2ba11386e1067c19e01f803204c83424388cca36988de6d6803204c83420678da601f88924388cca21d946e01180260bf8d9e1b041af00c81ae22081320d080320679fba43841af04c834200c819e4389fba09181320d081ae16180321609dea0678c0666190e23328cfa21d9e1e1fc84be3ca9b0a395893a24c8a81091c1320d081ae16180321609dea0678c064388cca32b8cfa04c834206b8586160803206790e2332807e21d888678787ce51b84be00d80261cfa2ae6c241af04c834200c819e091835a06b9f2a78884d613684a66d59c5e7c89e950d6c1ae19695ae04c834200c819e4388b2a062898a14a9bb220ca4363ca824238c94024fa853a501424704c834218981320d0803220ca2ba1969bb215f99920d681b206f94224fa93b25049fee1b8815a50381ae12e9b122bc940209188da116435b04c834218b93d10c6cc4e14d416f05b830312585821599aa105bc16e1608576144416f1c985660f740330d6830204c8032309a17e8228d9e1ab9bb205b886e6fb9a9a6f0903632b833e12b9bf905bdbb20ed835a0c6813200c8db60848c26118802a009a17e8228d9e1a986ae35c8342001887a1df83fe0e6816e0f1cd1a1e7895105bc16e6aa9aa26a59ab21d282d63478c0d05bc65a04c834205b9fee13282d60f144cb635883d05bc4ca1e78d6a05b8525132c8ce34543df713833e6f243b70d6831a0c0813200c8c2685fa08a36786a61ab9bf27149c927269bd66ab9bb221b833e001877e72b8756254435b0c6830204c8032309a08a36786ae0d0835a6ec83b621b90366bc9d3a76e8cae0cf84ae92b43b76ec813200c8db60848c268228d9e1a98d720d080061df865a1b883b606c8d6a8b58c6a4f243b71df8d223458d1a04082bd0d6c31a0c0813200c8d9e1a986ae0d085760d6879e06c839e74d886e10380061df8d69)) (q (ReplayFast.packedGroup 6 0x68e9a1e63d874a05a832e1129009006c01600286ae02c8002107842629684ca30b80661a880826869a0a68099fa356888a2fe874a0cb90124028fde437801a7a38cba9259a0617f9a15020cb462d2800a1a880161ab80b21e3800212f842629684ca019840204c80a61bf80d202084e613884b262a99b663899ae66f99c624e885a05440832b18aca1be800204c81221058c86020827624e835e8e0412304c8ac22b18ab2252893e389812209d835e08c940a22b970256381b665d8e0a64140d32d18b4a00286a200580b21e3800212f842629684ca10081320298ac22ac8c4e316894a24f81221c5835e65d997234da4620344153670874a26097f1020c1720209a0263e99b662f8152699417363d99fe66c98ba693815305a84b61dc408304c815202098ed054cb462d2852a1e3874a05480fe216a49657141535bb97a292586ce13898a9020d9fa62d99ae68d82522168bed019c4ba005c00a1a886ae2b08ab222f80161fd80021bf86bd005c00a2b08ab2258801614388d6252401700286fe2b08ab2005894a24f92620a581e6928401700289621bf84262b08ab2144841613f89421af8176183400b1bf8b4a2d18ac22b18aca2ac824e30986a60028082252a0220058066054865e1698766000878e67f99fa13f8c9e035926a1d286fa548879a545415300586fe05487f61af8001054c066005824e0208ab22b089422528c261bf850e054866e0aa88ce63641532ac8ac2020894a1438031019c0162b280828088ab22b0894200286fe68088fa0aa9971005c00a00584ba680401710081320938aca020a02200286a62d28b46054865e8c880021e399fe64f99fa62c926a1d2951653280fe1c18016019415302c8b4a0938aca020a02200286a62d180021e384ba67f993e67e98ea49a874a0e79499020c00a09386a62d28b4623599fe64f9a0a68099fa020817210080b212f80021e398ea1d2839e054417309388d630986fe1098ac22b187a214484fa06a8c6605880021fd92d6183415304c95de562871e1c1a23e005c01a3c6400b09386a613a87aa000801600240d321684e65bb401710992d610784be836856614484fa6529a5a6989a2264999b6020888a0ae81720348151002cb462d2824e1a987aa1e3800213a8092002861e1bf8b422978ac62b298ee63d892e1fd874a21680d610096ee09f832600584761be47ab13a824e30986fe2b08ac605880b290e87a213e81aa31944eb1bf86be0938ab22b08942252800a1878c2610987aa63e88661d9841605d84e9219d8be68e84e22638aca8088132100886653347ab2d18b4a09386a61e380022b2a0220028b42159840224698ee63d98d61ea874a138833e532491b000856612f465f1bf865d233c59612e8576000427f00298f613984b263f9f2263841232d28b42297812209f819a01646ff28d86fd22fcc1e23585aa252484300087f71fd98fa15998e91fdc57615a9a011bfcb422b08ab226d894224f851212f46f7084952e03f94a50fcc3f215d8a8919ac56e637419f0679e0a1618a2d113ca8e262414b052857615a9f41103c9d21619ce5067c9ca15d8a2d035c13219a80d6067840e14e844e1948031113c13211388411adc6f615a85827bf419f067a13e035897e19a8a0604c840e1ad419f281897e035813202f8c1e0cc86fe19a819e04c807e1fd840e210c89651e435b0d680bd1fdc13202f84fe1448df6810911204c807e3a188ce21087f651f88bd233c8ce7e08d3e7ca48cf16085767b4484304c83fe102a006233871a4ef46ff281897e02f8c1e06a81311adc7c651e43d71bd8566716426b718891a72e40d703586b61098895035c6b610983d604c83321e081aa25f866a28186fe16b813221b892200c849e39686ae1a9884214484fe8d788f2035826a34f8a4e719426b1bd9bce71b9aa670e806e09a80ba7664a4f34f856672f40d714486ae035816e2c0484304c87eb22a87e91bfc1320f586b600c81aa25f8a061bf88aa194884122ac8aa1599cba34d9cbd22adc6634d9c61210c13228186fe0f581aa1fadc8234b9c851bfc1320cc86b60b788751adc6b619481320f586b619a886e06a96d225f8a060d38d3a53982aa0cc8d2e0398b9e37d9b9e28b8e660fc88423a5916640686fe04c87ea1b29c12367a18e22a47eb04c884251297d21faa00609997dd28bc9ca715856e70746b7281897e02f43d73058c063078bba2ed897e19a8a0604c8a4e02f80e621b8da625480063508d2e539834e0aa8d2a17486520f5941e5c5959a10283de8018cfe08486b65c3497f25f86be28b497f332897e04c4a2f04ca0fe16d83b619a840a28b4a8f63a857a63748132a3881216185827874a8f71c9c9a15e9c152a1ca861608d4a34d9fa52a1ca7234c9f461619e3129cdf3e1619e2919ac886194813219a8cca91086be281887a301813216f85f2717819e34b892529ac57a70849ef7c08b067cf484b15d9edd0d3c34e212466b221813227b8c1e06a8032281850e) (ReplayFast.packedGroup 6 0x3c81fe03280fe61982fa08c80fa0f7a0060df421b2d980fe25689924208f5e1bc837a08697fd08cc0fe0b58aea09187fa8019fee90798560a5984a019895a1ed826635c837a08c42470b58b6203f883261281fa35c914e42990ae80d8f0a3ac8f5e0918066286810650c826e35196c1091c0fe45d96920dd83a507ecb6203f8e5a3918a565ff879e153969245d848a02c40f320d80ca07f80fe619a3da019a1865a481fa6128356615a00632680f206d80fa8bb87da35c823383f97fd03cc1fe03280fe619a3da01981fa61281b62c48b7a27c80f25ff8e463968d7210540f307f80ca03f98668f6806607e984a06da1865a487de03c8d2e08c8f6641d859e0f5423306d80fe86196920dd83be2a983d6167902225340f303281fe03f986638da1865a487de8f6806607e984a0dd8b122de89f23a997be0c782320ef8aaa39a9152455915a3a790623c286f20f282d25c0836a15880f22c6423303281fe03f986638da1865a48ea65ef831e1f7a3da01981fa61283762c48b7a27c8f663da8f6e3dd8e9e4188f0a45886f20f28e6a0b497022a58aa20da849615841fb07f80fe2c48b7a27c80ca619a3da019a1865a49be261581fa0f08efe2f841ff03289da57d80cb3a18e9257e8e8637d8e920328c7260f9fee486a006616895a90794663808e0e3508d2e0d58b6606d9696264a18641c907a54d9086841901e271914e2a980fa9219661032cdf63a48e8657e824648681fe801a41e6169466032953686183565a540cb3a18e9257e8df6091921a07fa41e51981b640da00608c8b0a03293560ce84120d480fa29483de0d0845a5f08db63b8a0860b4889e46e8de23cd435337d81fe90790360ce84123a18e92519a00661695fa091921a2d982d6099837a600881a83fa30e5f08d721c68ead099c2d62928b661bc8dea3d28d721458e3239641ff3a18df6091921a3a495fa3268a0e0998352618a34222881fe3968e4660083e20eb81728f683fa28c95365a59fc238192d10ebce863a48df657e82464868c9a0d4986207f8e5a39198020de80ca0bc874e5c182d20eb43e32e1958228c9536470946507fce923a18352618826637d82464868c9a2838d7225d81fe2e1958228c83e254d41ff3a48e860d4986237d8c9a091921a35c868a807912a426a05e228a3420998a0e57e83f605ca3da0fe8a3254d96962de9fbe43692522af8cae7f981fe5f043f73a18df6091921a3a48c9a0d4986235c8a0e41795f90d4c2460fd426737d8e923268e8657e82464868b6661682660cbc3f603e4267236895a2bb8a0e228a199091ca56032ce8637d80ca486832e35c8e9257e81be091946628583528619696099985a8018c9a105d0d60f5c83603e43533a18df6032921a3a4832e091946628595fa06f8d7254d8af636d8b3a61842473a18e9257e81be35c8df60d440cb0cb8d723a48e8657e80ca05c929e28f818e45d953644f969661883060f5914e31b879e42697c2600a05e1a482468a640cb3a18e9257e8df67fb8c9a2bb935603295362c4a1866f8969661687d6205879e5f0870260040cb286862e06c80ca041826e2009859100d14e804a47d0d4e41e3268a0e4358db60f9432f3968e423918352168832e9108c063079dfe92783f307a829a2e1432f0d4832e3818e863a48df63968e4660089ae19d9fee44f8b1232695fa61895360de879e2d883d60b586360f8c10651943533a18e920d48df63968e4660095fa1e783e205c8a3e0f584210f8c1b27308e0672643d757e8df649383fa1018a3e5a595361c38bfd0d4cdf63968e466008e42910921a30195fa1e781be72e432f3a18e923968e46600935689b8e427ec8c06245a4427ed89ae34e9fa9067c19e272432729c9c7d0a5d462282985509fca0a286983109ddff239d8cbe1cc40b305c82764f7a492518a18602c4277019831651940b351780b28588d729348b25079c6b60f5410f21381e5040c35204394760409541093ce46164410f0d4866204380b108cd85a51989fe61341e74f781ba57b419b10b855615741770fc885105cc066519416313084ee6c0415320e8e7e39d85de90841279278131048cc3e5ed4113113898a160858666140d37599d6a2609bd502cc0b2019a2ba4f340b34ee80fe4eb406701980b23a3918a22540b30198e8e3a19461019ce8601980824f84067019808327e8895019c3b65178e5e3a19bb204c93ca019a10a83f8d6a1e7854e4fd83fe91e8abe0f840673978e866ec93ca0ed8d72117909a817806635a86ee84694468a793f5019d45e1818131006c126016401700587ee12e8c1e0028b422b089ae0a8817606aa43d005c7ee02080662e388d682e84ba1098a5e0aa841219b84f6006845208a8015020c066294800a4038b4203589b60aa83fe2888082235842600c84f6114801a005408312e8c1e194a1da11840672ac8b81005cb4a2d08015006c4f61438ac22b181621718c65005c19a03b400b1fb8a52044801600286a202c84be000801a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b640cf00c958e033959a9248e8e56740cf00c8e9256340630e38625016c936018812a01640630c482ea0da405300c842610b8051011c8061a3403319680d66ec80320ed800601888761ff887201185520ca4063035803200180ce21b83b6018821233b842e01080828ae9fee6ec897a04c865217185ba0568cae1cb81622de8cfe34089a60b58cde06c895e4b885b683f8d721aa84020dc942d033c5be21e4063035803200180d600c813205f86e619d86b22ac826d00ec006927403300c80d604b972e1fc84521158652221840a203880a8f7849e04c9fee04081422dd899a03381ae1788522018803600e839a081406317885ee17c880a25e842604c887201183b601082fe0cd8c4a24b81c60188d3e1609901018da1664f99aa64698ea0e7806106bc1325cb87f2194880a2038886102845204b9fee04081422dd899a033a3de21089a62ab830606b81de011823609a85fe32f8855077c65204c8842114845610982fe0cd81de1ae426b18384fe05287ea09a8d2e7d185767b941df0ee8d928d1875a14841af00d803a4ab839a1ae818f3958b59033c0c6053803a0e685b62109f26033a0c63148d29050dfee11484561948886102842604c913e343a3962d3819639680421ab848605085120528d463509c7e21289ed050c522123814228489ed050c16e0f1412f5cb87f21948886102880a8f781321cf864e152a49e060812e8e9883e2de92663958e3e1a7412f1cd8aad040dbe228889662bea395023ce5209d40431e086463648e59001c00606383420d880070639196010810206380be21b8006295819e05d9bb20ed9fee02083fe19083ae1a5864606b94e6288812e39686c20b482c602381de245874613186522fd970e590941e0509719077c1de02f412f295810206380be21b80060ed9bb219083ae1a5864606b94e628880820ff9fee0e98e56372837204b43af06383b60409bb219083fe02080be7fb804221b80062958ce20e987be39588ba06b94e63728a220dc83ad010c10206380be21b8a56338a0fe8ec88ba06b94e628f8a56040818e02f886e0018ce283fa3b222e81ae5398e461e28372010a18e6ec9fee28883af02f812f04b81df03c8652180412f02fa05a194815a04b41af3508d3a0398c420d3410306383ae83f8e4629583b204081ae2478875040c18e0eba0fe29583b210ca18e39189ae21b829a077808a1948102180800e3509b4e6e4856e6c743b31ac877e21b80990ebca5606389a26ec91960ed83fe19d854a1cf92668e98ad1063c18e01441e37e89f1e15b9e7d054c9d22658576103405333b8ce229580ca01484f23f6405329580520eb86c5014c052295815207880e63508a3e53941e30a6924d054c15233b8ce229584f22f141531b680c9014ccee29581520ec83a60ef80ca38e81e21b6805237243bf05480f50ecc15226b80f5054c3b22e18b7a2ac8aba2af80ca38e8e7605483d284a80bd0ecdfee33b8a5626b80ca0c88fda0a580e63a48c724cb43af26b80bd0e9c0020fb857619a43630d88a550d6ce3a0d685310b3c0fe1c841cf28281cd0a5d34e03f923d09bc26e0a5420710b820617b80ed006c2ce006437f26f88fd0ddc9062608ed2901436f0308ef90d6d24e1ca8e590c9ca0a32542c3394875d078c8268ec8899049c126631409b1ab809a02f8cca044807e3058e56189889a15481e286380c9078c59a21d41270c9857a1609c25026c6ae305809a39581e20cc812619941e339586ae07886e605f817a06ba129078ce5626889ae07882c223741e38f696c68e9412729681ae10b8cca15141036ec8132927a2ba7fb810219d8b0e3a181266ec9fee078416305883b20d687a66c3435b1378a7d0d4db32104434303589ae2e1412f04c817603984c61d186e233f8cb25c681e204b941d0cbc63a1e7879657d420b33889ea367843d081c76e27340130818012082431f1e1819509ac8aa15a8d361609f09052c14a09a431b0c6831e1608576764431f9299dad0c6dbe66fa430704c915e0d682110a5c5a21dea12909bcb562d2877618941630ec84da058426713f8319091c0fa588423320a9409086d84a03f960d007c38e208869a007878907fcc1623441fb30588d21cc973d068c0ca36781a2109804d068c0ca063cb0e8738d9e83f87bd03cc34e34b80e5032c0ca07f80fe619821a03c806606d81b2295984903cc0ca03c82fa07f80fe9078c9a06398560888a325a4913e2de83e62ad82d607e984a2838d96068909a255836d07eca322de8ab6878418f03280f20be81fe03fa41e3268af26198b6e236823206391762be96920f983060dd8a4a07e8d72453909a81790b23989ba108cc9ba03280f20be81fe907886a0cb421b03280f20be81fe03f986608c80fa88a913e921821a05c8a3e90783fa28c984a32696926158b663418376422421b07f80ca03f986603c82fa08c80fa44f821a6158a22091421b03c81fe03280fe61982fa08c80fa921913e27c8afa0868bb26124247) (ReplayFast.packedGroup 6 0x306a0fa18c81ee05e81820cc878217e40db083817206180da016811a2f483323108c4e07581d2268800612885a209380ce03b827217ba11204f926503bc0ee2b7411b046820f036805a0a7818f80b835a0324187036805a109809e30781860a789ae290a02e0cca44207b81021e08c0a0639fc9061c05a83681720468c8e32281333f680c9046c1722de8b0a2c3a35d036c05a036a49e03787e604640df18b8065036c83e016c0de02f8132061a2960618102037805a052826a085890a08d405b04c805a2908132037805a03682860c640db04c820e2dd805a037813202f8c1e0908c0a036424303780be2878c1e090a0e2183424304c80de02f8a1e307805a01f8c8a231860e32f8d2a28981a904cc0de04c805a0378242094e41e040424327b87e6085890608ddaae15a9b3d085dcb215a9efd062c33232a4187907805904cc0be016a41e44f900d037c05a33280de06181720ad8c1a179818a085a44216d824e08d8132262423701f899e07380ae0e5418f62f9a5a2429a61061c0de332805a2908a3e040a4421af8c1a7178d4609a40df3018cca01680de03682b5037c0de06285b630185f606680e334380c9037c05a3018cca036ca3e910405b01982420168cca06285f6129a3aa09380773968d9e032405b01982420ab8252016825a2668a3628880be0c68b760138c1e06381860f3823603880da00880de1188522385a345013e16201380c9016c066090805a02f8cca17984a20338076910405b01982ae0168253680825263e405b30780661afa4423308332096824201f8e5a831809a36781860568536328845240d805a0f382d50abc62e6d5429307a81cd09ddaf2772890a770426b6d5826a7d0426f746890a744420f0ab820e019426b2429f39091db967e7890a7eb42076ca9eba2429ec105cc9462618101035c0d60ba84d205c82a20a4829a251810208182462419dd5091c0d60ba81720a8829a777420703582ea05c82920a69af905cc0d613488d66af8206734894605c420703582ea0aa9bf905cc3da04040d712b82ea12e40b32428101019c06605c96d601981720b0806609d817208180b2091830609b94ea8588f661b68e9e20180d609a406703f80664f9a4920cb43372c281010cbce92011432b17d85de02f422308880fe55c421b52880fe086423358780fe08c43272c2893d00cc0320d441a300c81a109fc03209f410f00c810d02cc03202c417300c8171048c03204842fb00c82f90c8c032451431300c933d0c3c032487430700c91890bfc03249742eb00c866d0b5c03210442d300c91d10b3c03261042c700c97b10a5c0324cd427700c943d09bc032513426b00c9459091c0324fc423300c9859088c0325a2421b00c9529084c0324c0420700c93dd07fc03257e41df00c966903dc03203d41db10a8426073cd7e14780cd071c30224281e5058c17a26a415b1f1804504cca52002900d046dfee040404700c811a01181c6518813218e95f60de80ca0a596d604b97be1ee883a5a480f60c3a29a3d98e9e4a8815a2958a220c98161011c03203281320a5832e011a161071c03204680ca07187ba110969257d8e3a8f6953239296c609141c700c829606bc0ca04bc1fe858411b00c80fe06b94aa032813218e829685896d635c8c1657583220c2870a55e811a6ea81023f68f663da8af2807a1060d2a1420d182d24f880ce19581c60568a560cb812d071c10225e868a0918afa1d09fcd06bc03204c863a03f80ca06b8162207957a1f083823498b120a59be2483815a4f8a1624488a1618f8c161a38ace1cc947a471896d06bc03203f813218ea18655e83821f0a3da4f8863e0738032032a1620a586da201947a1a3416300c961a03f9855056c032086414312096cd032c032032413300c80ca00c8296023412f03fa4927fb805255e810204b8a3e28893e229e961904bc0fe924833a2de8abe04b82ce11f412f7fba4927de8d423f69f7d014c44200c812e924a1860c583e68588c1604c810202c832200c91d248780524708c5d04bce9204b4133218813203f921604a413300c810204c80b21e4a4920fe822281ba16218e958288a924e5fd97a235c95160f981da5fc413300c846a040808e00ca49281ba16218e97a235ca186545924a3ac8c7244e90d904bc032924829604ae1623058321040c03204b87fa04a810203fa492581412f3a48101013c3aa013412b3a3810300c81a200c95ea4cb808e5b5a1625fb97ae305832231594ea3d98e9e1b6880660b80d7142868d023c8268588c1602340cf00c80ce39781a1033c032035810203380fe5c1a4925c0a36632b812a0c580325bc96f628396fe228a1628d08d727ef897228c96f904ac03203380fe04096f203596f65c18232502812a5bfa16235ca2ed04ac03203380fe0c59705040c03203580ce03f970600c8b0a03f96f6924970238ea1625b1a0062dea41e35c80fa5be89f208c940a2b9895a0d587b658e82d686194cd035c03203380fe5c1860a)) (q (ReplayFast.packedGroup 6 0x124811e8438c8242e8b5e35d8cd5017c05600480aa72c811a72e890a2908101015c022004805a017805614382ea046805a02a8012008805e01580c214382ea00a80eb2c58b79030c50e0ba8c1e32b818a3678a820a282aa738405702a805a05c80c208180560a2826d015c0aa0168066042810606981b206e80ea7e680567469f0617785d60918cba7a88f92355854207086a21a99d6e3c99fb103ac0aa016890a74485de34b8245030c0c20ba849e01981ba06980ea7ae9cee7b09eae2fc85de17085d66079ec67a19eb640f904e30c8cba82890fa1508c821d58e0a7a986a67b240eb0ba849e01981a602e80ea0159d1a7df9f0617785d67eb8cba7a88f923e78d563b3854284381c21a89d6d03ac0ba0ba849e01981ba0698a7603a8f923e780b67449f763558ece7bf85de175a10e7e79f8a7598cba1a885421d59f69030c23a0a29d12746826273b405f004802202a805a08f8066030811605c82aa0179d8e08f82e650d405f016806602a805e05c4117004823e0198116046c05a307850e2908a3e062411701680ef14380d33438601030cc1e02a805a16585be1958462009824e28f89b67b5831d02dc06608f85c2744405f0aa8275015c06608f85c2746402b1438cae0b78a422c2a149008c05a16e84f600480aa307896211885d2173805e00a86a60089bd67599d767369d720308bfa0159d6a034807b2418ef20df405701682ea0aa9d39008c05a13d802a1a989620ba801202a80567268a6e0cf80220aa836645786f5008c01200a8056726833e01685ce6ef85d272f84f61a9896202a8a6e3078462008817272d82667609f6626f8bea7fe813a553402b01684f6307846200885ca02a802a05c82667609f6685482d900ac05a16e85ca1df84f6307846200a802600885ce0ba80160aa80b60cca442126807a83140b70ba82aa0338a3a040861231e8891015c05a13d8c1e118802a00980220ba801601582aa28f805a1738332910849a831869201ee20a0e6405701684f61a985ba17380c23078462017802217489620ba823a00480aa05c82667609f6682a88f204e80567ed9d227ea9f8602d837e0cf88f5015c0ee3bd807a7e580567de407b01e9f9e0159f8103bd0463b291327449f7602d833e04540c3059816a73d407b0df9d127428057299833e1bd401302a805a6ab80ee2cc9b3e1098c1e05a813e08e80566ca84f62589ad61749b9632e85ca1739b866b1807a1a99b9a0308ef63ec87ca1ce9af20aa81726e3826676089be0e49ffa0c88011030dad602a9b8a016904683d8982046407b6e19b3e6db82ba0af85423eda0a61a086ca6dd405704f80ee6cf841e2cc8c1e02a9b8a2229aae01680566db80c26e68bfa356807a6b5896216a849e6dd81726e4828a30d9ac68198f9282490ba14b86dd01edb9a35680aa6e28bfa307888a01e82ba0578a6625e81be0b881aa3cb9b9632e8ebd030c0566db813e6ab80ee6cf816a1078b3202a9b8a222807a01686ae6b59b760ae86ce06080c26b182826bc41833ad8f9e3f9a41611e405703b8b321a980ee2cc86a26b5846604f8c1e6cf80aa6e29aae62f805a057897a26081aa6e382aa0a2855a910a0c6195861a118876a009805688282c9057c0aa6e29b9a08e816a307805a83d903e3bb9af20aa82826e39ac6030820228089be0409b967fb81a904fdaae03b9b3e05a8b3202a9b8a01680660ba81ba127850e13d9b926ca9b7630d815e6b185de1759b966e18cba1b4846e3e48d56410854204f82bd057c05a03b8b320ba850e6e484f66ca8c3602a9b8a2fc9b761279aae01981ba6cf816a107888a01ea0660308f9282490423a8815e6e585da0609b6e0af86de0ae9b9a1ab9ad5060c0aa04f9b89057d042355841e02a9b8a2228cba1f290ba19f9b6e04fc6a21a99ad683d9b9903bc0aa6e29aae01e805a1709ac604f85c616e9b966ca80ee0ba849e14386726c440ef01685c26b1813e33285ba6ca80c262f85c66e58c3a16f9b8616c8c066ab816602a823a08980ee23b9b8e0ac862626f819a0808ef6832847a08c87e20fe822103bc0ee016413f01685c61469b95046db8e03bc2aa6bc40ab0618c1a057a442060813e03b811a02a88b62fa8102302804631c80e5046c11a057a41e5d94187306815e14e83321e085ad057c9a644f813d046c11a0c5813d046c066060813e03b8186270811a14e8c1a20d8db60b58ee22be808202a82ee08b815d046c9a622c811a040415f2948332156a4421b58df2331815e8068761061c18204f80ee20d8db63b880aa0bb83aa08a82d66fc887e2bf418304f80ee306805a170859626988b204081820468065060c13e306805a16588b2269805a16e8656134818104fc0ee306805a04f810240388c2269800617085ba04680661958183033818201c411b286811a6e341833438cad046c11a2869d1505ede8615c9c4104fc0ee30692ba269892a30a805a16581aa03c411b092823e72d40db1e08665016c05a03680ef02889b2) (ReplayFast.packedGroup 6 0x3c00e907808204c400f063802a0a7828e003827a26c80a23068d0a02588e618c80d9003c18e00a828e004829e00589460408022159808602e842e00340bb6d289022439b45021c01200580221598946040858a0039f1e7c689066d3400f005817e332824e0038e5a836a3ee22e4023251810202180ba0089b6102ec9022439b5d021c9460358101003c946040801200380ba02189066d9857a6c740871f49f51003c94604080120038086243868600840871f38011003c902242800d01bcc1a269a441015c05601b8a6a71e405772c9e5a15f9f3900ae41e005802a717818e0158d0e0118e0e20440570409c5e02f82a628f8b76073884617aa3423518d2e0159b6900ae41e00a80160218a3e1af80e605240870408016343913e011900e31c808500ac01601f818e0a98d0e01187c600a86bd039c012040a0b21af81c5021c0120218582035df5a0359b65021c0860f69abd035c9067d440d338e80c902ede7e15e9f5902dcc1e1afa4423028149005c01602ac0b2225802b1b680c9005c0ba005853a0cc8c1e1e080e623580ea02a80b602b84520ba80ce00a81026e78c7a03480d60aaa4ad00ac0ba02d84520ba80ae2358a4200a894502dc0ba307a442005a0c614e83321e080e623580b616b8b0a02e8c1e118850e14e83321e088d625194f223a8a4240d8e5a03b86ae8f982d503bc3ce0f4838502dc462020804614380ea02d80aa04088ca0348a460aa8c7250d40e7027866502ec0ea02a853a0cc80ba0ba808203b80ca175812d02ec65690780ce0409b9e31e80ba03940ef03a80b602a8656019a49e5398152291808240d80ca04b96d685885da172883a44882d62b58146004a25e1aa8176704885e04381221b389d670d402b343802903ac5be10b808206b40d300480d202185766d240d30349fa102dc0b6020853a0328d2604ba16244885d625a81f9034dcd215d9f1d02ec1ea83681e102dca2234380ba03240ab02a810202d8a1a01940bb3498b7a80e853102dc0b602a810227c80ba3058d0e030e16203240bb9108cc606a89f22838a0202e89e6277828286c40bb19282cd02dc0ba38e80b502ece5a33880b207e80b727c80e102cc42610b800502ac9f24ae405f2828a1601780fe0b340877329aba734894602c407b28a810101cc406019406f1608586789406b90b853d017ca162829609016cc72011401b04d8019015df5e2429f55008df4e2429f59004c01201680aa00885a605c82a220f40230168022174805a00885c60158c0603b405700480aa0a48171008c01202a805605c829201685ba008405700880aa01680560ba849e140805e6e29b126e59b2a0218c0217087526b1405f01680560ba8502127802200480aa17081ea019817e1b98cca301a44225e806a0929cea0179d1d01ae4327e59e5e7af9fa619c9d15017dd122449ced015c0120fc8059008c01202a805a00880566e59f9e017829a773405f300806a0baa49e127897a26b9fa624180c22294057015801200e8012016829a27d405700481ea016402379980120168d3a07a9e5d004c0aa0048022015805e01e9cea08f816601c806e05c94e630180b677c80ee0d3836e12780d102dc02202a807a796801201c806e5398906040817201680ea85c406f01e802201c8056004805e73a823e019806e01640730158012017802201e9cea08f806601680b6332865616e80ce01c8a3e16c40b70158012017802201e9cea08f806602a9e5a7978906094407b01e80ce02d865601640b701e80ba017805600480aa0089186016806602d823e16e85be1718c0273b9d0a7439d1e84ea07101ec0ba332805e015801202a8022461805a12784aa10e82ea16e85c601c825e7ae9ec616c816625e8a3e01e9ebd02ec05615c801202e84d67bd40bb01580120178022265823e019857202a9efe30091860168376539806f0aa912d017c05600480aa008918601685c2173832a175834e067805e0a280660ba849e01b857205e9efe7a88c0284e406f12781ba06991867969e0677c8cba02e9ea23e48f9a3e78d564108ffe3b3817615086d21d59e3a01b810685b406f229a10e2fe9d4e1aa9e69017c02201685c2015801202a817253982560178065015c05a0159bbe17380120089c1a71084aa02e80566ef80aa72c8c02461832a72f8c3a84e8471015c0aa72c80227068c020049186016805608e82ea127806e040890a72e8c061849c421d49cbe17180ef00181a901bc05a015823a0ba849e00480aa72c80227068c0246188f201b850271080c2229897a1c4875272f40c34138f8a111406f016805608e82ea127801202a9cb20089c1a3009186111805a004802272e8f7a8338a7671085ba17480f1015c05a019805601980aa0168172017c65603440570aa9bf1008c0aa016802201780ee05c4023016861e10d80561638fc642a80120089c4202e841a02a9cb201b888a30782ea127850e72e9c9a2c88a762428c362fc897a3e48f9e3e8a4424108ece4098cb6))) (q (q (ReplayFast.packedGroup 5 0x348cca129819206586261c9858263f402b0038012006800a33284a60078b8202080460d7800600080162208e5624b8625008c00a00680060058e0e00a858267f8022353402b000800a006800625498f6008ce56189401f2c28b12031400b0078002005800639687c6002401f000801602f8c1e0048092118800601f8e4238f8e5610f8159006c016000807e0048e460088092006803615487b21a9a0fd006c012005800201f80223078092118801a0038e4600c801e0b5802a001a18e011803a28d80de0408c7276c403b33280223078012024846213e8006005800201f81aa83f8b821cb88b900cc0060058002863815900ac02a004802230780921188e4600380326d4814600782d500cc00e0378006005806604080322869f5900cc102343805900ac0223078016000800e1afa442210a0c60e380f5008c0060058002003806602f9c5e3328022049802a9108c1a30580565d5890204088e2017402b000801601f808e0088d0e04980067178e46004800e019802a01980462868c7604080ce6d481460b5402b0499c5e02f811201881f62678a1a34c81020c9838a2a18925008ce46000801602f8cca00881f2910402300180020059c5e3918a360408c72396800b3678045001c016000807e0048c06144811202f8cca002a4422668006154876e6cc80120038016288808e4b1a1921859f221418c4e2238b9d002c0020058c0601f800622680e1001c002005801214480be0448626395804d000c012003800205f87ad000c012022800e019801600a80b200189ae26c89a2836800226a9fca08280d1000c5122b0800a00092d62788102008862a159827e69740232d28b466829a0e2408725004c022004800e00c85a200e4033008800e92789ae26886762e180f65228ab200c4023020801600480be04480220348625008c01601f8e460238075004c0121af9fee040801200380660058042307806a86386020084043109889611580422f2801200580c239580ca3e3873214885ea39c401300480820144013005808602580ae0298c1e004a44206a8e423968d9e01b816e1148b0a14984ce8f9894a2cf82f9025c0160218c1e21084260038462225805291081aa390a0c6396809a01b9036032812e44883d22b5a25e0b5406f03980b5014c01602180120c08ce27fb8102014806e079890a04c8149014dfee00380ca01480f5021c09e109800e22580d292789ae2688162237402b003a49d008c0ce01186220428931) (ReplayFast.packedGroup 4 0x1c0020038072001849e0118082008801e00f802e05581d9006c8960324007003802600d807234380ca00480060064027033802601f801d00ac0120324007003807200580fe38e96c6001802a5b581dd00ae49203ea16235c914e426a05e49487ba190812d003c0fe2e1803a80b800e0c480ca14c8806858400f03f802a015958285882d2003402b2e1800a00aa02e42da22a03e402b2e1804203f8296007c0120684017020801600a801e2af8032032401f00a8b81005c0020688016924831603e401702aa1860168a62005801e0868006068401701781b6068867a005837a42f8401017c1a203fa1860b48129012c04a00b9e4201f405b223882e6dc80c9015e02e032401700581a1014c3362de4017005801100cc83a00c83e9013c23a0b5404712b8065010ca3e019403b28c806500dc29e0194033087806500ac3fa01940270e88065008c8f232b401f0b180fe572401b0b480fe46c401708480fe4854013858800f20180021a3400b0408a4201940070c280fe858a49235c804646683e5000c00e004801a0028cca129801e00980360018016000807e2de80220538a3613c86be3059c5e1ba8e022258045008c01a00280060008016020804600a8022)) (q (ReplayFast.packedGroup 2 0x12801d002c00e03f81a20028011003c01603f800e0bf801d003c00e0cd802201e8b79008c61e001814203f8312007400f001800e2be801600882f60138b81008cee2003c0aa020800600380ce00882f203e402303f800a00a400f0208006072804a00a400b02c8295001c0060028051) (ReplayFast.packedGroup 1 0x2800e0018002004400f0008e5e006400b020832d000c0020c3400707f800300080aa0028006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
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
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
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
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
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
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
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
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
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
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  intro h16 h56 h64 h78 h87 h90 h92 h94 h112 h118 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u112 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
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
  have good : Claims4 f s29637 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 27 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z820,(zp true [7,19,26] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1604,(zp true [28,31,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z158,(m.conC 3 (by decide)),Z158,Z158⟩,⟨Z1022,(zp true [11,21,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1849,(zp false [5,54] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2789 56),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z323 u23 23),(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1193 87),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2055 56),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 Z3063 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z512,(zp true [28,31] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1412,(zp true [19,31,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3393,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 33 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z905 u26 26),(zp true [7,26,37] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,(zp true [31,37,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z186,(m.conC 1 (by decide)),Z186,Z186⟩,⟨(R Z1068 u23 23),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1885,(zp false [9,24] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z356,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨(R Z1222 u23 23),(zp true [14,19,59] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u112 Z2093 112),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [17,24,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [31,38] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1468,(zp true [21,26,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3437,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z968 87),(zp true [7,38,59] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [37,41,62] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2652,(zp false [5,23,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1109,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z1956,(zp false [17,20] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z387,(zp true [14,62] [16] 1 0 (by decide)),Z387,Z387⟩,⟨(R Z1275 u26 26),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2203 u110 110),(zp false [39,51] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3263 u111 111),(zp false [17,51,57] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1514 u94 94),(zp true [21,37,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3491,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z998,(zp true [11,19,21] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1778,(zp false [3,30] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z268,(zp true [11,21] [16] 1 0 (by decide)),Z268,Z268⟩,⟨(R u87 Z1177 87),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2009,(zp false [18,39] [40] 1 0 (by decide)),Z2009,Z2009⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [21,35] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [19,21,28] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3339,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,11,38] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,(zp true [26,31,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3527,(zp false [33,39,57] [] 0 0 (by decide)),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 29 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z824 u78 78),(zp true [7,19,37] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1608,(zp true [28,37,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z162,(zb 57 1 (by decide)),Z162,Z162⟩,⟨Z1031,(zp true [11,26,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1858,(zp false [6,17] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2795 56),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z330,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨(R u87 Z1198 87),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,(zp false [23,51] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z3076,(zp false [17,20,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1421,(zp true [19,35,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3399,(zp false [20,30,51] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u90 Z923 90),(zp true [7,28,59] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1630,(zp true [31,38,41] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z190,(zb 62 1 (by decide)),Z190,Z190⟩,⟨(R u87 Z1082 87),(zp true [11,38,59] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1889,(zp false [9,33] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z365,(zp true [14,21] [32] 0 0 (by decide)),Z365,Z365⟩,⟨(R u87 Z1232 87),(zp true [14,21,31] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(zp true [31,59] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1473,(zp true [21,28,59] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3454,(zp false [23,33,51] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z979 87),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [38,59,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2668,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,35] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1124,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨(R Z1967 u54 54),(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z391,(zp true [19,31] [16] 1 0 (by decide)),Z391,Z391⟩,⟨(R u90 Z1281 90),(zp true [14,31,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.1.2.2.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [38,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1518,(zp true [21,38,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3500,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1002,(zp true [11,19,35] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1782,(zp false [3,54] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z277,(zp true [11,31] [16] 1 0 (by decide)),Z277,Z277⟩,⟨(R u87 Z1181 87),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,(zp false [20,23] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z459,(zp true [21,59] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1365,(zp true [19,21,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3359,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z753,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z753,Z753⟩,⟨Z1582,(zp true [26,37,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.2.1.1,(zp false [5,9,24] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 30 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,19,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1612 87),(zp true [28,41,59] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z174,(zb 58 3 (by decide)),Z174,Z174⟩,⟨(R Z1040 u92 92),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1863,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1863,Z1863⟩,⟨(R u87 Z2831 87),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z335,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z335,Z335⟩,⟨Z1213,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨(R u112 Z2077 112),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,59] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1431,(zp true [19,41,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3415,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 35 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z932,(zp true [7,31,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u64 Z1640 64),(zp true [31,41,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z194,(zb 62 5 (by decide)),Z194,Z194⟩,⟨Z1096,(zp true [11,59,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1913,(zp false [9,57] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zp true [14,31] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1239,(zp true [14,21,62] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2155,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨(R u64 Z3218 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z604,(zp true [35,41] [16] 1 0 (by decide)),Z604,Z604⟩,⟨Z1490,(zp true [21,31,38] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3460,(zp false [23,51,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 41 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z990,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1742,(zp false [3,9] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2675 u120 120),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z249,(zp true [7,59] [16] 1 0 (by decide)),Z249,Z249⟩,⟨(R u118 Z1131 118),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1979 118),(zp false [17,54] [40] 1 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2986,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩,⟨⟨Z395,(zp true [19,59] [32] 0 1 (by decide)),Z395,Z395⟩,⟨(R u90 Z1341 90),(zp true [14,35,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3319,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z692 u16 16),(zp true [41,62] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1533,(zp true [26,28,31] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3506,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1006,(zp true [11,21,26] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,18] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [11,38] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2044 u111 111),(zp false [20,30] [40] 1 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z484 u26 26),(zp true [26,28] [16] 1 0 (by decide)),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1383,(zp true [19,26,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,9,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3376,(zp false [20,23,51] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨(R Z773 u111 111),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1591,(zp true [26,41,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 31 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,21,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1616 87),(zp true [31,35,38] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z179,(m.conC 8 (by decide)),Z179,Z179⟩,⟨(R Z1063 u23 23),(zp true [11,31,59] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1879,(zp false [9,17] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2846 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,(zp true [14,19,26] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R u112 Z2084 112),(zp false [24,51] [40] 1 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3105,(zp false [17,23,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1435 u26 26),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3432,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 37 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z959 u23 23),(zp true [7,35,59] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1672 u92 92) u94 94),(zp true [35,41,62] [] 0 0 (by decide)),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u56 Z2645 56),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1101,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2946,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z381,(zp true [14,41] [16] 1 0 (by decide)),Z381,Z381⟩,⟨Z1254,(zp true [14,26,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2178,(zp false [30,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3258 u111 111) u128 128),(zp false [17,30,51] [] 0 0 (by decide)),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z618,(zp true [37,41] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1507,(zp true [21,35,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3465,(zp false [24,30,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,(zb 42 0 (by decide)),Z88,Z88⟩,⟨Z994,(zp true [11,14,21] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1768,(zp false [3,23] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2680 u120 120),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z261,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z261,Z261⟩,⟨(R u118 Z1140 118),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1988 118),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z401,(zp true [21,31] [16] 0 0 (by decide)),Z401,Z401⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [14,41,59] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3324,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,11,19] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1544 u26 26) u62 62),(zp true [26,31,37] [] 0 0 (by decide)),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u49 Z2505 49),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(zb 51 1 (by decide)),Z141,Z141⟩,⟨Z1015,(zp true [11,21,37] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨Z1837,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),Z1837,Z1837⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [11,59] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1189 87),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,(zp false [20,54] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z3047,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u90 Z499 90),(zp true [26,59] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1408 u92 92),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3384,(zp false [20,24,51] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨(R u112 Z810 112),(zp true [7,14,31] [] 0 0 (by decide)),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u87 Z1600 87),(zp true [28,31,37] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 28 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u112 Z821 112),(zp true [7,19,28] [] 0 0 (by decide)),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1605,(zp true [28,35,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [5,17,18] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z159,(m.conC 9 (by decide)),Z159,Z159⟩,⟨Z1025,(zp true [11,26,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1850,(zp false [5,57] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2790 56),(zp false [6,23,30] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z324 u23 23),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1194 87),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,(zp false [23,30] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 Z3065 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1418,(zp true [19,31,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3394,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z907 u26 26),(zp true [7,26,59] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,(zp true [31,37,41] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z187,(m.conC 7 (by decide)),Z187,Z187⟩,⟨(R u87 Z1070 87),(zp true [11,37,59] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1886,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1886,Z1886⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z359,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z359,Z359⟩,⟨(R u87 Z1228 87),(zp true [14,19,62] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2098 u120 120),(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [31,41] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1470,(zp true [21,26,62] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3439,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z969 87),(zp true [7,41,59] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(zp true [37,59,62] [] 0 0 (by decide)),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2662,(zp false [5,23,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,28] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1112,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨(R Z1964 u54 54),(zp false [17,23] [40] 1 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z388,(zp true [14,62] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R Z1276 u26 26),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2204 u110 110),(zp false [39,54] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [38,41] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1515 u94 94),(zp true [21,37,62] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3493,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 44 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z999,(zp true [11,19,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1779,(zp false [3,39] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [5,30,33] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z269,(zp true [11,21] [32] 0 1 (by decide)),Z269,Z269⟩,⟨(R u87 Z1178 87),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,(zp false [18,51] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1360,(zp true [19,21,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3351,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,11,41] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1576,(zp true [26,35,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 29 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u87 Z1609 87),(zp true [28,37,62] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z163,(zb 57 2 (by decide)),Z163,Z163⟩,⟨(R Z1036 u92 92),(zp true [11,28,31] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1859,(zp false [6,20] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2827,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z332 87),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1199 87),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2065 56),(zp false [23,54] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3080,(zp false [17,20,54] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,41] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1422,(zp true [19,37,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3403,(zp false [20,33,39] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 34 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u90 Z924 90),(zp true [7,28,62] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u64 Z1632 64),(zp true [31,38,59] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z191,(zb 62 2 (by decide)),Z191,Z191⟩,⟨(R u87 Z1083 87),(zp true [11,38,62] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1890,(zp false [9,39] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2893,(zp false [9,20,23] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z366,(zp true [14,21] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u87 Z1233 87),(zp true [14,21,35] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 (R u118 Z3189 118) 126),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [31,62] [16] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1477,(zp true [21,28,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3455,(zp false [23,33,54] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z980 87),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [41,59,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2669,(zp false [5,24,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u118 Z1125 118),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1969 u54 54),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u126 Z2983 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z392,(zp true [19,31] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u90 Z1284 90),(zp true [14,31,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.1.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u64 (R (R Z3287 u48 48) u62 62) 64),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u64 (R (R Z3287 u48 48) u62 62) 64),(R u64 (R (R Z3287 u48 48) u62 62) 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [41,59] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1521,(zp true [21,41,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3501,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 10 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1003,(zp true [11,19,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1784,(zp false [5,9] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z286,(zp true [11,31] [32] 0 1 (by decide)),Z286,Z286⟩,⟨(R u87 Z1182 87),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2032,(zp false [20,24] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z472,(zp true [21,59] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1367,(zp true [19,21,62] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3372,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z755,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨Z1584,(zp true [26,38,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u87 Z1613 87),(zp true [28,41,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z175,(zb 59 0 (by decide)),Z175,Z175⟩,⟨(R Z1041 u92 92),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1869,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1869,Z1869⟩,⟨(R u87 Z2833 87),(zp false [6,30,39] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1214 56),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2079,(zp false [24,30] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨(R Z3102 u92 92),(zp false [17,23,33] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1432,(zp true [19,59,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3417,(zp false [23,24,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 35 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z936,(zp true [7,31,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u64 Z1643 64),(zp true [31,59,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2626,(zp false [5,20,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 63 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1097,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z377 u16 16),(zp true [14,35] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,(zp true [14,26,28] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2175,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨(R u64 Z3220 64),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [35,41] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1503,(zp true [21,31,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.1.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3462,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z991,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1754,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨(R Z2676 u120 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z250,(zp true [7,59] [32] 0 1 (by decide)),Z250,Z250⟩,⟨Z1133,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨(R u118 Z1981 118),(zp false [18,20] [40] 1 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u90 Z2987 90),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z397,(zp true [19,62] [32] 0 1 (by decide)),Z397,Z397⟩,⟨(R u90 Z1342 90),(zp true [14,37,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3320,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z693 u16 16),(zp true [59,62] [16] 1 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1540 u26 26),(zp true [26,28,59] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3512,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1007,(zp true [11,21,28] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,20] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [6,17,20] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z296,(zp true [11,41] [16] 1 0 (by decide)),Z296,Z296⟩,⟨(R u87 Z1186 87),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2046 u111 111),(zp false [20,33] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z485 u26 26),(zp true [26,28] [32] 0 1 (by decide)),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1385,(zp true [19,26,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,9,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3378,(zp false [20,23,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R Z774 u111 111),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1594 u23 23),(zp true [26,41,62] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2521 113),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 31 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z883,(zp true [7,21,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1617,(zp true [31,35,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,18,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z181,(zb 59 4 (by decide)),Z181,Z181⟩,⟨(R Z1064 u23 23),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1880,(zp false [9,18] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2847 56),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z348,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z348,Z348⟩,⟨(R u56 Z1219 56),(zp true [14,19,28] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u112 Z2086 112),(zp false [24,54] [40] 1 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,23,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z559,(zp true [31,37] [16] 1 0 (by decide)),Z559,Z559⟩,⟨(R Z1439 u26 26),(zp true [21,26,37] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3433,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 37 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z960,(zp true [7,35,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp true [35,59,62] [] 0 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u56 Z2646 56),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,14] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1103,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1939,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z1939,Z1939⟩,⟨Z2949,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z383,(zp true [14,41] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1266,(zp true [14,28,35] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2179,(zp false [30,54] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨(R (R Z3260 u111 111) u128 128),(zp false [17,33,39] [] 0 0 (by decide)),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [37,41] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1509,(zp true [21,35,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u112 Z2479 112),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3467,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z995,(zp true [11,14,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1772,(zp false [3,24] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨Z2681,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z262,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z262,Z262⟩,⟨(R Z1142 u94 94),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1991 u110 110),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z402,(zp true [21,31] [16] 1 0 (by decide)),Z402,Z402⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [14,41,62] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,5,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3325,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z724,(zp true [7,11,21] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [26,31,38] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk113.1.1.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3522,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,(zb 51 3 (by decide)),Z146,Z146⟩,⟨Z1016,(zp true [11,21,38] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1840,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1840,Z1840⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z300,(zp true [11,62] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u87 Z1190 87),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,(zp false [20,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z3052,(zp false [17,18,51] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z501 90),(zp true [26,59] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1409 u92 92),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3385,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z811,(zp true [7,14,59] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1601,(zp true [28,31,38] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 29 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u112 Z822 112),(zp true [7,19,31] [] 0 0 (by decide)),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u87 Z1606 87),(zp true [28,35,62] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z160,(zb 55 5 (by decide)),Z160,Z160⟩,⟨Z1027,(zp true [11,26,31] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1853,(zp false [6,9] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2792 56),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z325 u23 23),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1196 87),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2059 56),(zp false [23,33] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3067,(zp false [17,20,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1419,(zp true [19,35,41] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [3,17,23] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3395,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z908 u26 26),(zp true [7,26,62] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1627,(zp true [31,37,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z188,(zb 62 0 (by decide)),Z188,Z188⟩,⟨(R u87 Z1071 87),(zp true [11,37,62] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1887,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1887,Z1887⟩,⟨(R u56 Z2859 56),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,(zp true [14,21] [16] 0 0 (by decide)),Z360,Z360⟩,⟨(R u87 Z1229 87),(zp true [14,21,26] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z588 u16 16),(zp true [31,41] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1471,(zp true [21,28,31] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3451,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 38 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z970,(zp true [7,41,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [38,41,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2663,(zp false [5,23,57] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,31] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1118 u54 54),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1965,(zp false [17,24] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u126 Z2973 126),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z389,(zp true [19,28] [16] 1 0 (by decide)),Z389,Z389⟩,⟨(R Z1278 u26 26),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2205,(zp false [39,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R u64 Z3271 64),(zp false [18,20,30] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,41] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1516 u94 94),(zp true [21,38,41] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3495,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1000,(zp true [11,19,28] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1780,(zp false [3,51] [40] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [5,33,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨Z270,(zp true [11,26] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R u87 Z1179 87),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,(zp false [18,54] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z3021,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3021,Z3021⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [21,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1361,(zp true [19,21,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3353,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z750,(zp true [7,11,59] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1578,(zp true [26,35,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 30 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1610,(zp true [28,38,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z164,(zb 57 3 (by decide)),Z164,Z164⟩,⟨(R Z1037 u92 92),(zp true [11,28,35] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1861,(zp false [6,23] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨(R u87 Z2828 87),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z333,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z333,Z333⟩,⟨(R u87 Z1200 87),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2068 56),(zp false [23,57] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3099 u128 128),(zp false [17,23,24] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1423,(zp true [19,38,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3412,(zp false [20,33,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z926 90),(zp true [7,31,37] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1636,(zp true [31,38,62] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z192,(zb 62 3 (by decide)),Z192,Z192⟩,⟨Z1093,(zp true [11,41,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk45.1.1.2.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z369,(zp true [14,28] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u87 Z1235 87),(zp true [14,21,41] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z592,(zp true [31,62] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1479,(zp true [21,31,35] [] 0 0 (by decide)),Z1479,Z1479⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [3,23,30] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3456,(zp false [23,39,51] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 41 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z986,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,5] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2670,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z244,(zp true [7,41] [16] 1 0 (by decide)),Z244,Z244⟩,⟨Z1127,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨(R u118 Z1972 118),(zp false [17,30] [40] 1 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 Z2984 126),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z393,(zp true [19,41] [32] 0 1 (by decide)),Z393,Z393⟩,⟨(R u90 Z1286 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3317,(zp false [18,23,39] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z665 u78 78),(zp true [41,59] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1522,(zp true [21,41,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3503,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1004,(zp true [11,19,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z289,(zp true [11,35] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R u87 Z1183 87),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2038,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2038,Z2038⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z480 u26 26),(zp true [21,62] [16] 1 0 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1369,(zp true [19,26,28] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,9,33] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3373,(zp false [20,23,33] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z756,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z756,Z756⟩,⟨Z1585,(zp true [26,38,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,9,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1614,(zp true [28,59,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 59 1 (by decide)),Z176,Z176⟩,⟨Z1042,(zp true [11,31,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1875,(zp false [6,30] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2834 u120 120),(zp false [6,33,54] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨(R u112 Z2080 112),(zp false [24,33] [40] 1 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [17,23,39] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1433,(zp true [21,26,28] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3418,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z957 u23 23),(zp true [7,35,38] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1646 u16 16),(zp true [35,38,41] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2628,(zp false [5,20,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1098,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨bk109.1.1.2.1.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zp true [14,37] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1244,(zp true [14,26,31] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2176,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨Z3237,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z615 u92 92),(zp true [35,59] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1504,(zp true [21,31,59] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,23,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3463,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z992,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1755,(zp false [3,18] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2677 u120 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z256,(zp true [7,62] [16] 1 0 (by decide)),Z256,Z256⟩,⟨(R u118 Z1134 118),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1982,(zp false [18,23] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨(R u90 Z2988 90),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z399,(zp true [21,28] [16] 1 0 (by decide)),Z399,Z399⟩,⟨(R u90 Z1343 90),(zp true [14,37,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,5,24] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3321,(zp false [18,24,51] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R Z694 u16 16),(zp true [59,62] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [26,28,62] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3517,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1008,(zp true [11,21,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,23] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u118 Z2770 118),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z297 u78 78),(zp true [11,41] [32] 0 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1187 87),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2047 u111 111),(zp false [20,39] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z488 90),(zp true [26,31] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,(zp true [19,26,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3380,(zp false [20,23,57] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R Z775 u111 111),(zp true [7,14,19] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1597 u23 23),(zp true [26,59,62] [] 0 0 (by decide)),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨Z2522,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 11 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z896,(zp true [7,26,28] [] 0 0 (by decide)),Z896,Z896⟩,⟨(R u87 Z1618 87),(zp true [31,35,59] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z182,(zb 59 5 (by decide)),Z182,Z182⟩,⟨(R Z1065 u23 23),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1882,(zp false [9,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z353,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z353,Z353⟩,⟨(R u56 Z1220 56),(zp true [14,19,31] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2088,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z2088,Z2088⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z565,(zp true [31,37] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1466,(zp true [21,26,38] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3434,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 37 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z962 u23 23),(zp true [7,37,59] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp true [37,38,59] [] 0 0 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u56 Z2647 56),(zp false [5,23,33] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,21] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1106,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1943,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [9,33,51] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z384,(zp true [14,59] [16] 1 0 (by decide)),Z384,Z384⟩,⟨Z1267,(zp true [14,28,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2201,(zp false [30,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R (R Z3261 u111 111) u128 128),(zp false [17,33,51] [] 0 0 (by decide)),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [37,59] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1510,(zp true [21,35,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3488,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z996,(zp true [11,14,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1773,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1773,Z1773⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z263,(zp true [11,14] [32] 0 1 (by decide)),Z263,Z263⟩,⟨(R u87 Z1175 87),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,(zp false [18,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2999,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z2999,Z2999⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [21,31] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [14,59,62] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3326,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,11,31] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(zp true [26,31,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3524,(zp false [30,33,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z150,(zb 51 4 (by decide)),Z150,Z150⟩,⟨Z1018,(zp true [11,21,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1841,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1841,Z1841⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [6,20,30] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z309,(zp true [11,62] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u87 Z1191 87),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2052 56),(zp false [23,24] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 Z3053 64),(zp false [17,20,23] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [26,62] [16] 1 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1410 u92 92),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3388,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u112 Z812 112),(zp true [7,14,62] [] 0 0 (by decide)),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1602,(zp true [28,31,41] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 29 1 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨(R u112 Z823 112),(zp true [7,19,35] [] 0 0 (by decide)),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u87 Z1607 87),(zp true [28,37,38] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z161,(zb 57 0 (by decide)),Z161,Z161⟩,⟨Z1028,(zp true [11,26,59] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1856,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1856,Z1856⟩,⟨(R u56 Z2793 56),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u87 Z329 87),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2061 56),(zp false [23,39] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 Z3070 64),(zp false [17,20,39] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1420,(zp true [19,35,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3397,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u90 Z920 90),(zp true [7,28,31] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u64 Z1629 64),(zp true [31,37,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z189,(m.conC 6 (by decide)),Z189,Z189⟩,⟨(R u87 Z1072 87),(zp true [11,38,41] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1888,(zp false [9,30] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z363,(zp true [14,21] [16] 1 0 (by decide)),Z363,Z363⟩,⟨(R u87 Z1230 87),(zp true [14,21,28] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z589,(zp true [31,59] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1472,(zp true [21,28,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk109.1.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3452,(zp false [23,33,39] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z971,(zp true [7,59,62] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [38,41,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2664,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1121 u54 54),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1966 u54 54),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u126 Z2978 126),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z390,(zp true [19,28] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R Z1279 u26 26),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2206 u110 110),(zp false [51,54] [40] 1 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u64 (R u56 Z3273 56) 64),(zp false [18,20,51] [] 0 0 (by decide)),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [38,59] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1517 u94 94),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3498,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1001,(zp true [11,19,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1781,(zp false [3,51] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.2.1.1,(zp false [5,33,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z272,(zp true [11,28] [32] 0 1 (by decide)),Z272,Z272⟩,⟨(R u87 Z1180 87),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,(zp false [18,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(zp true [21,41] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1362,(zp true [19,21,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3357,(zp false [20,23,24] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z752,(zp true [7,11,62] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1579,(zp true [26,37,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 30 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1611,(zp true [28,38,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [5,17,30] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z165,(m.conC 2 (by decide)),Z165,Z165⟩,⟨Z1038,(zp true [11,28,41] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1862,(zp false [6,24] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2830,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z334 87),(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1201,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨Z2076,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2076,Z2076⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,59] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1430,(zp true [19,41,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.2.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3413,(zp false [20,39,51] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,(zb 35 1 (by decide)),Z35,Z35⟩,⟨(R u90 Z927 90),(zp true [7,31,41] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u64 Z1638 64),(zp true [31,41,59] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z193,(zb 62 4 (by decide)),Z193,Z193⟩,⟨Z1095,(zp true [11,41,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk45.1.2.1.1.1,(zp false [9,54] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.2.2.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.2.2.1,bk49.2.2.2.2.2.1⟩⟩,⟨⟨Z372,(zp true [14,31] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1238,(zp true [14,21,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3211,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z602,(zp true [35,38] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1489,(zp true [21,31,37] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.2.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3458,(zp false [23,51,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 41 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z989,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1731,(zp false [3,6] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨Z2674,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z247,(zp true [7,41] [32] 0 1 (by decide)),Z247,Z247⟩,⟨(R u118 Z1128 118),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1975 118),(zp false [17,51] [40] 1 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z394,(zp true [19,59] [16] 1 0 (by decide)),Z394,Z394⟩,⟨Z1306,(zp true [14,35,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3318,(zp false [18,23,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z688,(zp true [41,62] [16] 1 0 (by decide)),Z688,Z688⟩,⟨Z1527,(zp true [21,59,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3505,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1005,(zp true [11,19,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1807,(zp false [5,17] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [11,37] [32] 0 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1184 87),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2043 u111 111),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z483 u26 26),(zp true [21,62] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1371,(zp true [19,26,31] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2242,(zp false [3,9,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3375,(zp false [20,23,39] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z772 u111 111),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1588,(zp true [26,38,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,21,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1615 87),(zp true [31,35,37] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2575,(zp false [5,17,54] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z177,(zb 59 2 (by decide)),Z177,Z177⟩,⟨Z1051,(zp true [11,31,41] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1876,(zp false [6,54] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [6,39,54] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1217 56),(zp true [14,19,21] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2082,(zp false [24,39] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [17,23,51] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,35] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1434 u26 26),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk45.1.2.2.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3420,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 36 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z958 u23 23),(zp true [7,35,41] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1659,(zp true [35,41,59] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨(R u56 Z2640 56),(zp false [5,23,24] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1100,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2942,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z379 u16 16),(zp true [14,38] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1253 u120 120),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2177,(zp false [30,33] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z3252,(zp false [17,30,39] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R Z617 u92 92),(zp true [35,62] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1506,(zp true [21,31,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3464,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z993,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1756,(zp false [3,20] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨(R Z2679 u120 120),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z258,(zp true [7,62] [32] 0 1 (by decide)),Z258,Z258⟩,⟨(R u118 Z1137 118),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1985 118),(zp false [18,24] [40] 1 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u126 Z2989 126),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z400,(zp true [21,28] [32] 0 1 (by decide)),Z400,Z400⟩,⟨(R u90 Z1353 90),(zp true [14,38,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3322,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1542 u26 26) u62 62),(zp true [26,31,35] [] 0 0 (by decide)),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨bk49.1.2.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,⟨Z3519,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,(zb 51 0 (by decide)),Z139,Z139⟩,⟨Z1009,(zp true [11,21,35] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1833,(zp false [5,24] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R Z298 u78 78),(zp true [11,59] [16] 1 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1188 87),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2048 u111 111),(zp false [20,51] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z495 90),(zp true [26,38] [32] 0 1 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1407 u92 92),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3382,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩,⟨⟨(R Z776 u111 111),(zp true [7,14,21] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1599,(zp true [28,31,35] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z904 u26 26),(zp true [7,26,31] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1621,(zp true [31,35,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z183,(m.conC 0 (by decide)),Z183,Z183⟩,⟨Z1067,(zp true [11,35,59] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1884,(zp false [9,23] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z354,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R u56 Z1221 56),(zp true [14,19,35] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u112 Z2090 112),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [17,24,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z579,(zp true [31,38] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1467,(zp true [21,26,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 Z2312 45),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3436,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z967 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [37,41,59] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2648,(zp false [5,23,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,21] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1107,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1950,(zp false [17,18] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2970 u26 26),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z386,(zp true [14,59] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1273,(zp true [14,28,59] [] 0 0 (by decide)),Z1273,Z1273⟩,⟨(R Z2202 u110 110),(zp false [33,51] [40] 1 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z3262 u111 111) u128 128),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [37,59] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R Z1513 u94 94),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3489,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 42 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z997,(zp true [11,14,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1774,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1774,Z1774⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z267,(zp true [11,19] [32] 0 1 (by decide)),Z267,Z267⟩,⟨(R u87 Z1176 87),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,(zp false [18,33] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z429,(zp true [21,31] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [19,21,26] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,5,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3328,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,11,37] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,(zp true [26,31,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3525,(zp false [33,39,51] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z156,(zb 51 5 (by decide)),Z156,Z156⟩,⟨Z1019,(zp true [11,21,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1847,(zp false [5,51] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨Z2787,(zp false [6,20,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z321 u23 23),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1192 87),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2053,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2053,Z2053⟩,⟨Z3056,(zp false [17,20,24] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨(R Z507 u78 78),(zp true [26,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3392,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u112 Z813 112),(zp true [7,19,21] [] 0 0 (by decide)),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u87 Z1603 87),(zp true [28,31,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 27 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
