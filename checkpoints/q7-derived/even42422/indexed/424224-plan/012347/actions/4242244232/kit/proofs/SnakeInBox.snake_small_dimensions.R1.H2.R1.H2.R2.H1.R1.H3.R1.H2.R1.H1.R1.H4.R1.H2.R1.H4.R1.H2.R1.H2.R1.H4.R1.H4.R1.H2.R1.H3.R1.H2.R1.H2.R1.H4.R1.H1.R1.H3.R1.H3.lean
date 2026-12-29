import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s26064 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 20414744088) (lf 3589) (lf 3589)) (node (lf 91811) (lf 14588952209432) (lf 91811) (lf 91811)) (node (lf 10891856397) (lf 15417615620150) (lf 10891856397) (lf 10891856397)) (node (lf 125557) (lf 23906509872) (lf 125557) (lf 125557))) (node (node (lf 20573393541) (lf 17065826906158) (lf 20573393541) (lf 20573393541)) (node (lf 8468586027) (lf 17065815596060) (lf 8468586027) (lf 8468586027)) (node (lf 45591) (lf 11013942417416) (lf 45591) (lf 45591)) (lf 100727928)) (node (node (lf 10884489741) (lf 17488084270200) (lf 10884489741) (lf 10884489741)) (node (lf 10915272581729302) (lf 17063668115486) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 24418845) (lf 13075507339276) (lf 24418845) (lf 24418845)) (lf 207153)) (node (node (lf 19253271209992) (lf 7893825645210640) (lf 19253271209992) (lf 19253271209992)) (node (lf 8949980942916766) (lf 6556823522405422) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 64872167) (lf 7331425980283924) (lf 64872167) (lf 64872167)) (lf 213345))) (node (node (node (lf 99979) (lf 17480959458328) (lf 99979) (lf 99979)) (node (lf 5299825684777029154) (lf 7894101596861464) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8389164252632262) (lf 14593515624506) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65400551) (lf 16380765699132) (lf 65400551) (lf 65400551))) (node (node (lf 4794436536768141323) (lf 30089971252) (lf 4794436536768141323) (lf 4794436536768141323)) (node (lf 23533014671) (lf 17066889341980) (lf 23533014671) (lf 23533014671)) (node (lf 23374409) (lf 11288260397064) (lf 23374409) (lf 23374409)) (lf 206089)) (node (node (lf 14315164081288) (lf 12801165244432) (lf 14315164081288) (lf 14315164081288)) (node (lf 33333792920) (lf 7472852006637598) (lf 33333792920) (lf 33333792920)) (node (lf 15491736383696) (lf 21512091662) (lf 15491736383696) (lf 15491736383696)) (lf 219451)) (node (node (lf 15482395) (lf 8951006083193872) (lf 15482395) (lf 15482395)) (node (lf 15696547384002) (lf 7895478939196462) (lf 15696547384002) (lf 15696547384002)) (node (lf 31332864681) (lf 13079559568426) (lf 31332864681) (lf 31332864681)) (lf 201071))) (node (node (node (lf 51712645) (lf 33328787484) (lf 51712645) (lf 51712645)) (node (lf 14103629321) (lf 8953893374980120) (lf 14103629321) (lf 14103629321)) (node (lf 30253883081) (lf 15421642156108) (lf 30253883081) (lf 30253883081)) (lf 65399513)) (node (node (lf 6312697351) (lf 17068650459190) (lf 6312697351) (lf 6312697351)) (node (lf 40815054864) (lf 33317492764) (lf 40815054864) (lf 40815054864)) (node (lf 65385161) (lf 13074970474504) (lf 65385161) (lf 65385161)) (lf 217369)) (node (node (lf 11422411269) (lf 11564213096464) (lf 11422411269) (lf 11422411269)) (node (lf 17205014647962) (lf 7048854174194728) (lf 17205014647962) (lf 17205014647962)) (node (lf 120551) (lf 14312731080718) (lf 120551) (lf 120551)) (lf 213321)) (node (node (lf 10069198377858070) (lf 15413589063704) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 10890808901) (lf 15418152481844) (lf 10890808901) (lf 10890808901)) (node (lf 25028547102796) (lf 11429457447972) (lf 25028547102796) (lf 25028547102796)) (lf 210303))) (node (node (node (lf 52240007) (lf 17068644167710) (lf 52240007) (lf 52240007)) (node (lf 10492234943714850) (lf 12804386476060) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 108179) (lf 13075512851468) (lf 108179) (lf 108179)) (lf 128220)) (node (node (lf 27824823943) (lf 27700010060) (lf 27824823943) (lf 27824823943)) (node (lf 15717393957) (lf 7892865451577374) (lf 15717393957) (lf 15717393957)) (node (lf 113355) (lf 6694807669316620) (lf 113355) (lf 113355)) (lf 202021)) (node (node (lf 40185491) (lf 8737700825816080) (lf 40185491) (lf 40185491)) (node (lf 50165407) (lf 8738528680768552) (lf 50165407) (lf 50165407)) (node (lf 30722597) (lf 6274108103346196) (lf 30722597) (lf 30722597)) (lf 217429)) (node (node (lf 30241275545) (lf 7470652178059288) (lf 30241275545) (lf 30241275545)) (node (lf 31329723081) (lf 15421642156084) (lf 31329723081) (lf 31329723081)) (node (lf 62758575) (lf 15965226033190) (lf 62758575) (lf 62758575)) (lf 26210232336)))) (node (node (node (node (lf 9735) (lf 13424765463576) (lf 9735) (lf 9735)) (node (lf 10280715587439138) (lf 6556820569615384) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 5984022775292528652) (lf 7895480012938294) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 13096848487663668) (lf 26324531248) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 27022140041) (lf 24470383668) (lf 27022140041) (lf 27022140041)) (node (lf 6589009423) (lf 26862446620) (lf 6589009423) (lf 6589009423)) (node (lf 60951) (lf 9776435043336) (lf 60951) (lf 60951)) (lf 199555)) (node (node (lf 9575653213215756) (lf 10464701460496) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 48058007) (lf 12528171117598) (lf 48058007) (lf 48058007)) (node (lf 49759) (lf 15961736378380) (lf 49759) (lf 49759)) (lf 207155)) (node (node (lf 42283669) (lf 7260781820802064) (lf 42283669) (lf 42283669)) (node (lf 36419) (lf 8949360842271790) (lf 36419) (lf 36419)) (node (lf 60657319) (lf 8601361919826964) (lf 60657319) (lf 60657319)) (lf 220075))) (node (node (node (lf 68101) (lf 42756124) (lf 68101) (lf 68101)) (node (lf 31050256007) (lf 7895063669542936) (lf 31050256007) (lf 31050256007)) (node (lf 8389164117101710) (lf 7895892866672698) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66973415) (lf 27945639996) (lf 66973415) (lf 66973415))) (node (node (lf 53302923) (lf 33317488180) (lf 53302923) (lf 53302923)) (node (lf 32123999887) (lf 14593515615260) (lf 32123999887) (lf 32123999887)) (node (lf 31769177) (lf 11425699351560) (lf 31769177) (lf 31769177)) (lf 199949)) (node (node (lf 47000211) (lf 14587878455312) (lf 47000211) (lf 47000211)) (node (lf 16525326907) (lf 17063668127774) (lf 16525326907) (lf 16525326907)) (node (lf 52837) (lf 11289068849166) (lf 52837) (lf 52837)) (lf 203069)) (node (node (lf 49100435) (lf 8741136799678480) (lf 49100435) (lf 49100435)) (node (lf 101959) (lf 8951422426589230) (lf 101959) (lf 101959)) (node (lf 8741766846058664) (lf 27959271472) (lf 8741766846058664) (lf 8741766846058664)) (lf 205173))) (node (node (node (lf 43330181) (lf 21918935070) (lf 43330181) (lf 43330181)) (node (lf 14105727497) (lf 12528165338140) (lf 14105727497) (lf 14105727497)) (node (lf 30253883025) (lf 8740320487450702) (lf 30253883025) (lf 30253883025)) (lf 33355379)) (node (node (lf 10615529999) (lf 14182433463354) (lf 10615529999) (lf 10615529999)) (node (lf 5516420955041973266) (lf 17070110579740) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 47691) (lf 18281953288) (lf 47691) (lf 47691)) (lf 212253)) (node (node (lf 14588969297028) (lf 7470651104317456) (lf 14588969297028) (lf 14588969297028)) (node (lf 8471211567) (lf 12529507526696) (lf 8471211567) (lf 8471211567)) (node (lf 124651) (lf 7331425174977550) (lf 124651) (lf 124651)) (lf 212301)) (node (node (lf 21650814607) (lf 6414433812757528) (lf 21650814607) (lf 21650814607)) (node (lf 10890808841) (lf 15420031537204) (lf 10890808841) (lf 10890808841)) (node (lf 12886153764588590) (lf 15964957597732) (lf 12886153764588590) (lf 12886153764588590)) (lf 217471))) (node (node (node (lf 70153) (lf 17068646789160) (lf 70153) (lf 70153)) (node (lf 45962891) (lf 14591099686940) (lf 45962891) (lf 45962891)) (node (lf 6128138514200037396) (lf 29972572180) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33355375)) (node (node (lf 7259957204161670) (lf 33337176140) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 15719492117) (lf 6415534129699870) (lf 15719492117) (lf 15719492117)) (node (lf 128723) (lf 10189288777740) (lf 128723) (lf 128723)) (lf 200999)) (node (node (lf 41758355) (lf 13763241601040) (lf 41758355) (lf 41758355)) (node (lf 66944695) (lf 17065010305064) (lf 66944695) (lf 66944695)) (node (lf 61196965) (lf 6274520420209684) (lf 61196965) (lf 61196965)) (lf 213335)) (node (node (lf 42283665) (lf 6415533324393496) (lf 42283665) (lf 42283665)) (node (lf 7614145052117128) (lf 17484844941364) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8953285932850350) (lf 8597241167111206) (lf 8953285932850350) (lf 8953285932850350)) (lf 13770105589776)))) (node (node (node (node (lf 75397) (lf 26212341784) (lf 75397) (lf 75397)) (node (lf 44386949) (lf 7471614250740760) (lf 44386949) (lf 44386949)) (node (lf 6020685853485732934) (lf 8740317266225206) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65399509) (lf 31972685872) (lf 65399509) (lf 65399509))) (node (node (lf 7048439726935172) (lf 51157044) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14911036943) (lf 30089963548) (lf 14911036943) (lf 14911036943)) (node (lf 111255) (lf 10188751906824) (lf 111255) (lf 111255)) (lf 206083)) (node (node (lf 28089589389) (lf 7469551592681488) (lf 28089589389) (lf 28089589389)) (node (lf 33201942195) (lf 8949358694788126) (lf 33201942195) (lf 33201942195)) (node (lf 115423) (lf 7331424906542092) (lf 115423) (lf 115423)) (lf 210231)) (node (node (lf 56967833) (lf 8949631693648912) (lf 56967833) (lf 56967833)) (node (lf 100933) (lf 7471892081439790) (lf 100933) (lf 100933)) (node (lf 12674634408839208) (lf 13078754262052) (lf 12674634408839208) (lf 12674634408839208)) (lf 202089))) (node (node (node (lf 18092549) (lf 26221245468) (lf 18092549) (lf 18092549)) (node (lf 8104935117636742) (lf 17062862821400) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 10892384785) (lf 8952248670928954) (lf 10892384785) (lf 10892384785)) (lf 31780457)) (node (node (lf 10342375949) (lf 13425310200886) (lf 10342375949) (lf 10342375949)) (node (lf 32128196239) (lf 26863505436) (lf 32128196239) (lf 32128196239)) (node (lf 31765017) (lf 11700580406280) (lf 31765017) (lf 31765017)) (lf 220433)) (node (node (lf 7121152531) (lf 10877018323984) (lf 7121152531) (lf 7121152531)) (node (lf 5660817894048293914) (lf 7895889108576286) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 58987) (lf 6696732083115022) (lf 58987) (lf 58987)) (lf 200005)) (node (node (lf 9996488740972556) (lf 11977602119704) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5876288089845695494) (lf 13768341875764) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 29152843) (lf 16791485081650) (lf 29152843) (lf 29152843)) (lf 214393))) (node (node (node (lf 10228231) (lf 12803741611038) (lf 10228231) (lf 10228231)) (node (lf 61166247) (lf 14177439071260) (lf 61166247) (lf 61166247)) (node (lf 54891153) (lf 8953901428043860) (lf 54891153) (lf 54891153)) (lf 128747)) (node (node (lf 21378702987) (lf 17068651507770) (lf 21378702987) (lf 21378702987)) (node (lf 16655125669538) (lf 17483234322460) (lf 16655125669538) (lf 16655125669538)) (node (lf 63059) (lf 8386955540200456) (lf 63059) (lf 63059)) (lf 210207)) (node (node (lf 28494080644) (lf 11976529959952) (lf 28494080644) (lf 28494080644)) (node (lf 17062196783) (lf 17065010292776) (lf 17062196783) (lf 17062196783)) (node (lf 8530729332999330) (lf 11428946791444) (lf 8530729332999330) (lf 8530729332999330)) (lf 213327)) (node (node (lf 25677344399) (lf 7469964983286808) (lf 25677344399) (lf 25677344399)) (node (lf 14114132489) (lf 28476217396) (lf 14114132489) (lf 14114132489)) (node (lf 66969323) (lf 14315683870756) (lf 66969323) (lf 66969323)) (lf 203137))) (node (node (node (lf 9804456457) (lf 13424771230766) (lf 9804456457) (lf 9804456457)) (node (lf 8245948290253962) (lf 23367539740) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8600134121530564) (lf 25543353918) (lf 8600134121530564) (lf 8600134121530564)) (lf 34291441343)) (node (node (lf 74257) (lf 17070130262094) (lf 74257) (lf 74257)) (node (lf 10844766129644564) (lf 8948808938970142) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 128667) (lf 21511561228) (lf 128667) (lf 128667)) (lf 199979)) (node (node (lf 48049799) (lf 15412515334160) (lf 48049799) (lf 48049799)) (node (lf 25684700831) (lf 8951421621282856) (lf 25684700831) (lf 25684700831)) (node (lf 118375) (lf 15962810114068) (lf 118375) (lf 118375)) (lf 221527)) (node (node (lf 15414813339792) (lf 7893276963134488) (lf 15414813339792) (lf 15414813339792)) (node (lf 8177645701662856) (lf 7471893155181622) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62509264) (lf 15965226039334) (lf 62509264) (lf 62509264)) (lf 17480957361168)))) (node (node (node (node (lf 75399) (lf 15419375140888) (lf 75399) (lf 75399)) (node (lf 7394316839) (lf 7049676660438040) (lf 7394316839) (lf 7394316839)) (node (lf 6020685853350202382) (lf 8953897401511990) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33354359) (lf 13080607619122) (lf 33354359) (lf 33354359))) (node (node (lf 3938827) (lf 28476212788) (lf 3938827) (lf 3938827)) (node (lf 14910510607) (lf 13768341875740) (lf 14910510607) (lf 14910510607)) (node (lf 126615) (lf 21510518792) (lf 126615) (lf 126615)) (lf 220075)) (node (node (lf 28093784717) (lf 11564209944592) (lf 28093784717) (lf 28093784717)) (node (lf 127671) (lf 7471889933956126) (lf 127671) (lf 127671)) (node (lf 115297) (lf 6695220254615566) (lf 115297) (lf 115297)) (lf 220471)) (node (node (lf 8141339) (lf 15412515346448) (lf 8141339) (lf 8141339)) (node (lf 5840188786643076100) (lf 14591905011758) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61197993) (lf 13079022697510) (lf 61197993) (lf 61197993)) (lf 200045))) (node (node (node (lf 18106885) (lf 28496930844) (lf 18106885) (lf 18106885)) (node (lf 5513169417) (lf 8740313239693336) (lf 5513169417) (lf 5513169417)) (node (lf 13040392777) (lf 7895894745720904) (lf 13040392777) (lf 13040392777)) (lf 65400565)) (node (node (lf 38083205) (lf 14592978742307) (lf 38083205) (lf 38083205)) (node (lf 40815057960) (lf 17481623703580) (lf 40815057960) (lf 40815057960)) (node (lf 56994457) (lf 14311925768200) (lf 56994457) (lf 56994457)) (lf 205077)) (node (node (lf 7121154581) (lf 7892176377756688) (lf 7121154581) (lf 7121154581)) (node (lf 13081846043802) (lf 8952244912832542) (lf 13081846043802) (lf 13081846043802)) (node (lf 120549) (lf 16374323240974) (lf 120549) (lf 120549)) (lf 209221)) (node (node (lf 5119330265992800268) (lf 13764315330584) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 60661447) (lf 17066889342004) (lf 60661447) (lf 60661447)) (node (lf 65918635) (lf 14319194513470) (lf 65918635) (lf 65918635)) (lf 221561))) (node (node (node (lf 18632199) (lf 14182426123294) (lf 18632199) (lf 18632199)) (node (lf 61166217) (lf 17475986537500) (lf 61166217) (lf 61166217)) (node (lf 42515) (lf 15352396292104) (lf 42515) (lf 42515)) (lf 66975419)) (node (node (lf 27821153927) (lf 14595423774792) (lf 27821153927) (lf 27821153927)) (node (lf 8201201189) (lf 11566092144670) (lf 8201201189) (lf 8201201189)) (node (lf 63003) (lf 8388192490790920) (lf 63003) (lf 63003)) (lf 218399)) (node (node (lf 14430743) (lf 11976536251408) (lf 14430743) (lf 14430743)) (node (lf 17062194719) (lf 7893828866436136) (lf 17062194719) (lf 17062194719)) (node (lf 30726757) (lf 21513664532) (lf 30726757) (lf 30726757)) (lf 221519)) (node (node (lf 7824008820894862) (lf 6133646028722200) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 31327621831) (lf 14596199980084) (lf 31327621831) (lf 31327621831)) (node (lf 62770895) (lf 16789594470436) (lf 62770895) (lf 62770895)) (lf 13421542128656))) (node (node (node (lf 4758337233296296964) (lf 26218108974) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 87180) (lf 23373831196) (lf 87180) (lf 87180)) (node (lf 8600133718083732) (lf 25523158064) (lf 8600133718083732) (lf 8600133718083732)) (lf 17557083503806)) (node (node (lf 6581132809) (lf 17070935568468) (lf 6581132809) (lf 6581132809)) (node (lf 10911423350197270) (lf 21226350622) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 25475661) (lf 14315162738700) (lf 25475661) (lf 25475661)) (lf 198961)) (node (node (lf 9857674860046344) (lf 7049400708787216) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 34275686047) (lf 14591904999470) (lf 34275686047) (lf 34275686047)) (node (lf 62771943) (lf 8597238751192084) (lf 62771943) (lf 62771943)) (lf 218459)) (node (node (lf 26147) (lf 12802238998552) (lf 26147) (lf 26147)) (node (lf 61710027) (lf 7472855227863094) (lf 61710027) (lf 61710027)) (node (lf 64875251) (lf 22832767018) (lf 64875251) (lf 64875251)) (lf 13421544225816))))) (node (node (node (node (node (lf 5637) (lf 21917362200) (lf 5637) (lf 5637)) (node (lf 84517) (lf 15413589075992) (lf 84517) (lf 84517)) (node (lf 14651005453) (lf 17066889353270) (lf 14651005453) (lf 14651005453)) (node (lf 15733664309) (lf 16379155080240) (lf 15733664309) (lf 15733664309))) (node (node (lf 22720877189) (lf 17068648362030) (lf 22720877189) (lf 22720877189)) (node (lf 6589011471) (lf 17478134029340) (lf 6589011471) (lf 6589011471)) (node (lf 42567) (lf 9638996088840) (lf 42567) (lf 42567)) (lf 100727904)) (node (node (lf 10884489737) (lf 10464695169040) (lf 10884489737) (lf 10884489737)) (node (lf 50163379) (lf 17475986548766) (lf 50163379) (lf 50163379)) (node (lf 59095765) (lf 13075507345420) (lf 59095765) (lf 59095765)) (lf 197939)) (node (node (lf 40185493) (lf 8738250581634064) (lf 40185493) (lf 40185493)) (node (lf 97953) (lf 7471617203530798) (lf 97953) (lf 97953)) (node (lf 62770887) (lf 8386957150813204) (lf 62770887) (lf 62770887)) (lf 215393))) (node (node (node (lf 83603) (lf 26213891100) (lf 83603) (lf 83603)) (node (lf 5299825134215644166) (lf 8738526533284888) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 7825252091006094) (lf 17067426224186) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65400503) (lf 14319978842172) (lf 65400503) (lf 65400503))) (node (node (lf 37558923) (lf 30115938356) (lf 37558923) (lf 37558923)) (node (lf 32123999911) (lf 17479207775260) (lf 32123999911) (lf 32123999911)) (node (lf 31765077) (lf 11288263542792) (lf 31765077) (lf 31765077)) (lf 208137)) (node (node (lf 14315164080264) (lf 13763241588752) (lf 14315164080264) (lf 14315164080264)) (node (lf 95803) (lf 8739489411272734) (lf 95803) (lf 95803)) (node (lf 15491736383648) (lf 13078212672526) (lf 15491736383648) (lf 15491736383648)) (lf 220475)) (node (node (lf 41760403) (lf 7895887229528080) (lf 41760403) (lf 41760403)) (node (lf 14595424355460) (lf 8739903875619886) (lf 14595424355460) (lf 14595424355460)) (node (lf 65393353) (lf 41973808) (lf 65393353) (lf 65393353)) (lf 205711))) (node (node (node (lf 39131781) (lf 33337176092) (lf 39131781) (lf 39131781)) (node (lf 6587435529) (lf 11566088993820) (lf 6587435529) (lf 6587435529)) (node (lf 54894281) (lf 17070915889228) (lf 54894281) (lf 54894281)) (lf 65393369)) (node (node (lf 10607664647) (lf 17480967322678) (lf 10607664647) (lf 10607664647)) (node (lf 91699) (lf 34124371996) (lf 91699) (lf 91699)) (node (lf 56988313) (lf 13487288907784) (lf 56988313) (lf 56988313)) (lf 218393)) (node (node (lf 4974933053048890372) (lf 6555857423192080) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8202775069) (lf 11979757476904) (lf 8202775069) (lf 8202775069)) (node (lf 124647) (lf 15962004813838) (lf 124647) (lf 124647)) (lf 214345)) (node (node (lf 10069198377858062) (lf 17062862796824) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 14112034373) (lf 17067426214964) (lf 14112034373) (lf 14112034373)) (node (lf 48883877964) (lf 11429460593700) (lf 48883877964) (lf 48883877964)) (lf 211867))) (node (node (node (lf 43855495) (lf 17480961031198) (lf 43855495) (lf 43855495)) (node (lf 10492233332311050) (lf 13766462820380) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 109141) (lf 13075781286926) (lf 109141) (lf 109141)) (lf 65661148)) (node (node (lf 27829026447) (lf 28496930892) (lf 27829026447) (lf 27829026447)) (node (lf 15717393941) (lf 8737290388000798) (lf 15717393941) (lf 15717393941)) (node (lf 128733) (lf 7328126371634188) (lf 128733) (lf 128733)) (lf 207141)) (node (node (lf 41759383) (lf 8948807059921936) (lf 41759383) (lf 41759383)) (node (lf 66944699) (lf 8949634914874408) (lf 66944699) (lf 66944699)) (node (lf 26511909) (lf 11289874155540) (lf 26511909) (lf 26511909)) (lf 218453)) (node (node (lf 42286737) (lf 8737289582694424) (lf 42286737) (lf 42286737)) (node (lf 31327621769) (lf 17070915889204) (lf 31327621769) (lf 31327621769)) (node (lf 34288293551) (lf 16377544466470) (lf 34288293551) (lf 34288293551)) (lf 13424763366416)))) (node (node (node (node (lf 4650039322884967428) (lf 12803740038168) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10280713976038404) (lf 7049401782529048) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 106063) (lf 8739904949361718) (lf 106063) (lf 106063)) (node (lf 65399539) (lf 27938289712) (lf 65399539) (lf 65399539))) (node (node (lf 5921439234722948) (lf 26220194868) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14911036967) (lf 19949596) (lf 14911036967) (lf 14911036967)) (node (lf 6165082517612825622) (lf 7328125834763272) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 201987)) (node (node (lf 9575653213215752) (lf 6414020422152208) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 64843431) (lf 7471615056047134) (lf 64843431) (lf 64843431)) (node (lf 48719) (lf 18818824204) (lf 48719) (lf 48719)) (lf 214325)) (node (node (lf 40184457) (lf 7471888054907920) (lf 40184457) (lf 40184457)) (node (lf 101059) (lf 7049679613228078) (lf 101059) (lf 101059)) (node (lf 8671741968485542) (lf 22053675044) (lf 8671741968485542) (lf 8671741968485542)) (lf 221537))) (node (node (node (lf 3412485) (lf 51144732) (lf 3412485) (lf 3412485)) (node (lf 6415535501558918) (lf 8739488605966360) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 107089) (lf 8740317803096122) (lf 107089) (lf 107089)) (node (lf 66973367) (lf 31166877756) (lf 66973367) (lf 66973367))) (node (node (lf 72205) (lf 33337176116) (lf 72205) (lf 72205)) (node (lf 25681546895) (lf 15418152481820) (lf 25681546895) (lf 25681546895)) (node (lf 25473561) (lf 11425702497288) (lf 25473561) (lf 25473561)) (lf 211217)) (node (node (lf 7400970914441363) (lf 15412515321872) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8202774059) (lf 17475986561054) (lf 8202774059) (lf 8202774059)) (node (lf 54885) (lf 11426507803662) (lf 54885) (lf 54885)) (lf 209815)) (node (node (lf 49100427) (lf 8953892301238288) (lf 49100427) (lf 49100427)) (node (lf 20746823) (lf 8741140826210350) (lf 20746823) (lf 20746823)) (node (lf 120427) (lf 31180509232) (lf 120427) (lf 120427)) (lf 203659))) (node (node (node (lf 51718789) (lf 26213902366) (lf 51718789) (lf 51718789)) (node (lf 44388005) (lf 12803044293660) (lf 44388005) (lf 44388005)) (node (lf 54894225) (lf 8951426721556558) (lf 54894225) (lf 54894225)) (lf 33355323)) (node (node (lf 6316367371) (lf 14594750326842) (lf 6316367371) (lf 6316367371)) (node (lf 32664022707) (lf 17482429013020) (lf 32664022707) (lf 32664022707)) (node (lf 63069) (lf 16373517940744) (lf 63069) (lf 63069)) (lf 215325)) (node (node (lf 28494080658) (lf 7892863572529168) (lf 28494080658) (lf 28494080658)) (node (lf 8471211551) (lf 12804386482216) (lf 8471211551) (lf 8471211551)) (node (lf 120515) (lf 8386956345506830) (lf 120515) (lf 120515)) (lf 215373)) (node (node (lf 21650812559) (lf 6555171302161432) (lf 21650812559) (lf 21650812559)) (node (lf 14112034313) (lf 17069305270324) (lf 14112034313) (lf 14112034313)) (node (lf 12885122300288046) (lf 12254094320676) (lf 12885122300288046) (lf 12885122300288046)) (lf 219519))) (node (node (node (lf 3359904263) (lf 17480963652648) (lf 3359904263) (lf 3359904263)) (node (lf 61693611) (lf 15415736553500) (lf 61693611) (lf 61693611)) (node (lf 6128983214411523092) (lf 19886012436) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33353327)) (node (node (lf 7259959083474570) (lf 34142485580) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15717386773) (lf 6556271619103774) (lf 15717386773) (lf 15717386773)) (node (lf 108187) (lf 6695219986180108) (lf 108187) (lf 108187)) (lf 202023)) (node (node (lf 48049811) (lf 19347302416) (lf 48049811) (lf 48049811)) (node (lf 50159263) (lf 17477328738344) (lf 50159263) (lf 50159263)) (node (lf 64342725) (lf 12251944214548) (lf 64342725) (lf 64342725)) (lf 214359)) (node (node (lf 30241272465) (lf 6556270813797400) (lf 30241272465) (lf 30241272465)) (node (lf 8177095005538440) (lf 17488066179124) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62771921) (lf 13078997006374) (lf 62771921) (lf 62771921)) (lf 26210244624)))) (node (node (node (node (lf 83589) (lf 14182424550424) (lf 83589) (lf 83589)) (node (lf 60117669) (lf 7893826718952472) (lf 60117669) (lf 60117669)) (node (lf 6020121941324106766) (lf 8951423500331062) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64342741) (lf 32779565104) (lf 64342741) (lf 64342741))) (node (node (lf 7048439728771718) (lf 27700010036) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6319525391) (lf 33317480476) (lf 6319525391) (lf 6319525391)) (node (lf 108183) (lf 6695219449309192) (lf 108183) (lf 108183)) (lf 208131)) (node (node (lf 28093784719) (lf 8736188997316624) (lf 28093784719) (lf 28093784719)) (node (lf 8668436843023510) (lf 7049677465744414) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114383) (lf 7331837223405580) (lf 114383) (lf 114383)) (lf 213303)) (node (node (lf 56963721) (lf 7472850127589392) (lf 56963721) (lf 56963721)) (node (lf 11428729413) (lf 7894104549651502) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 16789606033444) (lf 12673603213496360) (lf 12673603213496360)) (lf 207209))) (node (node (node (lf 18094597) (lf 26894700572) (lf 18094597) (lf 18094597)) (node (lf 8104935922943110) (lf 17475181254680) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 13040393801) (lf 8953897938382906) (lf 13040393801) (lf 13040393801)) (lf 31779433)) (node (node (lf 9434636550935556) (lf 13770115551286) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16380782793870) (lf 14595394670620) (lf 16380782793870) (lf 16380782793870)) (node (lf 59093717) (lf 7330049980126216) (lf 59093717) (lf 59093717)) (lf 212243)) (node (node (lf 11416119827) (lf 6414432739015696) (lf 11416119827) (lf 11416119827)) (node (lf 5660817894048289818) (lf 8740314044999710) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58915) (lf 8385581955961870) (lf 58915) (lf 58915)) (lf 202053)) (node (node (lf 9998687764228108) (lf 20414740504) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 54366919) (lf 14180660309044) (lf 54366919) (lf 54366919)) (node (lf 29152811) (lf 27959271484) (lf 29152811) (lf 29152811)) (lf 215971))) (node (node (node (lf 18616839) (lf 13425303909406) (lf 18616839) (lf 18616839)) (node (lf 44386953) (lf 14589757504540) (lf 44386953) (lf 44386953)) (node (lf 59089553) (lf 8953903038656608) (lf 59089553) (lf 59089553)) (lf 128699)) (node (node (lf 23526186635) (lf 17480968371258) (lf 23526186635) (lf 23526186635)) (node (lf 16654588003474) (lf 17072526508060) (lf 16654588003474) (lf 16654588003474)) (node (lf 42523) (lf 7331836686534664) (lf 42523) (lf 42523)) (lf 213279)) (node (node (lf 77335) (lf 6415532250651664) (lf 77335) (lf 77335)) (node (lf 17062196767) (lf 17477328726056) (lf 17062196767) (lf 17062196767)) (node (lf 117349) (lf 11703824700436) (lf 117349) (lf 117349)) (lf 215375)) (node (node (lf 7821947101064334) (lf 7892177451498520) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5912387943877872708) (lf 30089975860) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62772943) (lf 15964957603876) (lf 62772943) (lf 62772943)) (lf 205185))) (node (node (node (lf 9808650761) (lf 12805219316782) (lf 9808650761) (lf 9808650761)) (node (lf 44911245) (lf 12530312829980) (lf 44911245) (lf 44911245)) (node (lf 7755433910044820) (lf 25543360062) (lf 7755433910044820) (lf 7755433910044820)) (lf 34290392767)) (node (node (lf 2285640201) (lf 17482447125582) (lf 2285640201) (lf 2285640201)) (node (lf 10844765189326868) (lf 12528165349406) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 8811378329097370) (lf 12253578421260) (lf 8811378329097370) (lf 8811378329097370)) (lf 203051)) (node (node (lf 6414433838244998) (lf 17061789067280) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 34275686071) (lf 8741140020903976) (lf 34275686071) (lf 34275686071)) (node (lf 27577927) (lf 16787446980628) (lf 27577927) (lf 27577927)) (lf 210267)) (node (node (lf 18979) (lf 8737701899557912) (lf 18979) (lf 18979)) (node (lf 104011) (lf 7894105623393334) (lf 104011) (lf 104011)) (node (lf 118992) (lf 22308485158) (lf 118992) (lf 118992)) (lf 20410284056)))) (node (node (node (node (lf 99975) (lf 17062862800408) (lf 99975) (lf 99975)) (node (lf 7394315783) (lf 12802243720216) (lf 7394315783) (lf 7394315783)) (node (lf 32132931271) (lf 7472855764734010) (lf 32132931271) (lf 32132931271)) (node (lf 31780407) (lf 16791473518642) (lf 31780407) (lf 31780407))) (node (node (lf 11278859) (lf 28505319476) (lf 11278859) (lf 11278859)) (node (lf 14914706983) (lf 24447577116) (lf 14914706983) (lf 14914706983)) (node (lf 8670640303869078) (lf 13078211099656) (lf 8670640303869078) (lf 8670640303869078)) (lf 222127)) (node (node (lf 28093784713) (lf 11976528377872) (lf 28093784713) (lf 28093784713)) (node (lf 86681) (lf 7894102402167838) (lf 86681) (lf 86681)) (node (lf 12391577405141072) (lf 11428945218574) (lf 12391577405141072) (lf 12391577405141072)) (lf 210235)) (node (node (lf 15481371) (lf 17061789079568) (lf 15481371) (lf 15481371)) (node (lf 5840189336935760900) (lf 15416541878318) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 31333388969) (lf 14315973287974) (lf 31333388969) (lf 31333388969)) (lf 203117))) (node (node (node (lf 37032581) (lf 28505319452) (lf 37032581) (lf 37032581)) (node (lf 14103629349) (lf 8951419473799192) (lf 14103629349) (lf 14103629349)) (node (lf 10891858449) (lf 8740319682144328) (lf 10891858449) (lf 10891858449)) (lf 65400553)) (node (node (lf 19364385924) (lf 14592978748982) (lf 19364385924) (lf 19364385924)) (node (lf 20897309675536) (lf 27669338140) (lf 20897309675536) (lf 20897309675536)) (node (lf 59093705) (lf 15961199501320) (lf 59093705) (lf 59093705)) (lf 211225)) (node (node (lf 11416121877) (lf 8736601314180112) (lf 11416121877) (lf 11416121877)) (node (lf 17205419664554) (lf 8953894180286494) (lf 17205419664554) (lf 17205419664554)) (node (lf 124645) (lf 8386131711779854) (lf 124645) (lf 124645)) (lf 197959)) (node (node (lf 9998691925764108) (lf 20421031960) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 54365831) (lf 17479207775284) (lf 54365831) (lf 54365831)) (node (lf 61707947) (lf 15968461967422) (lf 61707947) (lf 61707947)) (lf 199555))) (node (node (node (lf 37556871) (lf 14590448019486) (lf 37556871) (lf 37556871)) (node (lf 15965644998792) (lf 11979749609500) (lf 15965644998792) (lf 15965644998792)) (node (lf 109267) (lf 21511579148) (lf 109267) (lf 109267)) (lf 65661148)) (node (node (lf 23529857679) (lf 15420057501768) (lf 23529857679) (lf 23529857679)) (node (lf 8201201173) (lf 6415121812836382) (lf 8201201173) (lf 8201201173)) (node (lf 6237280849675981850) (lf 8599298724896776) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 220447)) (node (node (lf 14429715) (lf 7259957187075088) (lf 14429715) (lf 14429715)) (node (lf 17062190623) (lf 8949360036965416) (lf 17062190623) (lf 17062190623)) (node (lf 28625477) (lf 13078214245396) (lf 28625477) (lf 28625477)) (lf 211285)) (node (node (lf 7824008685366414) (lf 11565286838296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 29180138181) (lf 15420836846644) (lf 29180138181) (lf 29180138181)) (node (lf 62770863) (lf 11704606938150) (lf 62770863) (lf 62770863)) (lf 13422884311056))) (node (node (node (lf 20573393543) (lf 14594747181102) (lf 20573393543) (lf 20573393543)) (node (lf 84108) (lf 14179586563100) (lf 84108) (lf 84108)) (node (lf 48729) (lf 25526303792) (lf 48729) (lf 48729)) (lf 17556546632894)) (node (node (lf 10884489743) (lf 17483252431956) (lf 10884489743) (lf 10884489743)) (node (lf 10915272581735462) (lf 14177439082526) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 25475613) (lf 11426239368204) (lf 25475613) (lf 25475613)) (lf 201009)) (node (node (lf 19253271211028) (lf 12526292069392) (lf 19253271211028) (lf 19253271211028)) (node (lf 25683648159) (lf 15416541866030) (lf 25683648159) (lf 25683648159)) (node (lf 64869095) (lf 13076581087252) (lf 64869095) (lf 64869095)) (lf 221531)) (node (node (lf 84643) (lf 13764315342872) (lf 84643) (lf 84643)) (node (lf 54367883) (lf 7895067696074806) (lf 54367883) (lf 54367883)) (node (lf 64349875) (lf 15965762910250) (lf 64349875) (lf 64349875)) (lf 13422886408216))))) (node (node (node (node (node (lf 9733) (lf 20418684952) (lf 9733) (lf 9733)) (node (lf 13569905189) (lf 17062862809112) (lf 13569905189) (lf 13569905189)) (node (lf 12502469133) (lf 17479207786550) (lf 12502469133) (lf 12502469133)) (node (lf 16271059509) (lf 16791473513520) (lf 16271059509) (lf 16271059509))) (node (node (lf 27022135941) (lf 17478143769646) (lf 27022135941) (lf 27022135941)) (node (lf 14911036971) (lf 24441808924) (lf 14911036971) (lf 14911036971)) (node (lf 42519) (lf 7327988395808776) (lf 42519) (lf 42519)) (lf 100724832)) (node (node (lf 9573450028423176) (lf 5569595485728784) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 48064167) (lf 6556821374921758) (lf 48064167) (lf 48064167)) (node (lf 115421) (lf 13487825778700) (lf 115421) (lf 115421)) (lf 202035)) (node (node (lf 42283671) (lf 8949356815739920) (lf 42283671) (lf 42283671)) (node (lf 97440) (lf 7893829671742510) (lf 97440) (lf 97440)) (node (lf 62770855) (lf 8598063384919060) (lf 62770855) (lf 62770855)) (lf 217441))) (node (node (node (lf 99987) (lf 26216517660) (lf 99987) (lf 99987)) (node (lf 31050257063) (lf 8949632767390744) (lf 31050257063) (lf 31050257063)) (node (lf 8389164252632206) (lf 17479744657466) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66973427) (lf 15969252575292) (lf 66973427) (lf 66973427))) (node (node (lf 44898955) (lf 33317480483) (lf 44898955) (lf 44898955)) (node (lf 25681548943) (lf 13768878748700) (lf 25681548943) (lf 25681548943)) (node (lf 23374361) (lf 7329637663262728) (lf 23374361) (lf 23374361)) (lf 216331)) (node (node (lf 13380115) (lf 19347290128) (lf 13380115) (lf 13380115)) (node (lf 8471737907) (lf 14589757528094) (lf 8471737907) (lf 8471737907)) (node (lf 15491736379552) (lf 14315163262990) (lf 15491736379552) (lf 15491736379552)) (lf 198973)) (node (node (lf 41760395) (lf 8740312165951504) (lf 41760395) (lf 41760395)) (node (lf 15694935983236) (lf 7895891256059950) (lf 15694935983236) (lf 15694935983236)) (node (lf 65393321) (lf 25543343152) (lf 65393321) (lf 65393321)) (lf 209263))) (node (node (node (lf 43326085) (lf 34142485532) (lf 43326085) (lf 43326085)) (node (lf 14105727525) (lf 11978407427100) (lf 14105727525) (lf 14105727525)) (node (lf 28105872017) (lf 17483234322508) (lf 28105872017) (lf 28105872017)) (lf 17144231350488)) (node (node (lf 6316368399) (lf 13770116599866) (lf 6316368399) (lf 6316368399)) (node (lf 7933291059) (lf 14596199980060) (lf 7933291059) (lf 7933291059)) (node (lf 65385113) (lf 14311925774344) (lf 65385113) (lf 65385113)) (lf 220441)) (node (node (lf 28628560531) (lf 11564219387920) (lf 28628560531) (lf 28628560531)) (node (lf 42428822580) (lf 7893279110618152) (lf 42428822580) (lf 42428822580)) (node (lf 118467) (lf 19087259662) (lf 118467) (lf 118467)) (lf 216393)) (node (node (lf 10069198377856014) (lf 17475181230104) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 9816541705) (lf 17479744648244) (lf 9816541705) (lf 9816541705)) (node (lf 122479) (lf 8174203796737060) (lf 122479) (lf 122479)) (lf 213375))) (node (node (node (lf 52252295) (lf 26216523816) (lf 52252295) (lf 52252295)) (node (lf 10492234942923786) (lf 22568521756) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 15725791765) (lf 21513676308) (lf 15725791765) (lf 15725791765)) (lf 125148)) (node (node (lf 6132957785691270) (lf 28505319500) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8201194005) (lf 8948396622106654) (lf 8201194005) (lf 8201194005)) (node (lf 113307) (lf 8383657542163468) (lf 113307) (lf 113307)) (lf 208165)) (node (node (lf 40185479) (lf 12526286301200) (lf 40185479) (lf 40185479)) (node (lf 50163375) (lf 7472853348814888) (lf 50163375) (lf 50163375)) (node (lf 64344805) (lf 8596276678510612) (lf 64344805) (lf 64344805)) (lf 221525)) (node (node (lf 30241275537) (lf 8948395816800280) (lf 30241275537) (lf 30241275537)) (node (lf 31329718921) (lf 17483234322484) (lf 31329718921) (lf 31329718921)) (node (lf 34288291503) (lf 12254362756134) (lf 34288291503) (lf 34288291503)) (lf 12803737941008)))) (node (node (node (node (lf 69253) (lf 13425302336536) (lf 69253) (lf 69253)) (node (lf 5263726380768838660) (lf 12527365811224) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 14918915655) (lf 8951011183467574) (lf 14918915655) (lf 14918915655)) (node (lf 64349909) (lf 31165806640) (lf 64349909) (lf 64349909))) (node (node (lf 7047339141565572) (lf 26221245492) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8468585999) (lf 27669325852) (lf 8468585999) (lf 8468585999)) (node (lf 111303) (lf 11015016163336) (lf 111303) (lf 111303)) (lf 203659)) (node (node (lf 9575653213214728) (lf 6554757911556112) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25683650215) (lf 7893827524258846) (lf 25683650215) (lf 25683650215)) (node (lf 65119) (lf 16374054811660) (lf 65119) (lf 65119)) (lf 219445)) (node (node (lf 56963733) (lf 7894100523119632) (lf 56963733) (lf 56963733)) (node (lf 102083) (lf 12805196510254) (lf 102083) (lf 102083)) (node (lf 119401) (lf 12254120535076) (lf 119401) (lf 119401)) (lf 207203))) (node (node (node (lf 5509637) (lf 24470383644) (lf 5509637) (lf 5509637)) (node (lf 8104935923207842) (lf 14588952221720) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 10892384841) (lf 8951424037201978) (lf 10892384841) (lf 10892384841)) (node (lf 8953906156129462) (lf 16798721298492) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 3896777227) (lf 34134096948) (lf 3896777227) (lf 3896777227)) (node (lf 32128196263) (lf 17067426214940) (lf 32128196263) (lf 32128196263)) (node (lf 31765065) (lf 7329775102217224) (lf 31765065) (lf 31765065)) (lf 215313)) (node (node (lf 76309) (lf 17061789054992) (lf 76309) (lf 76309)) (node (lf 8202774043) (lf 7473264323501086) (lf 8202774043) (lf 8202774043)) (node (lf 58981) (lf 8385307078052878) (lf 58981) (lf 58981)) (lf 222127)) (node (node (lf 12803069781130) (lf 10878086297624) (lf 12803069781130) (lf 12803069781130)) (node (lf 27041351) (lf 8952247060316206) (lf 27041351) (lf 27041351)) (node (lf 29153899) (lf 31985818672) (lf 29153899) (lf 29153899)) (lf 211321))) (node (node (node (lf 51726981) (lf 12528863702046) (lf 51726981) (lf 51726981)) (node (lf 31317118629) (lf 13765120637980) (lf 31317118629) (lf 31317118629)) (node (lf 59089609) (lf 8741145926484052) (lf 59089609) (lf 59089609)) (lf 130811)) (node (node (lf 6316367367) (lf 15419384053818) (lf 6316367367) (lf 6316367367)) (node (lf 32664020627) (lf 15421642156060) (lf 32664020627) (lf 32664020627)) (node (lf 47643) (lf 16785836374024) (lf 47643) (lf 47643)) (lf 218397)) (node (node (lf 14588969297028) (lf 8737288508952592) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062196791) (lf 14591099693096) (lf 17062196791) (lf 17062196791)) (node (lf 124611) (lf 7331837491841038) (lf 124611) (lf 124611)) (lf 216397)) (node (node (lf 25677872783) (lf 7047752515075096) (lf 25677872783) (lf 25677872783)) (node (lf 10890807817) (lf 17481623703604) (lf 10890807817) (lf 10890807817)) (node (lf 12886153764576302) (lf 8597240898675748) (lf 12886153764576302) (lf 12886153764576302)) (lf 221567))) (node (node (node (lf 3359904261) (lf 23396640814) (lf 3359904261) (lf 3359904261)) (node (lf 49108619) (lf 17065010286620) (lf 49108619) (lf 49108619)) (node (lf 6128982939130169364) (lf 41985584) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 33349183)) (node (node (lf 7259959083474566) (lf 14596229081166) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 10840916898629652) (lf 7893277768440862) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 128715) (lf 7328538688497676) (lf 128715) (lf 128715)) (lf 208167)) (node (node (lf 41758343) (lf 14175560034320) (lf 41758343) (lf 41758343)) (node (lf 66944687) (lf 7895890450753576) (lf 66944687) (lf 66944687)) (node (lf 64342693) (lf 19879976980) (lf 64342693) (lf 64342693)) (lf 217431)) (node (node (lf 59064985) (lf 7048852026711064) (lf 59064985) (lf 59064985)) (node (lf 8177644761352328) (lf 7049680686969910) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 122088) (lf 13491315439654) (lf 122088) (lf 122088)) (lf 15419373043728)))) (node (node (node (node (lf 99973) (lf 14590446446616) (lf 99973) (lf 99973)) (node (lf 15690632610948) (lf 8738251655375896) (lf 15690632610948) (lf 15690632610948)) (node (lf 6020685853485732878) (lf 8741141899952182) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17075377129684) (lf 14319173532720) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7048439728771716) (lf 28476205091) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14910510631) (lf 34124359708) (lf 14910510631) (lf 14910510631)) (node (lf 126663) (lf 7328538151626760) (lf 126663) (lf 126663)) (lf 209815)) (node (node (lf 21647137417) (lf 8947295231422480) (lf 21647137417) (lf 21647137417)) (node (lf 93865) (lf 12803049026590) (lf 93865) (lf 93865)) (node (lf 130783) (lf 8388193027661836) (lf 130783) (lf 130783)) (lf 214327)) (node (node (lf 7610840062175368) (lf 8739487532224528) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10353936901) (lf 8738529486074926) (lf 10353936901) (lf 10353936901)) (node (lf 65393383) (lf 22322110502) (lf 65393383) (lf 65393383)) (lf 209257))) (node (node (node (lf 9710085) (lf 51157020) (lf 9710085) (lf 9710085)) (node (lf 86569) (lf 7473263518194712) (lf 86569) (lf 86569)) (node (lf 10892382737) (lf 14595394672712) (lf 10892382737) (lf 10892382737)) (lf 13237654830239832)) (node (node (lf 9434638161548292) (lf 26220206134) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 16380782791822) (lf 15420031537180) (lf 16380782791822) (lf 16380782791822)) (node (lf 56994505) (lf 18269364232) (lf 56994505) (lf 56994505)) (lf 198933)) (node (node (lf 11422411283) (lf 6555170228419600) (lf 11422411283) (lf 11422411283)) (node (lf 5660817893911712794) (lf 8951420279105566) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 6381115388755739682) (lf 19074670606) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204101)) (node (node (lf 9998691925767188) (lf 12527360030744) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 60658375) (lf 14592978742324) (lf 60658375) (lf 60658375)) (node (lf 65920747) (lf 31985818684) (lf 65920747) (lf 65920747)) (lf 217465))) (node (node (node (lf 10231303) (lf 13770109259806) (lf 10231303) (lf 10231303)) (node (lf 61166245) (lf 15414394371100) (lf 61166245) (lf 61166245)) (node (lf 15421268398224) (lf 13074975980552) (lf 15421268398224) (lf 15421268398224)) (lf 66975475)) (node (node (lf 21378702983) (lf 26894702664) (lf 21378702983) (lf 21378702983)) (node (lf 16655124874386) (lf 17484844941340) (lf 16655124874386) (lf 16655124874386)) (node (lf 63051) (lf 8177086256685064) (lf 63051) (lf 63051)) (lf 215327)) (node (node (lf 6565395) (lf 6556269740055568) (lf 6565395) (lf 6565395)) (node (lf 8470158879) (lf 6556822717099048) (lf 8470158879) (lf 8470158879)) (node (lf 28627557) (lf 21513658388) (lf 28627557) (lf 28627557)) (lf 216399)) (node (node (lf 7824008820896918) (lf 8736602387921944) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5911824443228325896) (lf 33317492788) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772911) (lf 22040049700) (lf 62772911) (lf 62772911)) (lf 13420736819216))) (node (node (node (lf 9808654857) (lf 13425308103726) (lf 9808654857) (lf 9808654857)) (node (lf 44648588) (lf 12805191785500) (lf 44648588) (lf 44648588)) (node (lf 8600134121530516) (lf 55343152) (lf 8600134121530516) (lf 8600134121530516)) (lf 17557085609182)) (node (node (lf 6581132813) (lf 15421668114516) (lf 6581132813) (lf 6581132813)) (node (lf 93751) (lf 12803044304926) (lf 93751) (lf 93751)) (node (lf 113245) (lf 21511567372) (lf 113245) (lf 113245)) (lf 204075)) (node (node (lf 78361) (lf 17474107500560) (lf 78361) (lf 78361)) (node (lf 25684696735) (lf 12530312833070) (lf 25684696735) (lf 25684696735)) (node (lf 27577895) (lf 12251946837012) (lf 27577895) (lf 27577895)) (lf 212315)) (node (node (lf 20003) (lf 8948808133663768) (lf 20003) (lf 20003)) (node (lf 20748875) (lf 8738530559816758) (lf 20748875) (lf 20748875)) (node (lf 124531) (lf 16377544472614) (lf 124531) (lf 124531)) (lf 20418672664)))) (node (node (node (node (lf 75403) (lf 17062862816792) (lf 75403) (lf 75403)) (node (lf 13838868007) (lf 7260782894543896) (lf 13838868007) (lf 13838868007)) (node (lf 32132931215) (lf 7895068232945722) (lf 32132931215) (lf 32132931215)) (node (lf 33353271) (lf 14319173532732) (lf 33353271) (lf 33353271))) (node (node (lf 19667467) (lf 30089963555) (lf 19667467) (lf 19667467)) (node (lf 14910508559) (lf 14592978742300) (lf 14910508559) (lf 14910508559)) (node (lf 111193) (lf 13490527963144) (lf 111193) (lf 111193)) (lf 198921)) (node (node (lf 11014615144584) (lf 19340998672) (lf 11014615144584) (lf 11014615144584)) (node (lf 127657) (lf 8738527338591262) (lf 127657) (lf 127657)) (node (lf 30257029793) (lf 11703823127566) (lf 30257029793) (lf 30257029793)) (lf 212283)) (node (node (lf 8140307) (lf 17474107512848) (lf 8140307) (lf 8140307)) (node (lf 30791799493) (lf 17065815611438) (lf 30791799493) (lf 30791799493)) (node (lf 61197001) (lf 16377557605414) (lf 61197001) (lf 61197001)) (lf 209261))) (node (node (node (lf 39129733) (lf 30107549724) (lf 39129733) (lf 39129733)) (node (lf 6587436553) (lf 8741137873420312) (lf 6587436553) (lf 6587436553)) (node (lf 13040392721) (lf 8951425916250184) (lf 13040392721) (lf 13040392721)) (lf 33484559065)) (node (node (lf 73231) (lf 14594749278262) (lf 73231) (lf 73231)) (node (lf 40815057936) (lf 28476217372) (lf 40815057936) (lf 40815057936)) (node (lf 65389273) (lf 12250336224264) (lf 65389273) (lf 65389273)) (lf 213273)) (node (node (lf 11422413333) (lf 8947707548285968) (lf 11422413333) (lf 11422413333)) (node (lf 17205419664538) (lf 6415535471877160) (lf 17205419664538) (lf 17205419664538)) (node (lf 117443) (lf 13075775780878) (lf 117443) (lf 117443)) (lf 209223)) (node (node (lf 81439) (lf 14176633763864) (lf 81439) (lf 81439)) (node (lf 8106588688450694) (lf 14181197182004) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 48883881060) (lf 16380778830910) (lf 48883881060) (lf 48883881060)) (lf 201607))) (node (node (node (lf 43848327) (lf 14594742986782) (lf 43848327) (lf 43848327)) (node (lf 87595) (lf 22562230300) (lf 87595) (lf 87595)) (node (lf 108227) (lf 29972568076) (lf 108227) (lf 108227)) (lf 128244)) (node (node (lf 27824824975) (lf 17069324955720) (lf 27824824975) (lf 27824824975)) (node (lf 15719492147) (lf 6555859302240286) (lf 15719492147) (lf 15719492147)) (node (lf 114397) (lf 11014211902476) (lf 114397) (lf 114397)) (lf 198949)) (node (node (lf 14433815) (lf 7471063421180944) (lf 14433815) (lf 14433815)) (node (lf 50165431) (lf 12804391203880) (lf 50165431) (lf 50165431)) (node (lf 28625445) (lf 13490531108884) (lf 28625445) (lf 28625445)) (lf 212309)) (node (node (lf 21650813585) (lf 6415121007530008) (lf 21650813585) (lf 21650813585)) (node (lf 31327621829) (lf 17070110579764) (lf 31327621829) (lf 31327621829)) (node (lf 66969295) (lf 22295896102) (lf 66969295) (lf 66969295)) (lf 13423689620496))) (node (node (node (lf 27017941639) (lf 15416559452206) (lf 27017941639) (lf 27017941639)) (node (lf 89647) (lf 14591904996380) (lf 89647) (lf 89647)) (node (lf 45639) (lf 13080613125170) (lf 45639) (lf 45639)) (lf 8989227831901374)) (node (node (lf 6581131785) (lf 17072546181216) (lf 6581131785) (lf 6581131785)) (node (lf 10915272581735446) (lf 14589757515806) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 24422989) (lf 6696456936770572) (lf 24422989) (lf 24422989)) (lf 203057)) (node (node (lf 9857674860046344) (lf 7260506942893072) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 34275684015) (lf 17065815599150) (lf 34275684015) (lf 34275684015)) (node (lf 61198023) (lf 15962810120212) (lf 61198023) (lf 61198023)) (lf 207763)) (node (node (lf 85667) (lf 20421044248) (lf 85667) (lf 85667)) (node (lf 10354461197) (lf 8739492632498230) (lf 10354461197) (lf 10354461197)) (node (lf 64874163) (lf 16378081343530) (lf 64874163) (lf 64874163)) (lf 11979106311192))))) (node (node (node (node (node (lf 5639) (lf 26212329496) (lf 5639) (lf 5639)) (node (lf 10277415441155076) (lf 17475181242392) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 14649952781) (lf 7473267544726582) (lf 14649952781) (lf 14649952781)) (node (lf 15729994293) (lf 25517652016) (lf 15729994293) (lf 15729994293))) (node (node (lf 27017945737) (lf 17480965225518) (lf 27017945737) (lf 27017945737)) (node (lf 8468586023) (lf 24979728412) (lf 8468586023) (lf 8468586023)) (node (lf 36375) (lf 11014210853896) (lf 36375) (lf 36375)) (lf 197891)) (node (node (lf 9575649051678728) (lf 6132545443344400) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 50163367) (lf 7049402587835422) (lf 50163367) (lf 50163367)) (node (lf 113365) (lf 14312462645260) (lf 113365) (lf 113365)) (lf 205107)) (node (node (lf 40185481) (lf 7049675586696208) (lf 40185481) (lf 40185481)) (node (lf 35395) (lf 8738254608165934) (lf 35395) (lf 35395)) (node (lf 64868007) (lf 7331838297147412) (lf 64868007) (lf 64868007)) (lf 218465))) (node (node (node (lf 6836920372497540) (lf 26218093596) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31052357287) (lf 7472851201331224) (lf 31052357287) (lf 31052357287)) (node (lf 8389164252630158) (lf 7473268081597498) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64874167) (lf 26335021116) (lf 64874167) (lf 64874167))) (node (node (lf 44899979) (lf 33328787508) (lf 44899979) (lf 44899979)) (node (lf 32128196267) (lf 14181197181980) (lf 32128196267) (lf 32128196267)) (node (lf 25473609) (lf 8174062599686152) (lf 25473609) (lf 25473609)) (lf 198925)) (node (node (lf 4938833749578622995) (lf 14175560022032) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8471737899) (lf 15414394394654) (lf 8471737899) (lf 8471737899)) (node (lf 15491735330976) (lf 16376747580430) (lf 15491735330976) (lf 15491735330976)) (lf 199997)) (node (node (lf 49102491) (lf 8951418400057360) (lf 49102491) (lf 49102491)) (node (lf 15696546595972) (lf 8740316192483374) (lf 15696546595972) (lf 15696546595972)) (node (lf 61182633) (lf 26348652592) (lf 61182633) (lf 61182633)) (lf 218023))) (node (node (node (lf 51714693) (lf 13423693290526) (lf 51714693) (lf 51714693)) (node (lf 14103628297) (lf 21220047900) (lf 14103628297) (lf 14103628297)) (node (lf 59089615) (lf 7895895551027278) (lf 59089615) (lf 59089615)) (lf 128635)) (node (node (lf 10611335695) (lf 26221254714) (lf 10611335695) (lf 10611335695)) (node (lf 5514450355327091730) (lf 15420836846620) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 48733) (lf 15961199507464) (lf 48733) (lf 48733)) (lf 211229)) (node (node (lf 20440228996) (lf 7259544870211600) (lf 20440228996) (lf 20440228996)) (node (lf 97855) (lf 8948810281147432) (lf 97855) (lf 97855)) (node (lf 118435) (lf 16374323247118) (lf 118435) (lf 118435)) (lf 211277)) (node (node (lf 5155429569463331854) (lf 10878092065816) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 14114132551) (lf 14595394670644) (lf 14114132551) (lf 14114132551)) (node (lf 17074789935) (lf 22027460644) (lf 17074789935) (lf 17074789935)) (lf 215423))) (node (node (node (lf 6977933276680327) (lf 14182428744744) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 49110699) (lf 14178781253660) (lf 49110699) (lf 49110699)) (node (lf 6128983214411523140) (lf 21513682452) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 130687)) (node (node (lf 7258857692533894) (lf 30115938380) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15719492133) (lf 11978409008158) (lf 15719492133) (lf 15719492133)) (node (lf 128735) (lf 11015017211916) (lf 128735) (lf 128735)) (lf 197927)) (node (node (lf 48050839) (lf 12801165256720) (lf 48050839) (lf 48050839)) (node (lf 50163359) (lf 15415736571944) (lf 50163359) (lf 50163359)) (node (lf 61196997) (lf 6274245542300692) (lf 61196997) (lf 61196997)) (lf 210263)) (node (node (lf 59064991) (lf 11977603701784) (lf 59064991) (lf 59064991)) (node (lf 8177645701663940) (lf 17072526508084) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288279215) (lf 8386134933005350) (lf 34288279215) (lf 34288279215)) (lf 13425300239376)))) (node (node (node (node (lf 71301) (lf 13770107686936) (lf 71301) (lf 71301)) (node (lf 10280715586651140) (lf 7260508016634904) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 14918913551) (lf 7895892329801782) (lf 14918913551) (lf 14918913551)) (node (lf 65399525) (lf 28342320) (lf 65399525) (lf 65399525))) (node (node (lf 7048438653193348) (lf 26894700596) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14914708015) (lf 28476205084) (lf 14914708015) (lf 14914708015)) (node (lf 126681) (lf 10188748761096) (lf 126681) (lf 126681)) (lf 204035)) (node (node (lf 21647138445) (lf 7258445358575632) (lf 21647138445) (lf 21647138445)) (node (lf 25683650199) (lf 8738252460682270) (lf 25683650199) (lf 25683650199)) (node (lf 48671) (lf 16786373244940) (lf 48671) (lf 48671)) (lf 220469)) (node (node (lf 42283657) (lf 8738525459543056) (lf 42283657) (lf 42283657)) (node (lf 104131) (lf 7260785847333934) (lf 104131) (lf 104131)) (node (lf 16267907625) (lf 22053681188) (lf 16267907625) (lf 16267907625)) (lf 201065))) (node (node (node (lf 9703941) (lf 26220194844) (lf 9703941) (lf 9703941)) (node (lf 8104385361822854) (lf 15413589088280) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 13040393805) (lf 8741142436823098) (lf 13040393805) (lf 13040393805)) (node (lf 127609) (lf 31972710460) (lf 127609) (lf 127609))) (node (node (lf 3896777221) (lf 34142485556) (lf 3896777221) (lf 3896777221)) (node (lf 32123997839) (lf 17479744648220) (lf 32123997839) (lf 32123997839)) (node (lf 23368217) (lf 8174200038640648) (lf 23368217) (lf 23368217)) (lf 216337)) (node (node (lf 3898878483) (lf 17474107488272) (lf 3898878483) (lf 3898878483)) (node (lf 16524801587) (lf 7895476791712798) (lf 16524801587) (lf 16524801587)) (node (lf 54887) (lf 11701385712654) (lf 54887) (lf 54887)) (lf 198981)) (node (node (lf 8194894349) (lf 11565283686424) (lf 8194894349) (lf 8194894349)) (node (lf 20745735) (lf 8953896327770158) (lf 20745735) (lf 20745735)) (node (lf 28628523) (lf 23932729394) (lf 28628523) (lf 28628523)) (lf 213369))) (node (node (node (lf 3936775) (lf 13424767036446) (lf 3936775) (lf 3936775)) (node (lf 44387977) (lf 21226339356) (lf 44387977) (lf 44387977)) (node (lf 30253879953) (lf 8952252160589908) (lf 30253879953) (lf 30253879953)) (lf 128755)) (node (node (lf 10615537167) (lf 17067437518906) (lf 10615537167) (lf 10615537167)) (node (lf 12806297306258) (lf 17070915889180) (lf 12806297306258) (lf 12806297306258)) (node (lf 42571) (lf 7331424369671176) (lf 42571) (lf 42571)) (lf 220445)) (node (node (lf 28493292676) (lf 8948394743058448) (lf 28493292676) (lf 28493292676)) (node (lf 8471207455) (lf 15415736559656) (lf 8471207455) (lf 8471207455)) (node (lf 100003) (lf 11291507836948) (lf 100003) (lf 100003)) (lf 210255)) (node (node (lf 25677346447) (lf 10878098357272) (lf 25677346447) (lf 25677346447)) (node (lf 14112033289) (lf 27669338164) (lf 14112033289) (lf 14112033289)) (node (lf 12886153763527726) (lf 13491047004196) (lf 12886153763527726) (lf 12886153763527726)) (lf 199041))) (node (node (node (lf 5509489161) (lf 26218096686) (lf 5509489161) (lf 5509489161)) (node (lf 61699755) (lf 17477328719900) (lf 61699755) (lf 61699755)) (node (lf 32939281045) (lf 41991728) (lf 32939281045) (lf 32939281045)) (lf 6885977045520137278)) (node (node (lf 7259959083209862) (lf 15420862808142) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10844766129644580) (lf 8737702704864286) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 104091) (lf 8595176093132812) (lf 104091) (lf 104091)) (lf 197931)) (node (node (lf 48053911) (lf 14587878467600) (lf 48053911) (lf 48053911)) (node (lf 66944671) (lf 8740315387177000) (lf 66944671) (lf 66944671)) (node (lf 60132005) (lf 13076581081108) (lf 60132005) (lf 60132005)) (lf 218455)) (node (node (lf 59064977) (lf 7471064494922776) (lf 59064977) (lf 59064977)) (node (lf 8177645701663880) (lf 12806270252086) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 122064) (lf 14315952306214) (lf 122064) (lf 122064)) (lf 17068640497680)))) (node (node (node (node (lf 71303) (lf 14594741413912) (lf 71303) (lf 71303)) (node (lf 85543) (lf 8949357889481752) (lf 85543) (lf 85543)) (node (lf 6020685853485730830) (lf 8952248134058038) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 126583) (lf 16380765699120) (lf 126583) (lf 126583))) (node (node (lf 71179) (lf 28496930868) (lf 71179) (lf 71179)) (node (lf 8468059663) (lf 12806265531420) (lf 8468059663) (lf 8468059663)) (node (lf 102039) (lf 21510512648) (lf 102039) (lf 102039)) (lf 218023)) (node (node (lf 28089588361) (lf 10877012555792) (lf 28089588361) (lf 28089588361)) (node (lf 93849) (lf 7260783699850270) (lf 93849) (lf 93849)) (node (lf 114335) (lf 6273007786403854) (lf 114335) (lf 114335)) (lf 219447)) (node (node (lf 79387) (lf 14587878479888) (lf 79387) (lf 79387)) (node (lf 11427678725) (lf 8949635720180782) (lf 11427678725) (lf 11427678725)) (node (lf 61198025) (lf 22322116646) (lf 61198025) (lf 61198025)) (lf 199021))) (node (node (node (lf 18098693) (lf 27700010012) (lf 18098693) (lf 18098693)) (node (lf 6587436581) (lf 7895888303269912) (lf 6587436581) (lf 6587436581)) (node (lf 13040393745) (lf 7473269960645704) (lf 13040393745) (lf 13040393745)) (lf 33485089513)) (node (node (lf 38083211) (lf 14182432414774) (lf 38083211) (lf 38083211)) (node (lf 6589010449) (lf 17069305270300) (lf 6589010449) (lf 6589010449)) (node (lf 65385173) (lf 13074970468360) (lf 65385173) (lf 65385173)) (lf 199957)) (node (node (lf 3898878469) (lf 7469963909544976) (lf 3898878469) (lf 3898878469)) (node (lf 25684698795) (lf 8741138678726686) (lf 25684698795) (lf 25684698795)) (node (lf 118501) (lf 13075775774734) (lf 118501) (lf 118501)) (lf 206149)) (node (node (lf 9998691925767180) (lf 12802238986264) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 52792967) (lf 15417615608884) (lf 52792967) (lf 52792967)) (node (lf 62772907) (lf 32791128124) (lf 62772907) (lf 62772907)) (lf 219513))) (node (node (node (lf 18619911) (lf 26213914654) (lf 18619911) (lf 18619911)) (node (lf 31317117577) (lf 17063668104220) (lf 31317117577) (lf 31317117577)) (node (lf 43603) (lf 14527762571272) (lf 43603) (lf 43603)) (lf 66975467)) (node (node (lf 23526186631) (lf 14183106911304) (lf 23526186631) (lf 23526186631)) (node (lf 8527424342803602) (lf 17488066179100) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 38427) (lf 14311933124616) (lf 38427) (lf 38427)) (lf 217375)) (node (node (lf 8139287) (lf 7048850952969232) (lf 8139287) (lf 8139287)) (node (lf 17062194735) (lf 7471616398224424) (lf 17062194735) (lf 17062194735)) (node (lf 27576869) (lf 12253580518420) (lf 27576869) (lf 27576869)) (lf 218447)) (node (node (lf 7824008820896910) (lf 8947708622027800) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 5912387943877872648) (lf 34124372020) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66969319) (lf 16377276037156) (lf 66969319) (lf 66969319)) (lf 26210220048))) (node (node (node (lf 4758337232222555140) (lf 13770113454126) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 87204) (lf 13767268129820) (lf 87204) (lf 87204)) (node (lf 8599858840176788) (lf 58488880) (lf 8599858840176788) (lf 8599858840176788)) (lf 17557085600958)) (node (node (lf 10876100109) (lf 17070927179860) (lf 10876100109) (lf 10876100109)) (node (lf 8470160935) (lf 13765120649246) (lf 8470160935) (lf 8470160935)) (node (lf 25475669) (lf 13078212148236) (lf 25475669) (lf 25475669)) (lf 208171)) (node (node (lf 19244814706696) (lf 6556819495873552) (lf 19244814706696) (lf 19244814706696)) (node (lf 34275686063) (lf 14179586566190) (lf 34275686063) (lf 34275686063)) (node (lf 29150759) (lf 6697282644239380) (lf 29150759) (lf 29150759)) (lf 215387)) (node (node (lf 22051) (lf 12527360043032) (lf 22051) (lf 22051)) (node (lf 20747787) (lf 8949636793922614) (lf 20747787) (lf 20747787)) (node (lf 30729779) (lf 8386959566732326) (lf 30729779) (lf 30729779)) (lf 26212317208)))) (node (node (node (node (lf 83595) (lf 17068642594840) (lf 83595) (lf 83595)) (node (lf 5298136284355380230) (lf 7471889128649752) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 32132404879) (lf 8739493169369146) (lf 32132404879) (lf 32132404879)) (node (lf 66974455) (lf 25529711676) (lf 66974455) (lf 66974455))) (node (node (lf 11279883) (lf 30107549748) (lf 11279883) (lf 11279883)) (node (lf 25681548967) (lf 15417615608860) (lf 25681548967) (lf 25681548967)) (node (lf 25473621) (lf 5851894024521736) (lf 25473621) (lf 25473621)) (lf 201993)) (node (node (lf 14313150027912) (lf 12526286288912) (lf 14313150027912) (lf 14313150027912)) (node (lf 127641) (lf 8949633572697118) (lf 127641) (lf 127641)) (node (lf 30255981217) (lf 21512085518) (lf 30255981217) (lf 30255981217)) (lf 215355)) (node (node (lf 8140299) (lf 7473262444452880) (lf 8140299) (lf 8140299)) (node (lf 28641168005) (lf 17478134044718) (lf 28641168005) (lf 28641168005)) (node (lf 61196969) (lf 22858981418) (lf 61196969) (lf 61196969)) (lf 197999))) (node (node (node (lf 43324037) (lf 30115938332) (lf 43324037) (lf 43324037)) (node (lf 14105727527) (lf 8952244107526168) (lf 14105727527) (lf 14105727527)) (node (lf 13040390673) (lf 14596199980108) (lf 13040390673) (lf 13040390673)) (lf 65399529)) (node (node (lf 10607664651) (lf 15419383005238) (lf 10607664651) (lf 10607664651)) (node (lf 20897309675536) (lf 30089975836) (lf 20897309675536) (lf 20897309675536)) (node (lf 59093657) (lf 7330599735944200) (lf 59093657) (lf 59093657)) (lf 214297)) (node (node (lf 11422415381) (lf 6133644954980368) (lf 11422415381) (lf 11422415381)) (node (lf 17205419660442) (lf 6556272961281064) (lf 17205419660442) (lf 17205419660442)) (node (lf 117411) (lf 13488094214158) (lf 117411) (lf 117411)) (lf 211273)) (node (node (lf 10069194215795726) (lf 14588952197144) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 102985) (lf 14593515615284) (lf 102985) (lf 102985)) (node (lf 25028547102796) (lf 14319999819844) (lf 25028547102796) (lf 25028547102796)) (lf 213919))) (node (node (node (lf 43851399) (lf 15419376713758) (lf 43851399) (lf 43851399)) (node (lf 10488934797427722) (lf 12529507520540) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 124627) (lf 28356671500) (lf 124627) (lf 124627)) (lf 65661148)) (node (node (lf 27824823947) (lf 17481641819208) (lf 27824823947) (lf 27824823947)) (node (lf 7126927893) (lf 7470652983365662) (lf 7126927893) (lf 7126927893)) (node (lf 113363) (lf 9776971914252) (lf 113363) (lf 113363)) (lf 199973)) (node (node (lf 14429703) (lf 7893275889392656) (lf 14429703) (lf 14429703)) (node (lf 50165423) (lf 7894103744345128) (lf 50165423) (lf 50165423)) (node (lf 30722629) (lf 15964432289812) (lf 30722629) (lf 30722629)) (lf 214357)) (node (node (lf 42286745) (lf 6555858496933912) (lf 42286745) (lf 42286745)) (node (lf 28104297097) (lf 17482429013044) (lf 28104297097) (lf 28104297097)) (node (lf 66969263) (lf 13078997000230) (lf 66969263) (lf 66969263)) (lf 21915265040))) (node (node (node (lf 27022135943) (lf 15419380908078) (lf 27022135943) (lf 27022135943)) (node (lf 6589011495) (lf 15416541862940) (lf 6589011495) (lf 6589011495)) (node (lf 61017) (lf 25523158076) (lf 61017) (lf 61017)) (lf 33354337)) (node (node (lf 10876099081) (lf 17484863044704) (lf 10876099081) (lf 10876099081)) (node (lf 10915271640894486) (lf 15414394382366) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 24422941) (lf 18806235148) (lf 24422941) (lf 24422941)) (lf 204081)) (node (node (lf 19253271211016) (lf 7471613176998928) (lf 19253271211016) (lf 19253271211016)) (node (lf 34275679903) (lf 17478134032430) (lf 34275679903) (lf 34275679903)) (node (lf 61197991) (lf 16787446986772) (lf 61197991) (lf 61197991)) (lf 211297)) (node (node (lf 87715) (lf 14176633776152) (lf 87715) (lf 87715)) (node (lf 14651005509) (lf 14592978753590) (lf 14651005509) (lf 14651005509)) (node (lf 65922739) (lf 8386960103603242) (lf 65922739) (lf 65922739)) (lf 13423691717656))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d994a0f98e6e65999ae2ae8b5e23785be170992a66d8b661628dd63d58de61318006003841612f843d375c3e63708dd6105800210f4b6704d994a2ae83e67568f7636e8416014807274a48df39b996604d994a01a88de36e99163dd85622d999b139bc0ca65f854e66c8aee5a18dce3dd8dba032997e04d994a378c06a104c5b2662406b04d994a0f9840e104805201c806a2b099a664a9cce66d44cb1328dbd2d9cb6639b4a5366c991614ccb6614c813e13148df02a85260f98de21118a52297841223798ad378c3e63738dd23dd8f7a36e8de21048a5662b4a3f246891e28f58af04f85261314e6f14a8aee74e4ccb28188e929dc70e2038735237dd0a36e466f00681c9147c4022fd85a5146cefa39b44bf1408db9110caf62a8431b1db804d032d97204d994a0c6846e656846a182840212299aa2bf846203180ca00c98ae62c85a629d8bfa24d8c8619089862d4431b65c8442737831a13e8cc90c6c646182840204d994a0c684be11584661288b0a66a99b22ab851a659866e662999e14788dd146c40204d994a0f9850a2d984c23798f56370841601a9c6a64a44bf182840200c85a50c6c646182840262b98b22a1859a2fe8bf611999b600680ca03180be24d99160c6996619b998a667851a237431b04d994a2b083e6141813e12f8de63d58dc210485d664a831a0a35cdf65c84421829cde332d98a237dd52237464f04d994a0f984c67538b661938cca66c5cdf10084fa737802e00e84662a185ad737c4fa1009cde119803202f85ae6458a921419d49737c4fa2a08b0a13899b21429965110d972100995a11084fa1449cde145850e64599b2667814e2db866e13844431108f7636e998a237c13665283e675599b666b8aba104841673a805201c825223799a5755c3e62b085ce104444365699721109d55758d9ae66c9d5f2d68b79110cdce04d994a0f985ea110843e29480027548415755c402755859e1698bf666d81366528ac219183e666285ce3948411756cdde37384c212f8a5e0038445755d9720948136652992a01a83e673a840e754cdbe3de8df615c4e533708f563948689753c3e612f5d4b1389965110c13665283e617a860a656846e1105d4725a8935237c8de0a75d43032846174fc0967334f233d58f210d5c3560d4804d2d5cb561645d3b0fb8dce377844600384c5354cf7a3545d273e18f5973dcde674b9cf5343cd0e0055d17147857104ddd2604d56870fa84fa110844617b80aa667854a6454f533d58f35362cf763814d3734d8d893cbcad22f94ccb156999d04dc13632eccba2718cc91d3c7161d34d2b0328935346cf463d44d132de85721328f3104dc136662460702f845d132cf7a37d413705a84e62b683f610a990a66b81360268092669992a203835e545416b2b683f613c808a10a413774984ca04d83f605a9966662865665f8646193999e18185a21678bf609499b617499292d5c6566624ab334a8f39140cf7637344cb0fa995a12583ee659816b2d58d1a66d41377499d36669870e0fd99ae2d599b62ac96863469966140842a014808a024990a64a8136203816a74284c9140dd262d599b6346996666b8ab20fd8a7666285ba174997e64a9c8271a8f2e1408d123779d1574dc3f60268ade10a4b832038b815a1cb5666d99ae2d79966346d9ae65c83f6139998a64285ba174997e64a8092094842a29d8ad22b79c6a16a99aa669860a18184ce203995a5a1999d2d5d9ae65c83f62b6842a008802a014808a026809264299a664a880e3468b562d68b5e66c996666285b665f8bf674085a62a8866e133860a2bc999e65699aa5a1c47e1439685346d9ae2ad880e1c38ada2df8f363468e661cd88c666285b665f9cee31f8be574ccdce3448f2e2de5d2f3468dd574adcce6695d2712a8be5140d96665c9cde140861a6675d2315c9d1f3738f7637c5d1b37c8575745c4c22d799ad744cf7a3785d0f1c5809a2b78749742cf763775d073d58e65740cbf616a5cff3cd9cfb3d58dc1353caba01a841d05acd4e397816a09f873573dc3ee02a85261115cf33e18da1076c91636a8f663b541d7075802e0765cef2fd8c2973ad94a66285ca64a5ce74b9940a038979534cc0a22ba844528fca2228f8cea276884134bcf6a3db8d2e34c8e8a36187ae24382f9738cf4e3a25cdf656997213f9965653c47e11b994d736ca2225e8a45735ca267285cd371f83b61f8c34a01347d71f8891a1f55ccf1c588de2b5874d732cf02731cf7e3ae5cc327f88d20d99cbf3af9cbb3d98d9572dc9f60d98a3672ccd923df8f0172bc7ea2044eaf34c8ead72acca6729c4ce19f5ca31d9884d727ccb233c5c9b3298cc5725d96a655850e6605c932db84e1723c2fe722cda23e18d75721cdb23c48f9519dc3361a1866119cc6762788671720cb5e2de5c7f0b483460ed5c7b0d383a971dc58a17e5c730ac827a0be498f455914e2a848f722b88f626388d571bc2ba0e05c6b09485a5719c3e61055c630218175) (ReplayFast.packedGroup 6 0x11548f322d88f1239c8b623948ef22d88ed1d1c7161d1474b1c58749211ca262114a4f2888a4d1dec71a1de44e30ff84e1212ca2621248432898841213ca262134853289885133eca2a33e4ceb28a8ce933cca2a33c45ab10085a916bc40216b45a710085a5168c40216843b328b83b10e9ca2e0e95c7b28b9c790eaca2e0ea43af28b83ad33bca2a33b4cf728a8cf51b8c6e275e5c7f28b9c7d783c2c20ca43b728b83b5782c9ee2945e071da8935780c37e26b882577fc0320a65dfb0ac80cb2558a120bf8ebe0324caf0ab8cad77dcb46322473b22d8c261ce5df309e9db977bcaf62d45deb289876624d5de77378da5361ca2e3614f530ac8a51399c68e19e4b7f2df8f523994e8b3a28f4e36082ed3aeceba3df8d7a0bb4a5b1d59cae1ea8a5a3a45d3b74e8c69778c1a206a804d64ac2c664a5ddf38282ed776c3c22c35dd728782ae0e05dd32199da9773cca23278aa13a1cf663a145db11b85d9367ce5a36743cb28283c9728cbc27285dcb28299a51bfcc9a1bf9d7d38edd7609c8d963a082ed295ca5638e5dc7325869a19d594b05899f10f2ca220f29949728ca2e0719ca1234c8ae2345dc3058836d76fc27227f9dbb3028a5176dc9fe76cc2762945daf3a18f663565dab1d587ad75cca0275c48eb25b88e9163c27e1635da709f8369768c5c616e8369767cdaa38a8601384ce12348c0163be8d211bbcca61bb5d9b0ab82f5765c10e22882411bbc6ee75f5d9303782fd71bca1e1ac9c6d3b1ca1e1aa9c6d393c7663934e9f3c48ec5358ce5a35843033e18e9d0bbc30224082ed763c6ae7355d7f28a9d7d23ac8b623a5d8b22b894609f8c0a27f88d5761c1622188211760cb1e25680e61d5886a1eb48e33108b2a322473b1ce88e175fcbbe33c48eb30888e965cc94a65c5cd710c860172ec8867354e0738182f535fca020588d7e72e836575eca2e0b7834e0ed5d770cd868609c836975cc1620d95d6f3008cb975acc26759cc1a2a85d6309f89fe302858d756c9fe09d9d570ab8a51754cc563785d4f27189ca19e4b0f28b8b0d71aca2271a5d4b20e81d5364c9ca26e8d91750ca226525d3b7318f5d040c10203d804d74aca2a3268c561b48ced749c5fa198c66273ace26737cf7e38e5ccf22b87262334e233e18e2171ac97e29159b70b6814601359b37498e2166bc7563b3cf863b3891566acc4a3148aa1669ca222268976290599f3e48eab3d38ea965fc0e20bf597309d82f5107ca22107596730d9c75656c6c61c2594b2298a4919dc58a19d592b28b86f271e59171c99b7d5a1ca2e5a158b3253887e28d56871b09c7923aca0e23a4ccb22d8cc936dce5a36d4f832788cbd3cecdaa17e8e2b3d98e293c3c2f63afcf063a0cf6635f4e6f2458d763e18ecd394c5ba3e18e2217e4e4f2ee8841392ca2a1b783aa2788ced373c2b21a58cad370ca120d08a363bf8f860ab869e3704da33738da132bc956284834237b838132accae32a8aa138cc8b623a4e0f22d88e1167cf123c34253094859d382c36a381c43e35e44170cc82ae105838137bdc8a0bd412b28a86fe2ef8cf5049c1260068129377cc3e28a8c163078c9a377458f22b858d37acc3e378ca2a3784de730f8a2a1b78de33268ced377ccea375cba22eb8aa1373cf863bf4dc3368838136cca2e1b38d930b783a9361c34a06883a5294c94a22b8a51353ce5a38c4b673e18f812d5cb462f94b1307983652c3c6e20b79c79192ca221924ac305880e26404a633ae8a5b3df8e81295cf7e3e24a5323582f6237ceba3df8d791a2ccb230f8a2a1b18ced193ceba3df8da5192c97a107458f2358ebe3d98d960da455b3058c1e2a845333c48db1130dcb20da443f3df8d91107ca0a29144170da84133688f8636340cb2558a3501cc072105400f2c48b0e24d400b0fe8b127504007104843e6628532032997e04d994a163992a001800a1a28e4a3dd8dde130400b0f98a562988009001c41210f998a003995a13e813665283e63838f4637a84c2295841e001864e659854666c8b5a66b44c3104800e656855a078853265c84fa04d994a0f984c2659854264581ea642808617bc14a05d458f104843e04d994a0f98d4e66b443f104998a14c8e5101acf6e004cf12361400f65c8136652846e032997e003999e17b853213e83e601a8dba3dd8dce381843e004858d002c41e0028591156c532104998a1568df63de8e4e1a24413032997e04d8412652455b65c84fa15e45330038531155c57a37d8f7a3cc8b7914cd99e032997e1929989102cdc23d58f362de400f003840a659400f0038136652853e65c846e656440b003813665283e61028f56379997211b995a1568556294440b102800e04d994a0f9997211b995a156855666c991614c8dee3958f3a758440b382800e032997e04d994a0f98a5a10288de64a824a2d548df04d994a2b099b62b19d3e669400f032997e04d994a0f9800e656853e156855665999b264585323798f563708de1003c4fa032997e)) (q (ReplayFast.packedGroup 6 0x7f9ccfe5125fe35099fdf33f942d7f5d61a33f96217c7d7e633f97ed23dc2ae37b9dd5025c0961d348db6299fd6619478b22b88f6236878a0be8d7634d8ece3dc9f1d1e2c78a1e78ece3d68c6979bc0e279b5fdb0ae82b24ea5fd759d8dce5205fd3251896251b5fcf27e88d51ecc7c21ec89357f2cafa2bd89357f1c9ee2355fc351c89566265fbf2b68c297e5df8e7734caf5fa961e32b94297e3caca32e5b276c99f8e16e9f957eec9fa3d45b6f28b8a2a1c05b630ac82f56c9db6e6c99b617edc7262345fb31ac86b65c15faf30c8c366095fab30c8c3660b5fa7063990d7e8c8960915f9f3028f517e6c2ae5875b2716c9b257e5c5ce6c65f8f7e39b5d7e4c88e2915f8f1709b1d729c6be7295f8b3a78e197e1c69a6595f830ac9f7f162869a30e9ceb7719cea17e5d137448df57ded40a3d39771643d9ba64381fa68f5f771d988861f74f132548f117dcc2720bd5f6f3cf8cdd3d1c2ae3d19e757dacda27c542a303782ed0a5c2a200882957d9c87a0588f117d8dcf27b94f473d18da97d7c9822d187cd380cc9a3304b130ab8332252827627f8e022358eb63b29cf23678b120df5f5b3958d8d7d5c38219388d57d4c162056873239c80157d3c1c62145f4b2238bc22f85f47795882d7d0c88e2105f3f2d38be57cec58a0bd9f3717e8e2235d5f332158be57cbc71e2795f2b067837d7c9cbbe2925f232339f1f1e18c697c6ceea0055f1727b8a357c4cbba2105f0f73c9e8d7c2c6aa06283897c1ccaa33a5f031a783857bfc70637a4b430ab827a0bd8a5235d899a73c9c6d2cdcb362d08aa17becd260055ef703780c97a2c18e7a288297bcc18e0835eef063837d79dc34279d5dfb0379df97bacc3631a5ee70cc9c6d7b8c3320e0477b1de89357b7c18e0b84e9b27e9cae3a688cd7b6ce563a35ed73639cf20c09e977a5837d7b4cb4e22687dd7b3c18e6924cfb32c8cf90dac3320da5ecb2ee8ce97b1c7ea3955ec302387457afc18e0e15ebb1d58f653ccc7563cc5eb73688a357accc9a30f8ce97abc726689c1626894adf2b7874d7aac87a28d5ea73aa8f097a7de9e2355ea32349e9f7319e9b3c08a357a5c90e2095e932178f657a3c6960d09d797a2c9ae0df5e8728281857a0c43e0d95e7f03882ed79ecca63305e4f0589e4d3c3cf0e28d5e771a99dd579cc08e1d25e6f0ab818e0bc9e6b3a09e41799c9320ea4d231d5818e3489e41380c8de2354d233a187ad061c976290417f083821a061817e06485723488e013ccc18e3cc5e5b1bc9e59798c11a797c0320a35e5b32c8ced795ceaa36b5e5309e8a51793ca0210f8e920d989ae2045e4b0d383b5791c03a0a35e4336a8ea63cc5e3f66a8ce978ec8e278dddce32f5e330ac82fd0b8c75620942d70b882d578bc97a2895e2b0ab83320df5e273bf9e2373c837d787d99e2084e9b3a68ec1786c42e12d5e17259841d784cf063a089560bd5e030b4804d763cad61d25cd31c99b0d730ca0a2915cb771984ca1605c7326b8825298ca621ea594f73e9c65197c65e39558b33268cf13d5ca0209d8f5529acd2229a58af3158ced3e9cace1d24f872d387d5237c8de0bc4f7f28189662894f7b3438d693ddcc9a33a4f671fa88213d8c9f67504f571c988d23b28d3665c4f4f0ac99713d2c9fe7508f063d1ce8265c4f3f2e28bd9020c07a02088e50b5c2d60134f332859e01163c9fe1634417287841534bc95e34b4f2b28b9cd13c6c8ae7304f132849cb53becc3a7634dc32558dc13bdc94a71c4e4f2218e4d2b1ca1262c40732b18071396c3ea62b4a772ad8a7534cc47a65345931208d310e1ca1e0e144c70fc8591111c3ea11143ef0fb84c51ccc70e1cc47371c38735236c8ae23648272858825235c8ae23548cf22b88cd0e3ca1e0e3437f287837d0e2ca1e0e24cdf2868cdd20cca1620c482f285882d208ca16208482b2858829106c3e6106440f0f9840d391ce5a3914e1f3968e1d3b6cf123b64d673c48d65366cf123664d173d58d1534fcf5634f4e633de8e6135bcf7a35b4dbf3de8dbd3bccf7a3cc41433d381413a6cf4e3a64d5f3d38d5d39dcf6639d4ed73d98f61385cf663854ed33df8ed1093cf7e0934e933df8e91395cf863b54e373e18e35349ce563494eef3958f493bace563ca4e733958e71350cefa3504ee73d18fa535ccf4635c47633dd8761343cf763434ee33dd8f3d29acf1a29a49b73bd89b53b7ceee26d4edb3bc89b53b5cee626d4ed33ba89b5245ceda2454e7b3b8891539dced62454d673b78915352ced2245476339d8761349ce7a1d8424f359824d050cd4a05040173498015347cd1e0054d17345801575ec2ba0e0ca1e0e05d432558a372848a351ceca0e1ce5ca32219ca1740cc9a75f5cef0f79d41094c40209446070fe8605727cada73b5c931009d01292ca2a72748c30ff9c9110ac3f610a47431c58741095c8c209544630fe8461119c3fa1194a472888a49290ca222914a272888a41117c3fa117445b0fe8459115c3fa) (ReplayFast.packedGroup 6 0x227c62a18d863a7ff817e04e889e44c9349227d7c609c8a3211a8a0a0619876038a02e646849e1299aa26a78aea2ab8d0a2c88f223e845e318a863618e9ffe05f813a17898220ac97c609c9886280889e4d281626aa8b6259982aa6288c067df9855301c6c21c24b630cc83663638d9673c8e820df81f20bb489f7308272224889e624987628587562578b6262882aa599833237b98ce1a38c2e3784b636248a1630e98cd29ac1b60eb45e318a863618e9ffe05f813a09d8c022829c9a17897ea1cb9771178cc02282818625282b217897963d597a9178ca0a45d9c9a09d85e2619872f1a19ab1178c41e2488a0a7268372178868e3e083a9178c2b2061894a0af983e3d598450afcc3a0af437330e82b278282b658e82bf1629ce90adc276252833237b413b51c938650a813a5f69386502947209f89fe282841e380892224e94825a188d64ea9f623ad413b502942a511858a1a1833609f89fe22b903640e85e23008c063038a0a107818624e945645d94822868c3a7718c961a68e4638f8e423b68f9a3b28e2a3668cde23485f617e83722bb8b621cb82b60af813a29a45e3511858a1a1827e27f85e23868e9e235893a107417f18d862a44a817e4b493426328a0a09f89fe2518c0a7628eca3678e1e3a683361a18372178858a73b941a05892153a6ca46215818650c9cee7e49436486943a1c981623a658cb50f942228298ca3809475632c3362868c967718e3e3908e2a7e49f86516946a24297f32809db95f6cc024ddca0a72653432829e794b4c17e44a863618a937e4da88ae2518c0a30d9e864dc937627e87262338eb67318e222d98f5e31a8b1a4b4936e4bd935a28782ba3b387564de92fb2829f914bdd6864bcc92210752d330d9f9e4d682aa4e2869a3259f6d45dcc9a32f51730ac82ae5244e4b06189ea2944c6330d8c325514a631b581b60ec42ab0aa8a422478922392478b162868617842ab27289c61b79e66296417f44a862a1e2817e7628eca34d8f4e0aa4a5b1b78ced1caca1a28593410aadd8a3b28d9e34d8ec27388eb60c08c0a2589e86282841e2919cee7e4892221582aa4bc92f64be87261d587ea1e988222c68f3d0aac9fe09c8b120bb9d7603897da5a1960d05fd12a1e282727a189627ff862a11a8a625fc97fe45d91722808a0a2919cee7e488564bf980e038816228587560bb98ca80b8a5a35d8d82318872a3b38d5e0aa817d298cc3644a878a09c9e862589ffe2828a4673b9f922158a624b4933e2858756633c2b209c9f726328e6d4b4c2b230d896280780e263398ca35d8d7a80b8ece1e18756793987d298c2b261a8a027dc8d7a10f9d763308ca660d478b18a878a54e8a0a7a1956655e89622918a4273b9f922158922494958a03887561fa8a622098ea63a09e31298c17a064818e53e94a61b583b11e2de8644a862a302827a1e295327ee95611e2d12a09e8c0a258862a2828a4673b9f922158a624b480e20be8d7a7319fce1e28c3654d52d3258923e4938c362859ff1298c90e0ac953648f87267f380e2298512b18d862a44a88ae2519e864b495165429366544872630d82b22829e865448a4673b9f92215923a54680e228587563b38e7e1ea52d37a1912a7ff862a27fa03209d8a0a4b499ae03897626afc2b275b8a5166bc9460bb991a35e84b2731a02a6af52d37a19cee4b4894622b9cee66b92d63ad9fb566bde8673b9f924b292d24b68c360ac8a1666b603344a8636282a03180dcbbe2f660337a193f64fe872627f89462919cee7e4885648493fe05887563a5dcae3a68e963a18c661e9602f6af84b2646602b31988d574ec94674e88d5808c9fe76cc2b276c512b8088ea636a912a5df862a5da863650082b27a1978e282870a2919cee7e486c221592de5ec8f3257e60270cc9dd544cca0a73b512b18d9402547a0223658d5a3a5912a7a1978d44ac33644c912a11a9cc2215888e22997b24b797a21fa80e20588a02204836601b825e05f602318d940218a976a3a08a0a808601f258a01d808c96273b81864b7978e807c0e278c5f9f0ae9f9d806c53238b600b580940a7f69ce67239e8d7d1df460e360036ac85b26a75fff18d82957e7c6966594def0ae8dee75e5e6f1d59e6d7e2df8a1785dbb1fa8ed91f5cb4e22887d532bc92229048db76e88da32b9829236c8da782c69a1ac963976eddba7828cfe1a686b258d5e0b76ea00280289ee78296067e793ad782c6960ae944a5e28c0a7825dbb7ff982650b96225dd982e27b82ae76e600380098617ffdffe7c760175c98cfe5cb5dff0069dfd574d5d21ad86a258255d357486a65c06013803869a1ac95d5577d5de5fa98321a8970d577e00e5ca8696577600f1aa86921ab963d32bd7ea60c961e1a98cad755c9ee755600b609985a59a8dce51d60076078c0a5db60031a596717ffc6a67f55fd32549fd17fed8527fdccfe6165ff322b878a3ad8eca7318ece34d8f5e0be879631a5e0b78298617fbd3ae33f93a57fad442))) (q (q (ReplayFast.packedGroup 6 0x1628e3e7379ada38a8f8a17d8516337503b18d863a04e947a51c85e21e292265188e9b24f89fe21e8a363c09cc675b88d5387dd024f9478b0f18709057c15e7d4440718d813a7f4862a101878a38786de1b18e9a598963258582b23814e9b27f9d8a3b28d363679d763d39609387c62a18d813a101878a1c19fd27ff8e9a1b0903a27f9d8a3878eca34d8d9e75d8f4e5f9503b44a981e40e985144ac2726ac86867fd4e9b04e8e9a59a8cfe5984e9b18a863604e84061e287067628eca34d8e1e3d39619387dd8a3b28d363d391291e2d2d21e286c27fb478b3a68c0a762827e7f88eca7fa8e1e1e252d31b786c64e893924e58f273029d8a09f86861629f89350cb2603b8d423c951771608aba6538df944add8a3b28d9e09f89fe3028b6275d8cfe0a99f1e5a1962140ec2b23819f7e6274e0709c89f63819d753c3c87a3c34407101870a40dc63a18a85e73808de22728c523128c9a33c8ba232e8c2a2cf8ada2f985e613d84ee12d82323e8c14a3d4c07605d4ef721787e71fa8829179c4ee13d8546052846613880321698679101c62a18d813a1f99ffe3bd9fe218e9d8a3b28d9e34d8e1e09f89fe302846a0bb8b6275d80d20a989127c79d3a7f58ca60d38b1a19e83b616185e61018aae01784b67199caa02f8dbe1198df629b8a862c28c2a6c49ae67459b093bdd81e3a7ccfe60947e718d813a18a870a7f487e60ac9f7235d8d7a3a08e2238d9cc63c19d8a3a7966a62783c63d8934e21e98893a7cc3633f9dc65989852329834e19e858617e86ae72997491f9c7e63a6d46e33f94751f9dfd27629cc63c09fee0f187e651f922a7c5887a51947e77628eca3878eb638d8c0a09f8cfe7719442329834e19e867e16185e610184f6136837305d8cba008851d04edffe18e863618a813a1c183ce0f783721f98e9a3a78a0a3428ef63d493a24eb9d8a3ad8e367719e7a4e54f5325882b27dc8d7635e8e227319d8a59a9f8679e96313bdd392585926609c9d8a3b28d360bb9dca038960d3a7cd0a0cc83720f78e9e3bd89620ab82720bd8d7635e8d3673c9cc63dc9dd60df9d8a60992fe7eb8a0a79d9fb206397e26039c9a3008c6a2c69f493bdd4222518c0a16386862829e7a5044e9f0dc8e9e39483320f78ef67b98da67319d8a4d0943d3bdd47648a89fe762827e3b28d9e0d981625194e9f39482ba0cc89627dc827237b8d7a1ac9cc676293426164e9b1f9862a18d863a7ff813a1c183720f38d0a3a6935a5299172302827a29489fa5274e9b3a6953a4da8c0a09e917229489fa54d4e9b3948e9e3a693424db4e9f3008c0a4dd95513a6c9620ae8e9a09e8b4229489fa5614e9b2828e5279e9551394df9e392e01a7a34c2f10999a91f9c62a18d863a7ff813a1c183720f783ce1f9950a4d9948e45c923a54788ae30b8e1b2588c36386952a1ac8e4a7c2838a538818e2f09519392c96236a8e820bf80e27729511386ca1e2ee8bbe54694e27c28daa3a08e760bf87521d580d254489767b44c2f1fe98b254a47fb2588c361ac9dca54480e278c8d7673c8e227a39dd617e950e0cb858632986791f9c62a18d863a7ff813a1c183720f783ce1fe94024fb938e48488ae2518c3630b87e5365c2ba7a39f0a0df93f24f3818e2928bce4ff4c2f0ae8c2e7a39f0a4fc9f264f34c2f2878daa36b8e76357875230b93fe06387564fd89767b493fa0348162218820d30bc88e2ee88422768cf11f9c2ba0cc8a1e30d89fe25188ae50386b27b98da636a8db67318ed638a8e763e685fa1d4858630b93f23258cde3b48b8a1f9881a7d093fd30bc94675399a64fd9c9a3009f211fec62a18d863a7ff813a1c183720f783ce30387fa5da95fa4b78c2e36a8e828079dca5e34d0b2828e0130bc3327b99e8e7c2837e5f2977e5bc818e2928bce5ec4c0f0ac82ae57947fb09d89fe22b862a18d863a7ff813a1c1837225883ce0bd8a5235d8d7a3009cf210f9cc62348c0e2829c9a3808cbe57a960632383362868e560d987fa57c4c0f18a863618e9ffe04e87060dc83de0cc837e0d98c0e4b29ee62828e024ba4c0f07981ea6478c6612c9ae10dcc3de0f3837250297c65499f7a58092e627f827635e833210f836605897a90dcc3de0f385e22828e020dc959e550938656b94ae45c894a30e86b20bd8b426bd88933948d750dcc8922278cc23298c0e27f997235e843e75d97ea0dc9865303d822628966661586b20af4b6327f8a51227c2b27e6489351c942a4ea922627f83325209ee6369843e0d9816251845e3178959e09e9385178c27209f947105fc2da780413b18a863618e817e04e85e2567952655088ae25282b22278c022829c9a2918186556956e45d858a56b8a1a30e869a17e8e2e0048d663bd875603895922249259227c89e2c89259227c2b2567952609e894a227956e03882fa35e9cc67f39581227d59e549827a39245e318a863618e817e04e85e22278b227a1894a09d89fe2358eca34d8f525fe9e7e4c14b232299cc1) (ReplayFast.packedGroup 6 0x9a863a18a82b65dc97c60ac95265ea895627b827665c8d7a73188d21c88f563c397960a092e50adc26a0ad951e0ad826a33f97ca0af95fa32e8c0218a976a30d895627d84065df9e8e36a9cf23b58efe3878c690afccba18a826a0ad976a30d912e44d89565478cfe5f284061bf8c9a1b78a5a5df96f233c8c4a1a48dd62cf8ada2f985e22158f063d842b775b82b506cc77606c88450adc5e60af8c360ad827609a8cfe1cb952a255826a3268de233c90524158c4a2ee95163758cba5469f8e2b6885e17887d73c19f151cbc26a54a8c9a33c8bbe10194e21a4950d179c2b609d85e633f826a54a45e71c182be0ac8c360ad827627b88ae2558a1209a86de656872e2c68c6a3d68f5e3db9cf23b39cc616785e62339f161e08b4e57b472f25587d63bf9cf252385e77a3950d178c2b23a08e2a0bf86020349e190afc2b609d826a18a95090adc9ee2558fe509ac5e20af872e09a8c0a09e89ee29485e20af863604e9fd21cb826a302827a27b8a9109acfea09a82be17882b618e863618a8cfe17993893fac70a09ac72e18d813a1789fd20af82b618a8fea09a86c644a426b27b9fd2284951259b86da09a566f7f78cfe7fb8e5251255131b7912b33f93893fac9ee302827a3f9ca522a4c8d624491291f5df327c547872a48c290a0c1121f5426b30288ae4db935a3f98fea4da93627e788da0ae8c363898e2e388819a06781967318d663d688d62339eea0a0826a1e18ae67be472f17882be0ad862a1cb870654e966e554995a544566f39494a61b79511591d64680085be16d9b1d591daae6d785ca6c6472f17882be0ad872e544ccfe568472f0ad862a18d813a0af85e254e937e0ac907241d9fd23268de233c8c4a1019d02375955253e8b3e1a48be6659885638b859e38089ea28d45e30ad863a56782be0ad863a18d85e21cb42d30d182d20ea472f18e86364e1862a55082b227b893e0bd8d7a3a095127318f0649688d228d95821c888561c9872e55b55135608f0f27b893e3c342bf0ad813a18e82be5694bff22882452d8c5a22ff8bf632f48db1a582ba7e7834238b85320e348931b083ad193c2d25a142bf0ad813a18d93820ad813a18d862a0af959a302827a329953e0ac8a5227a8cc10afd59a09e9fd20af864e0bd8d76388953e56a9f86555464f0ac953d0afcc0a09e953e0ac8a5227a8e010adc13a18d862a0af83320ad9fd219395122d888da0ae889209c82f637b8d7a1ac9cc6762989d224c2ba51f946e27f827e224551323682ba394944276f98512d8c6c619382b60af813a18d862a38089ca7f483322368b6251b9d8a3ad9cf23b19caa4f84b630ae833209c82f637b8d7a1aa9cc67629caa5d248db509981e80182ae09c8b61193c63604e82b67f482be0cc862a2368cfe193942250b8c0a163868650484071b18405193c2b633f88da0af833218d82ba394864e1a383823699cc676294761b1943d193c6360ad88da33f9d6e30d89f604e9fd21939476762827e44adcc674e8f02387cb1a7cc8a35193c2be0ad8e52236833218d9d02101943e4f59d8a1938ec5236c2be27d863604e82b67f483320de82ae09c8e060bd8cfe35d8d7a3a09cf210f9cc63c183820d99d8a3d881562158e1e3b1868e04e863a18d862a44a88da740972144ad12a5d492d313384f144acca618a8de233c8e0231289ca753867e10085a62db804a66a90377e38be5387c2be0ab833218d813a0ad9fd209c82f635d9cf20e0868e35e9cc6762862a5f89826101d03665642b70af833218e863618a85e20ad89f6101942a60882ae25582f635e8e8210f9cc63c183662348f622009805101c63618e82be0ad85e20cc8406387895637b903b1a38709387c40618d863a0af837a7f682b627d85e20cc947224f88925208e1e3e19461387c63a18d9e8e6569445101c63618e82be0de9fda0ad89f617883321c1840651c893e22494825188f863b18e1d3e1c93e27d8da673c843e7318efe0d988d22008a35224c33230e86b27b98da636a843e7318e2a2359da217e440704e82be0de86360f8863a7f682b627d85e20cc89560bd8d7635e8e8273c843e3c1837e0d98f6205e8156215823e12984f50adc63618e82be04e862a60a947a62682b61a386b21aa98a674097550afd03a18d863a10185e204e862a0af966e599889e27d895665c8d7a3a09cc63c188d23d8872221596523d58e9a59192761cbc1123e142bf40e863a04e840618d85e21cb88920f1912a0ac89567dc8e823c18f62381862a7ff82be18e92d2615931e3a698454b4c85618e834e329867a32e8be62fd8b3e30a512b0ac989a75b8b61224c62a18e9ffe04e840618d85e240e82be1c2472f18a863a7ff813a1018636178903a0af982a608870a0f193063a698050afc68e1c186de1b082be1cb97e90afc2b20af98a262998662528e050afc2b230e82be6158b6265c88926ac503b18d863a10185e27ff862a50a93aa40e868e1b586de1b093e6520944630e9dc63258686)) (q (ReplayFast.packedGroup 6 0x349792292859a25a876677a8c5a2bd87dd1d0d5224b897b61d0803a051828e1e49c3a6c0835e68847435ed95224b881d200c80b60a387421e49c3a0d78176688479738788291e4c8625e947436c09ade0819925178cb8a28b976e30d8962451913e22d81be070883e01381963e38a0e2798c8e3268cde5f444c75db82b225888b60bda01e0969792095896a77a8bfa16841970ac8e8238a82f617e825a1618255050cca627940af02984fa18a976e1aa86ae1a495fe5f497820d38cb219e867e2928a5a24c8c4a0ed85a605380322ee81d1029c62a5db914644f8fe605080a61aa95fe0f186fd029c1420298fe618d940618a976e0ac863a5f38c362589142451913e11a81961bf9b4a63898e657f84c61809b3238b8496128849e14c8d666c89b7664d838a02b805e2ab841a2b987960678d2637244c714585126de9a460e2883a36b97b63aa87e1065c2b20f18232089952257f833237b9d7a1938daa38a86021448fe9050c0a618d940618a863a5f3813a065814209b97d110ddb4613f8665068cc8e066ca0e330414357f8a1e1a384fa5db82b230d8962333870205089b22689d7a36a8a0e7268ed63a08e7630082fe31a88a21e59791050ccce0508f9614c9ee654841971a380a6215862a5db863a5f38c361b786c25f4978232597a622888965e48f0e5ed41435f48c361d08cdd029cfe618d940618a976e0ac863a5f38c36258813a06680a61a3814257f86de1b097d25e08c9606581ba5ed8b8e3378f8e3a082f609681aa0e783a206886c2451913e0138a0e2d88255065d7d230d896209084a612c85e23e38cde2e2872d050c0a61a3819a065863a5f3862a5db8c3618d9406258813a050824212984b21788daa8099521050c68e13e976e0ac8c36258914244e817a0e28daa36b8db63a08e2a3e682f60bf860217e805a034843614584fe0928246055879219186c65f48cde26c89aa324814238484c51e4c37a1c0826f2838e01097ca0e79e40a70668fe618a976e451913e1bf95fe1aa819618d940618a976e0ac863a5f38c3625880a60bd8d7673c8e220e2851218040a718d940618a976e18e97ce2588c36065819a04e952263998e26dc81e213e82b2451913e11a8332097826e75e8daa3a08e2a39d82fe18085fa1d480a61e480d214584fe5e480ee09082466de9b4225a87de34e81462308b6e2cd8d8a1918bea131419b0658636501862a5db82b218e97ce30d896204e87060f1952257f8a1e1aa833237b9d7a36a8e8238a82fe1808512066835e1e8821e6319a9239d87927cf9791066c0d263f819a70e47a303498c2688819b39d87521e497922d3896a1f7419718d940618e97ce258862a5db819606683c654895fe1aa833237b8706193da020d79c0d066c2460669b51065cfe618a976e451913e065868e1aa869257f97820f1864e5a199b606b41973f98636501862a5db863a5f38c36258813a11a81961c198de6369b52066824264b81461e8979225a90021d4900b2d387dd400c17a0ac914644f8e7639e8daa34d8d4e0e282f617e95fe096858606a83a20e7825601347a31df879a1e89b4e3e99b55066d8da63782b230d896203484b20449e326d5979235d878e3b3419707882b2450913a63c9c2a6d298f60f1822a087952257f996e69b8332066819637b9d7a09b825e36a8d0e39d8d3a1e480ed3fad9c20d79a793f9c17210884f53d7c5126ce41071b581b629883ae04189222728f57021808e2394f0f2e387561fa9e1e33747e31f88e1f1fa97a51f8c856209875622897911bfc2d21bf475f7738cc11d6c17e0e947432e388965ed472f09084b22f846ff77881ad101ca0e23941af0b483b20eb82da1f841070b48a6206d82da0eb823a0d2810601341a706981ae01342b718e82b65e588725ea42b718e8b4e09a97ba21797a909ac8862ee8be1099c41a2c98eea372413b18d826a0ad936618e940a18a93ee30d813a50194027f4846a1d092121018c0627b900e401900a4008c9a1b78a5a1bf8cf231293ce2e28bba3758cba4ff8aa6300886e0649f163bf8f023c183027318ed620a882e23388d631a87ee1d5875a1d7806e0999f1a2c9440718d826a04e82b65018742500863a5029fd218a93ee4e384061cb93f1101c63609a82b604e863a5028406501474318d826a0ad813a501863a50287424fc84071018c0733f940d1f5c3c6301474318d826a0ad813a18e940a7f4862a4fb94025018646387938e4fe87421f58e964fd88721e993fe2258be53a5c8a22f947d70f1815613d8bda13c87d612982391f5c1b606888c11e9c7261d589ee3a5474318d826a0ad863a502813a501940218a93ee7f48e1e4e393fa2c68b3e2d393f61d088721c98f0e22593fe1d587a63a187d53c3c3c66df4e1f33f9e8e5039cf23bf9f164fe885621788724ff93f62ee8a932d38be11cbd2127a39cf23bf9f1621e93f90adc26a04e82b6548813a09a82b65f0827627f862a6af976d179c34e0eb42bf248892e1f642b7) (ReplayFast.packedGroup 6 0x2808a16070415b3df8a1a30c815a498948e4e39dca22382b225895ee57c95f60bd816228081c31d58d7635e8ece10f89a60d9415b05692124d983327b993fa06fcda60588a027a041af21593ee57992ca2588c0e669888e0bd97625d98e821d5818e790415b1ac82ba2588dee0cc87fa48e40af25882f5029de1604e401704e8a0e0059e7a5e04017029870a04e80ae02980165bd863618a976e18e97ce74097d2548869a3258a1a28381e25018c36451913e0cd83e20568d762d98cde2e28bda068ccc22cc8b3e773415b0ac89620bd82fe807825a5e4896a72888e65ed87225e987920588a021fa9cae3a38302395890663c81f220941070d383e102cc9c6272867d02bc13a44f914600596f602992e202c95fe18a976e02b8d7673c8a0e5489ee638097d102cc3c602c40af18d940618a976e0ac863a5f389620bf80d20bd825a4b880a600596f630d914644f813a02b80c25f48a1a0418baa2ed8bc25ed81a204297821a68c963378f8e3e58e7614c98e27a38159068c7521d5979225a88a2402410b2839d6a726410704e913e45180165bd80a618d940618a976e0ac863a5f389620bd825a03097d230d8a0e0429522246891e06897827268c260418b321128b15068c69a3259b7a33783c63e595fe14c9ee5042c13a18d940618a976e0ac863a5f389620bd825a283810a239415b0f195fd042c13a00596f618d940618a976e0ac863a5f389620bd825a0bf80d238c8ad60418b3211284b62f888a2743410744f91461d740c32ef80c102bc636501862a5db82b218e97ce25882f609680a6451913e04e8b8a02b97d2030ccf633c891e31489c62398e322b58ca902cc1061bf40af548863a5f38cda18d940618a976e0ac89620bf82f6029801630d846a02b8b8a4b896f60f195fe7b98daa38a860210b80a22bb856a111821e1409d1a19340af1c280a700596f618d940618a976e0ac863a5f38c36258813a231846a1a387061b586da1af95fe5f497823259e8e0d08daa36d8dee3a08e2a3e682fe18085fa337805a0288aee0928b8a1118dd21408dbe35b8df20a180a615f9b46195835e6cf840e67884e66c540a703897922d38bd9005c636501862a5db82b218e97ce30d896204e80a64b8801602b979225a80b22d3810a35d82fe03480c27dd97b5042c68e73c8e222d99f0a18095fe1458109030c1921a387925e987ea0308f9638b860214587963ac8db67c295fe042c6de5f481a233740c306485323ab9f0a20a95fe2e386de5f440b304e80ae5e4896a0298636501862a5db82b218e97ce30d896202c8f5a3558d760bd82fe09680d25e980c22c68c6a3008a0e38c40c34b89f765ed8192761952102cc01602b97921a380a64b88636501862a5db82b218e97ce30d813a73c8b667c295fe1b797d20688b4e7db40af00587061a380a64b88636501862a5db82b218e97ce30d896204e80e278c8d763609cf23888b663579f0a18095fe1b797d20688a1a337851614e98da64b82163b384b21e39b55005c0a64b88636501862a5db82b218e97ce30d896202b80c263898e600597920389e3264d8d7612784b23b39b4a6cc9b761d58516144878e5ed9b7a691883a6dc401703080ae02992e218d940618a976e18e97ce30d8962451913e04e801602c81ae691810a64d81f26d240b3030813a18d940618a976e18e97ce2588c3602980ae00582d2451913e02c9936127810a03f9b4a6cc804e13f814e6d040b31df80ae03098e663880a64b88636501862a5db82b218e97ce30d896211a80da02c86026cc8e2e12584a23599b226dd8ae62ab826502cc0a603080ae10b80d254892e25e9816267b814605d9b4a022820614584b66dc8bd66de40171df98e663892e213e82b2450913a23195fe0629f0a6918daa0758e8238a8e7620582f60bf860217e80b209280da10e87623498d6a005828604b815a07299ee0068175030c0a618d83e202b80a64b884fa18a976e18d940618e97ce04e88b628b9522030801a06f979225a873e04284222d384b60af800e11941bf0ac8c36038a01e35d8d823888d5e18081be65b807a01d864e6b741bf14497a6058887608340c354892e2501976e0ac97ce30d81be21580c22219792038a01e35d8d823888d5e18097a6058821a144820d030c85654892e213e8c3650197b606481c20d281d202f80c202d83925e4896a2d387da5e981761c88a0205899fa72b9a021458e8e0c087950e4ca160ac8c362588756038a01e62a8e6d0d2c14605384f1070d2e2064952250182b2451913e71f9a6e69e828e68c835e67081c20ed82da013814a698850a13f87961808d4e3ac41c30d2817506fd2e2451913e06f81c25ed81921e49a91070dc7e07083b63ca89de1dd8845070c92e0b688461fd804d06fd2e213e94065db82b25f38c36258914644f83960e4874206f81c2178804e131825609682f635d8e221808a925e4811a038996e14599a1131d76e0ac97ce30d896222d858617e8e2e00482fe80784c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba8dd91fed28e217928917dcb0a18145f317d891217c47f70179c651efc7be74347e302a8aea144857674784451e8c6d61e847cf1d5886620947a747291c601347a30f18a691e5c96e2838c2238347932ec8772210478f2189ef11e2c8d672f9d711ddc8fa2438a3636883811d8cc362c78c691d4c4e205284f5127cdea3268de2312874a1278cc232e8a0e29e8c291d2c3fe0fd84ed1d0cad632e473f21c87a50e7c39e122847e124993d0e7c39e1238476654449f326821e33c8de2312826e1d0849e32e439f0e79941127cc9a04e870a378892a2478cf237a9d2a2b58d0a12786420c7873d19bc66e05d47437e38dd51cfc7da2ee88aa2f9472f28381391c4c47611f9b8d1bfc93e7a7464f7ef8cb9180cd623c543ab0ef83a917fc54611645e324f9f69163c686163459b0f6841d131c2763a6449f1c283d2112c13a190443b005864110dd7861a59601103deb60df43a310f9e990e7c4826e04397549955a16295410ddd5425fa889e0cf43630ac833f2558e050cec03a0a742d327d827277742bf2519d61036cc0a74e40a70d8899a0dd405b1f384b21f4401704e80a6005863a18d80da502805a4e3900e40182d20af821e30142d31b78c05036c05a029801604e863a036960233f826e58141972838c2632d40db029801604e863a18d8196036804a00a87164558cfe45786de3788a0e24782170a388e5065c0a6005863a4538cfe0669159036c62a18e813a02980160b482b2255863603681961e292e6085952627d8f620328f023c19ce63a48e820bd825a5ea816225a97aa283873a38c88e6306872272b97ba3308ca27738b362ec8bd9065c0da18e80a600586de5f586c25e18c9618a813a0b48c3a1b596fa1a3895606592e60858a0e3308cba3288c9e309898e2cc8bda2e28bb233797ba3e48f960648eaa16782ff20a81ab2648a35065c63a03686c25e186de5f58c9618a813a02980160b48c3a1b596fa1c1868e54981963378b8a2e397ba06e88961cb419727d868e0ac89563e38f963a0859e0bf8a360348856091824205c816e0e8839e06a819601340db18a863a04e80a600582d20ac895630d8cfe036868e1c186d61b086de5bf978a2838cc232e8c8e3288c9e3008c262a88b322f98bda2158b8a2ec97be54a89f60cd8f620328efe3c08f063888e360c08e923b58e821808c6a0bd84360d7833a4ba88a25eb979a1e79cad0cec1920cf40db04e8a0e330813a02980160ce82be33f9dce2cc80a60058be62f688562e28bb22ed97be5bf870a0f192ea54a80da0648efe0c0833f1f997ad0cec33a0cf8bda33c8b3232a433f2e88bae66a8caa296433b0af81390b4d772445911233f97761b7821e0afcc2632e42b72678e750a1c08e099c14605d421b2f9883a2f640c3024809a239405b066805a0298016030811333f97ad036c9f63d88ac62159f3e5e6405b0298016030863630180a600589f204e80c2254805a28d8cfe21e885e21c92ea5ef979a25a8b4e0449f75016c0a6005813a283821a0ae80c230d895228488c63bf8f0673c8e223a09e8e03680ae0bf805a1ac9e7a5e2405b0169dd60e289a60cc833e0ce809e39d82861c48f79066cc9a0668139087cc9a3788cf22e899a9086c62a03080a6005813a33f826e5dd415b1b69d01036c3ea0fc85fd030c0c21c180da029801618e8636502895618a837a227815a1a39dd636a8e820bf80d204e9cf23bf821e21582420ad8a0e0869e7a1c0421b1588bdd030c63a18d940a05680c27759cf236d8efe3e6952618e810a5e1862a5dc863650280a60058f6221582b65f58c3a3258cde2e28bdd042c25e04e40c318e813a029801618d940a18a9772056810a096914e45586b21aa97d603096f9042c95645391563738dee5e1868e1ac86aa5f596fa2928bc62f28109056c63a0cc9525036c0a6005863a18d940a255862a0de889e45291525dc813a23192e6085815a099821a266833e0ce8a360328f0603680d63a08d1e0bd8d720a1426773c8efe087dd4227c97a9086de8e7c29c6e75e837e5e196fa5f5868e0638219085c87a5ea415b0de80a618d83e20cc801627d863a502895618a977228d8efe73c903a75e40a704e863a18d862a281896602987060f383de3df8856056940a5dc9526580889e4b98332087888208597aa5ee872206388e60df825a06f421f4b996025029796739895e0bfa00a35d978673c83027c29c6e3cc96fa5f5821b08697b9085c33221588825ea97ba0588a021fa88120639e223a3415b04e8a06259815a09688e638c8ad66699d0e1d281c302384f506bcdae3aa8daa28781ad056c13a02983de0f3870618d862a05641af063875639d899e209415b3df8a0606b815a070821650392124d983324fe81be36542170ae89620bd8d7673c9e8e08589a60cc952a48e950e3868a49085de8e0ae8ec60df821606392ea4b39f264a8421b2f38a49085c88e5ef977a7c996ed070cc36498948e4e399a622382b225895ee57c95f60bd8162) (ReplayFast.packedGroup 6 0x59c80e04cc132059400f00387796a7cbaa2f6441709c841565bc30273c996d6a4ca1627c9ec5667c87a7ad8e4d26bcc3663749a3241881a3b44833269838d076c9b226881da0e3438b0e28386243891226b89b220c999e3374cb332c8ce9163c33616359b309d88f5657c27610548fb0c09cf266c482f36b995e3aa88fa20b4763256876169bc6da75f52c324f9fc5233c93e2334b7725092c103ec98603e41532dd81511e2c9fe1e241af21a81ad3c3c85a3c34b432528b41546cc3e5464f2b1a98342063886e3ca877606a5a632e28cdd20fc86e691883d633c8561bf482b06398ce20a5a4721b9a21266c19e26656cb09e86fd4a4d29203896c968cc036010871a0728845688c30273c818e0e283862439c7167ec2ae0e252db21792d92cecb3a2cb8aa1670c8ba7cb59b729e8a9a30a48cf27b88cd26ac30273c89b226a9e9566cc18e7a2890e20b59530d0995106acdae73c8eaa3bf81aa209499b33a8cee2e2868e657838626689ae28d9ea620a59af21b89f228d8efe73c830265d59a30c087cd33dc9f27aa4c5731586d233d59771fa996f0639e95659cb1a46b595f36b9cf23aa8efe0bf59530629f01653c2322f9594309e9d5564fc6aa0cc9d7964ddc860e3592709d88d563cc15663c591f00980460a348f338c88f225a9d0d63fceee3764f432399d8e38c4ef33bc8f4163dc5962a858f308e824605e885620958e70cc827223d4ae711e8ae5100c4020ff86713c2dce23c247ab1d5885a1ea58df0ae86aa73558db0ae86aa3b1843276758cf3ac8db60df47e7217819e1f958cb0ab9c8e0df58c722887d1630c3423ca58b3559885a56247df1c987de3b04a3f3d5817524aca3e2ee888e27089c6210892a33a4ec32169eb933ec18e1fa9ed60db47df3b087dd222c7261f7c94627e88cd1b9cc561b98cf91d9c76622287dd212cbc2223884962bc88e3df58ab2189cad60fdc462039a0d603c8761fa9edd0c6c71a0c657fb2598f563324a3f2ee888e7e48a3e28957db28787ea0638862574837e2418ed23694def0ab8dee75e8f3b16d8f393b0ceaa3b04f671fa830239589063d957bf022884d5ecca8a2a68c5a40e57af02d81c92ffc10e2ff57a74f080e64884adf0268add3b7c7ea1d58e763b7512f0248429116c45611680c60034ccb2598cca7638d1d0bec9620ab82f9054c152138476f1db912d13ac3f60ff84e93e9c7ba3e940ff1db80fe1f64cf333c86a61ac92ed5e6c6d262b578f2b5808e1d346230ab9eed187c62218789355dec6b65c257673158cf55d8c4da19f484f2b684291a7c69e1a986b65c9469f618869e5d6426b2ee82691fccdaa3a091c10f9cbc2213426b0f9826a27687f22ce9e3d292c6c6292568774a934d29cc87a217933d1e1ca721e1566f66c9965579c01a00781c9574c7ea063837e795882556dc9fa77c46fb1be9d5140ec71a22e89353f9c16e05c804d0a2c9720a29e0d2a0ca722a08b51033c2ca0334acf043903a3f947df1f787d22b3874d546cc9a2ef8ce9545c8ae27e8ed1427d07241d804d416d05e416804d426d09a427804d03ec2ca03e8329544c6ea179550f1ba9c7932bc3ae0ec89ca32b46f70b786f60ec52c327e9fb51f8c47e1f8528f2809dc1471c2b27dc51c32589d9146bc9627ba44530fe84511bfc9ee1bf515b7f49fc1393c2ba7c248b35748cce804436b27d8369093c8b209345ff2c285fd0eac2c60ea4a630f18a610f9ca2a39340730f9807129dc06629d51533ad9cf2775514f24f89ee7a8513b0b19139347c966347459b25f85990aac3ce0aa514b2829e2d1cec96a1ce51437bf864944fc3da785513b0ef968544bc8b67514823219875620851130d383a5414c7ea1f3503b2a28a7a3788b51402c9662818e0d400c9e23304feb33f9041378c8a23864d330e78de234c9b8a121995d3f9c7161c689861f64f7b1d484ed35cc9fe35c4f3328a88ba1c682cf31582cd3cac6a67af4e8f1c591561e5913539bc8563758e1f387885e21c91ad387d1c221991a9386c7161c6810e26187d1384c896381c71e1c69f11378c39e65d9b9211c9bc1375c7161c69f5d262c98a22e871a31182cf0b38935373c6de1274da33d89cb275d4d970ab833d362c27a09c9075178c5e20e04d7309f83327d54d6f1c5879535ac58a6d74d671af8709353dad66b0846e6b34d3b47591be1c991f5349cb1a2f64d1f28188e52dacaf22da8aa12eacbb62ea8aa133cd3221a593091a0c4020ff8681164c3ea164460f1838cab2bf8459324c342775473f256873d314d53a554869a568406b01a8c69303ccfe5514c0755f958233f95852fed25a2fad25e33f9255114ca8a114804d2f3cafe11843ef2d783ed2f2ce8676a4bc72c2845902fc0be1154b632bf845d2cfcaf21174b3733f94d52c5dc86337465f27389ba330465b196865d2b9c0a22774a9302a853a2774a6b1a686a656d49df2bb8445267ccfe4b0491f05388c1220c33227d836520fcefe20ec93e7c548131118b26)) (q (ReplayFast.packedGroup 6 0x54340cf21880cd299c2ae07647ab1ea80d2299478f09d89fe2568e8a76a8c661e341af06381ad241c9a639d482b280833228687ea21895d27bb882a2418da63348ed1222cece3ad8889657c18e21a87560ab9e6a0b0595b72282c134ac16266e4d2325780e2348400f34a800d64ac04a00a828e332592709f86fd0e0c3320da84120e048830cc816230e9ee60ae86b23698daa10f8e2a220928e16d85f9295cc3a3259dc62958cdd63cc2b23be407b01e9e61635c6a610558c727c999d62ac9f60cc9eb63b157a700d804a0b990395d8c37e3bf890228d56876ee9a6a1499bf1544c33225299b1513dc8e79d4bef1ac8c3a0ac8c961628bed4d3c956471534b2558ebb0ac9d91393ceba29847431e58c22283874278e49e3637a01a393412b1b79a6e04a89e2799466319885f1392c2ba39285f914cc5327a343af0ec83ae24c89e2296435b010804a0d699c14d1c686758533f77183361a18e423668b95036c27e036532f21e9df934bcd2e31a53270379ddd036c9fe03653170b09c8a79d52ff0a98a6138ec9f638e4e6b0378e670d098c9397c9fe6574def2808cf92fbc3422fb48f70cc88f52b3ca162b348ff23f9d25346c9ee7944d0f3af9b61304c9f228d4bef37b9d25204c13a1c19e1502ac4762ba80aa2044abf2fd8e651bdc1b61bd417f05f8935299c7561fa98f272b41af0ae8c3a1ac81ad093c70e2af87323978e6a3468c122998bee0938d0d234c27623452df0f79cd93aec2a60cf4d5727f99251e3ceba649478b09d894a1e240cf05880ce355878d4aec076046929300b817549bc9fe09d8365494c0d225a87d1488c3ce1075113280816262a4fe728389e53d7c2c60ee91113acc77e1c9887667c9ec26df4ea306286b60e143530d4851d39ec9be24d4a272828a2533ec332058886233e4e5b654887a7ad4d9f09e88f5331c1b65444bff1a88b8e3258cdd1decada44b46f31bc8de90e3c87220e41af06b838d1d3d9e2079992d0b3ca2a0b343573b0894e27c874d0c3c94a0cc827e23d404f01383565d8410f1d5886a0639f4503dc0f6043830e1de4b9727f9da5174c3ba64a43230f085d10c2c3220c289352b5c5162e548930f388912b3c7562588e7a34d82c129cc76629c934e29fc6c61274a73291934a1d98cfe4d09345293ca0a3304a474b78a4618f9221291c6324bf82b21d9868a4d38c3a28793462558ca64cb92524718d763a09cf23888f067b98f6249b887229c86c20d3932619e9ca216192ba1ab85f9287d3421d9492f2238bdd20cc6d61c247cb1c1849d1dac3ce19247671d986321d9934a1f293462829d2a4d399a61da926e4c586a616692de04e860204988261b299821a19251209ca0a3308cba3288c9e7ef8f791f2ccfe5a1476b1d993161da88324d1476b4b792521a183361b382aa0f38cae4d38d9205e8a1a32581a60618a4648882964c988567e482724cb933e28087ea1d588263a898d63b447671d9876a49b87ca4d28832166934520ccdce33f934d1f2c63e1d9476b4bf93161d992de394863e4d247674bf92de4c592220ac876649b92520cf9f8239493464d391424d247674bf92224b7931649482b20cf9f824d182aa4d346eb0d386e91d3dea628d41db287875606781da3c3473b2878ea63ac8e7636d88311bac6ea72a40832818082332461373d8e59181c5422bf8605180c6024a480ea0379325180d7a651345d71ff879a1cc45d325f8a4d172c92218485c9173cafe2b484620068429172c00a11880c624d453b14e9b5a3d79a4d14ec5ca148853a6ca45cb68f851668d411f00b801e04745c733f9521170db125a845b317185ca17085ce16c9af1171c5d61749bb21719b95174c5b61749b99175dac26b185ba6b245c31729aea1709afd172c5d617285be70d44d34eb8cfe4ea434700b801e04542570d18255114c3261f281250c6c02e134845d0b2cbba66a9f050b0c95e65f428b27c887a75041bb06e889636741a70f69c69033c30273c833265d40971da87d9024cad679c403300c803a0744047033813a01183d22b380920b082ca3f98bfd024c3d204389860ca809605c809213d40973a59f8e0f4810e261832a0338096069876a2cb87d9069c42a13b83d204389860ca80ce0a7803a1d988a27658bde1c28b6e1588bd265684e1011c0ce0f4810e2618a7e00980461d381a60a78329069c10e261892e63140cf1d280ce18d8acd03ed062417869641140cf0f4810e0a289866c7817205b8fe60c680fa18d9b321ce8a0e1809d3e03384ee3319c9a32884e1033c10e3f9817205b831a06980ce1149e356ccdd3610a8ad21f65b2305384e1103c33225489f610343a325489f60e883696c7c3d22ff46030438986631421318082116c6c94625497c16c5cc3230d97756c4d6a633f969d6c2ce326c0cbf61684d9f0b18d860e982420d1810132dc3420ae86960e3419728381967598cb5029dd8a09f8eca36780a56b9c01e0745ae306d86e16b7cbba7ac5aab01f9aa32b48429) (ReplayFast.packedGroup 5 0xf2c5da1b386d61b787aa18f83ca647829617ecd6e17e43cb27d9ab223a86860f296ea6af96f11eac5da1b386d61b7863e09688ea0f2827609c96f10f2c3ca4f445db04086c21b592aa43a90e617e97221ea827617647ab43a90e617e97223a69719176c63e4f543cb4fa93ce4cf93dd0b4c6d60b4863e4f842d31b086d65c986ce5c296f61b799765d641030b486d61b781020f29759040c2d21b086d60f2972604086ce65f970916ec85a1d588ae27e87263528ece2458e9239f8eaa1ea41030b481021b583ca4f842d30b481021b086d61b7868e16e93d64fa93ce1628eda771868638f8cfe3858e2a4f993ce3fe8ffe17e863a0a593de4ec85f209f85da6b64edb04086d64d885bb0b481020f186c21b586de1a390fa3b6910230e863a16e90da43785fa5bc874375ba02117ec96e1d045bb0ac8956471833e35d8d7a3889cc617e858616e87963089d366c945bb09c82965c89ab216e8d55440c2b25cb833e5bf50fb0b486c21b586de1a394e254194ea30e8cfe3258d6a5408e2a3e38cde2e28cba31f8bd93b6c2b228c8eda0cf81b93b6d6fe116ccfe5be42d30f186ce1b586de5c48cfe5c386c25c081025ba863a59e93d253986860cd89f60b49b4636880d211e885609080be6cb41bb8059729040c63e1b086d61b781025cb972a33f859a5c941031b386d61b781025c4970e1668cfe5c2410311686d643e96fa1b59502040910227b86de1b5975e3258a1a44188ae0f183367718e4206e8eda5d187ea5ce51031b786d604083c666c950143ec6d643e910216696f5440d0fa1b586de33f96fd43ec1021b586de3c995060408f261b58d8733f859a53f445b1b586de442863e44041031b386d61b790fa18f845a0409102442445b5c4825733f970d040c6de18f86d61b090fa040972e33f9729040d74218d86d61b386de1b083c643e863e5cd88b628b897211682c65ec8d86283974e5bf968e16286860c5832a38c81026c082550c5c316094997a700847a6f2574f5d0833643e89f628b82c61b786ce18f86d60f1973625c97b22848c9633f96fa06e9dc67df97465ce8e4624287ea26d57431b7863e1b590fa5418cfe54057375d48cfe5d350fb0f186c21b386d61b7859a5d6970a43e90fe5c98a1a32594fe0cd96f67719f7e390890a06e97365fc974166ccf264cf975e1929759667d3e265fd6f665ddf8253f550f651847a6e151034408cfe0f290f93a2cb4a2f94d6b0ac9c75334c68635a4c670b183ba))) (q (q (ReplayFast.packedGroup 4 0x20483ce7a181021b580b60499e161b386de09483160b4801e05187460a742d30b481d10c5c03277f9ae60a442d3785801a1d1812677f8176094829f64e990264c991a0d794ee53c872653e42530948602483894a0b440b70f39e167a182c60c881a625f888e27283a600c80b60ca829e0069ae502dc0b604781d10b4d2a64b192364838a724ab92b21ca92b60ac8c9630e833622b89fe3b742570cd895e1c9816209d8f19094c2524ec80e25a0425303780e64f641bb1c186c21b586de0b481ba0f282d21b086ce1b586de094975a5d594fe1a3970a095974a25c8a0e5bd9dc616286867df8e3e2408e163b58e2a17c842e1168c0238c86360c59689116c5de7ba847618d9689095cf265bd42531b086ce1b586de0959712541975e5bf8f2616286865d49b5e28389720949b09095c5da0958cba6c08cd211645db36195010f2c2d21b086ce1b586de1ea83ca4fa971244095050f2c3ca1a3825633f85da54082725be47ab5c2999e5d645db0ac895630e8cfe7ce96f90f2ccfe4f942d31b586de0b483ca1ea85da54147ab0f286c21b594e9176c63e0f286d64d886d604083ca48d86d61b383ca18e94e61b58c3a176934a52d45db1b5868e35d8e2235a94e1) (ReplayFast.packedGroup 2 0x6e881209481ba04086c21b5967e0c580b64f5431704086c21b582524aa81ba0f39e865c580e678597225c686ce5c082b20c589422378b750c5c27653a425306e83ce4be81ba20483ce04086d602d86ce09489ca73686410b4c1ea640425306e83ce09492f20e9429f2138c89094c1ba)) (ReplayFast.packedGroup 0 0x2530309aa1093c2ae3484103129884d035c0d609340b7))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,26757124263),(3,2272956331818542517910),(4,219929),(5,86580),(12,14179604701327),(17,33338765969),(19,2309344500427554098308),(22,7614145052117161),(26,9895139481800792),(28,39209685029),(30,13764335575177),(32,7931355767842953),(36,32935873165),(37,8178677567555720),(41,4263158245243404),(42,1895035234691074575),(43,19257700396052),(44,29712021162),(45,50150958),(47,12530342776463),(48,15147331832453),(50,3419217028459528),(51,2784860963086856),(53,35494413188375408159145080932989388984836),(54,4265431901956637),(61,1163827537165161576342153),(62,6873758849072668),(63,8177644760814215),(64,32926667396),(65,7894171539812496),(66,95913),(67,1015996634260212034577),(68,17471012902964),(71,13766481745545),(73,13766483845257),(74,34271477919),(76,9434636551461380),(77,14315832778760),(78,108713),(80,7826077127374490),(84,27295046827),(86,130735),(87,242125811912511557938190854),(89,4831698640894171652),(90,32927994021),(95,595841864647958121852769412),(97,30256763552),(101,8812204305777826),(102,130729),(104,16041216922274),(105,59095193),(106,5173551314386062350),(107,1172956300338697876497),(108,14321487258247),(110,30114922030),(111,10103210088343569),(112,51726469),(117,14179607584911),(118,307625210509685375486410262),(132,12425587352411148),(133,3970782160052364420),(134,60923535),(135,17554119163042),(147,1876317633397928465),(148,8213106028531877),(149,1533938094405071377),(151,109243),(153,19364911748),(154,17551302427810),(155,130773),(160,27029230225),(161,26478714509),(162,24202295128593),(165,55652501),(167,4494256556348623492),(168,19246962976785),(170,66962079),(173,7588219999860067350),(175,4263158245243418),(176,19251257945105),(178,4601920599122347170),(179,8986886527348377),(180,2887238926039522824),(181,6838365632402564),(184,11757088458445326),(187,37587527688),(190,9859943408871432),(191,3252647643033599254030),(192,211791),(194,8670639495398041),(195,2994939356789273),(198,15828475006603),(206,28493289092),(207,3416945662898710),(209,11565311006345),(210,73355),(212,16861418317467),(213,3876957477182025),(214,8811378325157022),(216,3416945937627673),(218,9999035523676692),(220,12531007560330),(221,1172865719138445887564313),(223,19657937923086),(224,1749582213826227220),(225,19662099985422),(226,5156593958729039374),(227,24202297252425),(228,898506192869054740181521),(229,8738530559813148),(231,11429480550953),(232,2183160609359280660),(233,11016497343630),(234,25543128217),(235,17549009960590),(236,13078217174158),(237,13078081645710),(249,14321486225038),(251,20493045880330),(256,49903267),(257,29046966420),(258,39354422372),(259,2183160605466438670),(260,147229),(261,1659510224232135193),(262,10280715587439108),(263,59093152),(266,30645766788),(269,4474125997360049716),(270,33333784628),(271,213789),(272,4458087161577702562),(273,10351220965264902),(274,33341664408),(276,16040807440521),(277,12530342776454),(279,15828877659782),(280,15829951401606),(281,15829952974470),(295,130750),(303,151333),(304,12426413599896596),(305,3418735590519313),(306,156453),(308,4584393823790316568),(312,16105367754378),(314,83596),(320,199463),(326,207685),(327,32931145362),(332,57594899999),(334,16377557621807),(341,3842394256858128),(342,8777776389260450),(355,4087445900257821),(356,20217631100425),(358,115353),(359,220001),(360,32529542323),(361,32528492178),(362,32529540754),(363,16655125669522),(364,16791486146613),(366,387542095471053319739576854),(368,8953903049631784),(369,15410240186396),(370,4439649722866683543),(371,16036109831845),(372,17548607042193),(373,5840507096467247620),(376,1750392832935080982),(377,13081841319566),(379,22989052548),(381,16447352950415),(382,65383074),(383,16448427479207),(384,3826100923738925065),(385,16034633436815),(387,16037319364775),(388,3736558609911311),(391,4006810751191576243),(392,10068163423646225),(402,65389216),(403,33349544101),(406,3810949247288091113011),(407,223),(408,1126370396328040090650),(411,6132957785692810),(412,25550480554),(413,5660817893913029149),(416,33603536538),(418,66974395),(423,4583551325958077983),(440,25146769038),(441,34288006839),(442,49110687),(443,66942639),(444,34290890399),(445,12599194369681),(446,66940591),(447,7984500744212),(452,11284102795815),(459,113321),(460,11406618723912196),(461,11406619798702596),(462,3091958432413905595406),(463,2183160955518882316),(464,11422939673),(466,163),(467,5639138527158799),(468,16105367754404),(470,1792258148155000427652),(471,15836139062434),(472,13237654550507049),(473,14593531357200),(474,65389215),(475,8670639898832007),(477,1750639124755791386),(478,32927468181),(481,33350342356),(482,2092666194026312209),(483,1117562060521145119240),(484,31058927306),(485,65383108),(488,23529862289),(489,3824198903642761292),(492,4439755275993715350),(495,28103232137),(498,130721),(499,11758256689549838),(501,49102481),(503,2183831177381321289),(504,7222131957775),(505,6020686059509407263),(508,10106235355671569),(509,20079519484425),(510,3716886976109236240),(516,59080361),(520,11759152459977801),(521,17072684889262),(522,2290613471667301393),(523,10105486972067342),(524,45957279),(526,47270111824),(527,3418735867608593),(528,16383207118022),(529,14321487285390),(530,15489718378126),(531,32927468164),(532,16383071587470),(544,1173118358319320021521),(546,150076599910057313477031398422),(548,15487022740622),(551,8738252460667415),(556,6556823548657215),(560,16448965138058),(563,23380216818244),(564,6128138514196347417),(565,11970670340647444),(566,4261370867760654),(568,33484295896),(569,15147331848340),(571,16796599290004),(572,16797136145044),(573,3100489519739412),(574,14538715573272081),(575,576950710029208548553750),(577,7588219999858734614),(583,16448965138063),(586,66962127),(587,62505679),(610,17140997254809),(611,4476101559684493364),(614,1206513731101948720733727),(615,4473702823770741776),(616,3848347807923899764250),(618,14539608926469646),(619,10915477798539807),(621,7786519121491432474),(631,10351839440555526),(632,4155541796699665),(647,15490374215696),(649,59093200),(653,24202299093072),(655,7755433892715146),(656,30256771232),(657,17139641657360),(658,66968763),(659,128225),(660,4087720769235988),(661,2291703160174832157),(662,34291182751),(664,23529860241),(665,307625210509685375486410265),(666,3284542377976165928),(668,28491950096),(669,22279762250253),(671,130747),(672,17074032578728),(676,20218434833935),(684,208749),(687,8812961958016063),(688,1478266332063900906001),(689,24202299085329),(691,1118156606040701152273),(693,6597182617747481127),(695,55675557),(697,10351839844781577),(707,25146769567),(708,4087232486191633),(709,10106658568592446),(712,59064465),(717,7892861297381404),(718,8530729728574626),(719,8425099965320838),(720,2291915846417923609),(725,65380553),(728,16035036089990),(729,211839),(730,4530145099213014178),(735,22348487510092),(736,12814616116627981),(741,9998210895723034),(746,8531072653024930),(753,16448428265639),(754,7587727005261271560),(755,16036109831814),(762,8952243032438800),(763,2290928897293041177),(766,8953903043328016),(767,13449173369910831),(769,17488091846684),(771,8949353721130012),(772,24202298040397),(779,4602378266264029858),(788,4583129114563608092),(789,66968759),(792,17479206497820),(793,12874072011409),(804,19662107328025),(810,16036111405223),(811,15487425658510),(812,34290130107),(813,19661703626254),(814,244),(817,12874072276625),(818,15490523146372),(820,6273821281380893),(823,13449173917031486),(826,34291182830),(827,34291182782),(828,4582214040905596432),(829,24202298038801),(830,1660109527728273937),(834,130785),(835,24269800878612),(836,3842394256858152),(837,7154040715702963204),(838,4088064373961238),(839,30254925972),(841,121961),(842,2887309573422850574),(843,293118359379474330660644872),(844,15965241806889),(845,221977),(846,8951425934359621),(847,203529),(848,496791068624948602080260),(851,3212414830326075924),(852,201485),(853,11970669802961433),(855,217873),(856,221969),(857,49110688),(858,5588619562386745881),(859,65383107),(860,1071499418283345197590),(863,9892103855810577),(866,14594715431445),(868,15212553781407),(869,3416945663425049),(870,219933),(871,1588262008191202329),(872,1750639123142818329),(876,24603868826),(877,221983),(879,201509),(880,1750639123141246489),(883,130719),(885,33474843331),(887,17556951106722),(888,27028959889),(889,66974367),(890,66974398),(891,2784864855931409),(896,130780),(897,34280152771),(898,9893138809500692),(899,16797136956100),(900,34279884433),(902,14320680120977),(903,14183106921041),(904,211767),(906,215863),(909,211771),(910,3416945662898696),(913,222011),(914,4156024447329311),(915,1616959504220268280345),(916,8322989976095),(917,7444245549811274778),(918,896327513761860304401),(919,2994940296313369),(920,201541),(921,3100283360254984),(922,1587345768453513742),(923,17138849727057),(924,208709),(925,7588219999861902358),(926,8670640976530582),(928,215833),(929,215881),(930,65380521),(931,26203957300),(933,60920465),(934,3418735590516753),(935,4583128831501838390),(936,10071464107324433),(938,217935),(939,219983),(940,1959107502054228369932),(942,9857678891561489),(943,181017),(944,22967089928777),(945,19661164658202),(947,7444104811786046486),(948,7516303143849202714),(949,215929),(952,199535),(953,204673),(954,208745),(955,208751),(956,188269),(957,11759152459979278),(958,10915890115400214),(962,181065),(963,1173570162493812407343),(964,2183160605197215756),(968,203625),(970,1173118888356141088273),(971,60137637),(972,17552508808857),(974,2649235659231792999445),(975,118895),(976,7755433907398788),(977,4474264337791513),(978,3418735993172502),(979,19252876425753),(980,19364385929),(981,15147331820165),(983,12871922950798),(984,24202295917081),(985,1951464593711159725300250),(989,66972910),(990,31455796388),(991,59091664),(992,64075931),(993,5173551107811849236),(1000,22989052553),(1001,31327619716),(1017,8811377389573274),(1018,8950251241390616),(1024,112795),(1026,32808217284),(1037,117456),(1038,16934844335766),(1044,11758256690336270),(1046,3283766948358286364),(1062,1681505132091699915806),(1063,3824198903642761244),(1092,11686650724760081),(1098,8947292136814616),(1099,30645766805),(1100,115345),(1102,49102489),(1103,59091609),(1104,66974433),(1106,65389264),(1107,6677218756628),(1108,23441671205913),(1110,8741145934869076),(1116,12528158519831),(1117,3838469190459396),(1131,13237654558633497),(1136,9859944751049745),(1137,9857678894709273),(1160,59093151),(1172,7508591935850505),(1179,9998206727893516),(1187,9997661133616145),(1188,19364384388),(1198,13764334262921),(1200,23380216818196),(1204,49110668),(1206,3716039319215171600),(1207,33479309457),(1213,30248091807),(1214,59088544),(1215,23529857559),(1221,2290401128483138577),(1225,849632535856824985617),(1227,1750638916444369425),(1231,4474264344095261),(1232,115387),(1233,2182844293479414298),(1235,9858297369999897),(1245,64078523),(1299,2290928894064471048),(1347,2996169743511343652),(1348,5849485163033),(1349,7516303142908367898),(1350,66974383),(1389,4263160526942742),(1396,739295614441812929553),(1399,2347210625015013240895),(1401,11978433175173),(1425,12254120585269),(1435,6795689815638305302),(1441,5992769762910255),(1458,4088064381053465),(1485,4584397537594877998),(1496,3805184816374909514766),(1497,34288008375),(1502,2069320087605213948959),(1507,32939018893),(1510,66974903),(1513,4439367833563511960),(1515,6132957785691273),(1516,4584398230452530326),(1519,32927468173),(1526,1126911498020117294097),(1534,7931630645749901),(1539,11757019470249489),(1551,3753900662279150140),(1578,1750498385116020253),(1579,59091663),(1580,3826314219851389468),(1584,10071468409634321),(1585,1750498178957590033),(1586,3098358543817736),(1587,14377965365780),(1589,1173027688467325008409),(1590,4155541796699674),(1591,10915271640109599),(1593,3100492473055769),(1596,10915890115400217),(1597,2162420403674759915170),(1599,188199),(1603,5639276526051854),(1605,3753902033447459401),(1609,4088064381053469),(1610,15490523170456),(1613,13479879285156878),(1615,19661164658205),(1616,4088064373964313),(1618,3752634020990827025),(1619,31180792461),(1620,19661701529105),(1622,19732294282257),(1623,5438644695569),(1625,13245351814262297),(1627,7442766772962079761),(1628,19252869607958),(1640,14537822084567566),(1641,59095241),(1642,8989020060222626),(1643,1750498319345136657),(1645,33350330563),(1648,17209723291290),(1662,19662099984910),(1672,14536653850295825),(1673,1921997137093655018001),(1676,3754291962547092624),(1681,14537822081400337),(1688,13456871170567230),(1691,66974895),(1700,7444245754626742810),(1703,8530591616687778),(1704,31316855428),(1706,31316855433),(1719,66974415),(1720,12875149950609),(1728,32932195507),(1733,17479206497844),(1734,15421648712244),(1736,16105367754383),(1752,19253279076884),(1755,15350127750318),(1816,20036262538),(1817,20079519484420),(1819,19670830431770),(1823,25543124622),(1824,48883877931),(1828,32932193938),(1829,6696456399379976),(1830,64075963),(1831,17075369240229),(1833,33603542682),(1834,25550479002),(1837,3521809841659908),(1838,31998186126),(1841,213845),(1842,181077),(1843,6128983214411520585),(1844,1921997418912634147348),(1847,213819),(1848,217929),(1851,59095185),(1852,211743),(1854,203557),(1855,187173),(1857,203589),(1858,199467),(1859,52529829),(1860,156459),(1861,20905635635752),(1864,39607098408),(1866,130743),(1867,203559),(1868,39622857828),(1869,51728549),(1870,2183901960995908116),(1872,24202299088921),(1874,8423450695245967),(1875,29712021170),(1878,7982875949593),(1879,48884406884),(1880,2182844293613632026),(1884,9997656972077073),(1885,9998691797842457),(1888,11548799724179985),(1890,23380884744733),(1894,19253272785428),(1899,168721),(1900,4087720777103897),(1901,7982875423254),(1905,11056628142729757),(1906,115401),(1907,17279518606498),(1908,5912388563428479496),(1909,19662099985433),(1910,15487029034649),(1913,161567),(1915,8742729321386152),(1917,17144231342281),(1918,1750639122602799633),(1921,4439684908055106198),(1924,24271000972308),(1925,59091616),(1929,24262142864398),(1930,19657938711054),(1937,20440225412),(1938,13081841052814),(1939,7514824228755220497),(1940,4087720776577558),(1941,171807),(1942,34290103967),(1943,20440223364),(1947,813100675710062962705),(1949,19670831480345),(1950,112827),(1953,59085472),(1955,38401764895),(1956,11759152459979334),(1958,28600345604176),(1963,984062534368080607590929),(1964,66974446),(1965,19735533105232),(1969,3811453721503374023194),(1970,34291182799),(1971,3752634158430305809),(1974,6003093669052716058),(1976,19662099986966),(1977,19670830431773),(1978,13237654558650423),(1979,10068163423644689),(1981,1750639120719555601),(1987,55447416351),(1994,10068165572441110),(1996,118865),(1997,9894925791159318),(2002,31197601455),(2003,8388132652801695),(2006,5138402540597580826),(2009,1750498175462418449),(2011,13456390134230078),(2015,4472477100292630),(2016,4472477100292633),(2017,5588940276184672790),(2019,119525),(2021,17279921783970),(2023,10915478337514015),(2024,14246444603528),(2025,2887309581354810897),(2026,8952248132759136),(2028,3825468013987003935),(2031,17075377121445),(2034,8213862748890262),(2036,15421656855129),(2038,8736602387934743),(2039,4582071238754855960),(2041,4582211976243213336),(2046,4583553114281650234),(2051,8949633556180527),(2053,4583551325964629038),(2056,7982882241049),(2057,19662099986969),(2061,66965679)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26064,get4 s26064 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26064 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f891fe42286561b4cda245746572198c4646f457b268905618f865618c8579195c02a012828e1b4457b268863e40389a215e827644d457b035863e23a802a01282921918a9a16b86566ab83c62a5802a18f804a0a48526317864601080363409ad63b98dfe15e84fa13881de6b4850668b4657035863e23a89a200a804a0a491461918a96010815a13890de44586920ac86560e090961b783c66ad465719587ca6a949a3035863e191802a2a6804a16a828e1b486322718d8a268917e41f858a1a19ae9271c04a1918a9a16a802a0a386d218c8a960108a8a00d901240b8fee162827e54684e21198ffe6b59ad213f9acd268c04a18f802a0a386d218c8d8a268804a1918a9a16a802a0108a8a29e8036416858a18e8462412842a35346d330f8a2a1c5896e23989c633b8a5a1b497a5268c0d62878e6e36848eb3738faa3f68fae3ec8d963f0481b3bf8c11149c9a2348881a23a8526361802a012804200d8db6385c6324264db700a804a010803618c90e24168e4e4454d8718c8fc5130c4c220e49a323a8d2220685262688fae7e08fc1268c9a2411904e0f18831268c0d60a68c962558c3a1a68a1e0ac8a160cd8e6e7508efe3c08b6633789a23b388ae28e83c602d98e1348c81a23a85260358fda42f90fe1bd907e45f9f82451481b23a80d60a686323618d222878c3a0ab86a60d08c962858b9e22b894a79d8da636a8db63b48e763e6881a3374d231a983420358d21361c6a60d080d645f8d232559dd673c8a1e3bf8e6e28d48eb149863e3ea8ffe3488ff223a86324044d2329886f60a98fee4049f7e4034c8b18e846123ac69a18f80d640c83420ae871639b8796178902d1bdc3c61bd4527333863e0a68a962a284fa2f488ea14986322e384fa1918a9a0128a8a00d85ae40484663488c8a6f34d2310c863a3fd4c8b162900d186da6669684fe69c45273338a8a2a584fa2f4864601084e20a68b8e1a880d600d8c8a0778d221499a966999a8e69c865613f9a761869a59149ca96191804213e84e206790461499bfa1a19095149c5261419c2e6f1861a70886567014d232a5804213e84e22a2803611987026a59bee1499bfd322cb8e1a883c63488c8a24389120ac8bfe45f8f923aa9e9245a4d231b39b79322c02a012804200d863a322917e445833e4164c8b1a88c3a2ff8f8e38a8d6a3be90c923acc8a23a8fb1322c0d63f6863e3ea86a20d082ae32248eb18f8cce2a28a9613e8bd20a68b8e1a88d2228b8faa00a804a0b786ce23a8fae29c829209d9b05348c0d63f6863e3ea829a3f18c3a2ff8f961678d223eb4d4b1a5869a4314d2b7ad9ee128ec7163524a1f287907e27f8b9d287c9f627b8b9925ec3420cd9045035c63e03548d30638d29035c97a0358a42234922242e48d30a680d62348a1e1fa802a290804a0a48a221918a1601088ae27e864a0f383de41181763ec833609d88620589d726768d8e28e8e563238359287c97a4888ff1234c0d625e922242b40d70a680d61928a0a1c587960d0837a28886460f7835a3238c9a1e987ee2e68a1e28082f11fbc7ea0d08a1627e95160bc8da679d8fe11e9c7ea0d08a1640b8faa410951636998c10bcc2ae5f640d719280d60f78fd5035d14a2158a0a1c587960d0837a2888c5e191829a285802a012804200d90221e982ae22b894a7bb835a41a8da636a8c8e27f8b1209d843e7318e8275d8ed22349e6e0bc87ee01880d535bca0a0d64d4b1e590b9348ce6e3d84c8b1c5879629c8e6e1784c132178c11311c8a23754b9f1c5879647a4b9b1c5802a012804200d87964274a431c5802a012828e34749170cc8e0a76645f332985f123ac96e311903917cca2e0d399c10a6c5f2478829a29f91e629085f2478829a29f91e623a891640948eb17c91e20a68a7e47982ea23a8b77329871600a8a9a0128a7a32f828e3478c29290ca0a23a491716688eb33f91dd1eac2aa16ccc9a0d6429b44991921c5802a012829a47685b223a91dd16cc5b245b85f274a91e633f91e116cc5f24788a0e39490b237391e633f91de25983ce290429b0128a9a16a919217c91e200a8a8a29e80362318c0a66d829a45b858a04e90ce118842a6f49b9a11b9c090a6c04a2a685aa17c88c666d802a0128a7a04e862e10a829a16c45f317c863245b472b12b9aa917cc5f218f902517ccd6e476872a477906e25e85ea449894a4718d764889cf242c87aa17c830d1cac04a2a685ea169912635b91da00a872a479868a464858a18f90260a6827a1f29aad1cacd6e449891640991da28c8e6e1ca8efe73c906e4cf9ee642c913a4644917476893e28c827a0ac82f63a08f0639b8729237cc4623748eb347913e0a348df28b82de40e47ab1a29d2a4649e8e45b47472158e1a38741bf0cc81be7b8472b476883a47745f347986b245b45df27489ce24d45db2539dd1116cb5a2ae8b7a73f87f5084c21228d442f27290010c5cca60c543cb2e68a5e2e7432b27d8da10c8df9633043177538cc1) (ReplayFast.packedGroup 6 0x9d95166ad8f8a2ff80b5085c21627b892246d8a623c390fd0ebc12a043864603e90320e891fe41f8a0279d8da610f9d7645143a341f8a2a373849e32690be1a3835a283951247a412b03e86460a6895204a83ae1018a2a373849e74a8c9a1a3835a28383a23248daa73c8e823bf8c1245a8f4e47243a3373895242b83a23af8c11101c3ae27d8cfe475885e1b443af0cd89524088c123bf9cf23fa8dce0569d2a3fc8ffe3b190110e8c02a012804200d8dce74a90ba3d39099095cdce16c42472d48bd904ac12a27c906904ac29a03e812a3eb8fee21b9d423bf9cf218883a2411412b00a804a010803604a8c3630c824504ac12a4138cfe056908904acfee1c5812a419828241282560e8cdce0eb42b72179069095c02a012804200d897a4118cfe63682474229d2a416412b2198cfe4228dce0569046370904d03ec29a04a824609583ae3789066254802a012804200d862e4168c36373802a012804200d905a1918a8a41180fa0ad817a067904e2ef86da15a863611842b70ae87562858cb61ce8daa0ad87cd095c24604a829a09583a227d8952378862e33f90c646f91867a388667ad43a318b812a0b18a6228b829a03582460958de25ec80362a2846600a8a7a18d83262d4842a34c8cfe435425718b8dce0f48de21918a9a01285ae09583a233490950e8c9f62549e8e3949cf24478efe2198a35095c336254802a012804200d909a4599116219868675883a245e825a25c8405091c12a043829a18b824626890bd091c62e0b18a6243f8dce45f869230d8de246d91fe3258f0e473412b043812a09191cd04ac2460a6825604a852a1a3849e14a8d4a33f862e461452b21b895241a89f628d8efe68890ad0ebccfe42242cf33f91d504ac2560ef812a0b383be191829a2a580422a2803602d86ce1b5819211984e20748bd268d9a3a14a9a4d0b3c3be0b1804200d87a60ec42570918fd504ac04200d8129091c10e0a682ce26182460d082562548cfe66b8c123f88efe3cc89c5095d07e3f68a0233e868645142470b3898609182563ec42470b38986043824609590bd091c3ae0b3898600a804205d829a1fa80d62858a9a22e804a1c6803625489f23048efe3c0843e187904628b8652048832e5458246427412304886de0ea46533258dce422461f1918336058928e62e98b61968e56679865216b861e67b43af0a6810e0ef904642f89523048f020919cc642e9d8a42542cf043829a010803622a82ce0ef897a07383ae4118fb242a90be058873e09190b90ebc02a01081761fa87160eb8862063996e6719a9a3bf880a05890662b1907d0ebc7ea3f68fd22548cfe3048fe23bf9cf20c09e8e2088fc62e28c550b3c10e22a829a1c5804200d82ce0eb837a07387ee3f68fd221799150ebc2ce231810e22a878e0eb904642a81623ac43af01080360b183ae1e9c83207443af10b83a504ac6de04a81d20eb478f3ec8fda33f8dce3f842cf04388aa0a6878e1e9829a01080360de81ce1fb8fae3f689f6254885e33f8a363f88efe0b389c773c9e8e3f147ef2189ecd1e9c29a04388aa091878f00a804205d91ea41d8a722179949091c10e0a6871625c8a0e239825a0958fb22188245095c0d628b82c6373862e5ec424725e904642f81623c4410f166810d048cdb2271410f44c81220a68a1623a82463fb8ff2408901e3ea833628082aa0f387ea4109e16325902e22b8726043424723a802a0108176048829a09187660f390463ec90aa095992a42e476700a80360468716012804278582921d990664278fae1c980e264e47671d98a722b091b11d9c71609d9aba67387260588fd1091d06a42b91aa3f583ce038886a785878e472412328886460a6837a04883de23a992a35b8c8e32687a609187ee41d8a7246c80e2033424741a91d63d191c9090c7ee29c980e46c4123090802a0129e160a49e860de86460a68716010803604881ce0469fa63eb8faa3f58fd21d9872609d9ab9048c2427a19e1600a8036229824604e8121090c02a7859e860de804205d88a6035802a0108a8a29e803604e870a2d481222f8824215881dd1e9c7a64084cef33f90bd296c19242344071c5840523ac71600a871a00d8976016889a23a49ef25a82171c5802a0128a0e08549c70b197b10b3c8ba1c689720b349a345f8e5245148eb04587d115ec96239a452725f83d610744c330c8f0d043deda444405b1c5871a25d889a01640d715e8c3e28a852618f80d60a68dea7ac868e2e284c240c9d2a379917e42f97a60ac8342260810e46d457b0a680d618f852615e84c240c914641f9f82195c63245f44c30a6852621b863e1c58796195900e40b89ee3fb833609f868613046570a685260358a1e21b87161e586567508f0210f88ea415833609d9d7244848eb21b802a012804200d8da236288ea0ac863241648eb7849d41195c02a012804200d909e368913515ed04247f886e15e9089188c342188457b27d86d1149c63e035829a1498a1e15e9042)) (q (ReplayFast.packedGroup 6 0x3e876a03480d6466836a03e40d303e829a1c5802a2a5804a2a280d20858a2e09689f221782820d58c461bc91be25383a22f4812a2c388de1b8898a25b915e0a382264108d3a3629b0d04ac9f221786f231191be25383a22a2803646184660eb83ba28d904204a90890ebc6f227c885e31191be25383a24438a363bf8302414817a14e43a33199ae241091864229d4204ac12a3434357035829a469835631191890d5c85e0d58b8a7ac42830a680fa034821609680d60a08a161c58c460f18796462919625381ba2e38cd643a92fe16e428303487d6085425b035918e09686f2475425b035918e0d3829a2a58a8a33387a22f490f22e3834e0f186c21e88b0e6de90f21ab9169085c0d203e829a00a804a0108036311821642b90aa2538c123c18e82385863e3fc90964d39045085c29a03580fa0348c4638783a23118282253825a4638c123c18e8218f901a4188216446425b25383ae3048efe3c183023a0905205e819e101825a18f8ffd101c406096c6be15a8a8a00d8259101d04e08590dd0ebc94e0eb428346a89f20a043a33118e1e0a68b8a0e890ae0d590a90e8cc460e891aa2538e1e0ebca3218f8a1e41a90224488a363c18e8208543a32e28c46387829a27c83560a0c63e407911e7508f063a0821641941bb2538ec20c08819034c0fa0e8803601081ce0a08a32035829a1c5871a0eb88aa2608b461f680d2101818e06e90a600a804205d92d1101c86e10190ae28e89f224f904628d816210acf16358820d101c7161e5886e1018b9a03391c9101c83a3bf8f3e23e43af21b8dd60eb818e6928a320f5c63e0f843af1c5802a01090ae28e90aa1c9817668990450e8c0fa0da80d61c58796465918e0a0863e406911a09e8e9a418438b26087d90a0c0d63f382820dac34e1b08a9a0128ca619e863216942833f5829a21787160a09cf23bf883a1e58a450a0c0d63f3868a3f88fb218c8fc67b98fad096c63232242430678b8e1ad882e0e241bb0638a5904ac27245740fb03e80d646881ba0908c66430812a096829a06e824247480d646886ee47e920225387562858c123bf8f0673c862e46082ba30e890671b425b06e852603e424306e91d203e80d6468829a09691fa288897e37891ba216824243082c677685d25ec424303e83d60a680d64689106090804200d837a07788a6692425b42180d646881ba44e90c20cc829a03591a203e91d206e910644e90c21d182421fa83d218b91062a2803646084663b19e560a0424305e819e3d790c106ec29a47487ea03e80d64688a8a00d903e06e91fa21790863d88efe73c8302090825a441836a4308b0e46084660a0817a1b085e50a0c7161f391ba22882826cd8432434436b0ab83327ca425b474885e4218f623c18e8233190c245582172558215090d03e474829a03e81ba47e885e4218f623c18e822558a962a68a8a29e83c6430898e085c27276641bb42191d206e885a08541bb09588a606e821777291b906ed03e1c5802a01291f20a48276734410f05d876503ec10e00d804203e81ce03591a206ac3ce4bd40fb0a680d64688fde04381ba03e903e42181aa43082ae0cc837e36b8eaa3f788ea474980e46e41bb05e818e43081ab0d38891043c10e43080d6468804200d81aa1ba81d106ac0d6468810e43086e24608fde03e903e47e829a21b90863d889f63c19dfa3a090d24d38015043cfde03e903e47e829a21b818e0ab90860cc9e263d840fb03591a20a680fa04390c23f791fa21b818e42183320468b8a06a91fa0468b8a292920220a91d106ac90224382ba06a91820e186e63369201046c9f60cc886e063882e23e9761043c29a03e90c200d804207383da4218fde00a80420eb91d103ec0d644e91a1035c0fa035829a06e821640f810e4808c9679d8dae73c8eaa3bf811a47e8a422829dca73b8242474411b2558c12474410f085903e191810e04691d247e89ea0e8421716691fa08584064609d2a48090861a98c96085834209691f222b883a3bf9a92474425b27d87162a58a9a2a28a7a283897226388e61a1825a0da838210f89027a6440716691fa0d086462a58a9a2a28a7a1a582ba7a385e236991f27378a0e421811a2639dc648041bb03e80d60a690c23739202101859a421862e460869a10a81ba2e38a56455442b10b83a9101c0fa035829a40f840646086ce10a8d92118d00236c442b42183ce0f191fa3f789f621b8da2455440703580fa4218dce4809f8245543af05d88d10e8c9562178c123708efe4419cf21be9e8e46042570f79e15085c86e2198fde04acde246e411b28a8255043ca0a28887a903ec10e04a91ce04a810e0858fda41f833603e9032191829a285802a01087ea2808162218817604683a227b91fe47a8c9622b9f5a49b411b3f6903200a803604688aa46d80e2642421703e810e04a9032191829a47383a247f83ae42f82161a686a245f86f643f42170f1864640c83a247f8c3232587ea41f8336285802a01282160a491ea) (ReplayFast.packedGroup 6 0x202c5126ed434b5b08cfe5b141df1c286ca1b387ee32e862a0d28102213801a05c9fa207747ef1c286ba1b2865e10b8cba13b86323de87860548ca21f7c8b63f947db1d095a11f4c89621147cf09c80d51eac69e58d47a75bc94e209d93cd1e5d76e5dd8cfe5dc47671d997891e3d47615794491e2c6a6397476b33f94051d9ccfe5e147577f28b510cec01e0ce47472ca85591d0d59e33f95991cfccfe53f473b33f95551cdc72621c914d1ccccfe4c846f70ab895608546f30ae827e06f46ef33f96dd1b9cc3a36a8e2a35a437f2768ce221441ef27d833235d8d7a3a09cf210f8f060df836607b8a350a3c28e7b946d321088462e2817a64d8cdd198c27635f9971196c65a16689664888f7e09593d657592aa62b889a5c7995e5c5465b09ba015194cdde194465709f8e99194c98230f9df5188cab60198731187d82a550977250a832a5fa414f05381d1186caae1239c65183ccba3308c6e31e8e7917dc1f21418122744857517cd15a7f4893e2529479179d8220d89899175c01a79745d309c9325172c69210c866116ece42366928d16cc01e79140371c6805a0b380362ee885116bc62a4d745331a5853219d42b70cd8a020ad8d8e75d45a70ad8d8d157c3364d1453b569827251e453314c8e4114ac52215d45272d68b81142c50e15c44c707a87e111dceee2e4445312a9aa1110c63230a441f2ab8476105caea2c944071458ae50fbccfe55743c322f88b62b28c7e30a409f02781f203b41cb743877a383403700d804207243bb2509ccd04ac07204a9c4d0a6cc4e11040cb0ee83c2441829a43f8dce03243bb0f091060a690fe01683ba225871e1c6804200d81ca2148bba03243db1c2862e0f843c30a690fe0ee88561c5879643d805a22190ee43c8726453863e0fb43bb0f083ba0a690fe1c590f20f691061e58dd643d90ee1c99b7e45383d20fbcffe09d904d0f6c29a43f831203243c30c4910e0a690fe43c887243b8dd633f91050eecfba0c4910e0a690fe1c5802a010904e33f91061e58dd643c817643d90ee21e9ead0a6c3ba282805a2239cee0f382990eed2fa01643af24c85c90e8c9626d8438327c932d020c966020436b2ad85d50a1c2220a1435b2528d550d5c4b2114432f128860d0a6c71e0a6410301f81010c4ce0601642cf3848059057c70e05742b72858f650a6da32016429328197f90a3c4124a3421727d8d29073c2ba0e041a7503827654a41875f28cfe5f0414312a884d04fc55e17d412b2ae9c65048c50604f83ed046caba1fd410f2ad8b7e1cd40fb154891d035c68616286960d082ba10588f626588fd034c94622b8a161d58889016c05a03e80d20a680d6043907e29f811a42282b6090410f035805a32980d20a68a962a2810e29f812247391fe330842e32e8a0e7298c0247a8bd243f8bde2e388a21f791b5048c05a0a680d203e8a7e048885e0b3412327d895229f833228d8efe046819e090840e26a91d62429a91046ca7e329842e72980c9043c0fa0cc805a034829a00a804229f8176043895227d828e28d8efe04699ae69191d61ad92d243c411b0a38a7e3f882424b48fb9043c02a010805a05d8a7e00d80fa0de81ce035829a2a58a8a4738fda47f818e05892d22f490fe2e399c9035c05a0348a0a317859a2dd40cb33f910d016c0fa03480d60a6805a46680ca3f39062063886e046840e2e282ba4588c5633f91a5032c0d6016919a03e80d20a6810e0f4906240682ae032918a219812210340cb0ab88a2032885e46340cb27d87161c68f4a0329252465410f035805a466829a463885e03480d6016919a25480fa0de829a2a580422a2803633f810e46981de43a84e21279d2a326819e2669a3a339846668f850a186412306790ea043ccfe05691a5016d13201680fa035829a166918a3f3995e40640fb03580fa04a8122050919a0f38a0a061802a40680422c8810e4634143034812a04881a640c80fa00a804a050829241f91ea09d82161d0917d085c14247a91ce41f8c5e00a8a9a0108a7a2c383c64518c2a3f68176302816267741a708580f9048c0fa44e80fa04a80d646680d228b897e0f08c5e04889ca069412b04a80f90a3c86e2178fd5050ca0e17c412b0348cfe035812a37391a504ac0d233f913a373908a41087d617c91d63f88a0e13191f503ec0d203e80d64298cee29f90c503ec0d642980d2317871603e937666d8d1e0c48a4103ec1420cb90461078b2242b896625f8fb203e90ba1e28ff103ec716300900a42e8c0a425405b25d871600a871a00d9e86016889a1f483de0f68115034c0d603e812a034828e42990ae411864a1668a0a0509c9a28e83de3fc832e300878a3ec428f0348a0a79e80fa0348a2204a80d60a690620cc859a4068a4246589fe28292de0d68fce32382f24634143288871e22e8a0a050425b0cc8385034c0d203e80d6466825a1a291fd0a0c6b230e8b167b9425b034812a03e8b9e18f90be41f903254490be1ac8655085ca0a17c412b))) (q (q (ReplayFast.packedGroup 6 0x32e8ada0fd84f205c816e10b80d21c282ce213813a05082260f18bda16381de1d687010f1c2222f943bb0288aea350435b0fb9559090ddce2f68b062c085dd077c71e07742372a18b2a30a41db04e94d106ed88633f988906cd61657e836258c41a704e8c7e2d4404b0ff80d232e8c0208d8ca61f5934229f9e7a13784ce27089ea28381da090804a06c81a6808966a59290ba33f96661d18be62f68e962258b8a59081ba59641a72558cba3009d5a0698cfe7b986b236a86f63a088564718be65f18e8e1d141a70cc89565d486aa62a8ec6069885636a8b563a58ed665998a106cccba30081b26099d5a58841b332e8c0206c961658482761bf873633f88565838b5658741b332e8c027569fb245e86f633f885660887462f9404b32e824230080d2012954654e905e33f95421d1950a2f988565b2404b32e8242300804a56894b26509529012c0d245c8cba300865e01294a6794948d012ccba33f80d245c835a2f78be60918bd206c83ba1c6804a42182e618343bb30087461a78b42549435b1ac8cfe30e895628488562258a360168efe73c8b6671b99fa26989b23b38cde2e2881e2f6874656442430d693624e28fee4d68cfe4e187462f9885622582424de435b034835a4f4942e40493920ee8be61d18cfe50a43bb2158896090941d0d6c35a51d93de4e8902e33f94721d18be6215889609094690d6cc0224f835a4fa93ae1aa82ba35c940d0d6cc020d6939e4e3827e1bf873633f88564e68b564ea435b30e893e22b8a123008cfe0ae9ee60cc86b235c8da636a85e27318e7621588ce2f9878250282572d193f5076cc020348256076942651b93824e9945e4f886ae7b982ba3698daa7318e2a0ee94522288b563a585f251e8b4e35c89ae5a741db30081da598961a80894a9076cc02076953e5668b4254841db0ab83c63698daa7318ed638a835a5d2981e620836663c8c3a5b683de228889661c988e25781d90f7cbe63a28b1a46b98990f1c33271b977a7b8425760b975a59c989e51f95aa0cc86aa454835908fc9fa0ee423708f842e32e865e08d83c61e88152095813a22d8a0e2798ca20cfcf7a6c884e60408239095c0d2110423f18e833d08dc3fe0b382561a3870a0f78cba034844a190843a0898c2611384e604084aa08f8bda215858e22c95de08d84d250b95460ca97ed134e00e1968e52578444f2838cc23288cba30982260ff84f61d482321638bdd0b3ccba03482ce377826e1124257034825604e8443190833f32e83fe31f8c163078bda2db858e0ad8f7a0c5c01e21342b70ff858e230425732e8c020ff80d2283825630882263098cc210e85a232382d62c68be62f68e9621588962e2858e230870200785b23d0893a0ad844e110861e0cf81ba0c5433f586942660b98125c29faa29942b70cf87ee134858a0ad853a6bb44d355596360a098610adce52593965e0ad94a90cfc33e13494464ea85324e144d37f98e52134433f0ac878e0cf83ee085837733f963d0cfc2b2394833e16942d70dd87d215a89560ac878e0b587a91e3c9561e3955a63996391e3c2b2255833e1e3456b15a94467f693867df948115ac95233f856a51247d31f487ef51e87ee51047d30ac87d261795a67df98a51f4c2b225882d655587d258d43770dd961a509953e60a8962639437720689562088cfe0dd482355198e6588481b7f794291fbce524e947d30ac9ee223d8daa09c8ed646b97cd1ead1ae3d68cfe73c955e809963d1e3d5ae0d88bee52b456b7ba8f5a33f9cf27a393ad113d53658498021bd9419110d5325fd94161bd960d0c5d8126068cfe60542d759b9ee9091cbde2bc8be5089ca0e3278c1a32f41df1c687d201640d318a81de1c182d618c8a0e0348cba3308c263068ca632884ee0ff87521638bde08988a215a844e09142d703481de13d84ee05b82d632e994e08c9f8e2f788c20c58596110418706197c51daccfe51c469f33f959d171d66a33f9665169ccfe52c42d718c86ca13d84ee05b817232e994e08c83fe13599b67e3829a2f782d630a85462fd8625163cbc20168ba90d9d74a1ad989d0a9e0260cc8da610f926e0d982725f042371ea869e57686a259c41a761e966a62288721bd40d307780d2653817211440d3077823632e8ada30083f60f79d2a13c862a213801e008802a1fb885608988a2225881a0c588222f68b8a23085466a786ca3278c4e3058c1a330862617c89ea0a981a603485a679493861639445169d89261d989a06e9885034c5f20349e527fe85c6325874233f833675d9882169988d171d89e0ca95a1034c5c630c876a50f943250e80d250d476b33f946e1639381171c78e4e241a717181a61da940d171d7ba5ea97ce06e9795069c1862949db617181a5208c31613c8bd61c186322d48a822bf856a13843171ae8315206dc9279e86322839c9d1fbcbe62f7823e2bc8b6e1ae98f60c5423708d872a2f9423f08f80fa2f74793276879277341df07787ee18a8cba040884e05c8239) (ReplayFast.packedGroup 6 0x359dca05b81b20769632613983624a8876038985a0019722062820a3a840072238a267d2835600141db06c80d607690b642e965a08ec88e29390361e441db06c804a29c80d67728d0a076914a22383de61b41db03581b234282ae7728a0a076986e61e98762238c32289891a0f989da33041db035804a06c8d0a0ab8a7202c81627728876038823a4c580d628c989634197522238f9e3b881d908ed952062820b36b8d5e08341db13e8bc200183ca4ae9a2906cc04a0359dca02c81b2033963106cc0b20128a72035816e06c8a0204e95be57e868617441cb0f386d60718cad033ca72033813a18041b32828a020bc8c8e33041731a198d505bc3320cd9631035c0b2035959a4df89560b3804a29c828a3c18e8218c813a54e8eba53440d7035864602c817251b8a7e329804a05b827a29c816206c834e1b0867a19f813a4f0863250881ca1ba93de1ab856e68041b305c946e0358a7e09e804a29c864605b80b24e886325008882508417303580b229f804a29c8162076887a0a28f063c58e82358817206c813a08282724d382a25ab420b5da83825a641b329c86e218a817a08380de5b886321bb417302c804a29c81da0a28f063a08efe73c887a25580d629f83e2359820a06c81727ec86f5082c0d61ae8709076c04a29c80b205880d63298a7e62781da0d386c219e867e082981e07282965f0827267586ae08e420b1b8862a05e97c25b6827203782ee3608d5e082856e08ec6ea5d241db0358a7e0128a7202c816228096620f88d660d982a5072c14a0dc41b359a982664f9751035c0b203581b2566937e0128a7218c953a0e081d906cc0d602c832606c943e0128a720a28f063a0977e4d386325f841b30c980d602c833606c81ca373804a29c8632508940208e868616e41cb02c93a207294763258632508853250041cb4e89eb274a815a2e294224f79e8e36b8eaa1f98bba51a41b30c980d602c81b237386320128a7221e828a090832a3bf83825f28b665a68c961a68c3a2d29f6d06cc32625580d602c863206c81ca1a383c61a5849e6094327035946e61484420f5946d035c0b217c82ce03598526158cfe616804a74a8dce0568a725f8963263197210b3c5f202c959a1d095a274a8dce056804a54e94a653e98c629c40d717c80b20f480d60b38dce127868e072832650841cb06c82ae085887a07240d70f4946e60797c209c9f82035989e37396610f4c33617c80b20f49d2a09e818601282727d98a710f4c33602c8a0251b804a29c97c21a185d20f443ef39497c10f5d6620fb83d5110c632373981e6279f825f043ef74a981e1f397c10f9c34232586a61b443df25780e20ab995e613944e62543d762797c27e0863260743d304e96d90f1c69a1a996150eac63e567437b00784e10cfc5c60cf9e8e3a7433f6089e8e599432750094723738e524e842cf28c827a06185e60d88e9d09ec76a51d42430cd89f6508976a1a185d204e96ad08ed476771940107bc63e33f9855070c63e6158cfe373985906ec852016417358591c657e416f51d8a7e50f40b305c816e62081ba08e817205b988206e957a07080b261081726229f825e840b305c816e62081ba5e880b205c988a55e81ee59286c244e8b0e51682965ff82726ad86ae359973107bd57a0118a725e8823a05b988225582ae09c81ee76640b302c817205b988218c81b902cc172622816e62097fe30e80b25cc86ae55e8242592834e1b083aa51682b2329867a16197a27cd934d090c04605b988205c988a33f98860de83d502cc4ce1af80b219c8ca632f835272a417305c8a7e610423b18f945905cdd2a5ff816e6208172516957a0d897a105cc172072c04629c417305c8dce592815a5cc818a74a97fe23697a105cc63e621416f05c964a0118a72772986a166945a072816e622859a5168172592804629c9dca61a957a0ab888e289891a656833278a8ea205e83e65cc41cb657987d070c6325ff41735e88a0a16683ce11897fe06a9842516816e6229f8255e416f373964a29f9842450988674a97fe39497a1030c0c2072884e23c41430229aa103dc55a32e40d358082ba54997965f396022538215011c04a18f862e0f4870a32e80462f98bda225805a034814226e89be283878605b817203d823a1588bd21b19b2213c41733398bf2316416f32e804a0f4863e0508a0e1e1870a18b80462f9889601680d22f686365ef84ee153833e29f8bd1050c04a0f4870a18b863e0118be6225805a0348bda32e86363308e0227489ce3278ca22f48c5a15880f608e97be0118bda01283d21c28be62258cc2328862e18f805a0348e022f4854e13b40f70c980f5034cbda32e8a6e2a18a8e2ed8bae30a8a0e25c9e7a33087020b18241011ccba012863e18d80467e39dee2d482362be8a0e25c825233085de0c18f4207088e5011c04a18f8046012c04a13c84ee32e817205b80d2050994d077d5b609e891274e416f01284f205c8cba13b9e7a283813a21340d301284ee)) (q (ReplayFast.packedGroup 6 0x2f781760068bce18597661ec925e0399571102c4ee13d814a121840a2f7448704a85026eb848666545032f7850213d8bda0b885326ea99466e79a522d68ab607c8522155453313d8bda04a83ee11a84ee05284860cb9982336853205d823264c45332bf801a0218bce11799221be860a65e85be54a450304a83ee11a84ee1818bd90fbd50e121846e655422b08a9b4504acbde0fb84ee13d814a04a9996102c07608b817504ac3ee13d812a08c822e64c412b0fb84ee13d814a05d805201d808e651999204a8b5a2ae8409134c5161489a550cbc53e0cb44636f684626f543ef0fb8bd9132c77e1e7809270443ef13d83ee2f744c31ff9c11113c20607c9a810fbc3ee11344773368475103cb5a10343ef02882e213b811a6e39c22017812a36e85022a489de69a853670384d26d1411b12f84c20469a8e6eb851214e805e1328129046c406374850236f8df204683ee69444bf7179baa101805e12f8129130c4c26e79bae2ad8b5a74c8405130c4ee017812a36e8dbe1408df6101850a71084d26da444f130852a113845b6ee9b866f99bea695811a13283ed113c2e213b844e13e853e1169b8e6ea9b9e6eb8b5a2ad8d11116c4fa017853204a8dbe37d845a14ec1f215d445b707845a708453369f9a6a6a39a7a118c0721329d15113c44e6e39bae694852252d444f13b805e14e8aa61fd84623728ab2113853114ecafe117801a052853a0728b5114ec8a205d45337079d5e708452b13b86066ee9b866f99bea0468dbe37d9d166f59b2e134c54a088814a0e6866d130c4a26e19be61169be9118da8e1169a89113c1f272d44472b6858d110c7ba74340031118002719440f10198fe0d543ef07c85290f9d4f255d819e52743df49294ca03995610f5c80607f92490f4c8ca180416b2ee81690f2cb726c843c7483819e48743b348c935e533995e531418f062818e53d43af561872655c43ab133814d0e0c13a0dfc04a32e43730f387090dbdfaa636436b65a81e70799a69057c44663f8b91020c79e057407b01e80810a4c9662818f5605d85b20a4436727c8e590d5caee2b540d732980d508dca6e08d433f24983ad07bc71a07b432b01786190c9c80e18842f301883690b8c08e3e942d37ac8ba22eb9ade01685590b3c94a36740ab2ab80a9093c86a09342ab643874e07c82d10a9ca0625984f613b814a28f41af25681ad07bca7a2a681ed06ec71a1c781b90a8c5462f4428f058990500cc03271f427b3088a0e72642432859ec508ec9ca3e0420b3008c7e6338be507bc58e1c79f4e01641cb31f8cb905bc8c605b41c32f28d5906dc65659441ab1959845061cb4e3a5416f09f87a505ac37e33a411f01d811e05d40d710b868102cc316230404b05a84ed00dc71e00d400f1ec800d001c00618f804a00180b2529859a37387d902cc00618f804a02c8a7e5688006166874102cc04a00195520ea804a001859a566804629c80b227c895233f8e5a082404b001863e05b80d6001804a44e8a7e17140d7001863e03580b205b804629c887a0128a7e28c818606d98a260989520ae98c608597361a381a906dccfe220982106ac87a0cc98a260989520ae99ae103989605e8bc2133856505bc006012913a02c859a0118a7e5988a7262783325f080d660782ba0a39ee61ac8c3a3ce81bd033c5ee13b404b001804a033859a0709851033c00618f80b20118a72033887a001804a18b8162373859a0cd8a0206186860db843e3c08a3624089526289f7e60840cf001804a18b80b2373859a627981e1a68c9628683360ef82c6280813a5b697c21a19f7e162867624285ca39189b602d974a1fa80ce0ec40d718b8005012c0b2001816e166804a58c985203581ee61640d70118a7221e8a0274a849e05697e21a397220ae8776062840e57498566b7984d012c16e035800601280b20118a72001859a598887a280895228d8f0210f928e1a195f9035c0b200180d606a862e166863e0118a7205b833e369843e4a3868606141ab18b859a0118a7205b981e627828e1a197c1035c0060118a7205b80b274a849e05680d61a3863e280887a1dd81aa0ae95d2085895225391ee47c989209a987506ad8225c1895239640d774a8006166981e18f83ee62640cf071988d012c63e5994007035800606a80ce03580060f39e8655982aa56880b25548c9601294fa1a8864a4be959e1309589012c0ce55480d600183ce7a195660aa95a24df80b21b581ca32b958a62c813a05e81b61fa94d229c82e23a98e8638a9d82567863254e8c525478c3a35a400703380d60019342554400703394a60128a7202c80d6772956621d937e038907241d800653e99520628dae3aa8d5e603820e56281562238a4e13d8f2e1e4400703394a60128a7202c80d6772956621d937e038995e0019589082d4fa05695a1033c0d64d080cd076c01a4a441b30f38831033c0ce03583ce192883220940cf03580b2772804a06c902a40b93a2033823a51a41b302c804a29c8162) (ReplayFast.packedGroup 6 0x69a9c1213483e605a84aa2f98182125819d060c4e606084965a141832ee805a75286de109821d01bc12e0329c1e02e85be0118bfa01b99fe13c8b6e0608be60638bd22b89c1a2aa846a22a877e2c98f1e398832670487be1ed996a03f81e5063c0ba2db8cba2b680ca707874a2ec888615a9d0e2839c12001880e0eb958233f957d060c0ba01180ca7078bd612b9c160f5996901bc046032874a02e808a139806e05d9bf200b814669a968614b818e0648b0a1199c0e1b394a101bc08a1618cba2b69c1e2ec8ba67738aa2065806e2fd9c0104bc0ba13b812e04e8cba30985c504bc5a602e406f0fc8ade7048ab61c3808a13981766fc812e051833a7209a6a6b68f36060806e0928d1501cdc1e13d9b8e5e38aba70480723728ab23ba8b862de87fe2979c162f59c1a2c9877e1e788aa08b9969067c4e60889685032c0ca0678cba3088c1e2828cc23278ca602e848a04e837e213801e0ad419f0328a0a3308c9e0678cba02e8be677288a6223837a166842211181b215983b1108c0ca772837a02e8cba2828cc23278ca615d9d0e1de8d1e7ef437b032819e2f9888e2299dca2828cc23278c9a32e80ba07a8ada166837a13c829230a437b1668a0a3308c9e32e8ada7728ca60ad842216c8cca30a41eb13b84f60a8814a3d484b5066c7860de40cb07a837e0118cba0668c2207a874a30780ba305858e00180ca0678be62158c021728b0a2ec863e22a814e11b94d652e96ca4d741eb18e819b32e80ba07a8ba22ef819a29f857607dc84e0de8049066c19a07ac19e32e80ba0118bfa07d838216e804a151855211b84e607a438332e874a0e0845107dc0462fe85be07d856e16e41f732e81f60e0cc2604e41f716f804602e81f613b84f20e08b0a15545d34e280e255c438301184f213b808a161874a7738cc22838381161c04205d41f70118bfa02e85a61cb8cba79e810207d456b3309e7a7738042138419f011874a0679f8e02e858e3278cc22828cba3058bbe2fe858616e856a159458702e819e7e38586171c3fe114c58e08981390c4caf20509aa213c802a172419f011819d07dc0fa1398501067c0ba2bc8bd61148ba23738a7e74a8bba0c4857607583f603d872a07d925a48d924e48e922e490923e06788d9114df8e02e8af232e845217180ca01285cb0ff8b6e03d40cb4128fae15b80c9171cb527728bfa16e856e16fd5021cf950516ed4da2cd94dd114df8e02e8af22d285860ff85ba3eb84522fe45bb2f585a612b84e604d45a70428575161c4aa13b457713b8b6e3de43b30ec948515acbd6050872a04d456713b84f6151814a158cf520fb455702284e605d8146141447774a864104dc47604d448b13b84f605282b511bc48a11b847e6e9448b6e1848a6f844470fd844514cc5f66ed414f26085320268097260809601f853103fcb6e154814e1528bd20b680fe28b8b021db8add14ec53a712454b1549d4914eda7e1f89bd905fca2e05f453321388e1148c05a0fd8c2e145c1d679680f907ac52207a8515148da1211f99f5145da8611f9a55141c50669784fe6954507141880911dc20607e9a0d113c6ba19041f7113998a07d991108ac22a69042a32db8b0a0a84443040996905ac80e67f410f2038806704844270540bb02e816a11d9c1e7088b5a2f78bda2d284427048ad231f912e0509c266b6810e67f44d3522818e48d44772f68bde05a9c1e02e84761109c1205099fe20384d255f88a622683de1ca9969134d58233f95863dd826e32e8c4a7ef447702e84aa2f64453282875d057caee057416b05a8bd903bc05603b416b05a80ba103c10232e416b01181690f4c4d26fa85126a3416b02e852274d852205a877e11484f214e84060f481ca02e8ad20fd8bde22688862fe805a08743d30cb83d1101c50207e86066869a1667a99f62d685161018aee1c18dda11d9a0505ac1ca05a43d3103923105ac0ba2b4852244b9d0e11484f20fd8b5277b8bde2a18a8a2be8afe0f4816a14c88a905ac88e05a853e1039906664998620385274cc933633f9339103c47a67d9be66f6880e49243d3743835620588aa2888d1e7ef83d264199926659986648999a2d6810f2038066232810d0d5c40e641999266599866558b5a2ad83563bc852514fd29a4a78cfe4a5453b641999266599860c98b5a2038ab62df4533347864d0f4c1fa62f9a0a67a99d2687830a0f4416b0878cea05a8cb215283c9148c4aa02e42036419992203998504dd9060808135103c1fa6869a1610399f5140c49264181ea644449307c81fa66f44532f680ba0228451121c84e32e440b124847a6f8431f0819b6508ac1f264c41236589992048991104adbf66639c5617d9a8502ec12a11a840a121822a02e9bba1c49c1a2f787c60c7812508ac486102822a13d40bb12180ba13d8076102812a11a81160c7c31e6d14487102996a10284f61219b4608c8bdd121c40a70884ee6e3812a11c9bba1239c1a0cb9c0e336846a63b8afe0cf98ea13d814a)))) (q (q (q (ReplayFast.packedGroup 6 0x14808101cc502063405f664998e2aa8415014c002017805208b84b22f94053000805e1298051019c4b2000405f000846a0198be612d84e601781e206182227438072018857e04a8dfa37c9d2e7428592048405f139808a05d8146017406700084aa011874a13b814a04e8176283802a068405b016853a160806637e8df634f8d5202380ba1e79c560599a85023d98e1319911016da1268599060169a09020c00201fc4aa13d405f022805e01c807e026812901fdc1e02a8aea706405f65a996213f857237c9d0a0998121000c04600080ee0174073141968501bc07e213405f13d80533e884ed000c05e01480022f9837e011806e1219d3600a85ca2ec809622a406f0118cba3088be613d814a05d978e00a85ca2ec8b060244063707996a7069c12016caaa1e780620ee40030118cba017805201c8002655805a2b68102213405b6ee84f613b80862db81f2695821a1549b2207683a9000c05e32e8052000808e0008072014805e01b8cba14f884e006808a0df850203e821a0ea40030178052000a03629f8575000c4ee016807201784f6055805201b8be614f808200081f20289e7a283800617080a609f96e63a696d1028c4ee15d80fa13e9a86026dd22164400366499466638aba2ba8706725857237e9cfa74b8001020c22a1c2854a1b080f901bc05a32e9c1e65a9c1a2aa806e020808f80d8a7e02c837d020c77a6b680a20fa853e213809a02285c270499fe098808101bccba13d9b8e0ca8dca3ba84ca107405f2f680530149bba65580720178bd66f78206021831201c80526559bba0178bd66f7820601b40876ee9be60459b8501bcaf21d29f8e2d480464a58fb614f826a1fe405f01c80526ee99562f7806e0218046017408701c80526558bde01b8046043406f13d852a116405f2f788562d1805a32e8c2230097be74d800622a88160d592966499281014c1ca011805e0148ad201c874a02184f201b8bd62db813614f8fb62ee8bbe66a821e49f85161c18512690406f0218052017807213c8cba213811e101853e12786de1b695e601b408705a805101bc4920f4853e1b6927d017c04665a805201c805e2f59c16121809a022806e67f81fe4a2405f0289c1e70881260609c0d014c04601c808613d805201780ca2f59c52023820670f853e1438bbe49f40cb2f782e212f405f04680ca2f5808e1c287ca14f805e0819ba1023c4ee2db8706153831e1d486c614f405f0178aba1fd9cb636f820637d850a70e405301c808613d84ee05299926518aba05d80527198dbe37d850a660870664c408765a80467079b8e2ae805e02884f6016811a02380867049ada0609c0e0499c222f59c160bc879a1468e723718d46106827203c41272d68cda14d815d046c0ce13d41170179175032cbde13d808e046407301180ca01c81161039955045c0726ee80ca10281ca043cad212181036ee9be61d2802a026808a6f699f607e880e6cb8706087852501cc0ca043812e01f814e11f810218f9d366a881260459c4a716898217580726be414f04b807e040863e7099d3604981167048982175819504bc12e11f847a6638ad23218c7e44b9d36666992201c998504bd96a1209c1a2b4814d043c10e10380c9043c0ca05a810e11f847a663811f2b499066648cba74d99860808ab62e18f36741832629d877e23182362d4410f05a996a67f84827068ad244b9ada707805a74d810e7048ab62e18f36741832629d80e609f92d503bc07e12140cb13d84ee05280ca1589bb9032c4f613b814a3d483ee04b9b8d02ec0a203b406f01b9c4e01b880268540930e288a901bd83e20187fe682405b01b8a0a3308c9e3268ca632e80ca707874a02e9dca06c8be6229888e01680922b684467439dce7048ae22c29bba047808a02a846a213411f70799fe13c880e03e819d02ac08a13981766fc81462d7861269a409370684ee13d9b8e15d81ea0a8855202484fa0479bba69a9c1265a879e02a41b302e80ca01b8a0a3308c9e707874a2f59f8e2da9c161c584c241a419f55d94f2492819269a40c325980c1065dada01cc8ee01c414f31f8c8644b9d3670988ee6b69c1201cc8ca001406f01b80ca707874a02e8cba01181960df8b6e01c83125ef884e74d99fe00a807e70480f665a880e05383dd01cc4f601c802a161419718e806d01cc1967068cba30884ee1728b0a2ec9bba1c48071065caf22d285ca0df41831c19b4504bc47265a406f03280ba01b812e0608bbe32e80462fe837e21397be154807e063c36a67f418304b806e02e81822e88cba29f81f5060c12e01b80ca02e85ba32e816a13c8b6e0608bd20a88af26ee9c1a1208441060c06e04b816a13c80ca67f9c1e0639c162018c0505ad7be32e412f01b80ca02e84ee13d9b8e052812e2ef854616e9bba01184723d4996904bc4ee13d814a0329b8e01b80ba15d8a7e16e804605d801a01d996a12384727068b3e6ee406f02e838204b80ca707874a02e806e2ee8046373826e0758ade) (ReplayFast.packedGroup 6 0x25405b0028059030c046015800603080ca039c27e033c20a32e40cb1a292ea4b5863e0cc800a28c92120f882760ab8d663e19ee21ad92a1030c046001800a498827e32e8c0218c92c24998eca34d934e18f9209016d27633f8a7e49e4057001893e015805a0308c9a5e680ce011849e4c792ce4bb868e03240cf00280c23269a6e00d979a0018056016893e30f9eca0118fca4aa92ee4c498aa21986524c340c301580c2001805601680464b380ce0c3863e48640cf18c8cf1030c046030405b002804649a4057001893e01680ce011805674a849e1a380e61579d2a05680464a892ca62a88562f792d62ee92d9039d2e64c1827e1a181cd015c0460cd800a02586860af9356015933e48980bb18b80b9033c05a001893e0028046498855e49d405b18f8059026c38e732823d016c0ce001809a5469eb237a8bba1a3804603986860c383c601640e70118fbe029c2d232e409b0338006011863233c80a60c38099029c0a648440cf18f800a0338c9a5e6804648292620d89265033c00a18c8046482926249e9f8249940cb0ae8c0a35c400b002913a0ef82c628b863e18d8832031ccba10b804a02883a5030c7324c740bb4c18cfe4c2407326792c500ccc42781400b373804600280720d386c2329867a1ba8cba79e851e283844a31f9c7e086803101cc00a01c895627d8a3202e80c20008cba1a18c0203182b24718e8234d9e523c18f720019d422838c2230988563308be60918b1a7ba91a24679dcd031ccba28c80021a197ee33f97ea308800619597dd030c0ba002807201189f628c800232e868630093224bb8cfe0ac931e7948c2200140bf2e286ae33740bb002843a011807200280a600580b332e8c02308804a00183fe09d86fe215887e2f78b560918b6e4478559029c9f63ef92ca02585fa32e80063009db1002c0721b380a6002834e329867a18c859632e9e7a3008a0e0018c2a5b29f8e7cc400b01c80a609c82de1b389560118a2e28c862a000842e32e86321a183b6300804a02883fe03e84d601f8bde2f688562c69f8e0f0829a1ec8f623c18ed63a082ee0bd891231a800a5b040a701c804628c801602986e218c817a170809603780aa0a2816221e842902ac1125ea40a71b380160b78072255804628b89f628c863217080960378cba10b8c0201283b60ff80fa2f78bda02884d62158b1a7e383c201f8f627bd829a3c1890e24487b23b58e8631a87ae5e540a30f281526c887de1e140974ba8cfe4b9407301c86ea025407337380961b0834e329840219f80a201c84de3308cba2838c02001827e19586fe51990222158cfe09180f6518407302880961b0940e4f38cfe502827a04e86324ed80724fb843215b86ae6ef40a302586c20d38ca619f8402011922a4848faa33f922609e84de32e800603d8c0209f98ce09140973738096028944a4058cfe17e9445025c0960118006028921a1959435028c09628c809f1a18001026d22a4cf9215025cdce0258006401940e33f85fa50240970119212373809324f93f240390065038cfe50280924ff8cba30093fa33d8f020259cc62f6823e09540972ec8ba603d409350389f632588ae0cd886e20e8efe09093f9023cf8e69840872f18caa2f6407727e8075020ca06030407f2a781ed01dcc0a077407302f84560b69e49019c8661768f0a750406338283a1017c59e3ab82fd016c3322e584120964057496935649d878a4c7405356b955a1a994ad003c2c254c400b00280de0399455002d32a03a9225000c046000800e12580020028b0a04f805213c854617f845e00b80c623086ba79283d9014c16a003c0020028b0a13d84ee151800e18a8059003c546015400b0008bda2f78afe014849a2b4800e00288a22d48632173400f1268606017400b0008bda2f780522b4849a2bf83fa06e80620c6832e1c2800a2d49cba1f08cba0c88a0e19789be7ef833e2fc800d018cbda0148002126805f05084f1014cbde2f6800213d84ee01482320cb8709014cbda00084a22f6800213d80522f6800213b860606e805e2f7400b0fe863231d863e321800a2f383e200680c60ed89d605f405f2bf83fa32e9f8e0c88a0e19784d62a889be069833e2fc87b1016c1da11940572c281da11740530768b61000c00201784f61298052000805e01f9be66ee99f613d84f211a995607e813a1608dfa37d8d3e35480566958bda1548059015c05607e8132027877e018405f000805e01d80662f9822e12980cd017c0526f99bba000846a655805e12d8be601c822269584e614c407302284e66ed85f60999a55017c05200084aa6559bba11a9b8602181e207c820618d9a566cb9bde0f882860e68bd601740632039d0e6f6405f1189be9016ca0e330825e0f24053011805213c80822f68b6e2f984f6000805a086855222a852204e896a03f405b020805213d8002129846a01c80620169d0e1df858237e8f2234f805e02e99be1f89a11018dc1e65a9c1a67f80622aa8056743877e0ee4083)) (q (ReplayFast.packedGroup 6 0x228642019803a00f801a2939dca32e804a32389da30084ba01a80120248c32026896201b948e5268b1e31a8f6a7389d8252898ae0018076527409b30c935a4dc86a62568b1e31a8f5a3da8b667388cde7608b8a24b9379024d38a52c957215e8b1e093817a06295962129505004d23a481925e48b92462588c320d086a62c780ea31a8f5a3db8e36004866619a85b60be406b4db955e4909496552896230c82ae2c7806a470406711a808a190801a0248a2e1b382de0269086420925a56993860378cba10b804a0ed80fa02884d605e81c62f78bda5648b1a0f09f8e0a687b255b806617689926688e7d026c46a022864202486ce00f82de28b801a0098cba10b804a0ed80fa028817a0718bde2f6807e13585422158b1a0f09f8e0a686261ec8bf616a8756008893a02c815602692564e0958e55a80de070804d026ccfe497938a5659572174804e76b85d9024c46a02286420f8870a1b2809249694ae4e1809a540409300f808a0f8846a19080921c286ca0298cfe52a925601b9381029c46a497938a52c809a541409300f801a024408b00f846a006862e166808a0ef809232e804a12e80ba52a953e02995a502ec0c201480c502dc0ba54a408b166862e00f846a006808a13e870a1a380b60248cba01284ba03194aa54f95a654895aa0d09f9e1628c963899cde19a40c703095ae0e5954252b8c960d09c6e7798669030ccfe54a954602ece5252c40a73949521024d55e1ce9559022c62e00f846a006870a6db87020b180c500fc03e00980a500fc26e006846a0568cba012819a016402700f802605d84e9021c88e552995e553406f79d82ae1fc40571a9869a524403b1b3837100ac02a53986a2551402f11a944258d809a4c6402b00a86921ab955d00ad4ea1a69505006c046329802a1ae801a72a89ca330401b4d0802a1ae870a32e8ca600b863218b810a0f881061b8867a2fd8cc20168a0e0068c2a0749f8e086402b329802a1af9caa015823900cc08a3d48d3100acca60428cc232e805a008851e75386c20428cba016802a008801a01284de3298cc226f80d6197934200e863e03d8c7e3208c720b9824600c8bda24d883622a403b0428cba01695e63298cc228380064d08a7e02e9d4e1a3803a16e803657096b24a5969e1bc96cd016c84e046403b3298cc232e8a0e02e9d4e1c1810a01284da01b800630080864d08a7e00e803601682aa49c93524af93020cc836d016c16a718839e59180925f3403b00e805a0aa8be9016cc6205a9c625918059024dfaa024406f3d4806e13d40bb1479c9e008811902cccba21384f5026c0de02640ab5bf97d60628962632409b15b818a64b9a3e0d197ad013c0de08340435378cfe536403b56b954249694ae5408c3a278402f010802e007803a01340932518c6a3d68e2202480da57f96f6637976d024d53e52a89ae53f405b542948e48e89e253840571339ca60d48671013c402013403728c80060158036056800210b80b20268cfe01686561a19849016c03610b80b20268cfe0158006016815a0248cba3008b1224f8a321d980aa5038cf618b8efe7c3879502ccca6729409b28c800200d815a016805600180b202697d502cc6561a19845026c056001805a00d815a0248cba3008b1224f8a321d980aa50286a621e862e08582ba1e540930028091025c37658e40370168056001893e27d8a3200d809a29f8002025818a32e99b61e180b209f835e02a887a63182121e5856e18a85c102ccc0210b80d632986fe4b088563ad8be60919cf27e38aa22af8259025c09633f96fe195973d026c0360cc805a015800624f89f628c800232e8c0266d87863de83f62b68c2a2a1809a12782ca1a3883e02c818a0e18da673c9cc63bf88d633d827e5e740b35c786865bb409b24f809a02c8cfe02e8766195984902ec3661a180a902cc93e02c81aa1d940b30d986865ea409b28c80968058cfe1a196fd00dc05a0158006002803629f80930248cfe581865659540370158006002803657a865658a4037002800624f805602c8cfe02e80360168a320008cba1a18c021e195ce42495f20268f7a33d95ee2b68efe09a99aa0c095f63dd81922e28ef502ed606157963d02cc05a015809200140975ce86565be409300281b6580405b18f8006039805a28c800a01581e20f88d6618c8006033893e002827605b938e4fe98c64fb405b18f8006024827e28c800a01581e20f88296634805a18c813a32e804a3078c163208c7231f83fe5e99a9d016c00a024805a00d9eb204e8ba22eb8cba01283fe156409318f805600180b209d8096546809102cc05618e80063a680b24fe409724f800a09d816e4fc938e0d993f901cd3ae4e5933e4e4405b001827e01581e20028a320f8829618c87020009ab61a188b25cba00e5fb4057001893e27d805601180c229f8ca60168332025827e0328cba10b8c0272988d601c8eb673c8ec602e40cb0158046030800a28c83e204e844e1c2409701580460308a7e) (ReplayFast.packedGroup 6 0x801a17a800e18e813a005863620489663df849e488822616880220cd86861629c321a686964eb967609c80622809655008c0220ac827200a80324c7963a1ac81be611403330e82b20898a4221585ea25880ae35d8d7a34d9cf23dc9ee6428926a00c8c023098c6a2c69dca62b9a9e01e962658b88b20e440334028722793962900ad322619963e02b833235e843e75c9849008d21a511944a4e5833277298ae50c81ae50e401f4a786625b5400f007800216685ea00280120068642008864a00182961f287060f3802a09d894a00396a656c869a23d402b4ed803e4f2401f0068012000800a2828e025b1859a4ef85ea5a5864209c802219280060f3894a56e86b223d400f7e087ce572400b000801a002813a18a86362048966007923e54b936a1279222551949245c9e7636a8e82772800d007c002002813a3df89662048636005862a18e801a127922208985a200a858a00782b200c8c3639480b648b869a772888e63e949a2b394a100cd4ae01495ae1b99e8d007c01e4e2402b490936e5259dca021400b000801200694c2002804e52f94ba74a94de00e94860d086a60b3802700b8005002c012000801a530859a4d785ea52e864200c9142192894a53783ce2fb9485000c012006802600a8002002862a005809e5f9400b0068055000c02a00980660ba8012006895600d800a28383e232e8cc21c28ca21a38002010862a00586866399609010c01a01a804a1b284e20c5875100ac026004802a535862a54f402b009802a18e813a18a954209b8c0d00ac02600494be18c9d2a0104027019801a00a805e0098cba01b863a04e8016283822630982723808cc20008c8e1a1985e466986230d83a27738d762cc8b666a78bda02fa01501bc012019802a17a82ea01a405f01d802b01982b2004801a00a94d6555907e41e863a04e80165698c3601b8a0e3738cba33095aa3098c8e773869a7e18b32017402b019801a01f863a04e801628380260898cba3808cc23098c8e0d6802a42195ae773869a30e8b3235a805f2f68e2a023402b17a895630d8cfe422925e7738b320919a9e2f68856541802a2e28bb235a959638b8192017407f01982b2004801a5308cba300807e37394de33f94da00c8d1a52e407f48c94867a39cf23bf828a5324067004801a019807e18a801618d936a027941101fc05a013809e01cd3b618b9691013c04e52f4067004801a01c8076015801618d806501dccba300802617a801a00d800a28385fa0898c26380807600586360f8870a1a387020b5858e349407700d8a0e380802617e801200685c200086860d24073004807253586364e04073006807218e813a18d93862838e0244a40734d794c218f94ba5368cfe5378dce394948501bce5252a406b00686420088036015c0565af40670279441016d6aa18b93bd015c09e5a7404f18b85ad00fc68609f80721a99af5007c0564d9936a4d68c3a1628e49004c01211a801a0098cba31f8c8231c8c1e305804a2f68b6e0ad858e3de801e0a7403300180233088cb9004c46a0068032008801200f802632e804e016862e01980021a197ce50292e6455800a00d89f625580de5808a0e3098f2a3998cc277397ba05e89da1dc8bb221440675f5948262993560378e39016c01200f80220068026013833632e805a00086865f391565dc800a00d843630e9602283822630998da3309dce5be82466a788562cb80d1016c09e5f5404f0068cba61997864c791a2617803627d800a2838c2658e8cc27738246215804e51182ae7bd404f002963a18b97ea2209845008c46a006802200cca4e32e804a3288c9e00b9fbe30a805a13d87527e3801e00c85462f6402f77280820a9402311a8076190801200f801a00b8a2e1b3800a0b780020098cba10b804a30083b605e80fa02881c61508bde2f6807e13588562c69f8e0f0829a18987b27248756008893a02c815601a868601994065ed97920139dae760406b510931a5e0986260e80de09c8c3234b402f11a8076190801200f801a0f8870a1a386ca000802e0cd86860228cfe01a806e019408b50396064ba80de02a402f805802e2548cfe0258766639944901bc06e501407711a801a1978cba10b804a01d83be0b183a620c80a101dc03e004859a32e8c0211a804a009862e01d833600086861e59b160228c9633f95fe4519ee6636828236a96f62e28ed61358bda1d88b1a5e48c6a2ce82266c6408b32e97d2581915e00d89520ae86962838c260858cc27738856091407732e8c0211a804a009859a18b803e006807630c8cfe58d97e646697820cc9ee66368da636aa0167318ed61359d8a1d8800660e82263098b3a6a7407718b801a32e9b02197859a11a963e5e298625fb91a60cc803630d98da22d8a0e25c8226309a0163309dce6a78af62be9fca094830a0c1964501ac0021a195fd019c0021a192e1004c03e11a801a02286420198a0a00e801256b955a49694ae4e182ae79d8daa3a082c2669956d004c46a))) (q (q (ReplayFast.packedGroup 3 0x583829258480e20a3402309c868624598e628086a6602401f485939262b941e37b9419004d4125fa92ee582827225883327668d7a10f9d725f74007000802e000802a0098022166800e0028012001829609d801e18c864a5ad96921c183ce29a86866bd401f00289fe000802a00980220cd859a004864200e801e00c96a205c95c500cc3363d195b21a182bd007c01e0ab95c900ac59a1f2864a11d402700280220cd8002166800e00493ba01c86321a193c60af8025008c002003800a004801a4a196aa016969618c803a09c96c256e89620cc9d9a35e843e75c96b9003c00a) (ReplayFast.packedGroup 1 0x800a003800618e813a18a801618d8812259849e48880121a1801e09c80224c19832587889e1a981be60140231a189620089266772807a)) (ReplayFast.packedGroup 0 0x11801a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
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
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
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
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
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
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  intro h16 h64 h78 h86 h88 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u94 := (R u126 (R u96 (R u86 (zu 29 1 [31,21,61] (by decide)) 86) 96) 126)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u118 := (R u126 (R u120 (R u86 (zu 53 1 [55,61,21] (by decide)) 86) 120) 126)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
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
  have good : Claims4 f s26064 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [11,25] [16] 0 0 (by decide)) u90 90),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1956,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1956,Z1956⟩,⟨Z2946,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z178,(zp true [22,59] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1150,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u64 (R (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z369,(zp true [59,62] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R Z1385 u28 28),(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 23 4 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [7,26,47] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1624,(zp true [22,26,28] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,30,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z958,(zp true [11,28,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z2043,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z2043,Z2043⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z218,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z218,Z218⟩,⟨Z1186,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z404 u88 88),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 (R Z1463 u90 90) 92),(zp true [14,35,41] [] 0 0 (by decide)),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R Z2482 u128 128),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 28 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,38,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1778 u102 102),(zp true [22,38,47] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2670,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z999,(zp true [11,59,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z2080,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z2080,Z2080⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨Z306,(zp true [26,59] [32] 0 1 (by decide)),Z306,Z306⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 3 (by decide))⟩,⟨⟨Z479,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z479,Z479⟩,⟨(R Z1517 u94 94),(zp true [19,22,35] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1838,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1838,Z1838⟩,⟨(R (R Z2759 u22 22) u62 62),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1064 u22 22),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,30] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z344,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z344,Z344⟩,⟨Z1316,(zp true [14,19,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk109.1.2.2.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,22,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u96 Z1601 96),(zp true [19,28,59] [] 0 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 3 (by decide))⟩,⟨⟨Z810,(zp true [11,19,41] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1880,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1880,Z1880⟩,⟨(R u120 Z2823 120),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z905 u22 22),(zp true [11,26,28] [] 0 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1965,(zp true [26,38,47] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2968 u62 62),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z186,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z186,Z186⟩,⟨Z1154,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),Z1154,Z1154⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1394 92),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 24 4 (by decide))⟩,⟨⟨(R u92 Z603 92),(zp true [7,28,38] [] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,26,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,54,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90),Z35,Z35⟩,⟨Z981,(zp true [11,35,47] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z2048,(zp true [28,41,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [25,59] [32] 0 0 (by decide)) u90 90),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1190,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1470,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1470,Z1470⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 29 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,47,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1784,(zp true [22,41,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2678,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),Z2678,Z2678⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1008,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z2084,(zp true [38,41,59] [] 0 0 (by decide)),Z2084,Z2084⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z310,(zp true [28,38] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1279,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,19,41] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1583,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1583,Z1583⟩,⟨bk113.1.2.1.1.1,(zp false [6,30,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 37 1 (by decide))⟩,⟨⟨Z752,(zp true [11,14,26] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1844,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1844,Z1844⟩,⟨(R Z2809 u56 56),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [19,59] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u86 Z1071 86),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z2177,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2177,Z2177⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z349,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z349,Z349⟩,⟨Z1326,(zp true [14,22,26] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 1 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 Z1605 96),(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 42 1 (by decide))⟩,⟨⟨(R u96 Z820 96),(zp true [11,22,26] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1885,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1885,Z1885⟩,⟨Z2839,(zp false [18,24,57] [] 0 0 (by decide)),Z2839,Z2839⟩,(zp true [7,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u86 Z921 86),(zp true [11,26,41] [] 0 0 (by decide)),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z2017,(zp true [26,41,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u126 Z2984 126),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z191,(R (R (zp true [25,37] [32] 0 1 (by decide)) u90 90) u102 102),Z191,Z191⟩,⟨Z1158,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),Z1158,Z1158⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z383,(zp true [7,11,41] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1399,(zp true [14,26,62] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,30,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u92 Z610 92),(zp true [7,28,62] [] 0 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1731,(zp true [22,28,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z986,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z986,Z986⟩,⟨Z2053,(zp true [28,47,62] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩,⟨⟨Z262,(zp true [26,28] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1194,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1194,Z1194⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z465,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z465,Z465⟩,⟨Z1489,(zp true [14,41,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,20,30] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1807,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1807,Z1807⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,28] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u92 Z1024 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u120 Z2094 120),(zp true [41,59,62] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z328,(zp true [28,59] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R Z1302 u90 90),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1587,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨(R u113 Z2521 113),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 38 1 (by decide))⟩,⟨⟨Z767,(zp true [11,14,41] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1856,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u90 90) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2815 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(zb 63 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [22,26] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1094,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),Z1094,Z1094⟩,⟨Z2202,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z353,(zp true [38,59] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R Z1330 u28 28),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 20 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1610,(zp true [19,41,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2575,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩,(zb 42 5 (by decide))⟩,⟨⟨(R Z825 u78 78),(zp true [11,22,47] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1889,(zp true [26,28,41] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,(zp true [7,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z941,(zp true [11,28,35] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z2022,(zp true [26,59,62] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [25,41] [32] 0 0 (by decide)) u90 90),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1164,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 10 (by decide))⟩,⟨⟨Z394,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z394,Z394⟩,⟨(R u96 (R u92 Z1446 92) 96),(zp true [14,28,41] [] 0 0 (by decide)),(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨Z2435,(zp false [6,9,30] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 26 5 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1754,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z992,(zp true [11,41,59] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z2060,(zp true [35,41,47] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u92 (zu 59 1 [58,57,27] (by decide)) 92)⟩,⟨⟨(R u86 Z285 86),(zp true [26,41] [16] 0 0 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z471,(zp true [7,14,47] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R Z1513 u94 94),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z696,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk109.2.2.2.2.1⟩,⟨⟨Z333,(zp true [35,41] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1312,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,22,37] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1591,(zp true [19,26,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 38 5 (by decide))⟩,⟨⟨Z775,(zp true [11,19,22] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1869,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1869,Z1869⟩,⟨(R u120 Z2819 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z165,Z165⟩,⟨(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118)⟩,⟨Z2206,(R (zp false [23,30] [40] 0 0 (by decide)) u88 88),Z2206,Z2206⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z359,(zp true [41,59] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R Z1381 u28 28),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 23 0 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [7,26,35] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1614,Z1614⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 44 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z883,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z883,Z883⟩,⟨Z1959,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1959,Z1959⟩,⟨Z2956,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z179,(zp true [22,59] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1151,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (R (R (R (zl 63 0 [62,61,55,47,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z372,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z372,Z372⟩,⟨(R u92 Z1387 92),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u92 Z594 92),(zp true [7,26,59] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u96 (R u92 Z1657 92) 96),(zp true [22,26,41] [] 0 0 (by decide)),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨bk113.2.1.1.2.1,(zp false [9,30,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z959,(zp true [11,28,59] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z2044,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z2044,Z2044⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1187,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z405 u88 88),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1466,(zp true [14,35,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R Z2484 u128 128),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 28 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,41,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1779 u102 102),(zp true [22,38,59] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2671 120),(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1001,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u120 Z2081 120),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨Z307,(zp true [26,62] [32] 0 1 (by decide)),Z307,Z307⟩,⟨Z1254,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1254,Z1254⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z484,(zp true [7,19,28] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1525,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1525,Z1525⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1840,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z1840,Z1840⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1065 u22 22),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2155,(zp false [6,30] [40] 0 0 (by decide)),Z2155,Z2155⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u118 118) 126)⟩,⟨⟨Z346,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z346,Z346⟩,⟨Z1317,(zp true [14,19,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk109.2.1.1.1.1,(zp false [5,6,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 17 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,22,62] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u96 Z1602 96),(zp true [19,28,62] [] 0 0 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u96 Z811 96),(zp true [11,19,59] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1882,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1882,Z1882⟩,⟨Z2828,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z2828,Z2828⟩,(zp true [7,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,28] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z906 u22 22),(zp true [11,26,35] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1996,(zp true [26,38,59] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u126 Z2973 126),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z188,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),Z188,Z188⟩,⟨Z1155,(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90) u102 102),Z1155,Z1155⟩,⟨(R u43 Z2225 43),(zp false [3,6,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 0 2 (by decide))⟩,⟨⟨(R Z378 u16 16),(zp true [7,11,26] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1395 92),(zp true [14,26,41] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 25 2 (by decide))⟩,⟨⟨(R u92 Z605 92),(zp true [7,28,41] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,28,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2626,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z2626,Z2626⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z983,(zp true [11,35,59] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z2049,(zp true [28,41,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z247,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z247,Z247⟩,⟨Z1191,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 7 0 (by decide))⟩,⟨⟨Z455,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1471,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1471,Z1471⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,59,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,47,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2681,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z2681,Z2681⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1017 92),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u120 Z2085 120),(zp true [38,41,62] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z314,(zp true [28,41] [32] 0 1 (by decide)),Z314,Z314⟩,⟨Z1293,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [7,19,47] [] 0 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1584,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1584,Z1584⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 37 2 (by decide))⟩,⟨⟨Z755,(zp true [11,14,28] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1847,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1847,Z1847⟩,⟨(R Z2810 u56 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨Z146,(zp true [19,62] [32] 0 1 (by decide)),Z146,Z146⟩,⟨(R u86 Z1072 86),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z2178,(R (zp false [9,29] [40] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩,⟨⟨Z350,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z350,Z350⟩,⟨Z1327,(zp true [14,22,28] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,9,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u90 90) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u96 Z1606 96),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 42 2 (by decide))⟩,⟨⟨Z821,(zp true [11,22,28] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1886,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z1886,Z1886⟩,⟨(R u120 Z2872 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u86 Z922 86),(zp true [11,26,47] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z2018,(zp true [26,41,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u126 Z2989 126),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z192,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z192,Z192⟩,⟨Z1160,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90),Z1160,Z1160⟩,⟨bk107.1.2.2.1.1,(zp false [3,9,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 5 (by decide))⟩,⟨⟨Z388,(zp true [7,11,59] [] 0 0 (by decide)),Z388,Z388⟩,⟨Z1412,(zp true [14,28,35] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u92 Z611 92),(zp true [7,35,41] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1742,(zp true [22,28,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z988,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z988,Z988⟩,⟨Z2054,(zp true [28,59,62] [] 0 0 (by decide)),Z2054,Z2054⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R Z270 u22 22),(zp true [26,35] [32] 0 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1198 u88 88),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 8 1 (by decide))⟩,⟨⟨Z466,(zp true [7,14,26] [] 0 0 (by decide)),Z466,Z466⟩,⟨Z1490,(zp true [14,41,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.2.1.1.1,(zp false [6,20,54] [] 0 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,(zb 33 2 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u92 Z1029 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u120 Z2095 120),(zp true [47,59,62] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z329,(zp true [28,62] [32] 0 1 (by decide)),Z329,Z329⟩,⟨(R Z1304 u90 90),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨Z512,(zp true [7,22,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1588,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨Z2522,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 38 2 (by decide))⟩,⟨⟨Z772,(zp true [11,14,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1858,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z1858,Z1858⟩,⟨(R u120 Z2816 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(zb 63 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [22,28] [16] 1 0 (by decide)),Z160,Z160⟩,⟨(R u86 Z1127 86),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2203,(R (zp false [15,30] [46] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z354,(zp true [38,62] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R Z1331 u28 28),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u109 Z2328 109),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 20 2 (by decide))⟩,⟨⟨Z559,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z559,Z559⟩,⟨Z1611,(zp true [19,47,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 44 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,22,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1890,(zp true [26,28,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128)⟩,(R (zp true [11,13] [16] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,59] [16] 0 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z953,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z953,Z953⟩,⟨Z2028,(zp true [28,35,41] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1166,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1166,Z1166⟩,⟨(R u107 Z2241 107),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z397,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z397,Z397⟩,⟨(R u96 (R u92 Z1456 92) 96),(zp true [14,28,47] [] 0 0 (by decide)),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R Z2457 u16 16),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 28 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1756,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1756,Z1756⟩,⟨Z2664,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z993,(zp true [11,41,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z2062,(zp true [35,41,59] [] 0 0 (by decide)),Z2062,Z2062⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [26,41] [32] 0 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z472,(zp true [7,14,59] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R Z1514 u94 94),(zp true [14,59,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 34 0 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,41] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1038 u88 88),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u118 118) 126) u128 128)⟩,⟨⟨Z334,(zp true [35,47] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1313,(zp true [14,19,26] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u45 Z2312 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 5 (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,22,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1592,(zp true [19,26,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨Z776,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z776,Z776⟩,⟨Z1874,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1874,Z1874⟩,⟨(R u120 Z2820 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(zp true [7,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [22,41] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [23,30] [46] 0 0 (by decide)) u88 88),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z363,(zp true [41,62] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R Z1382 u28 28),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1615,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1615,Z1615⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 44 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,35,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zp true [11,19] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [11,25] [32] 0 0 (by decide)) u90 90),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z898,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z898,Z898⟩,⟨Z1961,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1961,Z1961⟩,⟨Z2962,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z2962,Z2962⟩⟩,⟨⟨Z183,(zp true [22,62] [16] 1 0 (by decide)),Z183,Z183⟩,⟨Z1152,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),Z1152,Z1152⟩,⟨bk43.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R u64 (R (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨(R Z374 u16 16),(zp true [7,11,14] [] 0 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 Z1388 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u92 Z597 92),(zp true [7,26,62] [] 0 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(zp true [22,26,47] [] 0 0 (by decide)),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z969,(zp true [11,28,62] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z2046,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z2046,Z2046⟩,⟨bk107.2.2.2.1.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [25,59] [16] 0 0 (by decide)) u90 90),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1188,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 4 3 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1467,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1467,Z1467⟩,⟨(R Z2485 u128 128),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 29 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,41,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1780 u102 102),(zp true [22,41,47] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2672 120),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1002,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z2082,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z2082,Z2082⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z308,(zp true [28,35] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1255,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z489,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z489,Z489⟩,⟨(R (R (R Z1541 u22 22) u32 32) u62 62),(zp true [19,22,47] [] 0 0 (by decide)),(R (R (R Z1541 u22 22) u32 32) u62 62),(R (R (R Z1541 u22 22) u32 32) u62 62)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1841,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1841,Z1841⟩,⟨Z2787,(zp false [17,18,51] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1067 u22 22),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2175,(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z347,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z347,Z347⟩,⟨Z1324,(zp true [14,19,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk109.1.2.2.1.2,(zp false [5,6,54] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u96 Z1603 96),(zp true [19,35,41] [] 0 0 (by decide)),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z812,(zp true [11,19,62] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1883,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1883,Z1883⟩,⟨Z2831,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩,(zp true [7,28] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z907,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z907,Z907⟩,⟨Z2008,(zp true [26,38,62] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨(R u126 Z2978 126),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z189,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z189,Z189⟩,⟨Z1156,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1156,Z1156⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z379 u16 16),(zp true [7,11,28] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1397,(zp true [14,26,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 25 4 (by decide))⟩,⟨⟨(R u92 Z607 92),(zp true [7,28,47] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2628,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z984,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z984,Z984⟩,⟨Z2050,(zp true [28,41,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z3047,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩,⟨⟨Z249,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),Z249,Z249⟩,⟨Z1192,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 7 2 (by decide))⟩,⟨⟨Z459,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1472,(zp true [14,38,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨bk43.1.1.2.2.2.2,(zp true [22,47,62] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1019,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨(R u120 Z2092 120),(zp true [41,47,59] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨Z317,(zp true [28,47] [32] 0 1 (by decide)),Z317,Z317⟩,⟨Z1299,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨(R Z509 u90 90),(zp true [7,19,59] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1585,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1585,Z1585⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 37 3 (by decide))⟩,⟨⟨Z758,(zp true [11,14,35] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1850,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1850,Z1850⟩,⟨(R Z2811 u56 56),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z152,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),Z152,Z152⟩,⟨(R u86 Z1076 86),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2179,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z2179,Z2179⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z351,(zp true [38,41] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R Z1328 u28 28),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk109.1.2.1.2.1,(zp false [5,9,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u96 Z1607 96),(zp true [19,41,47] [] 0 0 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u96 Z822 96),(zp true [11,22,35] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1887,(zp true [26,28,35] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128)⟩,(zp true [7,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [11,41] [16] 1 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z933 u90 90),(zp true [11,26,59] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2020,(zp true [26,47,59] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2996 u90 90),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z193,(R (zp true [25,41] [16] 0 0 (by decide)) u90 90),Z193,Z193⟩,⟨Z1161,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z1161,Z1161⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z390,(zp true [7,11,62] [] 0 0 (by decide)),Z390,Z390⟩,⟨(R u96 (R u92 Z1444 92) 96),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,39,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 26 2 (by decide))⟩,⟨⟨Z613,(zp true [7,35,59] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1744,(zp true [22,28,59] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨(R u120 Z2659 120),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z989,(zp true [11,38,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z2056,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z2056,Z2056⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z272 u22 22),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1199 u88 88),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z469,(zp true [7,14,28] [] 0 0 (by decide)),Z469,Z469⟩,⟨Z1492,(zp true [14,41,62] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨(R u49 Z2505 49),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 33 3 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1030 92),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z2097 u102 102),(zp false [3,30] [40] 0 0 (by decide)),(R Z2097 u102 102),(R Z2097 u102 102)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z331,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z331,Z331⟩,⟨(R Z1305 u90 90),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [7,22,28] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1589,(zp true [19,26,28] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨Z773,(zp true [11,14,59] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1859,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102),Z1859,Z1859⟩,⟨(R u120 Z2817 120),(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(zp true [7,11] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [22,28] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,⟨Z2204,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),Z2204,Z2204⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z356,(zp true [41,47] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1360,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1360,Z1360⟩,⟨Z2329,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2329,Z2329⟩,(zb 20 3 (by decide))⟩,⟨⟨Z565,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z565,Z565⟩,⟨Z1612,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1612,Z1612⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 44 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,22,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk45.1.1.2.2.1,(zp true [26,28,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2893,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,59] [32] 0 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z954,(zp true [11,28,38] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z2032,(zp true [28,35,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1167,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z2242,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zb 3 0 (by decide))⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 (R u92 Z1457 92) 96),(zp true [14,28,59] [] 0 0 (by decide)),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨Z2476,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩,(zb 28 1 (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1771,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),Z1771,Z1771⟩,⟨(R u120 Z2666 120),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z995,(zp true [11,47,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z2064,(zp true [35,41,62] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z300,(zp true [26,41] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨Z475,(zp true [7,14,62] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R Z1515 u94 94),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 34 5 (by decide))⟩,⟨⟨Z724,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1833,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1833,Z1833⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1042,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),Z1042,Z1042⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R u126 (R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z335,(zp true [35,59] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1314,(zp true [14,19,28] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,22,41] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u96 Z1599 96),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨Z808,(zp true [11,19,26] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1875,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1875,Z1875⟩,⟨(R u120 Z2821 120),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(zp true [7,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [22,47] [16] 1 0 (by decide)),Z176,Z176⟩,⟨Z1148,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨bk43.1.2.2.2.1.2,(zp false [24,30] [40] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z365,(zp true [47,59] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R Z1383 u28 28),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.2.1.2.2.1,(zp false [5,18,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R Z589 u28 28),(zp true [7,26,38] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1616,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z1616,Z1616⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1950,(zp true [26,35,59] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(zp true [11,22] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z904 u22 22),(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1962,(zp true [26,38,41] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2966,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z185,(zp true [22,62] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1153,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),Z1153,Z1153⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R Z375 u16 16),(zp true [7,11,22] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1391 92),(zp true [14,26,35] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u92 Z599 92),(zp true [7,28,35] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [22,26,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(zp true [11,35,41] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z2047,(zp true [28,38,41] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1189,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z429,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z429,Z429⟩,⟨Z1468,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1468,Z1468⟩,⟨(R Z2486 u128 128),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 29 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,41,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1782 u102 102),(zp true [22,41,59] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2673 120),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1005,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),Z1005,Z1005⟩,⟨(R u120 Z2083 120),(zp true [38,41,47] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z309,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z309,Z309⟩,⟨Z1275,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 13 0 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [7,19,38] [] 0 0 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1572,(zp true [19,22,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 37 0 (by decide))⟩,⟨⟨Z750,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z750,Z750⟩,⟨Z1843,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1843,Z1843⟩,⟨Z2807,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2807,Z2807⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [19,38] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u86 Z1070 86),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2176,(R (zp false [9,15] [46] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z348,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z348,Z348⟩,⟨Z1325,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1325,Z1325⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u96 Z1604 96),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,18,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u96 Z813 96),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1884,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1884,Z1884⟩,⟨Z2833,(zp false [18,24,54] [] 0 0 (by decide)),Z2833,Z2833⟩,(zp true [7,28] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z908 u22 22),(zp true [11,26,38] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2015,(zp true [26,41,47] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R u126 Z2983 126),(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94) u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z190,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z190,Z190⟩,⟨Z1157,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z1157,Z1157⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 0 3 (by decide))⟩,⟨⟨Z381,(zp true [7,11,38] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1398,(zp true [14,26,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 25 5 (by decide))⟩,⟨⟨(R u92 Z608 92),(zp true [7,28,59] [] 0 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,28,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2648,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z2648,Z2648⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z985,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z985,Z985⟩,⟨Z2051,(zp true [28,47,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z3052,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z258,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),Z258,Z258⟩,⟨Z1193,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨Z460,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z460,Z460⟩,⟨Z1473,(zp true [14,38,47] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z688,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨bk43.1.1.2.2.2.1,(zp true [22,59,62] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1023 92),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2093,(zp true [41,47,62] [] 0 0 (by decide)),Z2093,Z2093⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨Z320,(zp true [28,59] [16] 1 0 (by decide)),Z320,Z320⟩,⟨(R Z1301 u90 90),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk45.1.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [7,19,62] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1586,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z764,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z764,Z764⟩,⟨Z1853,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u90 90) u102 102),Z1853,Z1853⟩,⟨(R Z2812 u56 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(zb 63 0 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),Z158,Z158⟩,⟨(R u86 Z1077 86),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2201,(R (R (zp false [15,23] [46] 0 0 (by decide)) u16 16) u88 88),Z2201,Z2201⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z352,(zp true [38,47] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R Z1329 u28 28),(zp true [14,22,59] [] 0 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [5,9,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 20 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u96 Z1608 96),(zp true [19,41,59] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u96 Z823 96),(zp true [11,22,41] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1888,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128)⟩,(zp true [7,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z936,(zp true [11,26,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z2021,(zp true [26,47,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2999,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z194,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),Z194,Z194⟩,⟨Z1162,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨Z392,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z392,Z392⟩,⟨(R u96 (R u92 Z1445 92) 96),(zp true [14,28,38] [] 0 0 (by decide)),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,9,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 26 4 (by decide))⟩,⟨⟨Z618,(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),Z618,Z618⟩,⟨Z1746,(zp true [22,28,62] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨(R u120 Z2660 120),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z990,(zp true [11,41,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z2058,(zp true [35,38,41] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u86 Z276 86),(zp true [26,38] [32] 0 1 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1207,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 9 1 (by decide))⟩,⟨⟨Z470,(zp true [7,14,41] [] 0 0 (by decide)),Z470,Z470⟩,⟨Z1503,(zp true [14,47,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1031,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z332,(zp true [35,38] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1306,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,22,35] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1590,(zp true [19,26,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 38 4 (by decide))⟩,⟨⟨Z774,(zp true [11,14,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1862,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u90 90) u102 102),Z1862,Z1862⟩,⟨(R u120 Z2818 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z164,(zp true [22,35] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118)⟩,⟨Z2205,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),Z2205,Z2205⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z357,(zp true [41,59] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1371,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1371,Z1371⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,26,28] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1613,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1613,Z1613⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 44 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk45.1.2.1.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [18,30,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z957,(zp true [11,28,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z2038,(zp true [28,35,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1185,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R Z402 u88 88),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u96 (R u92 Z1458 92) 96),(zp true [14,28,62] [] 0 0 (by decide)),(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨Z2479,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2479,Z2479⟩,(zb 28 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [7,38,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1772,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1772,Z1772⟩,⟨(R u120 Z2667 120),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z996,(zp true [11,47,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z2067,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z2067,Z2067⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨Z304,(zp true [26,47] [32] 0 1 (by decide)),Z304,Z304⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 11 2 (by decide))⟩,⟨⟨Z478,(zp true [7,19,22] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R Z1516 u94 94),(zp true [19,22,28] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1837,Z1837⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1063 u22 22),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) 126) u128 128)⟩,⟨⟨Z341,(zp true [35,62] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1315,(zp true [14,19,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,22,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u96 Z1600 96),(zp true [19,28,47] [] 0 0 (by decide)),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u96 Z809 96),(zp true [11,19,28] [] 0 0 (by decide)),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1876,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨(R u120 Z2822 120),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z177,(zp true [22,47] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1149,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z366,(zp true [47,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R Z1384 u28 28),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 23 3 (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [7,26,41] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1618,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1618,Z1618⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1955,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1955,Z1955⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,30,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
