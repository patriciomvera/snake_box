import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s26637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 9003083094431732973676) (lf 57349)) (node (lf 31338833174565) (lf 6346436649659320827928) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8265069198701746569292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8707908112678497615880) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3539291) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 9297978755151535980574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 127557509644300) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1099005860212703244) (lf 1941613) (lf 1941613))) (node (node (lf 936845490254913678) (lf 878307491057238046) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16443138197) (lf 9298086847040151207976) (lf 16443138197) (lf 16443138197)) (node (lf 123709085524113) (lf 1062965522348212272) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549875) (lf 8560036937906308562980) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805797013) (lf 9297843639466133225488) (lf 10805797013) (lf 10805797013)) (node (lf 1423205656064114732) (lf 1008906380142968886) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 778333) (lf 639585917903945736) (lf 778333) (lf 778333)) (node (lf 8523849849) (lf 936845484885508144) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 7084387477402337886232) (lf 57728186064937) (lf 57728186064937)) (node (lf 6912860231) (lf 1144027563506466894) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 10737909772) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3342701) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564839) (lf 7600977379558972555294) (lf 1564839) (lf 1564839)) (node (lf 8707854109071898132676) (lf 1004407180440879124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 7674638246268285353998) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295408787) (lf 94566053412899) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 9371783753541599313964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1099000916973879352) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365750) (lf 7674674287159932289060) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8191210140627843104910) (lf 7379472327789397770256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 918836586618650682) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 6789140484234552836104) (lf 2056395) (lf 2056395)) (node (lf 991329) (lf 8707908134668730171440) (lf 991329) (lf 991329)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 9371864807339775852568) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 1004399483054063624) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 96761050169356) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 3219847) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 7379472340983537303592) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191291231262545068174) (lf 950363985986175012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909417) (lf 1044916484390223892) (lf 909417) (lf 909417))) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 927836089292013612) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 1071979319612260414) (lf 1777875) (lf 1777875)) (node (lf 16980598971) (lf 8781587017975575740452) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454609) (lf 7822284257551779889168) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325151) (lf 7822338327135587500096) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 7010555456314998652936) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 8707908139066776682552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 13745036271621) (lf 13745036271621)) (node (lf 1925293) (lf 7084306415907579953182) (lf 1925293) (lf 1925293)) (node (lf 128107132035209) (lf 122606552645644) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542568) (lf 114354578489356) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44533509398541) (lf 900827137522073616) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225878470707) (lf 7379562412976084877352) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223437) (lf 1062965521677123622) (lf 6510223437) (lf 6510223437)) (node (lf 13577299093589848621104) (lf 1098979474886524984) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 101715631349897) (lf 954876383787122766) (lf 101715631349897) (lf 101715631349897)) (node (lf 864792845495894168) (lf 9297996782744185028662) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288981) (lf 1099008066416705644) (lf 6510288981) (lf 6510288981)) (node (lf 139105000128748) (lf 1062940778772791334) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15369347237) (lf 8265069165716397735952) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 1135012667536113728) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 882780298319200264) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277077) (lf 1071986461069115452) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 9297915701458217795608) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 9298113888429124780108) (lf 125907840344261) (lf 125907840344261)) (node (lf 1089999768121016514) (lf 738668406630367244) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 837756400163045406) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 130856849883148) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 828750301896310798) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 107212987891742) (lf 10134659219) (lf 10134659219)) (node (lf 16443023509) (lf 1008898683561574440) (lf 16443023509) (lf 16443023509)) (node (lf 1008921229322158224) (lf 1099000916437008432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549845) (lf 6789194542823244169252) (lf 16980549845) (lf 16980549845))) (node (node (lf 120957017735316) (lf 711647914015047696) (lf 120957017735316) (lf 120957017735316)) (node (lf 35738356244511) (lf 1144014369366933558) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 9002650693891923230728) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040505) (lf 1098975073886765104) (lf 1040505) (lf 1040505)))) (node (node (node (lf 4630585349) (lf 3211577) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678565896) (lf 7600923333064909127704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13490512007) (lf 1135023662652391508) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 792723697592205324) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3178869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1958079) (lf 9371873817837565493278) (lf 1958079) (lf 1958079)) (node (lf 1062970472097464516) (lf 122607895838776) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735119) (lf 936826793187835918) (lf 8523735119) (lf 8523735119))) (node (node (lf 14295408773) (lf 878307492667850806) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 7822284272944942678060) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 116012436029500) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 882795691481989156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15100813471) (lf 9371720687753653223440) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117047) (lf 1008908579166224442) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 8560027915313891016712) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1062947375842558002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 8265096191712208519192) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 116007604027400) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044931877552914444) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 11879686313) (lf 9297933724652820332584) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 1004417077119418404) (lf 1712209) (lf 1712209)) (node (lf 909361) (lf 1062939682751217700) (lf 909361) (lf 909361))) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 954857687056285740) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 1062965523690389572) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 8781713118765142343716) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 9371810759746200797200) (lf 417827) (lf 417827)) (node (lf 35738356260913) (lf 9371864829330008408128) (lf 35738356260913) (lf 35738356260913)) (node (lf 2072797) (lf 8707655911099364409352) (lf 2072797) (lf 2072797)) (node (lf 3244301) (lf 1044939574134423612) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 128655344107658) (lf 756691606870229022) (lf 128655344107658) (lf 128655344107658)) (node (lf 8560262138234951729288) (lf 122607358050316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108407095464) (lf 134148203708428) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10035389090457605734408) (lf 1134986279256612880) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11289920815357025861650) (lf 8265006128515753967656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750363153) (lf 950357389721616432) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1044942876427747396) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 1144027568137027662) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 67624059232307) (lf 864791192066850870) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288969) (lf 792708304429219848) (lf 6510288969) (lf 6510288969)) (node (lf 139104597410012) (lf 8560226090190170095654) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10847144904496058220550) (lf 9371900831738748370960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115624272032) (lf 8265060189303468556360) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976714764448) (lf 1071931485487333384) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424537) (lf 8560226103384309628990) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 8264916047727113371672) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 1144026463994839116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 936826793187459084) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3162467) (lf 1006739467) (lf 1006739467)) (node (lf 1450127) (lf 7600923336363444011038) (lf 1450127) (lf 1450127)) (node (lf 100344827885064449117683724) (lf 1004393985898496014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 738668408241160206) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013756563) (lf 927848736896958504) (lf 12013756563) (lf 12013756563)) (node (lf 134152365310100) (lf 1144006672785539112) (lf 134152365310100) (lf 134152365310100)) (node (lf 1745107) (lf 122607895019576) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 7674638258362913259556) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 6862945479326081286160) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 7600923351756606799930) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 828750301493657608) (lf 2056413) (lf 2056413)) (node (lf 1040449) (lf 8707718983484380266544) (lf 1040449) (lf 1040449)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 9371810764144247308312) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 1144037459111116896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 882795691481792524) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204103) (lf 3309941) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583311) (lf 1008893186003435550) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 130856850292846) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718439) (lf 7674701296663068655630) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 9371810775139363586092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 129756532932668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1071946878650122276) (lf 2056315) (lf 2056315))) (node (node (lf 12953329817) (lf 819734305072136208) (lf 12953329817) (lf 12953329817)) (node (lf 12819325111) (lf 1144016568390189114) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 6789149491433807593480) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 1062950674377441336) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 1008889887468552216) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 950373879711924232) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 1044932977064558604) (lf 8121032777) (lf 8121032777))) (node (node (lf 9346855575561) (lf 711647910458277904) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879653521) (lf 819747499211669544) (lf 11879653521) (lf 11879653521)) (node (lf 44535523155985) (lf 1099000915631702052) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315726385) (lf 855780696961564720) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511308769138242404392) (lf 9298167914032467279916) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827015) (lf 1071979320820219984) (lf 1827015) (lf 1827015)) (node (lf 8389566573) (lf 8560081975002093977638) (lf 8389566573) (lf 8389566573))) (node (node (lf 10773348923201055662114) (lf 900799098364952592) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362592305) (lf 9371873836529263165504) (lf 4362592305) (lf 4362592305)) (node (lf 1040479) (lf 828737102253850632) (lf 1040479) (lf 1040479)) (node (lf 3293455) (lf 1062957271447273532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92918464454791) (lf 3539285) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416805) (lf 774706005379743774) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 14160461836) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 1071961172301299724) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559503) (lf 878296495538143256) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308986035) (lf 900812292504485928) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573325) (lf 116010288382000) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 1071971071261786192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 1144037463741677664) (lf 3959676955) (lf 3959676955)) (node (lf 16845889723) (lf 900819989085880374) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 882780298318807048) (lf 5973286937) (lf 5973286937)) (node (lf 115457101795695841518534718) (lf 8781695105466144456742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342766215) (lf 1134986279257047056) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 927851482454802504) (lf 565315) (lf 565315)) (node (lf 942181) (lf 8781505937789120135176) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 8707800059272789360708) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 7084369463003828371480) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 9371900865823608832078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1062930883167813644) (lf 7852564549) (lf 7852564549))) (node (node (lf 1269899) (lf 3260777) (lf 1269899) (lf 1269899)) (node (lf 16040468647) (lf 9298023791147809767454) (lf 16040468647) (lf 16040468647)) (node (lf 130305886871749) (lf 122605076447246) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 7674593210272011567118) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46730922074117) (lf 864785690750451747) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772796967) (lf 9297978762848117375020) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1062965522885083192) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 9002803831672416895012) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777367054) (lf 9297915697060171284496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672799) (lf 9298023806540972556346) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 1044923083607834632) (lf 1826971) (lf 1826971)) (node (lf 8389599297) (lf 8560226095687728234544) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335497) (lf 9371846792941266337816) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 116007603634184) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1098968476816801804) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956875) (lf 3424633) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 1144001175227400222) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929432590) (lf 1004399484933111844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 8707800029585975410702) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671562903) (lf 954870335869190202) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 134155384815676) (lf 680007) (lf 680007)) (node (lf 8255266875) (lf 7674728330355460833316) (lf 8255266875) (lf 8255266875))) (node (node (lf 15101075617) (lf 837748703581650960) (lf 15101075617) (lf 15101075617)) (node (lf 140200551866527) (lf 900825486644019264) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 8707610875103090622472) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 8560145035292481929272) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 1143997876692516888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 122605076070412) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 1062950674377408524) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361898505) (lf 878304191582781456) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751733905) (lf 7527109343968265453608) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750412305) (lf 116009617293350) (lf 53331750412305) (lf 53331750412305)) (node (lf 860241) (lf 855785095008075832) (lf 860241) (lf 860241))) (node (node (lf 101715631349911) (lf 1135017070347386952) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288719529) (lf 9372080991117006307372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 1099005867393450088) (lf 1630359) (lf 1630359)) (node (lf 114852565098911132447113276) (lf 8707691956389057855526) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11611218085) (lf 8265060158517142978576) (lf 11611218085) (lf 11611218085)) (node (lf 4362543153) (lf 9371900858127027437632) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 8560117987306438590472) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 1071971067906097212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499205) (lf 3539287) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124849165) (lf 7084369466302363254814) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 116011630624780) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 1062963868517138444) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844690577) (lf 107212585238552) (lf 114910844690577) (lf 114910844690577)) (node (lf 12416606357) (lf 9298077839840896450600) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573265) (lf 950367285326413872) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936103172250681444) (lf 6494001601647080685604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1532059) (lf 139651063988344) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 9371864823832450269238) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368537) (lf 1098953083653816328) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443547838) (lf 7231952435987167510576) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15503515783) (lf 7084261376612771282968) (lf 15503515783) (lf 15503515783)) (node (lf 1663171) (lf 1008916275747618888) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 8781713142954398154832) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 6715371531134182948888) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 927853681478058060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8781695088973470040072) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 9371765731446508404766) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 127558314950668) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 1071986461069115404) (lf 8389501005) (lf 8389501005))) (node (node (lf 936845490254913672) (lf 900827138461597726) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416491669) (lf 9371873823335123632168) (lf 12416491669) (lf 12416491669)) (node (lf 1008921229322191048) (lf 1062972119417978928) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662549) (lf 8707610890496253411364) (lf 16443662549) (lf 16443662549))) (node (node (lf 14832378005) (lf 9371630615761105649680) (lf 14832378005) (lf 14832378005)) (node (lf 1423205656265465900) (lf 9298167919530025418806) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 761931) (lf 7010402333927667777544) (lf 761931) (lf 761931)) (node (lf 1040509) (lf 1044931877553012784) (lf 1040509) (lf 1040509)))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 8264979098121896673304) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181895) (lf 9372081009808703979598) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 104464342564876) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1368207) (lf 918821193455861790) (lf 1368207) (lf 1368207)) (node (lf 990906280989769924) (lf 122606553661476) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298226494919463764140) (lf 828740400788733966) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253525) (lf 94566053601324) (lf 1253525) (lf 1253525)) (node (lf 105015777091763) (lf 7379562415175108132908) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974708232082422267924) (lf 116011227922492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147497) (lf 8560118002699601379364) (lf 8121147497) (lf 8121147497))) (node (node (lf 8191210140077751713934) (lf 7527046280379342618640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 8265069188806141919290) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 738665109706276872) (lf 1663131) (lf 1663131)) (node (lf 991297) (lf 8781695110963702595632) (lf 991297) (lf 991297)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 927825094175735832) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 828737103797354504) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 855780690384781324) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 3288670225) (lf 7527046293573482151976) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 1004407181514620964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944145) (lf 1062930883168141332) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282224791) (lf 900827140743299136) (lf 12282224791) (lf 12282224791)) (node (lf 31339772715033) (lf 9298086849239174463532) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 1099000917376532542) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 8707908128071660404772) (lf 17114816755) (lf 17114816755))) (node (node (lf 8265006124671624741008) (lf 8265006115321614434320) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9371810785588751548574) (lf 8265060184905422045248) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810645) (lf 7231916385199915925512) (lf 1810645) (lf 1810645)) (node (lf 3293449) (lf 8781695115361749106744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852209157) (lf 3457359) (lf 40133852209157) (lf 40133852209157)) (node (lf 1532043) (lf 7379454321087469649950) (lf 1532043) (lf 1532043)) (node (lf 8560262142083443769540) (lf 116009617113100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 127550328635404) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398537) (lf 1008885487811190800) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289668611578869858322) (lf 7527136365566029725736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395921) (lf 1062972118746890278) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 107762877497404) (lf 1990771) (lf 1990771))) (node (node (lf 119309428072601) (lf 1008919579315667022) (lf 119309428072601) (lf 119309428072601)) (node (lf 1531963) (lf 9371783759039157452854) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 639585914816921608) (lf 5973385289) (lf 5973385289)) (node (lf 139105000128732) (lf 1071947978161750054) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1026915284316102788) (lf 927820696129224720) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115288670369) (lf 1144019866925072448) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 936823494652952584) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 1099008059235991612) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 9371702677753190219800) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 9371900864724097204300) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 792711602964119564) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129754184655012) (lf 9297996769550045495326) (lf 129754184655012) (lf 129754184655012)) (node (lf 59928551661581) (lf 134154579509260) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 855771899660582926) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 101167016476820) (lf 9298167911833444024360) (lf 101167016476820) (lf 101167016476820)) (node (lf 1008921229187940496) (lf 116010422599730) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547861) (lf 792723698397610020) (lf 16443547861) (lf 16443547861))) (node (node (lf 14765260954) (lf 9297870661063897497616) (lf 14765260954) (lf 14765260954)) (node (lf 69823350956091) (lf 9372080996614564446262) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 666607515668217864) (lf 1827037) (lf 1827037)) (node (lf 8523817057) (lf 7231979457584931782704) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 8265006119719660945432) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 1144030862041350228) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 828752495148040204) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270329483268) (lf 3195253) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1958031) (lf 954849990474891294) (lf 1958031) (lf 1958031)) (node (lf 1062970472298815684) (lf 14966587452) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203773485263) (lf 1044913185855340558) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1745045) (lf 927848737836482614) (lf 1745045) (lf 1745045)) (node (lf 105015777091751) (lf 8265006130714777223212) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 122609505796156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121032793) (lf 936838887815741476) (lf 8121032793) (lf 8121032793))) (node (node (lf 123705863954585) (lf 7084369458605781860368) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 9298167921729048674362) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 8707601867903835865096) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 8560226096787239862322) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 954846691940007960) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614661) (lf 122604673794056) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1062946276330831884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 13087211555) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 9371720700947792756776) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 1044957720103157796) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449747505) (lf 91270203015206) (lf 7449747505) (lf 7449747505))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 9298113870836938735660) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 1098994320709419076) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 6789194543922755797030) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 1351717) (lf 1351717)) (node (lf 4362592317) (lf 8265069192104676802624) (lf 4362592317) (lf 4362592317)) (node (lf 1826911) (lf 9002803816279254106120) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1062953972912341052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 116010422517772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 936853181466918924) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992841) (lf 1135014318145765392) (lf 88520417992841) (lf 88520417992841)) (node (lf 12550856883) (lf 864783495485456424) (lf 12550856883) (lf 12550856883)) (node (lf 5436416017) (lf 1004400585250062384) (lf 5436416017) (lf 5436416017)) (node (lf 16846348531) (lf 1062957274937262148) (lf 16846348531) (lf 16846348531))) (node (node (lf 7969822190145161576584) (lf 116561319755860) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751532957909018) (lf 9298023804341949300790) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120967257) (lf 828737101985054728) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 8707800042780114944038) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 1008885489422041104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624206496) (lf 918844283200045128) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714698912) (lf 1098953083654209544) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473689) (lf 8707800055974254477374) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 774702706844860440) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 9372081008709192351820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 1062927584632881164) (lf 7852630117) (lf 7852630117))) (node (node (lf 9814001127880497659915) (lf 3195235) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 1958065) (lf 7822284265248361283614) (lf 1958065) (lf 1958065)) (node (lf 100344827939109294114947084) (lf 1004399483456716814) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 7674584203072756809742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 107213658980392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152767963284) (lf 9372080988917983051816) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728707) (lf 1004407182856798264) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8560081973902582349860) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960965571011592206) (lf 7379454313390888255504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576148511) (lf 7822284280641524072506) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 87970057519112) (lf 1810587) (lf 1810587)) (node (lf 8523620417) (lf 7674728336952530599984) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222823) (lf 7822320290746845429784) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 9372081019704308629600) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 936838887815544844) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 9298167906335885885470) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 134155385176180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 8560145012202737745934) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 900814491527741484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778329) (lf 129757338239036) (lf 778329) (lf 778329)) (node (lf 8389615675) (lf 1098968476816998436) (lf 8389615675) (lf 8389615675))) (node (node (lf 15100813465) (lf 9371765723749927010320) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866551) (lf 9372080998813587701818) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 747672308961034248) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 1071957873766400056) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3539273) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 9298167903037351002136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311039013061) (lf 1004417075240370184) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032745) (lf 101159096745996) (lf 8121032745) (lf 8121032745))) (node (node (lf 26939175854093) (lf 774698305241579536) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 9297978760649094119464) (lf 12953460881) (lf 12953460881)) (node (lf 5436465225) (lf 950356289538883622) (lf 5436465225) (lf 5436465225)) (node (lf 893009) (lf 882802294725836848) (lf 893009) (lf 893009))) (node (node (lf 84628054252196339615170568) (lf 927851487487967304) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526455) (lf 9371954890327439704108) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 1062977069569114216) (lf 2023647) (lf 2023647)) (node (lf 8389566525) (lf 7674647266661679644710) (lf 8389566525) (lf 8389566525))) (node (node (lf 88255274378863047984037892) (lf 9298059812248247402512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 8265096213702441074752) (lf 35738222010417) (lf 35738222010417)) (node (lf 778271) (lf 7010591485112017682440) (lf 778271) (lf 778271)) (node (lf 3375377) (lf 1071964470836232252) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350157) (lf 9297933719155262193694) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 14965768204) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 936856480001851404) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773257) (lf 878304192119652376) (lf 97317584773257) (lf 97317584773257)) (node (lf 133602945163411) (lf 9298059825442386935848) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858316945) (lf 122607358148656) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 1062977066146562152) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 138551552344184) (lf 1302683) (lf 1302683)) (node (lf 16845856947) (lf 9298059833138968330294) (lf 16845856947) (lf 16845856947)) (node (lf 8120901657) (lf 936823494652559368) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889967) (lf 7674647272159237783600) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15503532199) (lf 1143993478646005776) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 9371873840927309676616) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 8707908145663846449220) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3211569) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 8264961083723387158552) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 1008919574282502222) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 90170691190796) (lf 7852564517) (lf 7852564517))) (node (node (lf 1663115) (lf 3309929) (lf 1663115) (lf 1663115)) (node (lf 12819243151) (lf 9371810767442782191646) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323589) (lf 1004407180038225934) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 6567833601843698991118) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1243006692703223812) (lf 864785690951942188) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 9371765739143089799212) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 1062972119954849848) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 7674647265562168016932) (lf 17114783975) (lf 17114783975))) (node (node (lf 86441664369572064459407374) (lf 9371702673355143708688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11732696719620923932726) (lf 9371810782835944980538) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728715) (lf 1071944681372106760) (lf 1728715) (lf 1728715)) (node (lf 1024097) (lf 8707800048277673082928) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 7600977376260437671960) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 122604673400840) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 91263491948556) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431691) (lf 3449251) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 9372080983420424912926) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858300559) (lf 1004403882979688484) (lf 114912858300559) (lf 114912858300559)) (node (lf 909421) (lf 8781587005880947834894) (lf 909421) (lf 909421))) (node (node (lf 12282175639) (lf 1008913531397734458) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 918828890037256236) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 1004410481794383934) (lf 974919) (lf 974919)) (node (lf 17114833147) (lf 8560172045895129923620) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677861009) (lf 9371783738148436525072) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819292319) (lf 9298059838636526469184) (lf 12819292319) (lf 12819292319)) (node (lf 16980386013) (lf 8781397851398063046664) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 8707718987882426777656) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034107016) (lf 9372080980121890029592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 122605478772748) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 1098979471933243404) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398543) (lf 864770297789153296) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446778294416) (lf 7600896320263237877800) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436465169) (lf 122606687060006) (lf 5436465169) (lf 5436465169)) (node (lf 860209) (lf 882806692772347960) (lf 860209) (lf 860209))) (node (node (lf 101715094462601) (lf 112163273244748) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526441) (lf 7084387493895012302902) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 1071986467847127148) (lf 2023575) (lf 2023575)) (node (lf 139105067245805) (lf 882796790993616934) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 95119098552453) (lf 918813496874467344) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238779568176) (lf 1008911877701107776) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 8707691939896383438856) (lf 1826975) (lf 1826975)) (node (lf 3522833) (lf 1062977062656868412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261111941) (lf 3359067) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477723173) (lf 7600878300367170224158) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 122608700391436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958123) (lf 1071971067906097164) (lf 1958123) (lf 1958123))) (node (node (lf 792721505079378056) (lf 1135014318682636312) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16443187379) (lf 9371864816135868874792) (lf 16443187379) (lf 16443187379)) (node (lf 123709085556937) (lf 936845485086998576) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798484) (lf 6789149506826970382372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671579283) (lf 1144052856904466556) (lf 10671579283) (lf 10671579283)) (node (lf 68723570860077) (lf 8265069186607118663734) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272265) (lf 720654014831771656) (lf 15101272265) (lf 15101272265)) (node (lf 1148555359906676926) (lf 8560118009296671146032) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1035927981128999046) (lf 7379409281792660979736) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1613893) (lf 1135017065582624840) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8707800026287440527368) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 8781713156148537688168) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 7084306412609045069848) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 9371873843126332932172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9003056017858387312648) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906250925) (lf 7084387480700872769566) (lf 15906250925) (lf 15906250925)) (node (lf 44535388872717) (lf 129756532932620) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1099008059235991564) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 927848736225869854) (lf 1204243) (lf 1204243)) (node (lf 16443187365) (lf 954855488033030184) (lf 16443187365) (lf 16443187365)) (node (lf 941365585509941392) (lf 1071979318672736304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664461525) (lf 8781397866791225835556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10738679956) (lf 6862900443329807499280) (lf 10738679956) (lf 10738679956)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 7674485120582419595272) (lf 761883) (lf 761883)) (node (lf 8523849825) (lf 1062946276330930224) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 837753101628162072) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 1008922872817385556) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 129753110380556) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1958055) (lf 9371864810638310735902) (lf 1958055) (lf 1958055)) (node (lf 1062963875027697860) (lf 122606687879206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1135037413527748780) (lf 855761998687207438) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295441557) (lf 107213927415852) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 7527136367765052981292) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 122608297689148) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131113) (lf 8707691955289546227748) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805829777) (lf 774698308798349328) (lf 10805829777) (lf 10805829777)) (node (lf 12953575607) (lf 9371873833230728282170) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 7231862342004387381256) (lf 2056347) (lf 2056347)) (node (lf 8120967233) (lf 8781713125362212110384) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 9298086838244058185752) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 828737104602660872) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 882802288551657484) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 4362477585) (lf 8264916056523206393896) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125265038) (lf 1004410480049553444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449944113) (lf 792723705108496420) (lf 7449944113) (lf 7449944113))) (node (node (lf 12282159239) (lf 918841539252813888) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 9371873825534146887724) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 950373883738456132) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 8781695104366632828964) (lf 17114816747) (lf 17114816747))) (node (node (lf 303139) (lf 864770301345923088) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 918839885153534016) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 7674638242969750470664) (lf 16980353229) (lf 16980353229)) (node (lf 3391755) (lf 882809985133166652) (lf 3391755) (lf 3391755)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 22541666230281) (lf 22541666230281)) (node (lf 1925307) (lf 7600815249972386922526) (lf 1925307) (lf 1925307)) (node (lf 7969930299079227113608) (lf 122606686879756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 129749620326412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035389090457605750796) (lf 79172890812432) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11289920815357227327522) (lf 7600923341861002149928) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436448785) (lf 1098994318696153126) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 127554087092284) (lf 7852679219) (lf 7852679219))) (node (node (lf 6789122479188201341064) (lf 113262784872526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638710399027) (lf 7600923349557583544374) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 87970057125896) (lf 8120901717) (lf 8120901717)) (node (lf 139105000063196) (lf 8560145025396877279270) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10846928731713944436742) (lf 954842293893496848) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 869299194036617376) (lf 9372081002112122585152) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764496) (lf 1044909887320457224) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 7674728344649111994430) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 7084324427007554584600) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 1008918474770874444) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 78069352218636) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1450151) (lf 9371783745845017919518) (lf 1450151) (lf 1450151)) (node (lf 59929625468941) (lf 134155384815628) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127639757) (lf 1044923084010487822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 134152768077988) (lf 9371954888128416448552) (lf 134152768077988) (lf 134152768077988)) (node (lf 696403) (lf 1062965522482430002) (lf 696403) (lf 696403)) (node (lf 1135041812513980628) (lf 7010555471708161441828) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14765211796) (lf 9371657637358869921808) (lf 14765211796) (lf 14765211796)) (node (lf 35738356211743) (lf 7379562422871689527354) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 7674512142180183867400) (lf 1810643) (lf 1810643)) (node (lf 8523817025) (lf 7674701315354766327856) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 864774699392434200) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165191) (lf 9372081013107238862932) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 90163980304396) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3228021) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 9298113863140357341214) (lf 16040583335) (lf 16040583335)) (node (lf 1695823) (lf 122608298491966) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 1062927584633257998) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 864785694508711980) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 127557509644348) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121032761) (lf 1044925280483246116) (lf 8121032761) (lf 8121032761))) (node (node (lf 123708011454623) (lf 7600878292670588829712) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 9371954898024021098554) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 8781388844198808289288) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 936849882932019256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 9298113859841822457880) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147973) (lf 1004407179635572744) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1071953475719790604) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 684626312694005776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 6863008542915004121128) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 1062972118612672548) (lf 53331750412365) (lf 53331750412365)) (node (lf 893033) (lf 828759099197292592) (lf 893033) (lf 893033))) (node (node (lf 10330428896601853558792) (lf 107215269593152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023577) (lf 9371900847131911159852) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023635) (lf 1062965524495695952) (lf 2023635) (lf 2023635)) (node (lf 9372081034555501134010) (lf 792724797909237798) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 55528357437477) (lf 7600959357463881646096) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356228145) (lf 927847084408291392) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 7674647250169005228040) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 936856480001851452) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350181) (lf 9371702681051725103134) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443753096) (lf 116010825220108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1044939574134423564) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 1143993478645571600) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 9298023796645367906344) (lf 12282388627) (lf 12282388627)) (node (lf 6510223377) (lf 950360688256548912) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 1071964474192019524) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822190145161560200) (lf 123158389522528) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325107) (lf 9371810780636921724982) (lf 12819325107) (lf 12819325107)) (node (lf 6510288921) (lf 74770817318920) (lf 6510288921) (lf 6510288921)) (node (lf 8523833407) (lf 8781587019075087368230) (lf 8523833407) (lf 8523833407))) (node (node (lf 10847144912192639614982) (lf 9298167898639304491024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115221553312) (lf 9371864833728054919240) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976446263456) (lf 7674701293364533772296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522841) (lf 8781587032269226901566) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 9297933715856727310360) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 954876378753957966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 792714901499052044) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 12819243175) (lf 8265006123018195828766) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114897932) (lf 1004403881503293454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 8707601871202370748430) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 1135014319756378152) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 950367285863284792) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 8707655926492527198244) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399830) (lf 7600815242275805528080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705591) (lf 8265006138411358617658) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 855771899257929736) (lf 1827019) (lf 1827019)) (node (lf 1024121) (lf 8560172052492199690288) (lf 1024121) (lf 1024121)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 900803496411463704) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 1144052852273938552) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1044925280483049484) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 3375481) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 9371954882630858309662) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 1004393987374891044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718415) (lf 8781505941087655018510) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080563219) (lf 918841538850160698) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 9298059827641410191404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 130856849883196) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 7674701308757696561188) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953329809) (lf 7084387473004291375120) (lf 12953329809) (lf 12953329809)) (node (lf 12819325087) (lf 7527172407557188288576) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 7674593206973476683784) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 1098979471933276216) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 9371954879332323426328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 1044957718224109576) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 936849882931986444) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 819734301515366416) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751766697) (lf 9371765736944066543656) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523123217) (lf 1004399485067329574) (lf 44535523123217) (lf 44535523123217)) (node (lf 892977) (lf 1062946279820984368) (lf 892977) (lf 892977))) (node (node (lf 10330573028832560988168) (lf 954873085252239432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639145) (lf 1135001672419835948) (lf 12416639145) (lf 12416639145)) (node (lf 1826967) (lf 1062977070374420584) (lf 1826967) (lf 1826967)) (node (lf 8389500989) (lf 828753594928267302) (lf 8389500989) (lf 8389500989))) (node (node (lf 10773348921001831055364) (lf 9371846788543219826704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575929) (lf 954868682172563520) (lf 4362575929) (lf 4362575929)) (node (lf 1843423) (lf 7231952413996934955016) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 1044949469739221052) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261111943) (lf 3424599) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477755949) (lf 9371720695450234617886) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772262603) (lf 116011227922444) (lf 15772262603) (lf 15772262603)) (node (lf 1941739) (lf 1062957271447273484) (lf 1941739) (lf 1941739))) (node (node (lf 114909770817673) (lf 878307490654584856) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089973376620322962) (lf 9371846801737359360040) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085573321) (lf 950363986791481392) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159701) (lf 1071984265401319528) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269907) (lf 139646433427491) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078618) (lf 918834387595395126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 1044909887320064008) (lf 15101272277) (lf 15101272277)) (node (lf 140204310388927) (lf 828759092486406192) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282290311) (lf 9372080975723843518480) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 954873080219074632) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 8707908152260916215888) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 819738703118647320) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 9371954909019137376334) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 96767761055756) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3342697) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040583345) (lf 900806794946347038) (lf 16040583345) (lf 16040583345)) (node (lf 130306960662733) (lf 1062965520066510862) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598572) (lf 792711603769704462) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1243039678052057092) (lf 918841537910636588) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638307680295) (lf 7084387488397454164012) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 1071979319209607224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 828752495416639524) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191075032088930599054) (lf 6715389541134645952528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405495) (lf 900822188109135930) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 1024065) (lf 8781587024572645507120) (lf 1024065) (lf 1024065)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 918817894920978456) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 1004392885984198664) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 936839987327189004) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956871) (lf 3539321) (lf 9731956871) (lf 9731956871)) (node (lf 4362477613) (lf 6862963506918730334248) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967695) (lf 116009483075620) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 792714902304587796) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671546515) (lf 107214866939962) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558569) (lf 9298077842039919706156) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 1044957721847988286) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 8560226089090658467876) (lf 16980599027) (lf 16980599027))) (node (node (lf 123705863905425) (lf 7379562399781945344016) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325175) (lf 9371846814931498893376) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 6789194527430081380360) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 8781505964177399201848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 1532077) (lf 6715371534432717832222) (lf 1532077) (lf 1532077)) (node (lf 128106595131529) (lf 14966587404) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 104457765879820) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 878307490117713936) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 8264979106917989695528) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1004407181648838694) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 1044936279357980728) (lf 7047094321) (lf 7047094321))) (node (node (lf 88520954912905) (lf 1135019269370642508) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 8264979114614571089974) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002143725928598) (lf 1071986468652433516) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664527069) (lf 936839987327369254) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11342749829) (lf 9298077826646756917264) (lf 11342749829) (lf 11342749829)) (node (lf 106115691389105) (lf 9298167925027583557696) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 8781478916191355863048) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 1071984262045827132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92919001391241) (lf 3391835) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 116012436029452) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 1098992666072973324) (lf 2056427) (lf 2056427))) (node (node (lf 936836693155233928) (lf 878294296917508126) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12013838485) (lf 8265069178910537269288) (lf 12013838485) (lf 12013838485)) (node (lf 114912724066449) (lf 1044951123838697520) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724936103172250566740) (lf 747687702123823140) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671579275) (lf 7084234350616960499728) (lf 10671579275) (lf 10671579275)) (node (lf 1423172670715281452) (lf 9371873831031705026614) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272217) (lf 6493893499862860808200) (lf 15101272217) (lf 15101272217)) (node (lf 1148553160883421374) (lf 8707691961886615994416) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1384489) (lf 711652312061558808) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 1144024264971583560) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8781587002582412951560) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 9003074085033454960744) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 756688308335345688) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 954875279242330188) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 87970459795468) (lf 1990851) (lf 1990851))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 8264979101420431556638) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162573) (lf 129757338238988) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 792721504877281294) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 1008913529518686238) (lf 3422724115) (lf 3422724115)) (node (lf 16443187349) (lf 9371900844932887904296) (lf 16443187349) (lf 16443187349)) (node (lf 1008921229322190992) (lf 1098994319367241776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980549861) (lf 6567833613938326896676) (lf 16980549861) (lf 16980549861))) (node (node (lf 120957017735316) (lf 7084261372214724771856) (lf 120957017735316) (lf 120957017735316)) (node (lf 35738356244535) (lf 1135007169977974838) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 8559928836122088685576) (lf 614427) (lf 614427)) (node (lf 8523849793) (lf 1071953475719888944) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 2483101701) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 7379562404179991855128) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15503794375) (lf 9298167936022699835476) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 747687700647411724) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483274) (lf 3482023) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1564815) (lf 9298086841542593069086) (lf 1564815) (lf 1564815)) (node (lf 1062970472298815690) (lf 122607358967856) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1957999) (lf 882783596854083598) (lf 1957999) (lf 1957999))) (node (node (lf 1220741) (lf 1135014320024813612) (lf 1220741) (lf 1220741)) (node (lf 101717107957911) (lf 7600923344060025405484) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 116011630624828) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131065) (lf 9002839860469435924516) (lf 8121131065) (lf 8121131065))) (node (node (lf 12953329823) (lf 9297933711458680799248) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372703) (lf 954865383637680186) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 7674584199774221926408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 794689) (lf 9003074054247129382960) (lf 794689) (lf 794689)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 9371873814539030609944) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 1004403881100640264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 936845484885409804) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 774711502937882664) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092016033906830) (lf 950373881590972452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 909393) (lf 90170691387428) (lf 909393) (lf 909393))) (node (node (lf 6715326495144419672198) (lf 927848738507571264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136281) (lf 8265096202707324796972) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 1044951125180874820) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 9003056033251550101540) (lf 17114816699) (lf 17114816699))) (node (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 35738356260921) (lf 9298077853035035983936) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810637) (lf 8560081958509419560968) (lf 1810637) (lf 1810637)) (node (lf 3195149) (lf 936853181466918972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (node (lf 1925259) (lf 8264898036627138740254) (lf 1925259) (lf 1925259)) (node (lf 8560226109437932765320) (lf 116010288283660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541313192) (lf 130849266171916) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10035389090457605750792) (lf 107212048367632) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11289920813158002606098) (lf 7822284270745919422504) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223433) (lf 1099000915765919782) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 129753110380604) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576596) (lf 1135020368882270286) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624193466427) (lf 8265006136212335362102) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973385241) (lf 738665108095467528) (lf 5973385241) (lf 5973385241)) (node (lf 1139548161054703836) (lf 8560172046994641551398) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10847144912192706764834) (lf 9298113855443775946768) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115624272048) (lf 7600977402648716738632) (lf 106115624272048) (lf 106115624272048)) (node (lf 8302034753247350751392) (lf 1062924286098374664) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408153) (lf 8560172060188781084734) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 7822194189957278826520) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 1135019264605880396) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 855761998686830604) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 1564849) (lf 7379562407478526738462) (lf 1564849) (lf 1564849)) (node (lf 100344827939109294114947140) (lf 122606285078542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 6493992582353198022670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 900827139132686376) (lf 12013723795) (lf 12013723795)) (node (lf 134152768077972) (lf 1134999473396580392) (lf 134152768077972) (lf 134152768077972)) (node (lf 680003) (lf 116010825252920) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 7231916400593078714404) (lf 2023543) (lf 2023543))) (node (node (lf 14765260948) (lf 6346436645261274316816) (lf 14765260948) (lf 14765260948)) (node (lf 69823350956087) (lf 7527136375461634375738) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 792721504474628104) (lf 1810635) (lf 1810635)) (node (lf 1040481) (lf 8560145030894435418160) (lf 1040481) (lf 1040481)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 9298023787849274884120) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 1135030259722158176) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 855774093314916364) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3277173) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040386703) (lf 9371900839435329765406) (lf 16040386703) (lf 16040386703)) (node (lf 44535523139655) (lf 127558315409512) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773452495) (lf 1071934784022216718) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 107214598504502) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9298023798844391161900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 127558314950716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643491687329514818043960) (lf 1062939679261163556) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780625) (lf 8264961079325340647440) (lf 10805780625) (lf 10805780625)) (node (lf 140200686117023) (lf 1135009369001230394) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 6494001586253917896712) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 1044936275599523896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 9371900836136794882072) (lf 128104984289417) (lf 128104984289417)) (node (lf 110514274869385) (lf 950367282642059272) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258185) (lf 1098975073886666764) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187857) (lf 878285499884830736) (lf 1187857) (lf 1187857)) (node (lf 12953460905) (lf 7084369471799921393704) (lf 12953460905) (lf 12953460905)) (node (lf 5436465229) (lf 1071979317867429924) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 96767761154096) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330573011789929414664) (lf 1135014321366990912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279021593) (lf 1008900882584829996) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728663) (lf 1062972121565462608) (lf 1728663) (lf 1728663)) (node (lf 2072701) (lf 7674638259462424887334) (lf 2072701) (lf 2072701))) (node (node (lf 10773096719422698307588) (lf 8265042144118633463824) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362592313) (lf 9298086860234290741312) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 8560090965708674318344) (lf 778319) (lf 778319)) (node (lf 3211535) (lf 1044942872669356092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869319544422404) (lf 3490133) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 7084324430306089467934) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 122607894986764) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1062953972912341004) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817679) (lf 878288798956634136) (lf 114909770817679) (lf 114909770817679)) (node (lf 16308953267) (lf 9371810772940340330536) (lf 16308953267) (lf 16308953267)) (node (lf 114912858317001) (lf 1004403883784994864) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 1062963872007028816) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 7527172402059630149686) (lf 12819325083) (lf 12819325083)) (node (lf 8120901705) (lf 855758700151930888) (lf 8120901705) (lf 8120901705)) (node (lf 8523735103) (lf 8707908129171172032550) (lf 8523735103) (lf 8523735103))) (node (node (lf 12282306727) (lf 9371954874934276915216) (lf 12282306727) (lf 12282306727)) (node (lf 1597507) (lf 8265069196502723313736) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 8560145008904202862600) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8707908142365311565886) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 9371720692151699734552) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 9298113889528636407886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 81367887151116) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171595) (lf 3211625) (lf 1171595) (lf 1171595)) (node (lf 11879637135) (lf 864777997927317534) (lf 11879637135) (lf 11879637135)) (node (lf 130306155323595) (lf 116008006680590) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 747675607495917582) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46730922074131) (lf 1144021519011135528) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930803) (lf 819749698234925100) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 1044957721445335096) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 8781442902787499622436) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399822) (lf 756683910288834576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705567) (lf 864793391090106426) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 882793497022201864) (lf 2056415) (lf 2056415)) (node (lf 8389599329) (lf 8707746005082144538672) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 9298059816646293913624) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 122607358337072) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1062939679260966924) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 3408249) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416605737) (lf 1134993975838441502) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465358) (lf 950356289404665892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 8560226076996030562318) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 927848738104918074) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 9371846803936382615596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 134154579509308) (lf 729111) (lf 729111)) (node (lf 8255332411) (lf 8560145024297365651492) (lf 8255332411) (lf 8255332411))) (node (node (lf 15100813457) (lf 8264979093723850162192) (lf 15100813457) (lf 15100813457)) (node (lf 17114325179) (lf 7600959383852160712768) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 7674701319752812838968) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 1134990677303558168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1062972116733624328) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 1044936275599491084) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854089) (lf 837748700024881168) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7084387486198430908456) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223439) (lf 1004403883113906214) (lf 6510223439) (lf 6510223439)) (node (lf 7315529777) (lf 101165807665208) (lf 7315529777) (lf 7315529777))) (node (node (lf 10330573028832560971784) (lf 109964249989192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416639129) (lf 1144008871808794668) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 1099005866588143720) (lf 2023623) (lf 2023623)) (node (lf 68727329366077) (lf 8560118003799113007142) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773348923200854310916) (lf 7600977371862391160848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575921) (lf 9298113881832055013440) (lf 4362575921) (lf 4362575921)) (node (lf 1827023) (lf 7674674271766769500168) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 1062963868517138492) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92918464454789) (lf 3473751) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 6863008537417445982238) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 122608297689100) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1044949469739221004) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559497) (lf 927848735823216664) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416606373) (lf 918826691014000680) (lf 12416606373) (lf 12416606373)) (node (lf 114912858284177) (lf 1004407182319927344) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727597867093) (lf 1099005863165591656) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 139646433427523) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 9298077847537477845046) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368585) (lf 1062924286097981448) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678942) (lf 7010591507102250238000) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15503646887) (lf 6198817661073102192664) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 9371900862525073948744) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8707745983091911983112) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 8781695128555888640080) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 873778601320824964) (lf 3162419) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339370061833) (lf 9297978751853001097240) (lf 31339370061833) (lf 31339370061833)) (node (lf 6912811079) (lf 1135020364117508174) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 101165807632396) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626565) (lf 3244397) (lf 42332338626565) (lf 42332338626565)) (node (lf 16040468623) (lf 9371846796239801221150) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629957) (lf 1071979316391034894) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 7010555459613533536270) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220755) (lf 1008913530458210348) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 837764096744439852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1098994319904112696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 7231952429390097743908) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140627843104918) (lf 7084324422609508073488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 9371846811632964010042) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 6493992579054663139336) (lf 1728667) (lf 1728667)) (node (lf 8389402689) (lf 9002947953457562779696) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222821) (lf 9298077831044803428376) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259970569) (lf 1004393985495842824) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 828759092217905164) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 7084324435803647606824) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 122606552842276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976881) (lf 8707655917696434176020) (lf 7449976881) (lf 7449976881))) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 9371864818334892130348) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1062965523287736382) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980599019) (lf 8707800041680603316260) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454617) (lf 7527136352371890192400) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551833759) (lf 7600977398250670227520) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 792708305234821128) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417355) (lf 6862945487022662680606) (lf 1417355) (lf 1417355)) (node (lf 128107668971721) (lf 116009482878988) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 107756703416332) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361882121) (lf 900799095143686160) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284424723) (lf 9371783751342576058408) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535388905489) (lf 1044957720237375526) (lf 44535388905489) (lf 44535388905489)) (node (lf 663601) (lf 1062950677867495480) (lf 663601) (lf 663601))) (node (node (lf 101715094446217) (lf 1144026468625399884) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 837769594302578742) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 1099008065611399276) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 1044926379994873894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15369314469) (lf 9371864802941729341456) (lf 15369314469) (lf 15369314469)) (node (lf 106115691389089) (lf 9371954901322555981888) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 9002839845076273135624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227925) (lf 1099005860212703292) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261177481) (lf 3440987) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723149) (lf 819742001653530654) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 122609505796108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925323) (lf 1062977062656868364) (lf 1925323) (lf 1925323))) (node (node (lf 936845489248256136) (lf 878304192522305566) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16443138213) (lf 927833890268758056) (lf 16443138213) (lf 16443138213)) (node (lf 123709085556881) (lf 1044957720908464176) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576213) (lf 7674593222366639472676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 684626316250775568) (lf 12550660251) (lf 12550660251)) (node (lf 11658900736126696767532) (lf 954863184614424630) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564270233) (lf 6789041405042750504968) (lf 14564270233) (lf 14564270233)) (node (lf 9408965512754617893054) (lf 882802288551755824) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26940786663461) (lf 9297870665461944008728) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042086981) (lf 9372081006510169096264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 9002947931467330224136) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9003083092232709718120) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p26637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c18c82e48f5f2af40248ded20a207a2116c7af0cf608b23d7c317048e37e40198dc505d31b146fe422d9bc60ba417b8dcd06ca37b41818d8d020e0c5c0ec8363048e37e41168db50c6a071c82981fd006637141349055054e023c4048d8501fe35cc3d7804901a6234c01587ad8f5a0022174c2e911612086315869c85d3208418b822d1b6a071c18283031bfe3634372810705d1208618b81fd045a36d41238df90c6a20843d7880920ab071c0f381e9063a01246f682a71b09414e01986fd8dfa3712828c637055237f255ec1c70636079c0f28637009237f41558d84915b0a846da48ab9156230444b47b9893e12642d343178066371418b86fd9ae609cc6f143179bc60c5c6ff86fd115a00840208df3007a36343a9851b0c32375c55e87b9020e22c255ec6e511630bdc6e647bf8f7e1fb2456c0331b8a22b436a8dfa8f731bec08e87b9116122b63158769850e078a3b0c7610b221da237ec3171bfe2af437e86191be6228614390468dfb378c18b8dff0ea62af437e828711411ece1fa84188dfb00cc6e28de307a60c5c6ff8041007a37cc6c6851b070620c43d988ad0e4e1bf255ecabd03c237ec0198dc50da2400c6fc8fff8c761982422c8451673228c4574abd9bc60c5c6ff9047114237cc01e8d8d0a362ce24d1c7b310620e0a450c0331b8a078c312862b1bf21b446fd43179bc600cc18b82871ffd0e6e460881a862f18bc0198dc5208e078c184830505fe00340108d8d1bae37341e983171ae637cc0198dc506c60d941348ded0cea0a9c6fd84a513450c5e0e4810706fa20bc41887ab0f66207c3ef839b02360c5c1a18ded157a0e7c55f47bd8f7a2282824c8bf100d268e24589a29fff37ec36a8dc4913307a40248d84912b1ecc405483f8be61ef444a48358ce220a633985a68fbb201c45f881880670a340198de28737041c1714033851e37b40198dff07360d9417f8dcc87370a0c6da828f1bda1f746eb83c70636071c14982911bfa361431b804903da202c3d988350ede0e6a173c17906e900ce6da82e700651ed61fa80410c621052202c3f5008218c420b42e785061f746eb831b209107ae33a8268806736d40f58d8d05061f746eb803303fa090c6fc860d0e5218d417385190a3637cc1fa80410c62105c219865911321ed44158fff06a10b9e6da8033048637e414187dd1bae1ca430681fd1bc63ffc1a888290f5e22ac3a986fc806707ac6c682830fba375c8238df307e21864019851b05ce37e439490510dfa1d3c82988070f5620fc202847d0d061a846fd50539bae083c31a87e3838e079a3dcc7b90fc541461078635038e22a43d5880703cd0b9e0f58d8d0506411c6f9851b00661f7431282e71ae52ce66b98df318a237ec252848b04fe2ce42e1853085cf378c30c83f11bae3ffc3a987270dfa22b445787b30f6a20c44228383080a09fc23e8dfb0cea1a7a0f5c283007a0b9c6fd862b03c6090c17e83091bf2378c6e68dff0c1a1d4c0f54ac3918220820f5c6e503920a0c3ee81eb1bad0b9e6b9803d05061f746eb82fd0612378c6e68dff04fe1d5c0e486e50c262b0c82381eb83fa08ac1218db51bf20c6439486f911521eac403881f03d6001c1734ac39bfe1a0414187dd1bae37cc252848b1586078c1218df90e522cea561c2830fba375c31281df1bf22b0c10784ab851a36d2252c4ab0b1e1292827d02303191f2e44187caa09b15dc825c5c30a5d210e3e488b310851f7611f90471be64134010803d1b1a0bdc1828dcd1bfe378c0e481070dca146c08e904b0fb9413611f90471be6078c18182f7060a182c3158d8d1b9a37fc6f18dfb020e146c0e486e50eae1bec454904b8f56207c174836520930a3c6f65047808218c40f1504591661ffa821c67f013609a24d1cd73056a361407f80d313451a962db85750bcd1a8635085f70d4941063e9903f918e1fba800c53f0fe622ec43a4fc78f2a2eea4e6c9cd09d6137481f49cd9f8e40fc26789cc9f8f139426d8be694070d2c1a0834d140528661a2834f14313ede7e38fb707963eb27e3c3cf07aa3f1a7ffcde307aa375a7fecfff20021aec7fe4fc38e4a1c9c7e14fffa0023ffa81fc9d709a6272a81ec0470c6a07a281dcac70caa2cca800c6cd0d82400281cc25904a6189432f50378136169a81ac6e90c421c32819c5d50bc61ddc2d084be8cd319a45318653153921464538850a06317542bd85010bcd19a632a865114d1199e33485f50ccd40be2ea85110aea1572816c20b03fe36a2815c5d509e211cc260419d82e6067280dc5d7203540a622c844d0ab91d2663a8c770ab911b62ae85a70dd618243a2872082fb1d2c3a4860882f705ec0d1817d003d07ae31a81ea88cf11b42a28466a04f0fd4294862d0831409630687250cb119e633c86770b4d408e0ba8177003d40864628868a03f11e426350198af6175427a90190b1e179280ec5d7084a11cc27784c0a03710942625019884a175427a84c0a02f1d1c3bd50158baa13ec2dc85e4a02736bc6de820f1b8d40462e4818ea01f05540b6c7ef118e1f920b2c16d0a9205920bdc13d02f6068a806c6210cbd402e34686930c11402634786950c11401e0bf819e8b031b0c35e8fda8a67143429985810a4140160b9819ea00737f46fd86bf1b8936960e281d29ae3369401680271ae1369671880231b49) (q (ReplayFast.packedGroup 6 0x2062000c31d03fe0b1c40e88b3023a0002255c10f1b8a0ba46f680591b9a00cc6d381c5095636d418e81ff00920b1c3ee81e48bdf187c33044ab821e415c6e241d785d237b402c81d71b990b9630f869e821f0ba46f680591b9a00cc6d381c5021e182c2f786171bf60a4414682850cea36146da869d063a01243a781ed1ae6378c403827906ca0f2c45f882f06fd04762f881c50239075e1b28de2821f043c37186370955047641182e4821f234c0198da71bc6047402c8dcd0066369c1748ded038a075c3fd88bf100e0a346da8291063a043c6c242e985d200cc6d3828f054237140ff8db485d30ba44564001838a1ffc40581d300020792174c0591b9a00cc6d3828f055237146fe863720aa201c45f87fb20a6363202cc0331b4e071402c8dd705d2371410986fd11321fec45f88071be636d455e8ded054e1ebc6c24abd9be636d437e88990ff622fc40380591bae00cc6d382e91b8a084c55e4df39be60a846f646fd85d21bf26f9c0591bae0ba46e283cd054636146b980591bae00cc6d382e91b8a084c6f94dff9b0a034c6b94df384de034c44c82c707370e6c3fe489f863618dc44f489980b2375c0198da705d237141098d8c904f02642d342e99be6209c1748de2904f36343fd88bf100e22620f3c1c5104e20ac45f88a3100e20040f381e50bde00040ea4df38066369c02c8dd7040212aa44cc0591132375a6c6c0331b4e071446981ce9347268c3ff4c5380a61572628c5450a8e40ca419c8a3106522be2db852e913f071410081e6913300cc6d3828d051e36d46f6820115791ee62e48762883317043b141058c7e119202cc0331b4e01646fd810504f6378a082c0331b4e106402c8dfb0066369c17d8dff0c3604141b181c503ae1ffc459883106da378c6f6875707960dfa02cc1050f7205e402c47b986e6041202cc0590066369c6288c53113211f43dc8df31ae6187401a889f1b1a22ba423c883108d36360198da704f2378a457c0331b4e0714054905b0f91227e04882911b09226602c82850cea01640198da7038a0a3414982911b6a37f46c2863700921a7c30586290c3e37cc6fc8035040a07540f487e1a0921fea20cc03105f236321bec1c503ad0c9e3ff88b310620e02192c42708d50bc61028db485d300cc08e8da6820b00cc6d38de3020a047613c8d72821f01240f6410585e200cc6d381c505f637fc30d82f91b1a00c40eb88031106211c40088a30fc21ffc459889f1bc631446298d73064a22646da837d040a37e419382f5001e0074082810f023a146428d8df305d2188c20b9029065318f430442e98bee0ba423e8418864f00cc6d382fb1bfe186c17c8d8d0062314462983270652199c219902920052266146805886fb0be46c680331b4e071417d8dff0c3600c40eb87fb117e201c02c837d0c6e1b8e1498dfc86fb00cc6d381c505222262174c66b0066369c30d867505d10c9617c8d8d05e200cc6d381c505f637fc30d803103ae200445187e100b207f4126823306aa37e46da82f5001e0074082811d0a3637cc28c86350066369c0e2861b0062075c3ff88b30f921ff446088970ff622fc40386e3015211f4209843320490bc617d8dff05f236346f1805905e20c94126837c8dc700cc6d381c5204d0c9617c8d8d1bc60bec6ff82f1064a0df63928df885e31b8c0198da7038a186c01881d71002228c45782f0864b17fc2fc866085e31d4c37c40598066369c0e28c5118a637141be81fd03fe085c6da8df9064a19040fd8013002a016417882f505f20bec2fc86030dda36346ff899d0062186c0eb88030cca220c2199029108e400e6f983f10a36100a178cdc50066369c1be81ff1b6a07f419282171bf219040fd8017038a0bc417c82fb1b1a378c6ff80310c3609b40eb82650ffe1824459861f1062400c6fd505b91661ffc0eb437d9b8a0df482bc2a510331b246fe437d9b8a0df445f87fb1032378a829c26f1ae520660198da704da206417d8dfe91a700cc6d3802d1ae520660e2861b03a10df66da880705f236346f1837d11a619ec40c48d38066369c0e28dc51bc609b401881cf0ffe22cc41887c91ae641446c2809704d20a2c1558dfd0c6e07a436280051bf2187c46950518122034c051437d8066369c0e28dc504da363401881cf0ffe22cc418837ca04f00140f4437d86c60db46f683c906f9400e1b1836d1bda378c1e4875706fd2676135826891a700cc6d38031054e09a46f6826b1ae6378c1e4838301521d3c23e869a8f8f00fc81347ab8cde1a723d4c8c10f8d0c5e2e2876285d337ec3ab868a845b1ea40044033806637141168dd705d20f4c6f142e985d237b445682e91bda234c1168dd700661eac18c8dcd06da0c5c13482a9103319d48014317845a375c0e39053062e07f40198dc5012e35cc6c280d3058e1f743d747ab85d237b44699053006637143d580971ae603fc6c280d3133e0e944ce47ab838e0ba46f6822d1bae0c5c0fe803305520a9c6c287af100e1eac417905120050ba61168dd7062e07f440c87ab100e0ba455e8db485d30c5c1188df90066371415282e89033206482b9053062e07f40198dc5012e35cc6c2905981a60b1a82bc82f0066414482b867b2005415e41788d320a609a41b1837d1bc5414618b81df11a619d4134869d0e9e414c1b1837f1bc5234e0ec83169163) (ReplayFast.packedGroup 6 0x173482f41d38c3a074a440c5d511a50d2e1a58a1890ff0824816483d842240f20cbc5d3032d07960e381e483d3071c0f441ed838e07b2200c3f10801100e1f884028a47143429141d1838a074225ac5cf0969148628685208a3b143428e419b8ba6066a0c9c5d3032506662e981988ee317443b844b98b9e12e2259c5cf096512de2e784b683ab07140ea41cf838a073a416c83d10591ec645987b08fbf22cc3ef487b918221ea3d6c8c10f59210646088408ffb23043fe4859914e21623ecc8a70fb1205645388148f7722ec3dd48139176204a43ec8bb117121d64628874812723140494857918a215a43bc8c710ed20de41b889c909320dc42447d191061f423e1c8830f8520ae451882a8be722fc2f9422d917e08b22f9c8910be521ee44985f28b1322042c4487990fe162243bc87b0b1121d643e85888a7f21dc29f47c590f214fa3ddc8750a7d024e3e2809280131eec00447b18f62002280fc137032b174c0ca45df8ada16fe2e685de8a5715dc2df852a8c17176430544ab8bb212aa0cec5db0339405e2ec9016a02b175c80f441187ea104220bc3f5082d1bc628a86f08227145c08945eb8baa17aa2f4c5d50bd1179e2ea85e68bcb17542f245318a2214c2296c5110a5911ee1fc847a88270fd4209441587ea1052260c5d7098117b62ea85ec88630fdc21844c38bae130a25fc5d7097d13162eb84c4898f175c263477f8bb21dfa3bbc5d90eed1dee2ec877a9b4f00cc6d350058bb64012803c5db200d067e2ed819e8343176c0d047798bb21de23bec5d90ef937ee2bd909a874f069c1d3485d8e2e37ea3f7c57b20291dbe84e8a0d165a15cc4c787950ca61e245978b310e761fbc4cf82db00ca0b0c85485bd0baa15ec2f485e5035229bc098876e8fdf16f42ea81b72062234c2f58b230a8e15d426484f909fe01ac3bb8b29164e2c9435383fd0b9e107423884b3211a11223b7c5d30992175480a84f5164a2c9c23880b301ce1f4c46387ef10ba064c0cc84b702e20e14353876f163a405c59850a98116199c6e350a78352429c0aa41a38bb6068a853c13114dd42963418edea14716442d2818ca0a7064c2c384b4855f15b42e6815520a60aba850c0f50115427684e8b2aa13f188438685ff0cc1182e38d860a800f1cec003452f8b861444095852ea13b1e84596509b8baa16e427d85e68f5f1ebc42b50998c4a198a84bc7c1088512862dc84f1094142562e981310329424e3f48154a1231e443d18b56a11f1cfc39e8608a0f316943b3484f9176213a40fc57102a91fde3fb881f07b5268603589a0a0db41e48368b4ea0f31e9483c43bf8baa12aa003c5db077e001a846d07d1095147e286851ea11719bc83b5089883a111a843c3fd088542061869081061d1ede00488830f6d42160988150a10701940aa5081807a078a446c8510fd521be446886ea0ff03a43edc83d0fb536ee3f487d69b5b380c6d682051b7541f6463885c82af1e344d4414d82ae14dc0a647ed8fda173c25b883d10c914ae288852a823b144408e50798f1a2d4a836c79316ad404e7a88225202541a62e28764a06704b481943318ca2110a197c32f0ab60cc2826c71d15971764836452f8e1214ba560c5d515812b262ec873b0e3a0ea43bc4ac78a224132562c50d07fa1472560c57d0bd11ab63569076957f17240bc902514030c1c0c4498f958e263c3ca8ac8931f2afc56385c920f22b142ea81b90bd612ac2a3857b0afa2b04500906915961cec3b187650eee189c33786670d3e194427f898f011641ee0338d9890e7231c439853ea0f31e8456350778e2e1c6c30450758ec641ce3b2866f0c4e1a7a838c2dd063d412e288904aa0df17240c44863914e218a55fcac70f462afa836c73b0ef141ae033815488331c2420c50698f122b1a82ec3af0bb61d1c82e8778874f05cc1d350678a2a169a832c6410cc5418e39e8762a0c3019c0a7505b8bb6416a82fc56909d2177a82ec5530ab6416e1d09006915f144445747f9907a1fe282bc5a50ec5415618f882591762092829c8890fd322ec3f450338242007a814c5c92049409e2dd90258e821d8a801c5d9075e067c2d287789bff04cc1c98dfe9047208c3f74dff8ada17340b888ad032937f63a287430c1137ee28a87430de137ce30f86629b9b14442df852e9b6b1444297452b880e14aa6c6c5c709e611cc2514d858c3e1a7255ec5110a55234e0db85e8918719bc17248ad82da0542046c131100d022e045800b0119226639d886b8b761d8a434c299066d20ee35686b10c1120e62e48764905f0bac1ba4823918e22121d3c5db074e050c0cf46e38ace1434371481f911a20ea40ec2fb06e9206604184688fff17543ff480b918a230a403c5d3071205c40ca47ff8b7a17a23eec4490f8321a43d7c8c510991bf645d886a8dc714840a886a590d223143f3460b8c761dda2f8c0b301cd12ae2dd85e885d31fbc463883885c7175435242af8ada177a0e9c03503a504762df84070a59043e0368807117e1f0202cc6490c8e1572003c71d0ef100060198da7021e3714829810f1b8a001c6da8001054637fa000c10f1b8a0ba46f683d10001001e0878dc50066369c0ff80591b9a0ba46f6831d03ae07146c687fb117e201c40f81e5000e0b8a000c1d7021e37141748ded00b237340198da7095636140008db5055e))) (q (q (ReplayFast.packedGroup 6 0x1df2594c1f5003d2c861c98171110a40fc80f4a0f8f122d4a48fc7a1213923c604990f111e2247c5a98789169d247e48f8b2091e31e843c788f115922d5a478ca0f11e2285c590c3ad2209283e507910d16522d3487990f716362c842d584ed02e20e4c2df882321292ca65078b47169243e427685ab1652441a886cb5707462494882510b83de0952884c1790e8220ba32ec65b0cba1822883cac9124a2c5c88283850746407c0b88b1ea20b440c39d85c90eca189c565908b0ef5440e39d87b8a2030b3c1f350fd801a43f287fc74706e943f62e3904e917302cc45c84b6a1f7064c0b7818ca1f3069c53850f7834e29d287ac0b30325436e0b890daa1e706d44d44b47836a2692507d0f3141e15b45a350f38ace158450850f1a1e21e843ca8b50a1e32d3c84ec79b16a9024e84e80930afa1ffc04981b3213943be314841490b3147442c8494941b28340c950c98c5a1042863c7470efd423621284be8ebf402c847875ea0f311c443b506f8ab6059a81ac0b3032d286620e8a18966302fc00f4b2f8b8e363423980c9882e18a425340c583460314064801e965b172483c906e965710748774b29904616fa0b5c07d02d52c9e31887b2964b0c2c81a83129117218c4454a6f94de1482591c51f14df408444385be941b14f425a499f872605c480f48b98b0e064a3f6c575117112ce3a08764825b155c2634093812628342b98b2c812742740968093218e2cba0a8c13101661fb40a8412d96522cbc84e8b2d21e22c8c3288a0d025a267c0338b2b0b9212cc2d28a6f164a0ff42d887c10de61d8a537ca0d096605cc53781310b4a05bc0498b2f213a2cb48788b230ca204b44cf80671656172487985470f1217ac59884f10ef22c9c1c2841d032a111c42887f48967024c597909d165a43c45918651141a04b44cf80670baa2cac2e490c90fba2c9487985410a8e1e242f58b3109e21cec3bb8b270b4e1a9c20e846f088e423425947dd87fa16c43ee851ea1e7024c1df8b2ea1e3024c59785c91231436e1cb9094a1932cbc049811520dd430e2e4818aa17b1bcc2904b2b8992024c096899f09da13ac85e8b2aa15304c4059814f214f1fa486d4b1d8b7a062a0cfc55b033d246e20e80b31236436a58ad0a90a41246e4278446923315ec2f44853825606323b7c53d02a917862d084a8865f00ec042409381262ca459790a7213a178c2974093a13a06a4861854d21e22c945068b2d0ae62cbc853909d0bc21754264812d133e1dbc537813121ce2c740b88093164e13d4591806707fa1944224884b10a640fc3df819502aa434419d832f1629024e537909d0baa429c2f08b2f21e2430c2a6812d21ce2c740b88a0d0262174c3878b250b62143459685730992267c3b781fd1236246423880b303261fc43f987f510ea1fa441287bb10c61cc439a8421084612dc59886a70e3a1dec58a8385068e4344190831f02a201840f4810710121eb404e8092a18742740d490f1164a16c45068b2d0ae62cbc853909d099204b44cf876f14de04c48648b2709ea2c8c03383fd0ca211243e0884b10a61bcc81f87bf205205548688b1d06762c540b890c2a1932c942d8850d08e202cc8798b1d0e8243ac86450f38ba605c40c987f110ea1cc439a90eb1661439e0bc874121cd43c6853909d099204b44cf8a0d09f613c45918b2700ce15c420e8b2d0ca2111c425903f20fa43c40d48a6ea1e304c4877c0b3112143b63a38778a1d71de43bb83850d4e066425b90e990c61fd2873c7650ec6169c31386730d3d43963268468a1c71a940a650dd8e320bbc37850a7941a427459785bb165a15cc096899f21ba2c94272909b0bca2ca42bd85b11646019c32883fd0f82112439390a710a54376506909d035229bc0988b2f0b762cb42b9812d133e1e243f785e516622c8c2a3873b21ba019c3bc838503321fcc3f490d1077a2c52870c53f10a2111a853c7bf214d437605690dca1bf00dc04250dd81662c9c23986b509851f06224813f8f821472089c13f0225436e3f988611121436629e8444a1af15dc29750d5884a1302869c47709454346099834702a9433e01d8412a16f189c34e412d825a132485b48a3828a228a866c16f219704540c650c5910a40fc0c948c787fa147c247885990b221b2096d0b7213a14045918b2d0ca213e4593841d141a15c427f8b25118e431459785bb212e2ca42ba8709095604b455e8b310bea17dc31186a90d6e3bd284bc5b107fa425c28f50c98f122cc2862cb2f0b764312863c575077d431608a818e965f2cbc59647af88861ebc24748818b7a2202861c32f032904f609e801ea18315240ce50bf87fa3baa85ecb230af617b2089c2ed022542ee23984bea17316ec2f550b7918e427485ac5bd0bd542ce2c384b4a1631cec3bd4b2f8f2a2cba197c385065e413459850af8b7642b62bd85e4865f0e141cb832f163942ae3118414a1531a940a7509b8b6e15d42f2505f8ca21122829c5c3207b04ac3849057031940b639d8776943311c425948d385fa08c419a48c7965a06dc3d08b2a865f07bc175c2eb065d04b655e8db5025a1052462c1ef065d230624b85a6917f16e42f248bb8d5212ca45cc5b70bd122ce01b803b0a59229e028855c914704fc00f489d899e1a0c449c48f096641f442a48918b9e414a441c66f0d3d05ee2ed817a8b9b) (ReplayFast.packedGroup 6 0x15542ed81d9050e4644639899114ce29b456c8c8905520a9463b839307922b545778c8786a60cda56cc6bf190d299e0ec9191050e321c4c88a670aa2154c2aa8543072e46543a4499183b217544c8825d15b926468c8828718ba076412e8990959b0c240c64991990e2b644c89199159a465615486bf19112b362ec8adf0bb6297c2a9855518ee0e441cc8ad7159a0d4c1994adb87322b324c8c5d70bb603d44c8919518b2025c8c94ad98bae2b6c2ca858b18fe129c56c519d8b32466e2c5818ca33331cc6438c3b0b2e15542c5854305fa0bfc17b8c5b0ece32340b4919918dd2b662668ad8a3331d5c0a58a08a32f0d4c87c50f38ac243ca533c5db0baa299c2ec8a6d0b2e162c3c2876514d546562eb85db14be02cc56d5193809603328c8c28318d1463e2cc858b031146360918184a31700b40e75189a312345c6778217197546268c48cff043632e28c4c2130442332a8c3c217043a36f28c2c02f0802210c0525183804e36928c0c4570f6945fe0d88184a2f3156c3bb82ad0ef12f9e2708be6a20b133c2698be897cf135c2738be69f5719bc34d485988ba188c01d84168217158c42c40958216025400f4f678a6a14f42df882303293d4e2e3818c9e6f3904785827d1f0922c637288b09e3719d431582870d3d20e607a84a286ff1cec41c85c906fe27360d8835d07d12066092852c86ff3d9c39d8763220a2b2c00e837f0e361c5c2ab85471592444417a8f370ef618142fd80170d3e45e48be81fb0bde0b2c1fa8011002e0fac0da808308d2142c35a89cd1ea63c6c7d58205103145ee8bd8f231e0208346d4517ba2f6080410c8db6a2f737641018f569ecf1cec8828acb0bf61dec34c91111ecd45de219865ea2d718a431687609b5f36bc10b820b044636726d7d16b043a08146d7516ba2d6367a8bacf1904f2393a724ce491e5a398c1378f829c9345d4724826d1c6945d613c82731e2545a62e286930ec940ee4c78653207544a61898fe7821a0bd21bfc37f0e761dec7b2866f222209a400d91049f930d6c8804f8f840a082c7854f678cf645d41344f658e7620e279bc1b9077d24b60ae8082870718ac8b481e286ff2b2c38d87170aae151c39d877b15921d3c1e2826b0b921d943b1866f0d2a1a6438491690f6645e48be85ef050a40241f583e706ba0dfc1c1831d125a2064102820b1e19206600b89130ca206d440c890e925b3e3c79b8fc91fce07fc8944383a2ee06e4496437f95922b2c38b871b0e7617243b2917d22fe17bc3b191790d2a1a64384877b0cde45a43d9826b0e9e0f141c18f651ece3d7c78080350c3a45ec1bf43838e7617243b18765050a0f9c1838acb0e361c5c564917d22fe45e4135874f078a0e0c36d8ef887074604400883307061b6c7a651818c220df40e88031005a085c70a517f83f6005c804517d86b60b541f3517b906241141be517985120c141f351778f4224ba8bac01b20ed29be2b08a6ea23f158488f517389e217928b8c1bf077d45be02f8660a2db3cac730826f1f0145ae1088ef8a2d3004483b5167834e45528b2c4b722c7160c2df51619cd21c94731515f8ef61df438d8dfca2bb05e40c6515b8ae619440338155111a11228acc6b5202d455e0bc818a88f340243b2418f88f2007a08ec577023904a62e18129031d45560b9818aa2a7187c12b5151a0ee1df205cc0b9017a007a03bc17702ea01dc038801e830b06142c9818ea29f37f4356c7790d5a1dea291c4e90a4545360bf81a0a297100442087ce817f10b405f84c087430e840d0514982e606228a3c1b507d545162e291438d321d928a0c471096d44fe3c48a54a27b1e244f74c2d984e1e2c61651358e820dd2891c5a10ef505060999122827b050409e48bb89ba11c420e88baa00716e489a4a338aca15bc519419f833e17a42a38549200544ee3c4913c833f164c2c883af033e44ea89ec79513e944ee1d78778a273213c3928442a26f15ec28085eca1c3173c20e90e08a7f110c428853ea26b13fc2f551318c061a7a854d00f133d425e88b819a90b316c41fe8858918f107485448bd8e8a1dfa45bd0450f9121c64388bb30f162eaa438c7810f2e2eb22b5c56b17591efe3c48bac8ad70e4c55a44398ad644c221ac50d086a219c438902110e61efc45b815308721cba456c131115a4252299c03f0f65148e03382ae886f16c423890970d9a231a21ac50d0a66148c21b81530fca1efc43988bd086910de21b843f10e622d645a872ea153019c8545133826e04cc4fe51318aca15cc524512f8c7e18f42ae512ba2561302896ca4b0ada3092895c2b1097d18863c48b8480bf188402f51298c3a268c0e8512787fa147a892c7110e262e12891c13114fd3a1e16a828a9c0f381c6bd80dd1d0d43fe0bc90fea2431e04509511f904643ca4d0c065134144760b6899ea237003404251198ac6231a41fc097003d017e30f8760801320fc02f800886ff0d941bf48218cea208288bd0e9097144562c785e4a227285c3c58a12a1070d3c8415111a206172439d87650c4e17640bc83a3202e2b2c337854d20ee44361fc85a696a744345a9510f8c5e1c325a9cb5116a61e045a7510da21a2d643c58b54a21b1e5c3c28b56886b10d4397510780d2039a87cc3a507cd43de1cf83e6a1e716ac2df48f1812606e4478509d859e022a5a3c3ad0d6a)) (q (ReplayFast.packedGroup 6 0x467412e82ed000a154c2aa8adf18f6357419682a106652b7e176919d15be049c08f804f05da097c150801f1a260f4c2ec85d51a2d46ae0179050a32b46ac8ca432d85fa0cb46618d13043231328dbc5530aaa32d417e83349abb07f42ec85db078633dc6898207043e357268bc95112961e2c4a64cdf99be335c1058d1699bf081c1108cdea36b344c1108d3c996732cc65351b38c0207e400f4cff9972310410e8cfea31732fc3a98cd0965319040fd4adb873634121e4c5d90baa2b6c682879f0f0e30c2176c25d07ae0bb41e483850bb62ca48d8919123160e441c588fea317176456d897885db0f5c1c285990aa615542c5918b16520cdc19981f505da0634093825f003d2ca62a98555233a0be4093811f0672097c59451b1860e46728c8c5970b161d8a8c5c5d90bb624c44a88397120141664c6838913753f9e0598c8e87af17642ed83d71fce316461dcc3b15353f9e1eb85d90bb629e45b68d61872e2d6a65accb519de32e41008cd4996b358465a821319ad358610381ff1975357666e8c4d1ab3190469cc04f03f534d630b837c9a67088c61e4d058bb217546828adb186a1e4c6174d058bb217545f28bdd0f162f82666c5d90baa2e1c5c1878b171533161ef8ca6996732941038ca8990f154c2aa8c86993334841038ce698f7326463d8c549933088c10f8d169927323466a8c41040632e2646cc8d03fe082461e4c8d987e085465a4c7b8442088c623482f8b32165c4174c65997e33cc0ff8cda98af0c1c0c64b7d9aaa1d5c6ac4a5d94ba312a56accbf0eaa3332554ccab0ea632ca52ec75518ad1d4652e8d390ea234ca52ec7550ea6358240dc7551a050e6e1cd8cf28ffb34bc3a98d588fc71f8c3fe8cb5042e337a3fec20b03fe332a3f1ccb919fe081466a439b8ea63422163c2c70f0a1e0458442c7961e1e2c58540a38b32162c8d1402785960f9a002c00505960f14013826b04be028c3f181d9058e0a9c15082a9073632e46498cd5191a3412163c2c719ed1f8e051825f000a0b2c1e2802704d616642c587e30ffa33dc8d182c68ffb0f7c1548cb10d92329a3f1c0a304be0014165802704d61f8c3fe8cb919ee2aa48c547fd878a0e6c163c5d70bb6330c8c587fd103641641638c9b019e0374066804b18990e6e1e282a705521b246678c9f23160e6c82c47e3800a0b2c14383e70552165c2c587650fc633cc681875506451f8e36a86c91ab90c8e2ec85d516162c4c3c58b0e83a716642c5885283a3162c2a182fd05fe36d2051c00505960e1412e80a307ce00c62ec85db06a600c43f18a5d072e2b52051c38522fa001600281d10592028c1e4825d06aa0f5a0e8c1d104ba31920e8c0a3059a46b41478cac814700140518c7b004e09ac2ec85db04ba07441e182a105520a9c1918d35198a074c1e98cbf193232345be41d39972074c3f0918a998b32ec64a8cd7191b462c41cc7e114f507460e8800487930f2467983c719dd001664680a318f6009c13585990b2a162c164828b04ba097c8d291ad019e46bc0c68127023e04ac7f3825504a64644075807f00e22164159801f107200144a48943128a0ff46624fe783de07c47f38607003d46be2cc858b234f0be40c640a3a34e028c2ea85d917be1e245ed51a781461764644c78f0f422f8a051c5990b2e46948d680a3234e0dd416681d107af176c1eb8a7787220e3c1c58a7687af17642ed83d716c60e2454143d78bb2176c1c3838d151907460e88cf6814746948d682cd234a32241aa8027235a033c63d826b0aa6155412e8c650146330c19c8cf7005a462c151880319361f2c82840a386560aa4153800519720f5c65f4005805a462c3fd880320921f2c0e980a320a20014648910b193d32262a98555191146b62cc858b235206328ccd199100546ae1ea83d719dd46a62ea85db0246070a8d3c5d90bb609741e151a58b1616640c551a38606063263dc25d18f5468600b8608a3331f2c0514d359a6a34141e98d1c98f7076463d8c8d8baa2ba42ec8aef0f162baa63dcc8d18f5465668883d919e532362cc85530aaa162c0c6830305fa32261998c8385420cd263dc1d918ca16642ec85db0b160f0c692818d0606344c1e9828319ed31962ec85db234217642ed8c6514c231be1cb8aee98cb17642ed838918b70e2c5364c5987320e545424315808e442a0e9c5d90bb60f0c150831503a6335261dc39317352b6e2ec85d50f1a26463d28799186507461eb8d24804f2b6c8ca826b004e32248c88c830c2207443fd904913220a9463249918c6a07a402482ab18b1009e01382b513220a2a5beccdb15bf0a8469243c987920f346884adb8d92009e2a885530aaa150c0138c69051e1d22554c7fb20920a9c15082a9192633546828a7b8092442a013c25d004d07961ad8254804f465463480270ff6412453d828d0522319462c804903c929ee18a828d05923194018831b18de1f8e2ec85db072a0e4c1c38a6d06b62a6a0e9c7e303ca18dc0248d050556324a0e7c5d70bb2176c0e78aa9072a29ea0e7c5d70bb20e5c1c98b7c806317642ed8a5f15b62b7a013c1c504d6074c0e781d1004e00c4308861b190631ec61d8c5b233232328d0cad714be467e1c88adea33314a442c5195932231828c8c63b0bae176433786b6a21718dc0f44ad986aa442a533c0490c6a07a24c8c5530bb2) (ReplayFast.packedGroup 6 0x5a60b3839b000a175c2ec809317a20a4414782931936350462084b105a205a465641cf85fe1d8a0b3c291073617640e785d702ce2f442ed8a9b053227248d68a7c85330a641cd85d9039e175c0b38bd10baa2f7c002809305a2135c0b48c8e85330e6c0e781670bb2175c5e885d517be001404985990b16310416884d7031605a62ca858b01f231fc695827f04f2353c1768cc882cf0a340e783850736175c2cc85970bb60a64548882f07ae29e41ba8293235e059c4fc816905a229841a186a91a3905a62ed85d5038615aa0b3c1230aaa150c0b4816701e646b2417c3850b32154c2aa858b16c20cda14cc1cf070a0e6c2ea8397053220bc623429985260a442ea839916ce175c5b286a909ae32c464f8d51016603e44d541cf85321e3c4db8299051a0b4c1c285d9190e2aa40e789b314fa0f8c1488a86936726ec1c989b294fb0a447f341cf8bae17640e78ba4936f0a644db8a7d155317642ed8c5494fb29f44db85990b2e0e14146829106ea20bc14c82d30bb2162c54383e305f63f9c8128aa913e92a1e2ec8a8716f71e845c44a8798ca324418d8c9494fb26dc62b8298936f1e3c14c456b99520c6c652429985a60e142ea85db053220bc1498291051a15ac4db8789156126de2eb85d507322dec4d786a90166327a2b5c5d70bb217542ed8ab513de30745c280b319220c6c64a83e3191d0a661c285d90baa176c14c856b136e2e1214cc3850baa176c14c8a87072a29f44dbc28d190d0a6616983850bae17541cb8399136e2e8c5ae86a90166321c14c8297193d31a63c787a1176131962ec8c57016631863d089f298af175c2ec87a1184131563d08ab894cb175c2ed86a914c9311e5ca878b172d31062eb85d90bb62a6c5e880b3139130fe08f801e987b329c655826d194520f60e3883c986f15442aa81f100b530b63f081d49767013c041432d865a329a1a2c34519fd2df61398cf696c3469c19c4adf879231a4639826d18c10f2656f8cb904e632fa1cdc3c907352b7e137827919e50f262cc858b031a0f142cb858b060e0f2256dc7fb03a90e6e8ca828f07350f263b183c8951705c484a4a818c4a0924454c03903c51ff611e8d5887370e6c69283d51a250e6e1e583cf1a210cae2fe869e85db3c6c82384a283a3093c16d4005a34a001416582cd235900162cc858b03a2315c00240a39896085465f400585da07441a9825d232200146628cf707362a02002c32b000a07f4051828b191a0d14309c6410bdd12be130825f236646840fd4345868a315410a8cca868b085c699432b85da07441a9825d068a0cac2578ca70b2e162c1ef8cf70ec62a02257c34507360cae1a281d10b32162c257832b2346462a195c00503fa0bb40e88353065612bc1a2859704ba17642ea858b0a861d8c540861307be330c6a183031b6a32842e58d3b0a3630b4614461385da07441a98005065a0c0c8c7432b868a184c2c5859703a21d8c00285510aa6098415082a90fc6192c0f082f7050e1bc43a8832b0c111bee027864503f5184e0028345095e184c05187e3054a1b1466740a381460742309c2ed03a20d4c12e8ccb1a5e34f41438612895f0d1417681d106a6165c12e80050b16085c25786fb07be34f43b187fd15011bee0e5832c8c27165c2c58b7d0ece2a02257c00505da07441a981cb042e12bc0ff834504ba07f46ac832d19ce165c2c583df19ba1d8c3a98a80895f07f46328d591a5d0d168d881d0865b07f465181ff042e32946ac8cae83a30bb400281fd03a2462465a8641065a013c87c81fa865b0cb41a28cb9043231021a2c21f042630f2196ccef1976085462341d1850e07442cc830923350746002832d03c20bb42c58543068a074455e84af07ce0a840fe8cdf0c26335c10485cb188d184e0fe821f040e30fc2e5c45d0ccd12be2a1858b157a0fd42a985970de236d428c8767000a2b6c12e8cef1a12340c67587570c261b9454086fb19ee22a4824826104be0a84304903319aa18cc021831903d90d1600282ed03c20cb41f383850b2e162c3b38adb04ba2d8456f8a8b199a00142cb825d0b161d9c1a286d51a350d162eb85cb0bb217542ed8345175e30d455b8c2f183e30a44cf87350e2a05c409b85ab0ac214342574b61870a175c2e585d90baa176c61b8cef1a12340c3ab8727199a2ebc61a8ab7185e307c614899f0e6a1c540b881370b561584257c7f10fe621d43dd84af1ecd2b7e0fe866119be34e463d4a8b95161d5c68d8221040e2df43208ce29517348464c82210c822df2540c5d90bb62a045b08bb307322a2a540c5d90bb62a045c5839315752a061cb839515012b6e0fe8cf31a22088410f82071a5e312c6ac8cda865b43e4176432b8bb217544b9897b0f1625ba176c2ed05420caa176c2ed065a32b2195c32d065632cc00247498f0a2f6a195c32d065646445548d0486570c14196874904ba0bb400285d90bb60cac1ab83c319590cae0fe836115b60cac6564adb994a07fc6514749994e0cb61968749233a0c1c8c88ada8e932b7c8ce832d05da09ac2a885530aaa150c18183072352033c15082a31986350c3a48c9b0c3600b4048919906f92b7e1968005233a0c0c1838c65232233440ff8adf19cd33466688adf8ea63412196c25d05da00142ec85db233a0cb48db83c31aba46d467b432d85da0cb41508cf6865b)))) (q (q (ReplayFast.packedGroup 6 0xe8c66f85e89a7b01946cc4d3b83b23a1a69cc455215534ce0fa83389a570d3c7e04d258cea1a6a690c5fd0d35347602580829a37293c1fe8a389a2f04c487a47b58b860c143da49af857e26ba689c71d0ef92cc62fc86030d35288e1bd8a22958f10a423540bb81762cc23dacac70f693446313870c9a07340c5854d098fe61fa462c4d05885a131a681d11d18b133fe39d876499ef11c405990ea99df025c15940cb8196007a298c5c30a6133ae1d1901699cf06d40c2411382ea044a671c3a307d12b660ec8ad889ef02b427b46898d1202842494cdf8a8e43b266ec6290a65336e44784e320fd335e26184c7084a142a45ecfab117a1a6a66ac5d90e8e40da657c3a30362048c1ae8caf07ca0a4c86347b58f6a14c25b1c131022a43ea546ccbb0825264e328865313252a0e1c6838916c529de53b8a831519333612e85bd0baa3332668c4710166064c87484b4999f16f439d87650f721a3c34a870120ee20ec3bb4ccd876e439c2a690ec8a5b16f42ba852c9997122c7c94cc5877a4132661c5750a5d32ee0938184997305dc0c54cb58bde187c1954cb3851e0a3419b4cb19c9e146c70a4caf8a8e41ba656cf7f1f12146c75e4a8387122a0a4f0c4e509c2133c4f044438a1a16c443a413f827e110a655c4dd0ca21f72654c31306161ba417a4ca7818e4052652c3b52299328e1da900689ef13dc86a43b1876244221ddc5bd0aea04ac6da414382860eec8024ca18b62449a541c38707162a0a62cc57321051f762b187dc8e5f15cc397458b8cea162a0e8c0f703a10e3e1c78c589937135c882492d806e24b264cc21b230d29be2d58a6e992b10e48964c938ae64342191c5bd0645074e31681d2992318ec2f74c8f8b7245ca646c5c922ad28ce2b98a32990f171c8694b238ac216ac5914c7f8b7a31ca176c57505d900c60d9803098f715f48b8419f835a067a0c7c4c5098610b40c74c77837e1fb2639c1b7206110c6028844f0861224e2388892913b11c42da889c98cb0c4c18586e90e191cbe38983470e5d31761fa85c30a5b04ac2964c5798ae1e7c3cb894c98af253c3d28972989b06d416983ec8a0701fc2814c47836a4632620c5c7031530f616b828a924f2474493868712b930de0af83ec974b17245d1d05703152df61d683ea923b1a0c342891c9033170c40c44a187ea0fe42504b658aea16dc55e4b6187f20fdc27c80c309812b561fa83f70c0217ec2bd850108c6119403f866090ff21fc6d68211043a3c12554c3f510312a4627f84a2950f1d342d34a7d8bae15aa536cff51f321afc7fb4a658482078a52ec5a50ec921fe7018f7104063d12378cdaf0de221fc78082151b6d26ee16590f8855f019415749b78b4a1ee21b7c36f0b4d26ce1d283ea8ad717241fc85130ad526563a085a6905f0e5c81a48198af220623a8c73b0bb20fe428985c902e6169a378cdaf1b8e3c4c1018f508a5318241eb85290f361e9c3c78973129a1824378875112f1206e12190808ea30dfc1d783a3070a2b24497896b127a242409b881b09ae1d444b2481b82e219c23a8c3f509da13844738d8d12b51bc620c873b12f119de1d483e88ce3447c0ca45958b9215aa2c5c2850d3d15ae3a0855582f2169a2a1c2cb1b8d14a6304896d07af1e8c3d087890f2a25c44a5896f07370eb41bf4345928a0ff44a4432d9f561a6c3388776864713e40db85ea85db16dc29641d38a52105a0b3c3b721d9028e31d86770c1100c62de8ac0800b00c414c816707da00140b38031053206c41f64005800a0f5c1cd81d28063028c14c8167000a0d6c4c7803107be30f2018c58b0b2e028c14c835b02ce00144c783230ec60bec2cc82ed06ea00c2191c5d90baa0b1c1918b110f2e2c32051c16715be00140b380a3053232d41ae835319260e6c19640a383fa059c2a183450c8245bc0b3854303fa0d1432083d7000a15542f780a28aab17642ea8b5916aa1e2c5a840a381462b5452e82151035028e0518cf28a870a642a1835306ba0f5c0b3839b000a0cb619681d383a623c22a1c29902ce462487c87fc87af059c56f429982ce0e6c002809305322b7a176ccc31a4a09b467b42998b32162c8d1919d0a860bb40ef80050736024c0b391a905fa0c242aa83d70b2e16641ba82a907ea154c37882990cea182433a83f50aa2154c15082a70c962a0432e80ff09361ed22aac30905fa0bb40ef80050736024c0b3856b07af0f5c134867505310f5e2a985970de217642aa85db00360a6433a860903e60cd41e183d71a4a2df463b456b86120a64131856a8533165c2c58767053115ae17e85970b320dd42a182ed0cea0a9c2c591a903ba077c1cd80050b2a047c2b584a30d3d15ae2ec85d501ea30dc68b801e8a8700141cd809302ce329c655827318b90bb6002854303c618ac1764543807a4672176c58b0b2e1d9431782998ea234120b3c28f02cd05a622e84a282cf0a640b48167052635041cd85d70f121aa45e6429982d2059c00282cf0a860bb4689856b05320a3466e456b94ca0a4c6a04543859e0b4c0b38169000a0a4c148828d1a82326c66e85430bae17542b580b30f1e2bf22b5c6a91329150e14c8d1305db0f8c656416982d2059c00282cf05a6175c2ec85db051e0a441468c9b19ba32b41f18d130532266c58180b314d90a661078201041a34f46618a811899) (q (ReplayFast.packedGroup 6 0x89c5f88c1f0b5e1732113d03f110a15b426c84b50bbe16bc5fd41978d5604b63d0879b175d02c635a80af825a1df2031c7a10f1e296403187710f1e222c3d084ed032e40fc44290f321ae30aa031c78f09da06442ee80cf03861dc42b68131111605c41e285c70f4225d44bb8bfd00ce40f461585ab21e619c429185691112223c5b1838507260cec8e08813109e1fa43ed80af01620f9c8b1814f00c60ad416788f1022e03a4045866716221eb432a8809088e379420f827903da089a81ed03d0ee31e848df44e98a761dc225ac4e9016612d2445c6ab18d120be85187b8845b02bc1164197905e46440cb482f905e308486d8a42832f05c40cb8193072e222a417c0b302e220bc0c9888b82622962355c7a10d5606bc0d8888b1fdb1e9c4e2488b82f2425c3a086ab0362171c3d090b30bb215ac8b487650d1a41dc3bb86a711163fb43d38bcc9fdb17648804fe99fda3fac35c8fe8a1671aac0d887a12165431e1538374896f02cc8c484b6a12f1e8435581b1218d222e3bc83850166136444585370a6a43ac2c39096896b107425a51a189b20662863c7a7239942ce3d391ca8d671acc263489197c21e4c61a456989b202cc2b485cd083a221425a907d1121419e1db90c69c2310ac6534d8d84ee38b24f1c4ed13c5322670880dd1d4129be4cb806715e11aae3d387a1216606d464485c702f21d1c2ec910d22ba468408a91cd20521d948b486f30d1a41dc5ea8a6f0eee135c5e685c722ba049c0bc8747234217648868d8d08e61aac27986af0812419a8e6c79b17c1322685981b51911472e3c78be2a3932f8c3c28be0a167171c2ee8191038642cc3a383a321fe46bc1f382f922b9471e3cd89f0a1671e8485991c2a38b1e6c3c78a5aa3871e3c52c50b3832217740e187a121661d048dfc79b0f1e30d2859d1bf073e05e42e38375216606348d08301204a46f427685dea3831e3c6104d0588e634128dfc78f13e542ce1cf8fc90f1e2c4485989f2a37b16bc2d58c28a37701948dd406380c604640a751bb868605525b1c13111121fa4442903f16c542ce44487e9026215b4032814f022a45720ccd07d207e02cc0cc81970a7a42ca8dcc13103310cde2ac8336a36f049c0c6505f87fa417a80ac54718ba4052886c5132219443e887830aa36746cc0c651b588e6130a88ec6990ecd032e239911d098d031e06380caa367171c2d184a8a07b171c81e51b18aae016a8d7c2930ef546b605988b8a353228c19b4113823e044a45cc8b90a7a12e25b1cb63029d4236033800089df11cc277908ca3370edc356510188e61abc8334359874a0d64880516388e6172434c87650ec2129c277919a896b1fd481f8863110a458c25a519b8b4a16848cd818c91171ddc3bc86a7070a45940cb85850b0e16fc44584b6a34f11cc27786b52119419e304817d20cd28360598a0ca34b064c45c858520fa22142ef51a3825604728b2c7f5207e218c4429164a34304ac8ae519fa06a128a6fccdf91e7a080c7b4426384c6007a50dc6290f650d3663f919e86830d041a68a1aa33f13fc62085a30191466e25481d3807e074a597c389233d13ce2798b2ea32b04dc1c6819895070e445414d338956151c5654145828a34ca8c8c0ad2039463e8b587b2a3170edc80b4abd8c52189c55e488d82a62234844518990ca1fe40c951878c521a72295c11d060e14aa2fec5fd0d3945ce0bc8c40a2e3048c8bf514d8b46062a629c131201e064a02bc05718a5437638190dca263061465d818b0256168c25384a30d2e105a896c131026e287a4eec9e713a60ff44ee40c98192128a171c4ff05c544a682080e6a0ff41fc0cb51278c3a0df2436c3fd10da28662658a18a23f20ec837511d8a96169a207c40f16c934ce38e8d32a1570fec8554d6187323582436c86d220b15942d8851ca02b405483b467f8cfe169a092c5c3024a063266ac0b308e233521d9c71d0766431a874c5c922b9421e38387010c11225644a87c890b71374843449389ca028442d8492a09b15ec8264cd5833243a4882467f99aa11ee33f847a845b02c411651099f9a122c730510589a212d287dc54d0eed43e62de81b722ad22be2ba88ae89bf137c074485b81ca1f6c42d50d584ba099434f50d18fa6039a855c11505d9429e20e90a6a01b423c806508383de0d5412950818e621dea249c4e501421a1c249507fa082039256cc2c915b114e62e98538a0df1c743bb453988e202cc2688cd1032614e482bc8750fe102fe27c80bea09b13d42f250378c3e197a087c83d008e043a632c3130c4e319281ac5a3031940c6383870110754056385904a8f6f1edc40750118e0a1a543b3500d8eca1d8c37f900890db218c436405980b207ea690c5f51a412a1e303860507f22a1a803c5fb0c02197a7e0c06909be195c3ee4f71850a1a827b3c35b05b2393a7a2c0691be92c9e0208b269e0b0ff47744ebd9f7e433c6ec4e87a2d61042727c1b907d93856305916e903b05e42e48741157e0f7c40e90249c0736ec0734db582ee430a6d7c6270b1536b608a90109abb11843334d59a2520c326a8c5f70bf21d32459c457116610526a7c687057e02847254d418ae604c40a94bad8bf244c224ac25b0cba3502248c4910b0612525aecb5d072e0e4c5c24b5d975a0e645ae4d438a8e152419a4d4184b6094c320900c99bf) (ReplayFast.packedGroup 6 0xff46fa414b829606cc170c1b9012506ce0a58007012a0f140d9836082970d5c0a583b105c20d7c1ef837e87631e7c04981b114261e5c50842e1942a1eec1704357800e02541ab809306c206cc836435786ae052c0d88a1707620f1450891e111e10ec65a981bf224228521abc14b0bba444c83682e18362024a0a5c149012a001c1b083e307be052c1bf91d321e102be05680ae8297052404a800706c20f1447881b920a62d4a003c3530296001c1ab8a12800f47dc04a83530126263c19d90531692159c0038a7102620ec458f8389011a403c3f989a50fd205540358b3318fe0b82003d1f706a6024c0a1800720d9050e0d48142a1a302cc44790d0a3ef14741a980928d4b1a940a94c5382e2314a813d0270f0e1e345aa502796ae1e645ac451d8f3a1e8c5aa4095a3ee0d6c049909106b6024c3d1851d0b760254565873b0ef61d94337871b124a421c3dc4a0f941e2d5c3c78b4e941f1e845074e0380ce380c03c479f8f3e1e645a747bb96a21e945aa46398b5a16fa04ac0950a3b0d6c1afc0930f460b863d38b4e812b0d6c0498095029629c41e0879116ad07a62dd81a922a902561ad80930f46174c0c891f706aa0d7c1ad80930b760e140fe833b124624944908a13162e05048138b570e760edc58f808d0fe21fcc81087e9104a10645a4850d0ace05543dc8765012a1bcc383902d20ee1c3c335868d063e0c843dd8b3b05c2011c31c85b103d2147440483ff10f5409e1aa819106b616ec3b583c3204e0c1c8ae51f7a3ee0d6c3ce8092a3ef2d541ad814b8f46024a012c14b004a01ba8facc2d03d1419611b906494cb00e453250ef807643ba8f9c30303093b8676e8ee10e5a3bda76ec7270e4a3b7286fc6030d4501862198084801301840044187a1be061a8f8c41d09aa12e2669cced19d20c64669512399e21d5c68340af8d6a448c05743db835a0efa174c3db05d20232414c5c902f220a425951ef80ce01e41ec80e6a3db17248aa51eb8256412a060c0c1194947a60988349201d479e0dc87eca00b4014650c54913d1278e2e48ca08aa3183c4f144518aa215142ac854b225e093c2288662a3cb479477f82111bf147960e5821d1bf135c60148d70a3c7187c34d40cb8bae171c06551cd93e61e144f5439d8f424732175c39d05d60a341f24827a08619d44138268a3c31c242e0909b16ca1d843b1862909361cfc34f438d871a0e245af48b7916e02a26c7ce1d01a2363a421c8430151477e0b989012045477632a89d08bfb17d42fe4581a3ba16047ea86b91fad47767ec8fdd0d9e3f82807c0650ace403c54542278e5a089a8edc219041a3bf28eccf5d04023caa70ac73b1c29089e3938fde82c70ff4113415982c605642ae4ff19fe23cfc30a8f389fe3187430b8ff0874306b41d051d78b7a459a839c39f1f91279e16591d293cb16ec83949c193ca27044f350738e762264839902c93cb1e544f251d58756069c1f251d383720faa845c8990b761d043b286271596422c80b49e98b7a06a42f449c19382474c4f44a5d8b9229728e9c78913c927068e9839b1381474e3d189e4a3a341dc81651cf873e09a28e5c45508214726135869ea30f461c3d187a10f122f7a8e0cc571297252c4b7879912d920e641c81d494ab0a1c54049f594aa294c3c08a5093df27bc3c5879713e927be4f7878113d946b6009800d0105469e0b0815f03091bb637386ed0621117e22f8666a0d7003412f81e2812b40c444c40798ae241aa039c1030202062c0c2807900e602521a6c5ad09c6177a171c2e30699468e1d7837ea32311f428c83fd151a365a560c1bf158146366c786db1b31438e87185aa835f06bc8c6411b820e046a8c4c42708d1461e8c387910f4e30c28c3d1cb17b52ad655887891569348669085eea2b71e848ad51658f362ada8adc79b161d447655c8785156d443e3ca8ab2a2032adc3cd8ab0a1cf1e545c150d7a1662c243c78b10a1671e843c48b0ca12f05c409b8393033540f60db87ec9a37183c41e84011082202233fc161010509c61388d1a8a7b1d1c2ec867e8a6f14dc29e844699df33bc13450158cfa09a279bc5db02e6443278ac06921c138de2de85e49b1b3c24791820b1df506860b981a084e309c46c6826d04de39926c6c2711c9609e479b427184f609f41388e409a37346c6c68e2904fe3cda6c6c2751b19346e78a8e3704e63cba259c5c909653286851876496c741f481f8a0c9657346c5204b158e3a1dfa541c5bd037217a253bc1a92009278e21f840091a7443c18740638f42018c0d891ca9173171c88e48918e3a1ad41de877c911f41f481f91ac91171fd48b288630a6a12e2409c0b3207e41f40cc83850efa1a9c45c47c1a3921e7c44840b18bba064406781490386018c1cd80b08ee32a0c53b45cd836a45ca2d5c563194110d62b884348ad313ac8ad443789a610da291c5c921cd12d612388d2883f135459542278ac61f020cbc5671629053e8c384a28163018c05891a70162065c06787a1029e089c26c89e2844f40fc44285df234646f20a7c1710262107a058c1970ada04c403181910bba033c0e187a1044e13b405887f3207e1fa444285df0b5e46f45fd8067029e04541d686b50ef61df43a29014816311cc0b881311516064c1c280ad0161089e0b88131044e107e0c980b30f36307a113d03f110a))) (q (q (ReplayFast.packedGroup 6 0xc844b281b90b7a337c44e43958b6e2aa2190c32112ce25943cb878112c625a41ca819f12090e56190896712ca0fd429689610dee181c2fd870d0b7a06e4434892b026e174c389801d05ea00443008017006223dc48c834712a610d408a88d306b6244433280890cae01ac702432186420e6c4b4432190d224ac49b839512ca22044b18c7b11ee15cc1a381b915061524190890502e20d5c456488192ca0e6c3e048699102258c4b288f110d2259a478c88112c61e5c4b2488186a6220244ec78112d122060dc891e90d32b243e0c78b12d11eee30385fb0c0a180429445978b3a165c2ae47b78f6e1f0461847b793222f943cb8bde837704c40dd479f9cb61cb474046a58b76179233bc8351b0914d620e83fd113914762b186a50b550bae0698d6485c3368c1048efc82af0b3c727413984023dea049c139194501f61a982ea800f1e7c0ab800705c21e34049807d02ca1eea170c79f02ae001c03e8b370af61e8c541809282af01f4848879f05c21e7c3f68157000e01f401885bd0bd614d433b8b4d168a13e427889a90a3a019c3ca8cab1b5a2d6233bc789000d14d6003807d0ced055e003807d0f3e00c40ab85350cef1e2450b41578f3e16f426484d502ae17aa29ac0070f121e7c29a81570fda1074003856f00fa26a45a690030a3a1e54328843708e20ff42d88b59027e1ebc08a86f30d022cb20abc00700fa1e7c0dc81b702ae024a29ac00700fa1e7c0b58677035206e429a416b80ce15bc098891b0e5a05aa33bc00700fa19dc3c48a748cef1e7c2de85e90a9201f453b83ab2122024a29ac0930f1a29d228ec00700fa2842003c79f000e06a4003879f00fa147481385bb22a91476049807d000e2d5c3cf878316aa0ea61df854906430eac53b431f883a1aa4059911721e90b66056907e800f29c43cf800716921fb403e8b570f220b820ccc57120c1001e03e8b570f3e14643c8878301262d542dd8c7b142623c418f81310ace24642648b33000e2cec27f84f1134a2d04033891b0d521b6c868400780fa2d5c3c18b550f3e14643c8809318f623c42dd89191666284c003847d07fa393c5468199134a019c84e8d96833301f45ab87910126001c3cf82d31c9d01f603e8093033214720a5c99f02da01e203ec3a903321e7c003807d16aa052c4d281c120061a848528b3a829701f43cf819f14e20ea41e2814b0b722b0418f8a1309e22d040b587ef166505ae059813109d6429c03c414b80fa06645aa83a90f3e001c3508b3b0d0606e476f407d87521e7c0cf8199064201f429a82d91636052c50a813100f21f9481f907d083e05ac5a3854715050b660b2879e82d71e545a141658af62a0a0a5c19916361e7c1d48007037e2b0463b85b9166a1edc1fe867680fb06643cf80070382400c89b87ed0f6e2c6c59a83fd10d228542be8ac10b22052c333860b05b201f40b591792071052e003879f0382400c89b87ed02962b042c8857d07523efc81d82d900fa05ac8bc82588297052c867816490d306643cf81c1226e2c6c3f68b3520061edc1fe83a9000e21a44c78667207601ac75e48698f3e07040038b188cef3b6c86484110c463b821d4c79f03720ea229ac795134d0ea633b879f110215f45098535000e0ea458b8343059e263a1d4c5490a8e0ea44348d1291032a0c3cf46778332001c440867713c922063cf8199068e00c450a47b78f2a2cf229ac79f0372001c1f644238b722b02190c79514e50c7e3cf909b11e217aa0ddc57100ce246a0ccc1bb0e761e7c2dd8199110206dc2a3900320ea40b20ccc79f03d21e8c4d28a7103322d3c599419996a22d04059879f0062284c098892112461cec2ea87ef167611c426882c521d61534387871d0a462c5c1c68b1f067e46540cc8cd502e21fcc3f28535084641fc25b88252376027c04e8321063e442c16f87b696a31e7c2dd8b4f209a2cca5a7c79f0062284c0988b4f163e02343f987e900f20cfc6628b16969f1e7c49283b7211504fe2b183fd0996107409f4b4b88c2142a507c1b507d9206e40d830c8f3f1e7c50743178e7a0c5c5d6491f874a0fa23cfc91f03761e9c3cf491f923e1e7a59fd13910c1154601485508f3f2d3c3cf8b510f4606ee1cd809282d706ec0b54b1985b20fb24d0cf57042e3d2a40fd1db1b651e7e3a790f0876301ac40f435f82e222b20a5c03f0825025609991ba800f001c1af8007012a0e6c5074095a1e2001e003809502960f1401883608297052c04a898f012600c42de8a83123217ac3cf845f20760ec4801808b1632268450ac79514292c6650989a1934236621d8c7ed166a16f448c8b1b207617ac018898f151a2c643ca8a13167601ac1d84b3596921e545a54b1b96661e5459a4b199e0a2cf24f2cb170f2a2c623cfc093012a001c0188a83029616f42f589190fda1e7c58b8b490a1a2ccc4c78a1300d604cc2af845f207627945468f051675279626484f120da2d045ab871521c11e7e0a580070f3e1e248368b1a8f3f16f42f584c901262a0c2af891900621fb404a898f08be194c4f2900309e241b43cf850d0f761c4c3c48b3ea22701ac870506d91322d4e1838184967f26a450b8b4500ca04cc87049e58b7a24644c7865301262a0c2a387ed151a27943cf87bb1e0a28463c48b3e8f771e2459b479f8f122d321d8c4c90fba0d5e08a81848367) (ReplayFast.packedGroup 6 0x6b604981ad120e002447f83ef120e0eac48691110f4a24020d6c00911fe17540d6856b121506b60d689010f32024a0d6c5d5001223fc04985bd037215ac66f83a8835717541fc85130b7626520d1c0a11cf1064e110821b1b3d030632a90888127024c004893d0326242406081a522e5064e0608009127a45cc0608093001224f40db86ab12d903063dd80c10126068c0c98978834706f456a89570afa256c1fa86050bf612ac4b983950d361a0c85f896a832706f42be8783077e25ca060c95b001224f404990f912da03040da8192818323e4004893d0182064e62b82990ad50306190856d099a22243f48093001224f4060890905a60e7c1f2833b06ae4212049c09311ce002449e832102f2064c0d180ad01660e8448441a3801224f40c9839f01261f043a38979037205e403e892f0036005c0d190050199068e1d0890907323a2a0c9c0930baa002449e856b0f821d1c4bc89730f0e2532049c009127a064c484817f012602b41da8ca50346156c0d58973034e25340b3878712f106ae004893d032624242ed856a8127064c48485db01260c84004893d035a23e44b688e709b206ac46583b5202d06ae35385db0ad625cc2d785df110a41f48a0895b0b8e10d43a388ca8327024c1908009127a006c00b8191019a239c47c896d03561a9c0c8819303863f9c2b58c56835704c405984d9111646920c9c8e711f206ac4bc80b30326327c2b5878512e5064e47388f90356064a0d6c56b12e506ae0bc84d90bb21d1c888910d12e616a42e385df12b6221c23888570d120974492409391ce002449e832107ea024c48480b3006225b426c881912d643cc442903f111e46840d5892f073246544bc8caf129906ae35383b303271aa44bc4093801224f4490896d0356024a004c6050c0e18042fd85290642064c0048535063e24248d189790d52181430086b718f60f6c0d6857b200e255c3f6896b07ea004400b8eed1dea0ff421f895b1b36400c042431f832614d4004832102e21724490896d0372241463d85eb123223e4264895702620e6c4bc87350a720c7c4ad900311cd232e3c289788a6b1eec01880090372064c19080110036005c47c85351bf6255c465819f1212400c4738085019a019c0598d7a91970c840c98009037214d46fd895709a616f42ea83630c0a181c289860112f21adc3a68a870d523cdc0b7890902623bc418f84ff11cd14d60c98009120a25ac0dc85bd12e60c8430285fb12b61a6c34183f51232401c4ab853507fa1b047f9486983821fb2210c78112bd0ffe098900e83270f5c1ff80090c0e17ec2de81b9120a2464803842103261c3477088cf1ded064e00481b90b7a24640c983ff10d21cb446588cf86b61944329890e9197064419083f50022006c00b8c4d1db603340428e891b2202cc21f88e090d300241ff8193037216f448c90070842064419080110036005c77b8b53189a393c06680851d1a366405988cf11c201ac3c4839b059e245a210c5bd0372246400880170de61c9476e835b011236645d184208fb316940c544218f2a23ec4ac806b12290ffe8b8800887df1e5c48543ab8f16241a1d4c90d0f02242a16fc19f0751064e00483630a26064c2ea85bd03720b7c0cf817307530ea454342df85be1e5448542df8012064c0dc85bd1232401c16f815786b6055a16fc1b90b7a2464481865118f623bc008801711fa02241a7806b1bb21e24836890c8327064c3d08906834317248b341938012069c0c981a105220faa0c9c3ab001102762de89188013064c3d18008803b017487240098f76002401888f88013064c3ec891115aa239c19084db058a16ec2bd886912d6232c1b183ef0c0a181c00e801b0bf6005c3c887ef13d225e44ad8909019a1cec23885b111920e240b880b3026213a48f4876516c6108483f90eb0e6e1ce448986810d3e1f4c42a809d0e3a123c07382c905ea24bc1ff800905be3a6a434c92112da21a41fa870916c924862ee87ba9237142406447d98f761f640c9891b0f2225e248dc7a303251f660c987d90f46255a3ecc1930fb206dc48d8d3310d1247e2de83f507f218142fd8a910d35246e0c987d9036e24441df8547055240b2488c19310d31e743fac7a312e51f663ec83c1194229da3ecc03106421f643d188f88fb3244404687f30fea1fa43ec88690f46239a434c4d510d124463d1890891ef1e343cc897a8a6304ac29848f180d637d2431c06b1b310d1637b89488327064c46e83f50c0a181c30085fb10c614a456a9007128606dc81e9003068a3ba2469c2ed06122d92431c19311ba2534328894315aa0f5a0c9c94d0642234c478803111ea23dc2ec83f90b76144c39d85a702de136c008801723be02cc098816b0326250c3f987f50fde21f4431894508e2450444c90eb0d821bcc38e872f125123de47b894c920b15d462e48f78f2a253a478c3d71299234e4a6878912a123260b8813119a12276059873509b612e2440c1711a2d18e61d680268a7311c40b885cf21b61fc43fa844310c622ec4aa44e9826214e225cc7f911921fd443186a9072e13a425c44cd899a18e2434c131016647ba3e0c5d50b7a05e488643218642251c3d189648b6f05e41e144358bb605fc8864321864210d44b385b712c6195e2ea856a8b6f2594190843512ce44443e0443592ca10d43cb8962886b)) (q (ReplayFast.packedGroup 6 0x5fc0624ae989820022566c8350d392b160348000957b002405c4aa98b9e41e2531c68114b90f4653183d0952309f47104a899faa3cac1028f5c8ebf17143af4a8789e242ea53ec61f20c929d63ce89f0934b0af416289a494e70ff454e4a718b8a1cec8b487650ec61a3481891d094c70f641e78ed087a33b341e88ed8942f135c5914a158f3a30ba41dd02d0d1e41da269c6b5001220ea164c2c9000d030626980c082cf059c2a388be86671c641994a1397ee1e245fa4a1199ae141a432c5a10b460dd23edc58f088f16843b140e789d615c403380b303761b04275841d23e22184432884f0fb6111c36d80e6940716442d084a293cb037476649a98f362ab24d3c4c70011268e2de81a90bd526864d08c090f2a301a4d0cc0713421e2460549a193420e6c5e049a18f46301a49dc93b161d266e4cd89a11e5a09fc71a49a184f609f4731499b9cfe3d0c13c8fda932b08146d8499185162af4692498f886a0dba060c57100d603024bdc97b131e09b41378e68931f45d47c4497b9e663c641398e388e431b9c39049718a8a151c325496f87ee0fe425f800892d325a44b78e3f04ea39624b7c27f04e63df24b4cf751ca609dc7d84967a02a1d924b2ca5d2185258e72e8e4304da38ba3c6c5b10f19258630e88388dff170439e86ff0ec50bce179833892bf13741fe8490897b12f42b049598a9e1534199495588e20eaa4a9c2b501c6035c644494b9de63bac21d8eee928f0974003409381260efa4a0c06714c524fe3a186e70efd24ee3288af292731e244cd4937988224d62d28593228524ce3c18789161d24c63cd8b1286ff24c4584878f22b60dfc5884931a1660dfc8ad8795161524be1ae835b011524ae4958219043e3c4a495cf7b042a3c8a3dcc34d026243121c6c38d14fe0e1c544433d924a280c1a4833d14391dbe843908f0f7111162b8884f0fd21dbc22249298c2a00bc2004925924a28145018a06924b2494567834715d5249619f8a0315a12486315828914ca126c49049238f520292490c289080a411c121846a865717d4195410f8422043a48cc5c5094d043e011810e8cc318941218660922f171425145618012453c35b4439992a10e42b0856714a124563cd8a508e8b1d0c3a2883b22a1195e32b8db292271e545e2491181061bc2487cfbb0d723ef2486c7a1156d195e32b8f5e921716442f449078caa0f92481c62b22a5053e0a786a0920336fc1088f828caf087477e43b594fa0022062c3b50189121e24386571a9923fe31191ca91fb115c86748fb84ee34c247bcd531abe1ca468c48f384e63362477c287000d23863ab8d56919f166c288858d164e101422a84a68a27145428986750c561822415c261000d20361a8882b1019121e24284869197186c1be48c78b3a43ea424c1e1000d19fe01c82450cfd1f3642487cd0155223e0ec8006911b2ba43d08aea9117081c18c8ace911303ac68e48878b3e1634566482186061f0240cc457094d1f4601d8a1a8f83167c2c6818c8d1310cc04545a98b521a22266c43f09991ede14e87788f6b12c43ccca7b101e1f4405b47938afa2f2232bc48b1a89121e2438d488b531edc2d4878b0cad1e362b18ac48e931e443ce8c348d1316a45f1874917c1195e3c08bdc8193171c06445df8bbe139427089ce8bbf272c2768be88bb71e8c54e45a98f6e1e4c3c68787185d15f63d18c1086e3171c253436f86e20dba194c719065115be6588e448ad715ac7d186cd1f4915ae35d86c11f4114e60338df4880710fc201453593460df226cc747233513360148d1a87b713741ed43b3883a0eca09fc5b1027d06ae2b881aa85c716e4171401b803643f2255c287104112863378d84892706d465d447b80ba35c20a2c3bd028910de5b08008886b026c23d43ef894200221f2c57111190f6e2b2905e87af171c89843b9857e124a1d9c563086d0b8e0db82e2875716c488c43a9872235821d0c12b0f690e5613883218516001a18fc5c70b861eca176cf230e4a3c9a16fcf2304223bea0dfc1bf05be3c441058f3c85bf08140ff8f98837f3da47a782171dfd06b60d681bf2026088410f8db6837f06b46d88f4b04463d5a0d6c1ad037e08241058dd8837f06b46de82111ef506b6103820f041a371a09cc1ad02723634103820f1e2506b60d689a10426086c7a841ad9df63be41108f00827307fc102813882d7185c8c1400982d61eec00481b902f22c720d5c4d5118d05ae48881bf0cae0022049c54720590026049800902d61e8c498416b8356064404980090642006c00b816b022a0b7c49990070ade134c32887bb05da033446c80b3118e06b474642ed926615bc20e81c110d2400c49c843712690b7e049816507ad06fe1eb809282d7024c1eb80090356024c19083f500220bb449c85bd00622a0c0dc88f30af617ac499900709921944774816b07fa23641718934835b06fc47941ab812600240d58921127606b42de8f3705be24c41ca873b063d0e56049800903560b7c498878d12810b7e0d68009124206ac49d81a90b7a05cc2ed851305bd06ae49081ad0bb6024c0d5856b12de0e540d3878120ba25c21cac1ab124206b42ed856b129506ae0d68ca1035a06ac1dc8a76835706b40bf81ab01260e540d4905b129e0e663c08950872b024c0d6817f035623da18fc799127d06f6389813310e5) (ReplayFast.packedGroup 6 0x13bc8c34451a30e0b4c2d4828505c2093c148867505ca11448c3861f0d3a199c86b845d088e245c23b847505f6337c3638b44986f03840698ea881d719d48e780eb07d513be2e3916709de45fc0d88c3689df19d48d6808b239e13bc8c982b298ef430c646809904d12d6665e8cf104de31c2170d18718ee0b845ac90d698ef461c1678cd721ad1bbe63b8ca11f021bbc6f14ca181be03846df4c779c821bbc6b648238cea473c04b8a148417082c4118f4c888f1714223891698c30e74816871b0e2e18ac347852897df2fbc7c386c11f052fbe36486db1fb9208e10588231b652f7670b8e5f0a3639a232bc6570eed2eb689f8a509263069c0c2488d926222325d1cba30d8e1b7c7c34ba39f021b247ec4b5986b6094a5a6d0b107392d167b18f3104023eca0b4cd5d02d1272e3d091c292631e3c630488da27a27aa0ffc1ff1e9a3e3c7c142e192620b847a6483b8d2a20ea2f0c88d0f461e9c58444518c3e11444e58461092e1782586c64122dd19fe15182a1142a0f9c1f5804f0cfd28665ac8f0b1b7e08747c14a15975a28622adc55b236124061d68c32914f1cec8a2450b8866142a026c04d114d082e480820b04123792498c2e118ee3c2a3b9c04717dd14261d6837e81db00e45a284610a12021c0768d048da716443b245e1898e14222c8c5910bc11ade10880f3194519e664a83e31945190e33c86430ee61ada163c2c712622c322d4cca1142a16a41698a150b520b3c5a686d3186628542d483ad0526344c3be871b0cc12d363698c33142a16a414983ad1a2632c4668837e8da728542d48a5d1746430c4f183e107c61b4c1bf8c9517ba207c1f4815d192a207c0458461169930ce61991bf18621e0c6174c338f121e843ca8c329a27344c7ed86bb1fb933466ae8cd09a271b043668fe099bf47647d64cd7903e0f8c7658d9304063b1a66accd50f421e544f64cd5a38e27aa5eec5a91396017c7ff8cd08da732c4369863b059e45ba50ad1871eca0e761ce8bdd142a2f6a5eec7a317b9177e27585de903f335440f8f5499ab335410191db1e3933566d182011ba1334666886bb1e5e3d841018de699a33d8c79882031bd11b4e3698fd70d9a3f52369c6d30db23f6a658ccb11fb21aec7eb4cb18d8e1b4c7f04ca1851a16a264acc9519423ebc1008f2c995f3a441018e96994b32947e784411bc1329621d843d1bc930fe61f8ca501aa3aac1028e90994b38b41028e6299473b1c76582051dc9328664a820f040a3c7264fc58f20691f6618183e30309195e2c887d88423084432b4c9b9d5a383413e8e908423326c10282111b45326e7968de504063d7a64acf5f1dfa086c7aa4c5d9fae3cac13e8e60987f38ec06a8e9681471cf402f80a2969f16442f245a98b522d3c1ca8c5d1f0a1b347c18c3f048e0aa41f34c77840636fa62ecf85230e1b347b28f8323820e543128c5785521ab250cca191c8116a661a85a8989b0ac47e44c3597460e520ffcc3503fe082c7964c359dfa085c7af49c7938a1e544e345a9969e0e5461a8b4f0b520e5433d82a90d6a1ac40ef8560873b1e9c1ce4bdd8f2a2f722d4cb4f072a16a461acc3f186916a661a867b0c76189432f86b705520aac80c85a8987f18947ff45a98b52451c2d489ef0daa30d41f38ead04a2035c6f34c358daa1b6c7ed419d836a03ea09ec13d0339302e3c28c108ddf038c06e8e6086e70dcc37782f4976700e45d94b4f969e3e1444ac6bb1f0d02ae0488894814f2a1c2a28c8e8007029c00180aa981306dc8014c078f162aea5fbc18521460f7c3bd4bef804601b25f4c3bd1a252f7e1ef8184979306e40c24bc19c2a461a5d6cbad1ada034c6c049ef93de47344f84bad81ae03747064ba38ec20c244f14b61806205940454823844608247af41f590460d32089c1f502252d665ac8da304463cb25acc217042a3792170c2e1042a07fc6d94b57886614125aac8391ec12d4e1518f6096a310cc20a417d82fa40525a7c6d50d923f825a6c45d0949225601180d111292d2602280d9016d225653d8895014903b602580ec968b11845a24b47855a15824e5c4611395139e27684e68227044c00f49298c560a245324843805e210c20047cd805e09dc24587cd125103b60768086968b18ec124909889cf138427349cb81ee142a273c4e713952d0e13582da955716ec67f4aa3997630fa4fdcc9b17de137460049f789ba27624a0c94113f601a44fb494180ca2502539caa314e62aaa4c2caa5155e0ff454f438b871626123a6c17120ad19f633e874c966b019c2b8884f0fd22cd2506c5d310ea1fc442f8a0c88eb11d482191cf10c92d061378ec695233b9c5488ec6967f394c78e827d1f612cf62fc90de96771a143438bc6966f19546cc4b35a1b20662075c0eb056528666df80d11d3921b64368b3f1431282e34790090cba46224b7c06700d2282a0c7c96f031d0cf61e2833c8807183c2014929891624a200dc01300352cce219919089731cd425c41bd8ae606f2464c4d111910c5e18b8760905301748f2474b8e9620a2596c38923d106ee26a81ba9647194c49d42eb9c0e363c06b82ea8e171e4452c43c187821ab2207c70b081d2c7e3c88c2096371e444f9411d97f604746074b1994ae0cfc5c349a79bfa1dfa3a2c3f707f2269a356c7450d592c5e275908c82ff01941a48154818b))))) (q (q (q (ReplayFast.packedGroup 6 0x392156c2db05590d0613589a4850f0d04143447588ee11d242dc56310b522ce45988fc9127132c449434b86920d2a2efc0cf0bbd2d161178bb296030be40c2492192422c9a57ac7a1170d2ba60f5827095771a6469d478b8f162e1a49dcebf1f2e146c7d347718ee222440044585960224ec8448af287731c9c2b440e5857e0284059847101ca0ee43e9858516c52a263d189f085d30e24174486d87fa158c20e886c91270ff42d8889294f30edc8ac487388e21074265887310aa123a52ac1711419286622287f293f71e0c5fe470b8e1628b2449c41d112522a63d188a893cb0ff45548bf089bf019c26f49c38ba604dc3899001133d22a63ca878917c91ede3db8a570f062962440cbbd0f122ee23b8c3bd0d59191632287950f062f8a322c64517c90e0e3b883829047213c06047b78f2a1e2452d476993e61e0c4f846fb956e1bde3c18ab88d6f1e543c48c228cff1e243ca8aba8cf31e543c48bfe8ccb28b43ca8a2e8c8b1e245f0432f865e128a309c051205517c615f85ef910241042b041879eee3eec3688fb8827b05cc09e8017030d04f60b9818708a2002c025813c8b5313fc252456189b617c22aac4e509d62ed228ec5b502e213a21a5c14906960d0c5b4450985461bc225cc06b0a39100e7688e2301ba36521d4ca6118de2b5a1c8cd9113ca387a1c1c38318762db21c7c2ad1391066e0b884b903350ab6156898687070ea41c1438b953a019c4c44383871e29e21b9c6f713410b6e1c8838a8347139434381a2855b0e5c4da40e181b603846b1429f81be382a14ac34b124908f62de81a914ee15242f3423b8b7a06a486085e6847308e40328069146908e64e8806b12fd085e5378a06841725bc57a419d9d26034471940eb8866199202cc0eb054601620b4cca5104503268db80c880b303ac1468169073a082c0b48503142a08e407585a9230e016431588a90d1e067463041698472082c075816918660a541d6804f07ce0fac49682a517ed05a607585a9047608e41cd90d70416223450a804f02d20a9433f821705420f9c1f5892d02c246b411e85c50d32125c00381eb16b21d042aa423d993e284211cc23d073a03ac11c823d052b082c50a8cd4847b03ac11e9187054a0a84858423d81d608e4105829f04160e6c50a888c842f34bc6798217197d08e611c8294847708ec2d4861301d508ee11d80eb047a08dc105829f942a140a11dc0eb047608dc14ac2a107cd01662ec80eb07361cec8bc8295118e2fa481685e11782151c50c804f00b10a5639d839b01d616a433782ad033a1de402f85e10e3a1bec50c420b841603ac14f82db05a60a545a642dba30e0b4c14fc0eb04160a7c16d82a116990b6e8c3829f81d60a848a3420b854a03aa0ffc3731cbd07960148402833b191435a8b4681d707941ce819d0e76082c0f280eb0b5207fc1c1850905b6178435a8e15053e1a642838503187e2a22284c5a901d606740f2820b0e7607fc1c18bc10d6e17821c1c66f05120e0c3db41ff841607940ce85a901d619bc5e085e103fe18ac35a86b100121dba105c1e5073a082c14980ea89431ad40048c56841707940ce80eb0b521ad425085030a12141c10545098d621ad4337869305521582281c5030f423fb2281c9c30f4627aa250c0eb033a1ad435885a90cde1284154856100be1da2250c0eb033a1ac435a85a90cde0aa42b086930a06240a143ca2b068e2d9a0f2c19d0b5203ac1cd83ad0d6a1ac40f28287059e0b2c25086790a110a1e2d480eb033a0eb435a86b103ca3f242f7420b855605a20f2c66f0c5615820cec19d230e082c62680ea833b27ec8c3820b033a079412283e7055203aa0f2d187041627ec14381e48aab15544134287833a30cc2d480eb0cde187c31d903708c20a1c3b7419d93f6461c50a819d111927ee8c382cf0415208e7ea8de3087e3f323b4c7690dbe1b647c147699f021b6c7ea45b797ce27ea134ce3b1cc635b42668e5e841716a40758c9121ae0a4c0ff862b041600e43b4416982d230dc13444ef8b8e467a1fcc1730b6d0a1e1fb83f915d105a62778e0c81d716a433a80eb02d2208c6758a55050e0eb431c877d0e360d6c2f7c37f0bde07fa52ac3ad19dd208e0758b4d054e03ac0b485a9073a1d1433a902d20ee017c5f746c7854e457a134ce9d01aa3e020b4c0eb0b5219d414282910e8a05a4411862b0d8e0e6c675826901320b3c2848f71192a0f8c620482385221d14147915e8d8f03ac1478b4c82d3187c8e88d8481d705a40758bee89df390406d8e6082d330cc2779187059e16a4315828502d113be8c382cf230e03ac33c90d689770c14181882e88a3004c88d43739efe09bc79442e187be31da128c595048f12ec21a40eb8b5203ac52a82510c3e0b8425585c5230e0dcc123828707ce208c507888c86e70a1c33a81e3001a473c0f583e7060a4092170c5a91e3603aa128c5a901d60a1c30f8243095605a60f1800d007a03d687481ea81d716a40758373230e1144170816904a20fb427780f5174513be170845116962e8a1b9c699186505a617084511aba2e8a075c5a905c2461c228861f0cea001c34e869f15be2d642e280eb04a20f9c8e783a50032026c04c85a70eb60dcc18640eb8b52187c33a869f0d3a171422882e1230e13bc075809b02d2199a277c5a90c3e19d434f845105c2) (q (ReplayFast.packedGroup 6 0x4752145c115104a41c418542618ba61d34545425d80ea2b1a013c073004d08e647e84e2842b01cc31c420b87262aca0cad13b0ed10476165811c831313ac130411d87da01ce08e8073036a339c1838ba4823b04740d391ed00e5054e0a98bb0823b0d6c08e415595ea2ad20a9ca591822054c5c4411d83120d740398215023a05540dc87ed077e42e42bd845f16c23a1c33485ad128237d44c2878914e5055608e8189156a062457a811d842a06241ae8073032a04740dc87ed077e42e42bd845f16c20554165820b10c6281a105d18d0f12082a0aac0731d0e055411c82cb2319055632987891a7a2cac7a28a38823b062486b835d0312065412e816d051601cc19d811d186229441cb813121b601941ff87f3184a1fa40aa855f0a5d04761ae8189032a09740b6828b02e204744e5428b842a0cec86b81b38f421e3c52c82af182106560c4835d00e60a2c0dc87ed077e42e40ca89c10af6117c5b08e8712720b8c49c899317061e244ef89d500d606ca171c2390cfd0a2e0c4888c842b01cc34c819507c60a2a0cac93700e506261cd807282db31a45e0415396420d320a0c78510e104761a98b5d017304c462c816d032901ce03991d700e6069c61983af13a501ce1a98073028202e4039811d11fa479c5c0411d80e6479c05c910104ba0d7405c8153226601cc19d8189185e2ebc4f88dff133e04543f9903f0fd2221403c834d0239062612e835d0172054c89980730b860cec0c4899f06b61fcc3f4821513d62c2403c809517f2157c29583a10596264210ac99f0ada16bc2df91c6831304b45d44153922a295a05cc073017205060958ce6817301cc8f38b7b00e6479c3d0910f06b61e8405c825d0f2a04cc4f68d03175502fe095818481730d743d0879514a501ce1ae825d06760d6c2ee818907160b5c0da8ce7092604541818c3d042a01cc0a080b9170101ce08a8215226602e40398ab08173047c08a85bd18fe0b8c48f8cb903162a8c0b785a3017e02e407d810100ba13240a98b0515e2438c57b415387ae14242b381530fd6214427985b1097213dc3998bfa8a132fd44838c1489ef14342b381530fca1f9c3f5902110a2147c4f284f3980603045f543d797422e9a039c215087230945848ba9185e14342d9807317f201ac32a84b902a630343f583d709e621442649089183501ce617873312da2c240398c0d1a4213dc3f2815300ba142407d44f782e2174c81f8aa910ee425c60d846f09ed01ce2e384fd00e508565038a4b14a231fc1718667146a28f4546865509ba0ff43ee8f95042a3cea1c5c1890bba0d6c1ae825d067616141c58b0f156e2ebc4f88c2917ca295a2c2c35b04ba0cec4d88b81143a2dfc5af8ad114fe0ffc1c289e6871706242ee835d06b6097419d91330a8606e42de85e90bd602745b0854708be161453489fd13121bdc1c58669058637946e3875307ba38143bc85a5140116161ad81b90b7a17ac2f4845f0abe2d8404e825d0676161435b82cb10c729bc8c646b7847242a435b467f8cfe270235bcb371739161651283930b0919fe4ed89d1132606ca2c2ca0712fe0b0c49782390cce2eb451a454393d629446128b0917522f9455841898f2a06241ae8ce7060630f416b811f022a124c0da835b06760fac2a185bd18fe247c19185eb1466132405c83ad01f61edc02e867f0d6e35043f588510b0a1e240608bfe8a872fbc0c4c5dd06b60d740c484e3037216f42f485eb013a2d843ca845f16462dcc5698863143d06262ee835d06b606243ca8ab3131629ac4ff81b90b7a17a42f58b6100ca0b0c329845f0a85062638985dd06ba0d6c12e833b026e06243ca898d06ba1774389813703121e544cc811511e231040b7833b0ae622b41c289d385960faa4ccc35d0bba1c4c09b818906b6097419d8795030a26360dc8bab13da309c5f28b0a91e30d742ee8713026e06241ad88f1161626642de85e90bd602745b0845f164641ec57948f186ba177438981370312097419d865311e2263461348f186b616f42f485eb013a2d8422f8a8d1a7a277447889d2931b2ecc5f289ec83130d6c0c481150f2a294c4c08a09149a26340dc85bd0bd60274329850d0aca13c42648a371e2a29120c4c7b706b61e545298981141206e42de85e90bd602745b082c30ca606242a3845f146e16943bc8069174517761ae825d0bba1e845f38bef85ae06d45becb7d18652f9e8de85dd087204b447e8cd50b7e267c8b245bfa07e221427685be97cb0e4c1ff4bc18f7e2ea25d9cbb317512dd65ba8c1117d6300c09987150caa444a5d0cba109722e725d9c79517552eb632a8def17470f746e34815902a1faa5c5d0db02623422438c8711751272e4e58bac97071e244c1428b8ec20c14145493392662c424c6c1b9130228fc52b81650fda28dc7e08a4c927324e44cb45ad931a1e244c445218ace1482271cb7b17010abe09885ad09c60aba37dc6fb17012dee47e90e68f03302c60746fb970a1e045c1467f8cfe1bea5a3c2771f0107860f0828a95eb1e3c62a4027873e009a130c2c3220d07860f082610c11269e88e8797180d23f63cd8af48f0b177443888fd175d0cce199879706661e145c44993932647724d2c6b91f391e2e3c78b7a86671e2c5c542ef85de0cca47ec785176121b60f982a5134d058e2d8816285b7132c43640e5899e) (ReplayFast.packedGroup 6 0x177600486c68147002405145bf8012457a0bec00902f916ce0048a0a878300241e040c5801203122d7c00914e116b6004883a8b5700243b7459380121ab2194c0090651163e004875e8177002405d45858012421a26cc00909b1098e00482628abf002488f4543801240c203bc00900ed14e60048cce8a5f0024451452b80121972294c009211d147e004903288db002483b4449801237f21edc009209d0efe004902287170024236417b801205ea10cc009201507060048608803f002400f406b871607048018219182201ac3ca8c1280d70efc1c581c120060864608865109ce2a946238a41026221a44d085630a1a42e47b384c909f22bec602806b21c21c4c1ed8b7884330efc43481c120060e2c4d085630a1a31fc623821921723d9c26484f90f1228f457b8b7507b70b4c4d942198382400c1c5878304310e2e2248789077e070428f838b109a1124328885b083a1e5462383db14b6291c27c90b887b70efc0e0851f07162134224865110b610741ed806b06463d9c581444983820efc01380070d0e147c1c5884d08920c8c6108893083a1b0442d444983820e2c42f884d07fa158c26e8c4711760c8c5218f6715fe19540358448871740841c5451f877e21a428f8c2b188e21a45258323182a3d9c45d8b051046218228fc3bf09ba139c0e08869188e19443c48a4f155e04c41918f6718322c1c035834f06ae0f921dfcc7f10d2284c1df8c7f0cf20efc63f89fb17f50efe27385bd18fe070480185d5004e0efc85c85410abe13e4291852917e22fac5fe8b9d153a1cd40b8851e8a5307048018c7f0a521e245f64529838242e427c8c7f0a521e245f94529804e070480185d5077e15042918c7f0abe139c2de8789173e2a7c0b8851f0e62209c3b2451f88e2173c2d8850d10f21bf40c2818b022a42f44db45098d82379210cc789181d0806284827b0432376c1008db8843308641018f588a13147c284820d09ee3c92284c5091e05147e6d5850984fe359c713820d1c55108662e842104f609fc719433386661bea27bc27b04fe38aa279c29304e1135e5118a52886f026462044219e7e09e473c428b85162a421fbc43f021d0fd615180fa87df1a1c3428b7687b304b45d943a1998e33242d3439993c20e6426b84db13b10e664f089d709da30021b9c935000d0d160dc90b880e704c48dc83a10fe60f6484940178b7a06a48a44011907e002600486050c0e18042fd89050a510026004879d0012005c3fa4009802e0d144a7802700121eec00b86050bf613da004c345002e00444758009129e009c00386070bf61c3430286a312ba02844938e84802310dc3dd40098f7600241918345002e23ac4a78027000e25cc3dd80110c0a17ec34e83ef124e257405080731a9e078c393823f1cb10d161cc83450f2a009c00386850c0a17ec00b869d0f7600241fa860106e613e456a81c10cbe252c4ab43738f760fbc1b98027000e239c05087531cc90d161cc834512990e66279839907ee1e544ad43f787ee1eea1ccc7bb002e18142fd83990842009c27bc69d07dd1086210895a87330e644a644f389e61e544a644f38bf6005c23e86050d36181c3868027000e24747f1837b0bf6005c23e86050d361eec21b8027000e181c2fd80170e1a004474280730142078c83988d886e70dcc4ad44e782e606a458e43f78012181c1fb85fb09a62a1a1dac5bb2099005e1da86010c0e17ec3028529001216ec826801107ee005c1918031010a139c2798a8709e21ad427b895711ce2c5c47c44f78f121e8c4a844f392b61e8c4a244e7801218142fd8027037242d4278869f09c7297458e43b58012181430386010bf611f429485bb209a197c1918031076a138c01381b90d3e25921dac6010c0e17ec3028529001216ec82680310022005c1918085076a0fd43d1879112ae239c49e88f912d625e426e83fd00ce1d446f0890907aa286404644e38022005c04283f5129a25244a188f511ba19441fe853880e7001c03982708973168c2c984fb094512560d980fa89270edc87f42d7856a0b5c17844798b824042237c6bb0d823fba21ccf6f040638021ebc5050d490d761ae8f991f421af47d1435d86ba1b3c3618fa486bb26947cd42f194da1b2c36b8ffa85af1b1436e8ff885ab1b2436a8ffa859720a46fc82f11b4d0abe1578e0904fe3a52157c27b04f2384a145c28b04f609e4712428b9c3609fc76442159c3a38841368e1a80e70a4c1488744804f009c16b8073141d07662c7914c8367030c55e41538e86437208ec5df09ce27dc4e7402786ba009a05cc89d1515009e1578073137608540aa811d0362272c09882cb20a610e42e9888d0b9202e40138073078a117c0d982d522fa076455d8385075e1c043838d3b0d1e054c6188ba912da309460690db0e2a1cd41eb8495113a14342d887f90f8a07cc60d8261083609542378b4b2255054e3c781528367272c0aa888d21ae0d0c0d9854281730d7405c8215055e055205cc35d042a009c1658073111a414c08e81b10f42272c21c87bf026205c44dd8b5d224a188405c8a8b068e435c3f988ad03b20a2a05cc0b902e21efa0d9c0630365117e3c58b8087ff170480643d7a11e11e21d7d0631ab10e8689491b88227044c8d442cb86ba0b2a1c5c3570b550d760dc811c85c71e3c60942cb842a30ca157c0730596))) (q (q (ReplayFast.packedGroup 6 0x85c4db8c4107c206c40dc82b52206171c8b383c5061b0c340aa888d139605b41bf806300ca2e2c2f78c1c861b0c340aa888d139605b403180650bde306a186c997140e2c240588a6885730cdc6ac4217804e19d415c829105ca1a5c78d8daf0b1619cc38a86390cbe40a4314829303620f8c0f5828d0732284417682cf235a119c00082cb042d0ae678d80270cea0c3415c85c92392189c1d783e688f31c9c5ac430d857219d401384790d2a18ac31383e7074a0c3215cc35b0fb61f742e482b9060e409215cc6750fba18e401387d30e2a01640d8865f073607ac04b91ad2392187c72490d7057222323f3c2a50de11f7634b80268fb7009c3e98adf0d2e1f5685185c921d206342cf86fa8fa719d4013862b01ea1a523e2c1b900b11efe52487a11495184e30983e305d91c9e633826d18bd0bb611386c504f20bb4393872d1e8d184e309802686db3e0413c8f10861b0c341b68d588f7709b4718472396160dec56e43afa0520e941d743378e3e0cdc3254193844a064a17ac6cf0d861c8a088c11105e90e662648399203604723d7c78b03c51eae07a84aa8f3f34641078ce08f1f3b7c76b827f1c3d1e2e01e818486a31adc2d3405b8a9e152c28b805a83cf0c6c0f383508f0b3f6c6f382251f611dee0c28c41006e0efa3b7c62b007a078a3b4c3e305151c963be877b0a8e242a27bc4f7167d1c8e7418fe104f23d22339c6970ce61f6c374c62723911b163628e810e4e395a362c7250f3d184e4bd87251c9117866e485cf84fe35a2124c7af0e4609222b0c6750c561a5227bc4f71cb209e47924227844e3ebc3928fb489871bec14544758402207a157c2af19350ae615c84751c5208746b4447584f23a3c0688d9e87630d241d8437f86fe17821ffc4cb12a90ed623a8026872f00d4893434b8d8a009a19ec6e9038109262e7887283370e5c0cd40ed849203b2190c06716650a5614a833d124a0d2c516405b80b6007a14fcce119ca1d5c66c41db8b3a166c1da88e11a59036e071803307fe036c6be412783b60c82070c0e30002036c0708d7c81c70a7c071411f824e047c00f4215898608541398b408987085476782791d89130608f812700210bce04b80110a5e0bca228ce7904ea391a20fc4c50986151488a43ff81c2254c01943b59aaa354c2d340e192a603821a0c63b07fd0cbe2dc8433019e052423984f1162e0cbc0258612814f019c09880cf0682107c3c880a70b5e3082053c4330baa033c0a4847309e2029c6478b170a8211442ca82f081d304c41da8bb901ce2f340748bc5092311cc0538c8f09e2151415584c081d313ac03382bf0d0e028407487d50fae215c3f4895f092206648558bd4876b0ed43f78bcd01ca2f1220fc5610fa640fc83e841e811310cc044435d88921dfa109c2131b8d036e06d80d51ad10a7e06c835c81c73224071829e8ebf46646d2474d92561d3410e8f08897b127446042b1856212f23a8c71d06711d36111892a8cf711b4833435d92a632240688e4685e319ec4ce42d786ba0b5c36882f08e8b192c0e043c98a862262135c26b0791181613586048c1309ac304460784d6181a3a1c26b0f5511e61358b3c800f11e4003473584d62ba2004c009000d009e01380068bfb09ac2fe471584d631da389c8a7000d11d613584748e1b09ac461417d84d605f22d9c5b3000d1c161358acc8b5b16b400346fda28a001a195c26b06551bee13588268def09ac6c2414f84d6053a0f5c26b03d519de135867685cb09ac172431784d60c5a36bc26b11051b2e1358a648d8f09ac40d46c584d6473a35bc26b20291ab613590b68d47458c00346a195b2001a29cc539000d1a7e1358a8083a309ac0e844af895e001a34ec26b208d1a6613590428d231a44003468f8d1e001a144c289000d076e0ed800685070a0c0034285850a001a12fc25f000d078e13581e2859b0b34003469784d61a8234ac26b0d4519fe34b80068cf31a54003466984d61a7232ec8b9000d188634c80068a4745ac3828b64817702ec0c741e183c2001a22fce5d1c86258c13a8f1b1cdd111e1c487f7100d0f2681484b30c4e220c4638522863b28941bd8a5684e330bc1bd8ba8814703d4013800704e219d463b81b901460e6c86b40a3a32e009c00380f50146197413c8273079204e4378831d02c23b1218ec447004e001c07a831c888f009c00380f504e219d432f43c9804e001c07a865d04e609e41528f1701461b04724431da35a207457440a3961a199c3348027000e197413c80f504e63be4138861f196e19d41e4869f0b8a028c1f38f09073e08344138d9f0eb6118422e8446814703d4013800704e219d430f869f0b8a197413c82731df20e6c1e480a315d2473c8128f0d05f63c1c18e82e188be1e2c31040a3996e009c00382710cea187c34f85c50132025c04d85a701460b841594669804e001c07a8271004e181a32fc027036a31da32ec027000e03d4138867500b218e601381b918ed180670e82751c4903d601386010c5e078c006830901ea278a304c1eb12cd181e33387ef1969180601387610c56078c01e882e8adf18042b7827304ea39d4742851b1c3115be49d827f0add18163f7869e8c0332b45ee82771d863f4428d8fe28bf747144fa43ff8cf60702004c00907fd044e004811283c300240f040c78012031a2efc00910d9) (ReplayFast.packedGroup 6 0x16c03f859b0b1a12a44d080ed0a2e023c07c8505018e166c03f858d0a22004420284a900b6268407685050a960a4c26340ed890e31e4642848318f901fe144807f0f81016e02d87c0811f167c2c6818a80b7016c144807f8ede08ac121854b0a9a144c149864a80b70a7c02d8d0d0b1a167c698818d051a33844108d1905060c24118831905260a446ad8c9d0c6e01240f68809158622c414783651a7d016e1468283045e1f042a6854f10420cd42cd858d0a22004420284a90b3e167402d807f011e0c2418c876701da09fc6938c4909162dbc5bb843f0732076a076c5110022101463c80ed16ee0ff45b9422f8f8215342a78821066a166c2c6851100221014254859d04820c243b382830d3e023c186823104fe1d5c170408f98da09fc687407f9a1609fc635405b99b209fc63140118572023c02d88a1011e016c34e802700221d3c288807f164d016e04780410c6208bc1608243048214542a5854d05220a4c02d864b04ce0702160c2c1045e023c2888b27061e233c12c430f8b36163440c42c180221d3c2554231991609fc6af422f802214440478b270a9615041158231045e11ac24d82c1004e1f041ac830901da3212160c511011e2c9c118854b0a8208bc23584fb00221d3c1ce4011910e004415cc08f0a222c9c2cf83031ea50046008829f85fa1f0212ecb6b068e28ba008c01111de14440478b270b3a004432e802700ff166c2c684a709f60e72008c29f056a00441ac82b904ea31c2008c08f061e04542a6869d053e01042888b270c620fec28b854b0a9e150424d85130cb611ac12e807f045e004419a864b203a0c5c1a082c10632342c1398c6a8683343c1398c6c862f23cc63142c18e860af415f89c1135a26ac1a28a17135d0ae615a835919090a7e047859d0a22152c2a6854f0b1a150414f82b90d3a0c5c490839904561d9c68c8d0d11ee0cd41608ce0862f023c14f82b90d3a07f42198d0719da33a468086e50a2618cc32d8cfd0e52183432c88ab0df10ae614188ef1a010a7e14f8d0f19da0a0c13f8c6c853f16742c686810ece14440478b270c62152c2a6854f0a820a7c34e82b907321b2c115846b066a13ec170827f00b10b866458c6b19020d0463142c186322e1a15cc681062d0a7e340829f004e16742c68767011e0a0c4678d0719fa1ca45f0429f85060f54678408f8866023c3e0830306120b84013888f075e119422f84b5053e33e489182b90916319a15ccbc715f20d240918a3e853f10cc04787c106060c24170888f075e119422f84b50d0221242cf85150b1a0b0415c8221040e076c14f86411056070215cc2c108be0b8444780270f820c2404783cd05722b8a1e6c2c10866023c3e0830306120b8444783af08ca117c25a83d3079a349c6918615057203b44218091054e325a160c433011e1f04181830905c2223c1d7846508be12d4013843309820f4c6938c7109160b02260c681178e2bb4110821f098231e46a38c4f08c2121a260c483091631f46408461187112d60138d0f19da345468f875718da122c5e382c195f20b043e6446585c21f04184859d0b1a23bc3b3445f8f820bf4181854d0a9e117c641895888bf0ebc1708849111e009c3e082fd060600f44778d311a02346468683d308be222c670445f8a2a0fbe28b84ae875f0b84141434186321ca45c3430d9a4e34dc6878d2d18e233642458729041e2bda170c7c105fa0c24181854b0a820b841cc846912520b842a0854b0f820c0c18482fd073211a4120808f061a0d0413f8d271a6e343c696848b0e520a3457b820f19b10d063e0830306120bf41708399051a0d021ccc6250d8d0d063e083031a320bf46868ce1063215342a783350612152c2a0846911ee354c120879f15a10c363e083090b3a16343b382e105fa0c0c047854d0a9e31ac6368c85051a0cd4631831907dd0b863e082e10ede0d646388c8504ea319a170c54d0a821f0418183090682152c23482fd011e077c03f822f061a0d64170851286b30d6447d8cf086b309cc13f8d0086831f0417e8309007a023c2ce85150a9615342a7858d0a821a7c312834108ca078c78d8231096a14ac3b383590b3a15341cc839d09ce1ddc1d7826700b50ebe2cf859d054e431c1c18cf508be09cc69143998b3e16340c5859b0a2e06e428380c714210d662cf858d0a020e740da818a866f0a3c1f4431799e2340413f8c6685c31b5c32542b981da122c6a587571a4d03b663887571915023e2cf858d031a166c2c684a905c214542a585410ede023c23486750a55023e170830906061dbc15c812305fa00f427d84fd08fa10cc28b80ed168a01d4494801f011e1304255874f061a0c5c67c8d0719da33a467e8619005e1b943948401108a1be218bc2731a4e34dc64b861901a64612186c54d0a9e0cd46458c6d18ce31ac6318c8106321ca415f89b085c30ae427d859b0b1a009c254862107390ae62cd858d0945032e10b868d0c720e6c15c875b042e171c013800501961cd41f3801b0df60e941508059060211e4170827319a5032e15c91710eb6085c2e391670d1a009c1e282b505a60b3c0f5871505220a4c147817701960c3215cc2b9004e0c5c1ac8d588573085c2e3802705722b7c05184790df61cf41f383a51ab10ae610b89b718820f843498027062e163c16981eb051a0a4c15c863f194e)) (q (ReplayFast.packedGroup 6 0x243c7dc42299bb232646d04225851a0fd20ddcc5b14bd066e0cd86cf0d863d220cdcf3f0d723d020cbc46d0efd05467bc8f7b087e36f209ec43f0c6a0ae432c411988da045e2508776821714bc3a840ed8d761b047a140e98a9e0892053c52f067101ce40a822880bf461c02f807300621c2a039d18700be01cc053864517c62f143f78c091102023c2738a9701d2039c3518bcc814f01cc8c3805f0f2215f405384e71571029e02f918718122c6c3c887ef17fa1d2405380e70d462c7a039d18700be11f407687910e9216ec0858b1b09ca0b1408b8bfd0af641344f48b1f157211c407280b30262046461585b100e62ec40b885ef165a12dc5b184e900ba2c4435d88550e62123c3b2886b07f61c042d940739856159c2bd89e9157204c42dd8179096640a48db8701231e04f41e7834900e62c4402e85b2827b16ec379817921961b8a08cc05f230e330c3a4411780be461c3a48791022e330c615411780be461c0858b1b00ce10cc16284e50e9216ec23e81490a320ff4743813d022e3dfc7c98dc307aa0f2c85090e31ef23e2c1aa8115062d045e3c8814902162c6c162806708fa1d2421985191d0e04f40d48ab907fa13944ba8977022e37841ea84451baa1fcc04682fb1761045e1fe84330292022c12781fd0496090408b83cf07aa3f3c7e286c1053a3f4a08bc13107fa019c16284e521c63efc7018f1f022e0464327822d15b504f61fe84331da62ccc771808b07aa092c76d410b8f2206dc63f8323207a2ff458f8c2b06ae0eca076d1870b7a017c5f181490216023c0768a9703521fb404e8bd5110204f4190410ba30e16f402f8be30c8a06dc63f8323207a22045e68bd50d52062c531889281db461c2de805f17c6191407484e502162f34826888102a2160c0cd8bd507fa065c379886b20522e5c86d87f301da2cd20cbc06702621e340cb8867022a40fc87490db172d05468c385bd00be19145f180e902162f34826888109ca17440a881bb09661d945cb873121b61fc4221819b17a906ee02f91870c8a2f8c07484e50b7a042c5e6904d110205442e8868103362f5428683fd0b62123c42a903f10ee1db484a419ba30e330c32241518b7a05bc0b88b9709661a040c681150756330c5ea410b89ca04c423e80b303362e5c259867921a9017e45487890f46461c2dd805f0d821b6439686510e562ef42bd904d0fde31cc5e88793139211c401889e914622a6c0988151219a12da02fc05f230e22a408586fd0c420dcc3f78f530ec2074c2c8410ba30e1e8c3c488a90f26042c16081b72186298c1d7410b8f121e8c8c3810b09ce2a6a085c7890f261e8c1e68bd9230e00c451884e500be22a42dd813102164134440806707fa0ee40b1410b8f2613945ec85b10a1a00c451885bb17a211c40dd8bbd0af60f7434786790b5617fc085834f068e2bbc5b6865b0d41042e5ec850d0f2616c42728bd108e20f740dd8bbd0ae6042c02e806515de16cc66e83a687bb12cc3b28b9b0e6229521e6d187198622a21d3c4710ae64574417818d17361bcc0b788c916c614ec45a410b97a202cc62989471735017e8c388a90b761e8c3c4805f0de60e9c3c9868709ce2a6c1d789c9014213940728bd1209a22040858cc317b10ebe8c387a30f1206dc63f8323207a06144408bd117b204541ff43a78f46461c3f788810f1200c42738c0914622a6c4e4832f01ce2f4202fd1870f461e24454805f0fde220401884e7105e30245188a9b022a27240d583a680bf461c435874117361cfc3b091c90f26017c31591870b76392414782ed136e062c41781b705820be40508e5122c20d9473643a7865e2f421ccc8a90e9219121c7c2cd09290e367388e6d0d7239ba1b6c36d1c8d0d6626d84eb176d0d16337846c868316f48ae41ed8bee26720c7c76503da1d82063c0c7031d0ab61569059071d0cd63a086b686632ed42688bb68633036406a8d7704f6359a18bc3f903190996132867a861f11b43bb42fba05205e417d828f22690c362e391b285c3172416ac4b30c110b0604789c8844b330419c8382841f083c1128d9c857310fc44b889b10821f0c2a880a10ee5099e133838d152e0e4c5b44267871a2e5a118c23104ce0a7e1818bc884cf099c1ca823107ba0f8c149872484cf06e410b85b90bd2151c1d6877d05260faa118c3ad045f06e41f4422b8ad61b6c16a41ed8612428a0edc47916b209cc13c8cb6837b019c1f241a180ca17ba0cfc37905d106563ce8a8882cb25fc0b28795130105964bf81650f4625f20b2c08f0736260a076c1152145023e04787910f122712047c76b032a1dac446808f0372009c076868d0e2903b60dc84e2811f06e410b84e280ff03b40b2917101da01fc3cd88e880ff067c46a808f11da03b403f88cd0ada143c1f981a111b6444446b89c311c9067e076819f02cb059446d419f811e23b4564819f11d101fe03f88db034303b40b2c7a511c901fe46888e501da068403f40ed91ca03b43d188da81db238c1f8850f07e603b446a83a711ca23442e9819f11d231ec1a291e71592059446684c9146623b446f81310e22194429f419f8f2a2392076c8e307e2143c1f985bd037223948f389c10aca023c476819f158223444668165216a174c0de88df0992212c198408f8f12239203fc79711d1016e2cf858d031a00f42888011080a) (ReplayFast.packedGroup 6 0x18e75a86c11d65006e21b81ea800b006c16780050f56018a00dc063042e0014315801b016a17fc25d80f520a60f9c1f681a7036a06c40ee868d0b8e009c0f5869905520a841cd8e11123614ac12c805d139622340b68155016217c4052401b80c6001410b802712020f9c181801b03d500160318217004e07ac04c83170b8e062c002806d03b61bec8b39171015e1cec065835b06a60f7c051888d139605544b180b116b902be013806300da085c0f58099062e00142e381db001a004c8b8867706de17f404d83e71f920dfc1a981fb122101b603182170b8e009c33a81eb051a45c416782d3013246b40c5806d00b20f8c37b820f22b61c8a031c10b020e009c8b8806306b602bc1ca830506061a742988185126215bc0da89c105f60872057c063004e0f8c3ec828a80c704ec169813b22e2042c083812d059e0ad402c8027078a0dec05791c513de0b1c032813d066e069c03189a6827b0d340508cda815f0164013837b075a0fa48ad8cd5034e24343d08171063a02c40328c0f0bde1ee40578c1e80c7018c171413b941e0f9c1f681a7070a45c40858107078a0eb44d3814113de47143d08063151607d43c0411b82362d1c730411b84fe1142087cf9b04e639e2085cc350b92297467f802705c20a3416782d30026430c4f180f505be435a083c027020e042c2e48c3514ba0b843b282cf05a60a3400990a321862c2407a82de8217041c0138c2f04e21a140114107821e041c14782cf0526273407a810b0b7e30ca085c0270fb203d414986250c5e3ff411386c51f86135c391827f0d8234aa083c10f22e21e543c4811b09760c0c1a9810b07b208e4498820b020d046e01383e712d20e941d68b85068e272a087c027072a0a3c16782d3051a043c4e68a5d05c246b4861805906fe0f8c100410f804e0a3c4e68769059e009c147805906fe135c1a784f682170c0c5ef4107804e0164083827f04e63e42083ce5d1c8609d473740b58b8a14a405a87010ec502d6294821920d1029660d8789183901fe1d48b2f037501b662083e3019501165708ae315ce224c572404382f220d433d4039899611c420e850d0b620ff4124402b877a042a011c4150046016401585bd19fe08c44e38059005616f467f8023082a0652015c0a500bd008e0158f8500463ab40698e648047008c1558fe08057008c1498fe08047008c3648f84804701b420a82830046379c120845f1685008e773806d051a3d8414184150f8a2d0c1218fdb00723f4402086311cca008c1f98042804739941468f61004611f4148802a80870a4408780d11d5900e60368283082a1f145a182431fb608fc7d8828d1ec2008c732872d027900ae0558eac804707f420a80230056117c5a1828300d900ae011806d050607f420a8b430f8a1f643d786250f09008e7c2806d082a008c6f3802b1f6208841038fdb1ec21a7c5a287fd0c820a8409d82ef03c100ae03680231bce00e41f28ead1f0a399406981fd082a011418182f71d863ea408381c90056034c03f809120a21f243ef87b10236010c0a48082808b0c140fe841506061a742b785311381008e1f28ead1f0a399406981fd00da1a9c20a8045043e088c10480231f623f6c7b086250c820a848358303016a078c15b817d00162ca41a98b15058102d676183e51d5a3994048806d0d4e009c4a3882b03820bdc7e5841500fe3ea40e481070f5a1f3c05a8191055a24fc42e43e5888a379c14883e51f0911160fe806d082a00e468e803100b101b62228f85052201b2222c2b507290d2e1a582b2888700d441c441989622d22052c05903723b9a036cead1e5e39941ca80a50832379c02280d1005a024420a828d1ec2080c2218a7b095a203c3e1806d0866141423e80aa88330e5420c824f1ab910661ca8f2f1fb61064102844488330e54146841888bf10545b0805888333cbc7ed86111cca00b45aa40a58d4e160420c8de71d5a39947eb80d5096200b4048828d1ec2012405b87cf0f52117c7e884850149117e1fa885888333ab47eb8e6501aa02447eb84190406111220ccead083211161468f60888701243cc441980921ed220acee707ff06dc02c43f5a13601621f9c433087e10547e843e584122d4a1eec7470b7621ac67f862709b109b6136916c876b367c13c8d6886db19d4356821b84360c2456f875d03b61d6c37d859506da0c041da436d8612076c3ad8adf0eba1bec31384d900bd09b61b6826d04e638ca10dc6750dd104762a6821a817716dc05d811c84cf0e7438383e507ba180c5ed839d230e1cec7b2866f08321ddc1338bd487cb0f048c343dda30e11b41ce91870e76150c3bb4267952e1cec2e487631eca189c2ec854d0e361c74236821916d220d43a58bc5026e05bc13384e10ce10f3e0dc8b1c85bf0e541f1892d08e908766a789a0841f083c10e42298e9a08a210ed17b043a26546d0421d843a0b7a1e6cddb1baa122c6b543b9805a1d7a1d7ccb90a3e06121d5c62706dd0e9e03385ee85ab16ec16a436f8cea19a21a8c613004d0d2e1b78350813717dc1a5809901360dbc2d383ad1aa10d5e432869886ab09cc6bb433984ea173a190c3211dce3b541398e2486430c8413f860086433b3c13b8e20862f06d462042fb93821efc05889a8827b183c09e421b8a9614543a2420fa2f6086c10742b99cf239dc35c8e7a853b)))) (q (q (ReplayFast.packedGroup 6 0xbf42d2803109ce013c3ff85470af6350c17d866711de045c0cf82c7030d01560c2878b163a07b418183bf05fa05d404c801d07220bac02a80310b7a17a417dcd43052907b60bc81770e6a1e2c0f681e285ef3b047e7851b1fbd0bbe6578d8085db10fc7bf42e99bd23f4c21f8fdc85bf36cc7ad843f1ebd05a6233816901250b3e103837b03750a261b790e9133909c6193839684d710fc049401d803a0b3a0cac88f034d007602f8195003a01120cac19505bd099e692839480eb01d4049426185121292089ccbb022505962128092811f15ec049401d870a023c1de83b705d2226437981e90e7600c40b2826104e209ac2a185af19861ddc13389c10a8e155c54587f10fe6408443e87e90f1a44143978c9301260fec00e42e98f46023a13ad0ad0125023e04789f305d20ef404789f305da09d40228a7485d309d453a89b105d2023c4f9853905d90ba6176803102ca09d419f82bd05de26e41bb82e909ce2622177c2ed011e27cc13a879d07ba27c2176c9eb0f4e09d2171c4490ef1011655588990c4e2b2c1a290b0800b001402242df800a271a16cc005073103a600280e885a7001433242cf800a140a14ac00505290b1e002838280ff001403f42c1800a0fe215bc00516750a66002829883a300140e842ad800a2d0a0e1c00503850a7e0028b6a850f00145df4275800a2712138c005135509ae00289b484cf00144df4261800a261a12ec005179909260028bd0847300145144231800a2b92117c0051721089e0028b92844700145ea4221800a2f3a10fc00517ad08760028be0843700145e34219800a298210bc00515d5083e0028aec841700145774209800a28b2103c005145d08060028a0483f700145cb41f5800a2b5a0eec00516b507260028b8e8377001451041b9800a2a5a0dac005152506c60028a84835f001454c41ab800a27e20d3c00506c1067e00283c2832300145f1417d800a2da20b6c0051731055e0bc86fa82ab25c41924149800a2c645f040118a22004420241418b860eba09ec467012502060408092827737ec049412d8fde024a085c0051225024e04984e7004d024e08585db021604b402f80270f461e744e88bfb036e024a096c10b025a009c01887a3146904b6013813102160b1402f812d027a04ec5ce8b71067e067c2238bfb06ee14e209ec10b0f46017c0a083dd17f5017e002805e825b04b409e810b0f462ff20a0c79d021504f6085879d198a042c3d18bfa82771e8c085412d8f22042e013800509ce2a3c0188a27025a2ed409d810b028226f4198813108e202cc0a48bbb027a1cec875854707ad05260028795177105060028bb9036e1e5409e8bbb01270f24049413b827604f60028880827700140968bb509ce2a3c5dc8323137a15543ca8bbb1eca22643138ccd0d6a164c5c6902d0b5a0e140b8855701420afc33982d9098d04b6248800509ce2a3c0188a27181226f409885bd0baa042c1ac80b302222ef45dc8573025a0afc09d8cff0e761a04349868d08da2b2c816881321d60e1435388a50b0e1b8439688ad022a1f5209dc0051f8e2ee2096c00502222ef45dc87131f8d046e851855e822300143b5805e821f0dec011410b97e200143d18bb6820f001412e40f5891610fc73140cb9bc2122c6b640b582f20442058c42f03f2192a057c00515ca29840d58a0481370a9412a4099836e0e3a03cc005159e1e8c568406b8236043c0114043826201e2013c005004e0e742d79186804f0014013805f0e7617247b287630c4e010c380809880870014021806b00be17643d1802700b209ac1bb8ba88133134c2d6406b8f4e010e00280270b9201ac39d876300861e841334043800a461c01380430b921cec2a18762808700145e180af179611c404c8a9517b6009c2e4873b0ec63d9431385d900b22d344638777008641bc2d6809b070a1c3c5ca8b6702de414c5e9850d0b6202c40d78a2b050e04dc80f82610fe60da482a40b1800a039428140af804e02962e4873b0ec63d9431385d9014a231c02186fb0b5902962e4873b0ec63d9403ec6270cde01f204dc5d9118e1ddc41a846c8133009c2e4873b0ec63d9431383c080fb1abc2d5406b800a461a013c39d000b009c169806b004e06d400285cd042e12cc5be406b804e08c40354027813602641f1807d072a19d410b80af004e016400281a702f2171c0c6836d205225ec37b875306a20292057c1b9013302bc05885c9004e00143048099079d02c60578abf013502be0578005073e0fac1498ceb186502be5418541015d006e8ab801a815f16f42ea807d004e0f3c8ab85a50985026e05a80b1000a43dc04d80ae816b02c4002828f21ed026e0588005013612ca058ce4f051e08ba04dc07d0162175410b85b9016a026c013823108460b3c3f785fd1be6022c1d5828d05da083c499409b804e0f9c0ed809b06dd02d610b80b10d1a18e2058c00501620e7c1f440b1800a085c01385c702f20634058874120520db41f0830105cd02c60588004815f30cc14990168147086c874407d80fa06e405180f5000a02bc058cc330746405c14983e6815f028c002807d01ea0f7c17b817906ea1d1c61940a5985e1aac55b407d80fa0a7c1f4828f07d901f605187ab004e03d4002807d23e6338c8b8878f06660b1c1a185fa81473f241cf8157000901b675786c11d55) (q (ReplayFast.packedGroup 6 0x11e7c9843f1f3100be60480268053029c0494025805200bc023802500923a4406880ab00390126037806d01f6012406580b700b205a2065c04905a203ea024c0cb0092011c014802f00da009423d80fb003a06cc068828d051e0a4c30e8e971d463a947578c2d113d032e0238029005e01b407d80ab003a0ab40d980d1014209341198e97099a3aaa055c06f01f602ac05bc0f9003719d438a8697093a006a024c06f0cea011c014802f00da009423d80fb03fa080c0e682ad051a0a4c10882ef1eb63d8c172809108fa09dc0248f5c808f0a4407d402981f600a47068297005e00947168e3b0406011c0148e0d00da397c30e847b0556399c31b91f4805301b472f80251c5a1874037802f08f603ec01480cf055a07f405b8093087e398c53e8e3b10720a4c73340b781f600a406782ad03fa00bc0368e5f004a38b430e806f08f610cc05b82371c760bb4200847d0e1a20e473340b781f600a406782ad03fa00bc0368e5f004a38b430e847b03aa03ec0178e630ff6412441e828d1c7500a607d801d00520074055c06d00de03ec0b482d100b101be01280fb00de108401186bd052609ba037c025005e03ec037828b003a034418b406f80460c7407d402981f23882012c0ab00da03ec01280f1020a05a2012c0fb056a072c055868101960a0440b886f005e02dc71d8047038e01b472f802907e218ac15681fd048608fc7318e5304d220f421f86350c1e11f4404880f1022472442087c3106e19ac0f2806f004a196443d85b10dea1482078c0ab019600bc0368e5f039e398c21f82d90125032e07d806d005e02dc07a80f10486032c15640f180da03ec0b480f103c60a4474b41e3848e007405084cd036503c606780f11d4e3aac1fb8e9681eb00bc06880f50039073e07d862b04860b6413b82c0820b090c02cc60700b103d6055862b00da03ec255858b05760a3c16881e3001a0cd413b8917039e0d5a055c05900da04140b48023016e00bc07d80ab0126140400e8291063a091c06880a11d4e133474b40ab820a03ec017806d0156397c07a81b3803a03441488ea681eb01b40b480fb01f206ca055c0b700da041416f88d302d2008c01780fb087e03d4731824701e216a475589a1015608347d78303060a0bda055c06d01f60a4c05582e8848f007406882911d55041607d8243055a01b4065c0590486199c33085010af6041205bc28d01f5012621e914b083100be0368de11ada00bc07d82911b0209f4149828d1bd236cc02482ad03fa090c4b08da2809303ec06582911b0209f433a828d1b6601241498de905ca11f46b6809100da378401780cf048e378c25880b712461f3a123c24701f509f607d82930a1237a2123c0f91b25032e07d8d6d004609f46d1806d0196378402c88d3048e090c31282ad03c616a4006803d13420b546c5851b213e37aa123c0230d9a3792036c0fb0512008c12382ad00da35b413e8da30486379414986b91bd101b603680fb0512008c18ec2930d76399a036c247003a0a24011827d01a201b218bc291055d01b607d8247055a0a4c1488e91048601b2145c0f9051509be733827d1e61091e123803f07fe0612123c317048e09bc209431787fe02fa144c3170d2e126c1fa8288862f414c144c629062e105c006803f0cea0a2218bc629062e126c2c580fa862f0c7424f8316863b1a5c15d8317a15a016217dc46901250bb6423880303a90bae15f84eb1f01091e63f805881f7016412380fb036e0c8216cc50100b10b061958662857716ec02c424781f619d412382bb02d203fc314809723920dbc0f5849904a200445ac42bb848e19d407d80590a0213fc04991c91e3618a472486db022509de27f8058848f03ec12383ff020509be6048058848f03ec30f8675239213fc01340fb803a1bbc50a80fb04de091c23e82770936125c02c84fb012619d41518097133a0aec12886f68577044c06e8268856f226402f4277803a28541558023057e2252123c01d142a091c01182ab04ee0adc15d889484ef007450a8247012e0b5402c4247803a03ec1378a150dde3c6c56f8675012e091c4ce85950d2d09be67880dd18e1094614c859481f728543778dbf1892312c6b680fb04de008c6d18675012e267413b82510ac109de24b8595095507b6826809282d71f840b541b39b263b9421f8ee2822736fc1768f8281f736fc13b8d6c814f15ec71b409d9b82390c0688e9e81330e5431382668117007402a8015001606ca002c005004d015607d80a6800b001458e8055072a02642de8031030a00dc1df804b013a022c1338b310c4e0b6458e817902ee00c40c38145077a1c745808112811700c424d84b91812022a002c5bd0062026458e8185006e0efc025809d03da01541ca86210a72001204ec1010bce15ec0454005963a01540c2812b013200dc1df80510096013c1ca86750d0216f42d281d91aba1d8c2c28307060202742f486b30272350c4b882c10d4e0f440024099963a05dc0c28099023d089611282a3014f0bac00e4099963a07b40bc85a500aa0e540ba803109ce002c04c801d05d60a8c15582a70806029c2fc86270c3e1bc403f8b15030f069c6ac40a7963a07b40ba800b013200740bc85bd05d60a9c20182ab09ce0a8c0bb81850bd217742a382c702260be4053405580aa061458e81ed10920c0c3c583bf02f2) (ReplayFast.packedGroup 6 0xa0c6d08d6b005a03e469a8dda81f3189c0018297050903be35d8ddc8007000c6ec86db1b7900861398d6b004236f407c8ddb11de368413f8dd904b6029c36e8611000a0ee46eb80ef012235fa13fc021000736f400186c91bb903e6010827f1b7900860108dd701f23642010c273050a376c35e86cf1bba00846ec427f8d7e1b446ee80031bb109ce6b58dd104f209fc6d082271bb5008614980039b7a000c36a8dda8007000c1588d7e80070c746de8d6b01a60bb46de8dd11ad609cc01080d300061f24822863b0c3e19bc0e08dd104e60b8a010c31d0c76187c33781c11b7a37446b5827308fa0ac46bf80210f924114171cf1b1b4200b44658ddf0dce017c15482e28563187c18e866f0c760ac2010cdd104e646ac8288dd5004234e218ecdbd0dbe375a18ccc9f097d020e0278082862f1bac33e4301860215244f48026851318a4144430194ee009a17bc8bf05df023c2ba826885cb3aec75b86b91d7102e605c857904d1026e5928c65013608aa0f0c5f50bf219fc0f0422f825a009a06bc9470089035606a80d6820f041c0a441fb83f6009a113c62b052e23ba0fdc7ff0a8e07ec32b805e83f70aac02a41dd8bba017a0e4c5490ab209420ddc26b011d06c685a802682db0134044413f836e009a099c5bd036e0b92022c0450f460114013805f0f3a05545d7404580be07ec0228cc50f2a05b2022c1dd037604cc0fd805f004e16f409f808f0f2a17a416f89e90bca05b40db81c90362132408280450e7603fc117877519ed04fe32885bd0f2a05b444c85af01fe1bcc0e486b50d6208bc177813f044d0bce2e1885285cb023c17242ef8a46002202cc46d00b106ee07481ba810f01342ae8087042506ee0dd87a314490bb6168802681170b3404542e9833e1dd407f42e7806e01c400f42e581b6179a170c08f13d10b7e04780d90bc9033e399851c80c3033c0304087819e021a16cc0cf16ad0b56067850a8107033c04140cd819e0332156c0cf0d11070e06781c28207033c156401d82060072080c10100390b36166801c85a313fc00e42cf89f20072077c0ef003903e607c801c81ef03dc00e40c3818600720dbc1b7003901c6038801c85830b4400e40bd817a0072078c0f1003900e62b18038837b13540de42bb86320092112c28d044902de00c80b68503006416741938502064a15bc01907550a5e00c836e84df09bc48c428b80321bda144c0190cd10a0600c837284fb006434b40078032001a13bc0190bf909be00c8620810f10cc043426b88661042134c433082d098e2198666812711ac049425188c6024a123c40d012508fe22a8092846f115c0494233880e024a114c40b0125085622c80928427113c0494211889a024a106c44b012501ee03d8092840b196c04941ff8812024a0fac45d0125079e230809283cb114c04941e388b6024a0eac5770125074e2148092839b109c04941c78b7a009a0d2c71905e5066e00c8704829f00640a74153803230ca08dc12b081e054c08d41938b92006431086d30fde3d4c0e98760831f10ac3594155803214e207fc0190b5a33fa06dc0930a02007206cc4fb0125035606c8d6f01aa360a06cc0d901be383a06bceb11cd603446f6409d813a036c06b80dd1c1d036e6b780d31b05002600c80088147036c04bc0ff003901de01d918f0b8201dc3168525116601ba03bc0770ec102160cd82051ed61ae47b64077a1de115c3e8806fa136009a00cc06f003230d2037c0270cea028c4ce8013001a01bc03b8031010a025c302410d88ee0122051c019014503a6018802680df009c00c80e9072a19d403791c9012f189c15b406f803203a41ca8adf03b6064c04b806f0df5025e00c80e9072a025c24b81db04a1025e00c80e9072a01dc00e80e1012e028c39a40e9832603a478d818e81d3009c3f780270532064c15b8309039a1f54369404788ce024c074810d008e3712086c43b0882370a074c46701d2024a07ec43b087e000207ac1ff01ea1eec72240fb806e0a8402782e7021a098a074cf991b8e10f47ca407781d201da079c1a5004901de00c80f3000a430c3c5817500ee1252079c019042903a60db80268193126c50d40bb9caa39ac7198e3d1cfa1ca41e381e680330064147869910ca064c2d1818d0b420c043b14019803201be39d805e803705540644019804e064c00c82ad036e36d4646860880330a3c0fe8019004a011427385d503261d943b186750faa1c540c083090b4e15341808307051a0b9c07d80e904f231d200cc5d50326093c120823500321d943b1867500361f543138daf030212f4149811c803300640c984210cea1f5438a81810b4e01bc694402f9faa3cf413c8e768033071c049801909d6007200cc4c9052203cc07e80bb052200bc0e384c9036e16dc2eb87d505260064262842d023d03ce05d867501e61c5205dc293005e071c17080198992003400c80bb036e36d20e7c377004907363848404838f009c26490ae83670bd44cd41a58bc20ce41aa41938b76009a0b4ce731ae639dc233826a820b13d404940fb870a0b1c462807e81eb09cc13c8f0e81e306940b98b1d004d028e05190288197069c65440b98afe024a05bc1fb06f60872055c1f5040208c410c80b90415029e11481931256084c6d4406f98fa09e41d0406d870e0e4c10c40598542177a024c11f07b5))) (q (q (ReplayFast.packedGroup 6 0xec07086f0803f018c02b800b03fa02d4008882b00a617fc03686490c8e07dc1f78299003e029c0d381590449007e005805700a620ac036829903f207f403180b5003e078c05c8088803f018c02b80b5001607f402985ff105601b40fb83ef0c8e07e4324855d095e042400f406d83fa018c05a80110fc61bc409c8971023a01dc325806d02da073203bc71f004e069c0b085ec80db056c0b0897100c602d404381dd0201014e0318057001607f405a80111056014c3f186f1027201b403b81a70172056c08e855d010e084c2188b51018646d203bc01100ae002c02986f100c602d441581c100ee0acc02581a480ef0ef402f406d816a01b438c81c080db02d40d3815f0dda0702029c063016a20ac150805280af009c02f8063016a002c0fe882b08da40b402b82ef169e0c3a02bc011105611b401d8395025222f4131822880431ecc134812c803701dc133400b8156018c005882b016a097c00d805f08da036c0cb80b10a3e428a00dc0ab00c602d4415801b2146065c02f401b80da02ac031800b05ae02d4159825f10560084002803f19ba06040c184990246222400d805381b6017a010c01104ae00ec025831f0091002e03680ab0566097c00580bd023e002c077401f863e0f6a005c15d00da02ac12f82b300c602d4415818f0016084401085110b8605041198247020a007c0638053086a015c2a9863d065207541c581812095015e0298511205e015c2cc81248043018c10880b5031e00441ca80ed19ba42ec06680530042165c3bf805e81db018c05a818f233a1f0464f84bf019a008402b400b82ba01b4055825f0566018c05a80ed001618fc8bb40ed80c602d403680ab0566097c0ae818f1056170c0a081c7233a412c0c685a303aa033425f863f01d90756288805300ae44bc23683290e41071e0318181213604920a0c141009607ea0c7c545042a002c293818f0309002e13582692176002c066418f8aea15e40e1415d8156018c11e8026815705740948063016a00ec18f826903c602aa0aec06300dd04a603182a7012d01b603180e1054201b2070c03b01070a8c04b406d80da018c05a831f0546020c1ed804f012f038404b408384be020c0f8811e81070a8c0318005027e03540ae808281db1c0c0e0406d80da0e14180406d81da07dc0f9807900da035a076c38500c602d441580db01da07bc4a382c681db251c03f40db88da0d7205ac6290c460b5a031c0b5025208fc11b801100c6036c0c7828d10fe1b0435d843901d9063e14980db8fce08aa031c0b500220e541648027025207944f480b501d2036c11f82370526251c148828f008a063c03f8062831f2fa40a38079052a01b414e414797d2069a0a1c783041503263c8879d162502d631480e90252009c06c85d5041a079400885bd0286139c0c78cdd019206341a0800b001e017c2c98771028e157438b82e9016a3444188418f804e04a406c85bd0c5220ac34d86ff00be134c07f4145850a08940a241438c52050a0c3c1790a7904962e181250386062a0a2c2570009050e28885330f8104a609480268013002435780fe8253050c314849b04d62d4409481b70b7a00fc0c685a3030e0b640c7814501fe017a0a2c6290022099c14d8144831f18a42de8b51007e06342d1826b031e131c0048557065a017a0c3c2ab1f560b640c7800882e7019c4b78a090f0e08020a1c121028618b41478293028b16fc02f41438022048401882c900be251c14782930b7e2fa42fc818680c70e34031846f01a237c2090c0110729041600a812107b502fe082802680e301c400e40ab8bca009a010c46d00bd0046013803100422c9c318804116a20754008831f0156460409591eb0e060bfc447829907b6428c05f805700be20ac23640bf80be051402f8015017e12bc2ad40bf89a61dda055c0ab0c62010418f8021164e2d440ea85e48157008459380ab017e05cc17940bf80422c9c0e180be81df04fc0c240ab80422c9c318804116a2009c06d909a8043010431880270b720bbc055802101dd02ae01385b901560b7a07cc065058606e42f7825c80e70194161834f0ca601cc62c40ab911e098c3188041004e0bbc2dc80f90c62010413481c70e120bfc01380e9128e223c15684eb0506090c05580690237019c5038795141102ae02280030066373c6f28dc7052a0f4c27883650586050c08d80aa848719543288b0f0f3a085a0e3c631008209a41dd802681f30b442f240ef84d20b7a010c30506063732001c27300060a0c6e880ef1bbe368430d8273004203e46ed8757038e377433686b90d7a37646eb8d6b005a0df440287bd0d1611f41e688ff1a7208fc01f88af05a9071e149800281f309cc142800281df000c0108dd101f2376c077810304f6368412182931bb21ae46ee40ef84fe096c077816f038e063212dc2e3000637441b3828f1ba503be13f800301f2376c6b580ef0506123424082e3188631142c4882d04b60dac16e830a84b7000c07c8ddb1ad60ac41418da11ba200b430b83cb0a6903be00182831b42096c40187cb1ad600b407742e39ba2096c400883301f2376c1c082b18eaa374213fc0031ad60a0c6d0802d04b6200c3e5827f0f8e11f4077c0a9012235fc07c80ef1bb509fe12d88030f96000c1418da11ad600b407c8ddb079a02a40488d7f01df0aac077425b8006) (ReplayFast.packedGroup 6 0x40c0fe800d094a0adc05d82791d263c8477f8f3514ce0c6c1e3880c804b00742758025002a0a4c010800d1f9a015c2c04025803a13ac006802500ae1082012c00d1e7209e47394015803a0034012804d09da13ac26d85c7002a008402584ab052e19d4314806d029e321c50184ef08e600f40538037007e04e412a805101522bf2012c5c70042003400e806b06e20e54252805309d611dc02080a300ea012200ac01d001a171c012804d09d6008414b86750c5201b40a78c8709de07248d3803703b200f401f801500a2021405481c2807f171c024402580420034029806b072a09140514021801a007401f8025013601e40358371007a008204dc025001a00ac252807f8526002a03cc24d020500962e3803f00f2009c16f8263049a009203cc277004e187c2e3917705bd000e1a48065000501c60068b17003900fe013803f0b8e0b7c0068263049e17942a2801d134600c415a807100fe0a6c8158079059101fe00e84eb009600340eb8fb700ce0b4a01fc5c700e2012c006801d004e0b7c01889a3004a0bac1bd837701360cbc03f4025801a00ac30f85c705be45dc31d800b14060092010c03f003a13ac00684a50c4608cc42c822901460a4c048802102a5028e00e82bf001a0e5407980a301be0aac72586bd1c9901c6006802700e2017a054c08f04a101e61b18078808b061c02240a781f6011204ec363016d026e1b1828081230994022408994f20112043c53d00890216062804480e3059c0224069931e0112030d157008901568ae8044809f43b4022403d86c61a6200cc3b70089004e164888f01350036006802701b200740188013055a0b24415804b009e00f41ca805f001a19fc2508119118e169400c404f801a009c06c801d0062004c00fc88f0559006601880d90baa00746208f53097a178c01b801f08da0c5a009c04b004e00c427880d9099200740098019009e046c1558031005a0152027c4e7055602b401880690caa00b40c487d7109e1fa429b87b70762030403f8783049100b65f48147052a000a00cc04b0026006401380d9001a018c00e847d04c6016403486550586013c6c38d75005a36a202cc0590f3a1e8c5874059841e1e5410b40558192050c107404f9afa367c6e1804f1ad100b6048802d01521f24822839706fa185c1428df6809f00b41cb8091116d012e0c9802680270064006801305920e52009c00d0d2219fc01384f10032013c06c801d0062139c2ea82c9128e420c02a8a15008a178c03084a100b2164c18788c704ae094c1c290a30892193419d8307022a44bc0978013037a0b4c1bc87a314ad004e50a804b0ae2019c1af80130ea62a9a030c2c7033e0272027c2ab059207840ee404b948a0de411c403d801a251a00cc00d0032018c477830c8033006400682828033009c06c800d0032223c1314025a2ee182c02f4019801a018c00c8115004e00c427384f101b2007411582a5060609640d680af058a044c1ea81508033003447740139b12372c0698d78801b009c0068013072a007406c84f109ce00c415f801902ee05e4178807100f1006606c800d00260e542e3818d003212a434c82fd0926017a00cc03d061218c41dd82688027171c006801d0936125c15f80270baa03642788031003203d40ed803f1c9210fc0428c41031a12f42f18013076a0092009c03700c2007c009804f0096190c1a540858b4a055a00cc019095501e60128019008a073c1bd81af05020e9c110400d803a0a4c01380d909e2139c006918b00bd003601380190062011403c81eb002600340308025039e0dec03f4079804e0064018807700f20ddc03fc221035e039c10340799a26074401240778d0a043a038c69f04550076176801c80df0044130406d85160a2409e404d844e09b201fc61f052d00ae09084a4803b171c026803f003a0b3416082770c3e03ac015403f8b8e007416682c100a6015c01f84a280af18a414b4053894a1a7427981b308410136253803f827e0762015c027036e04ea00ec13f000a0074038877a803f0134030400f982e29340d08aac8017002c148802700c6107c031823b007e007c00582c9059a018c0088285001e00ac2e5800100a6080c0ce40539d32034471e402b810a3fdc35d8ff4801f007c0298947008a002c142825f007e003c16482cd00c600c402b802b1fd2035415681f4805701141c3807f00f200ac38e906f0a5e32cc17c90a280af007c00582c9059a0ad403180110462086410080b30bde3a647498ebb1d7205ac18a4053851e002a01fc00b059a13ac04780631c6d007e146800a801f002c146802700a6002c1648063001e16ec131806e801f014c01d800b05920b340318011001e007c11484eb1589007e008806300160b341648053001e00fc64f805709d613941088247134212fc00f40578b7a00ec000806900dd003e01f803b001e01b401885bd00ae01be10a85e480a700fc01d800f00160b2416680630022014c64f806f045209bc2758001004e00c4036817280df018c037803f00160b240088063059a014c01d800f004e16f403b916b0376179203bc5bd006201b402b827480db0d0401890a320de032a02bc4eb02e60002029c03f00760b2c27584e50452091c4d0801f02ca0c6200fc4ed09b613941438c010682139c018804515422cb451d400b80c600440058057003e)) (q (ReplayFast.packedGroup 6 0x36005800c804b0b840134017801e009c04785bd0bca018c4f48017105604cc01880090016035c008800d002600f420d82fb00420e5200bc025001e223c00b4025804e003c018819500be21243b84017804e04cc018800b00b2000c008400f804e00242de813300321754015801d004600cc642802d004a39ba003c017001d000e00180068083005c0a4403f82fe001a00dc4df003500f6464801a8077023400340398692001a01ac2c5000d00ce1bb8006805f0af4003402d8796001a014c3d5000d0076343801a8033028400d4013802e307a008c01714ad003600b8ab6801302fc0048027001a00440d8800b00261a9444c8aab00fa3142009c0070f222ae2008c9a3004d003601389a3002e00240058ab68013002409f81b080171e8c0034009800e006c16284e5001600340d180110012006c005800d03460a0a004c0091c8d0036113800b8016007403f80128017004c1ca80070036139413682c50c5200346e280e30556002a009c0070036139416280131f26006400d800709ca0b147c0802907963e32014c0070036005c272826d058a3c447c08271000e006c00b82c509ca09b4723847f091219d47888035038a18741f88cfb1f02174c0b882a7072e3a843fd8801045a2ce409a88070fe221d41b487370e723dcc2f987a30c661be47cf8627067900661ca8013803a0a1400d84e50032004c0114019800e006c2728ff100323ce40148389051e3f92014c0170036139400e8381106241141be809f1ce5006600e8029002e0e044189045072e0062014c00707120a3c00d84e51fd6122c735401d805600ba00cc01b09ca3ce4719801b09ca122c1428f3e802f1e740034013a212006a004c01b19963e6a003c019000e022402f4007800e0064052805e800f006401385bd03da004c074800700121e54083829f225a0b4c0138017029606da00bc01b0012001c00c80270f2a0b4c8968107216a1fb4167821f07fa15a2009c0191122017a004c0090222064444880188013006401385bd03da00c4104800702fa04dc088819100261ad404480ff133e1fc43f9902110161fa40cc8115002e1bcc1dd8008802f006c00c81110322022401385bd0d6a03fc10e87330b6a1a0c0f687590f1a0274111800b0a59004e0db801c801300640888191043a010400386b50ae20254021821706760c4c00981df005601dc0484007804e017c2de8019002e15d44f481b90f2a06bc39d80070011005e00c801709ce06e200bc5bd03da1e54014802d00ce005c0da81e9043d00b601881ab03d2081a00bc01b0ca213746558163022a1bcc00b8899035d00a607881b7059e42e40d740198076006c0168033004e012c01f801900be16f4018879505a617a409881b7007a087c28685b1009205bc0b880390051012600d8471099e12dc50686a7210100f600d85bd0bca17a40db80e500c614b2016c019004e013402f804b006206e410e825d041200f4020802d0256088a01ec01b0b7a033c01e80398a9a013a00cc04d004e00c400c8575011e00cc0dc825d0412088c073802c8067013402580330036009c025803f011e15d4018879505a6087c09882db0d7600e201fc795044100ee026804b037200ce3ca81ae805b006c0208133022a0eca00cc019009a012c01385bd00620b4c2f485e5036e00ec01680510066016401f80f900ca1e5411085ef035d00ce02580270b7a00ac164803304be0a84481807500f60122028c02b0096072c028888f00b100b601385bd0bd206dc2f2803b0062012c169802d00bd0146013803100960b4c02680f90f2a01cc09881ae805b006c154828f1a9e08ac1ca882b03ce18941878449040a0164032802c8033006402f404d804e06a407885bd0bd600ec170404b804e055402f402f8346006a00ec2cf0361006e013805f003600bc0aa801c8037006c017c79d005d011e0db80f7163a0614002817702ea0b9a022c145072900de02f8305006e0c1c851828f235d01060db8184807f0b0c02c401f8b7a06dc030401b804e017c0aa87a3003d0036006801a807b0034022403b801a0b6201bc00d013100ce0068266805f0034085402b801a09f2014c00d010d00960068068804300348f1401f801a303a00ec00d0435005601384eb099200a2006c02700620054010800d003a0094008806f045e13ac00f8033008e03740b4401f845e009400a801f003900960068015004e0094017800b00760a4c015867f05ed00be00a800d094a280c33f802f0a8e045c02f402f804e003445f4025802a0084006801d004a002c252813d050a13ac0388047010606fc16282570401009600682ab0526025a00ac00d004a007400a8103005e0084148803700ea01ec14782970c5207240bd803d0b72434c024403d804a007400a8103005e01d404081c30ef500de00e8015020600bc1208021001a10844cd829305e900be00a8025001a008409e81ff052e0a44017801d08420aec157402f801a0094010813d04520a6400a805b03fe009c2dc808f0126074c017810d094d00be1df819a804b005400e81030042012c00684eb004a09040198291052612ac17280d10571009600e84eb004200340178015003a040c006802501fa08d432784eb03fa0a4414980371e563d7475484431fb100de00a801d0206003401280fd046a092c1fd865109d600541478291003a) (ReplayFast.packedGroup 3 0x2f802702aa000c002802b003a008c019802f004e000401484e7001a007c00c80431b76006a002c0270062000400280350016000c033805f09ce035c006803b0bde1fcc00987e9112201040214005804e16f40db818b000e0b34002808b077e1e2c093882b00420112003c1b7008e06c2000c025001a000c013800b000201740998035001e002406b85ef0025000600780170592000c00080588007009c018800b002100060138133000600dc007801500ca00040318b650072009401a80310b7a00240068131005a053401f81150ace001c02a402d801e1f9481f803b01ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26637 : (runProg 6 (evenMask 217) (s26637,get4 s26637 0) p26637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h85 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s26637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7849,(R u1 Z3 1)⟩,⟨Z991,Z4937,Z991,Z991⟩,⟨Z1754,Z5818,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6874,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3741,Z187,Z187⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨Z1953,(R Z6082 u70 70),Z1953,Z1953⟩,⟨Z2734,(R Z7029 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z403 u70 70),Z4216,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u90 Z1343 90),Z5401,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2093,Z6478,Z2093,Z2093⟩,⟨(R u90 Z2979 90),Z7406,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z698 78),Z4749,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5699 u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2297 45),(R Z6739 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3265 64),(R Z7654 u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨Z1007,Z5002,Z1007,Z1007⟩,⟨(R u43 Z1801 43),(R Z5851 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3817,Z263,Z263⟩,⟨(R u87 (R u85 Z1185 85) 87),Z5285,(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨Z1990,Z6204,Z1990,Z1990⟩,⟨(R Z2784 u120 120),Z7112,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4357 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1385,Z5463,Z1385,Z1385⟩,⟨Z2178,Z6564,Z2178,Z2178⟩,⟨(R Z3047 u124 124),Z7447,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z774,Z4804,Z774,Z774⟩,⟨Z1601,(R Z5729 u124 124),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6783,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7678,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5035,Z1027,Z1027⟩,⟨Z1856,Z5984,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6973 u70 70) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3868,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,Z5318,Z1218,Z1218⟩,⟨Z2044,Z6318,Z2044,Z2044⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7260 u94 94),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1420,(R Z5491 u124 124),Z1420,Z1420⟩,⟨(R u107 Z2226 107),Z6620,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3141 109),Z7476,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z823,Z4862,Z823,Z823⟩,⟨(R u87 Z1618 87),Z5762,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2361 109),Z6821,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7759,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3683,Z152,Z152⟩,⟨(R u87 (R u85 Z1072 85) 87),Z5198,(R u87 (R u85 Z1072 85) 87),(R u87 (R u85 Z1072 85) 87)⟩,⟨Z1882,(R Z6044 u70 70),Z1882,Z1882⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7003 u70 70) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z369,Z4016,Z369,Z369⟩,⟨Z1267,Z5373,Z1267,Z1267⟩,⟨(R u56 Z2063 56),Z6386,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2863 56),(R Z7360 u16 16),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z608,Z4652,Z608,Z608⟩,⟨(R Z1464 u124 124),Z5661,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2243 43),Z6696,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7535 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u90 Z927 90),Z4884,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1659,(R Z5786 u124 124),Z1659,Z1659⟩,⟨Z2476,(R Z6849 u94 94),Z2476,Z2476⟩,⟨Z3417,(R Z7791 u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,Z4950,Z995,Z995⟩,⟨Z1769,Z5826,Z1769,Z1769⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6886 u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,⟨Z1134,(R Z5265 u124 124),Z1134,Z1134⟩,⟨Z1961,(R Z6092 u70 70),Z1961,Z1961⟩,⟨Z2754,(R Z7058 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z4244 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1353 90),(R Z5409 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2100 u120 120),Z6488,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u90 Z2991 90),Z7424,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4781 u124 124),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1575,(R Z5706 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z6746,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7658 u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1015,Z5014,Z1015,Z1015⟩,⟨(R u107 Z1819 107),(R Z5860 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6934 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3842,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 (R u85 Z1189 85) 87),Z5297,(R u87 (R u85 Z1189 85) 87),(R u87 (R u85 Z1189 85) 87)⟩,⟨(R Z1994 u70 70),(R Z6256 u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2795 56),(R Z7139 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4476,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,Z5467,Z1390,Z1390⟩,⟨Z2201,(R Z6578 u94 94),Z2201,Z2201⟩,⟨Z3067,(R Z7454 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z807 78),Z4812,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1605,(R Z5744 u124 124),Z1605,Z1605⟩,⟨Z2329,Z6788,Z2329,Z2329⟩,⟨Z3317,(R Z7701 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z5042,Z1031,Z1031⟩,⟨Z1863,(R Z5994 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z6977 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1228 87),Z5325,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2049,Z6328,Z2049,Z2049⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7303 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨Z1430,(R Z5496 u124 124),Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z6638,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),Z7483,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4867,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1627,Z5767,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6825,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3375,(R Z7771 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨(R u85 (R Z1093 u81 81) 85),(R Z5205 u124 124),(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1887,(R Z6056 u70 70),Z1887,Z1887⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7007 u70 70) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4043,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1279 u26 26),Z5377,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2067,Z6450,Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R Z7378 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,Z4672,Z615,Z615⟩,⟨Z1473,(R Z5669 u124 124),Z1473,Z1473⟩,⟨(R u43 Z2247 43),(R Z6719 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7552,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4893,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5791,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(R Z6853 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3434,Z7803,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z4961,Z999,Z999⟩,⟨Z1778,(R Z5836 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R Z6895 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 (R u85 Z1177 85) 87),Z5270,(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z1966,Z6116,Z1966,Z1966⟩,⟨Z2770,(R Z7073 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z449 65),Z4288,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5416 u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6536 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3005 43),Z7428,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z724,Z4788,Z724,Z724⟩,⟨Z1582,Z5710,Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R Z6769 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7663,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z5020,Z1019,Z1019⟩,⟨Z1833,(R Z5867 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6939 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z305,Z3848,Z305,Z305⟩,⟨(R u87 Z1194 87),(R Z5304 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,(R Z6284 u16 16),Z2006,Z2006⟩,⟨(R u87 Z2831 87),Z7146,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4516,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1408,Z5472,Z1408,Z1408⟩,⟨Z2206,(R Z6586 u94 94),Z2206,Z2206⟩,⟨Z3105,(R Z7458 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z815 78),(R Z4846 u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1609 87),(R Z5751 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2334 45),Z6796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R Z7737 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,(R Z5048 u124 124),Z1035,Z1035⟩,⟨Z1873,Z6006,Z1873,Z1873⟩,⟨(R u56 Z2645 56),(R Z6987 u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z354,Z3983,Z354,Z354⟩,⟨(R u87 Z1233 87),(R Z5360 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2053,Z6344,Z2053,Z2053⟩,⟨(R u56 Z2853 56),(R Z7335 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4588,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1435 u26 26),Z5501,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2235 107),Z6664,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3169 64),Z7507,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4873 u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1634 64),Z5773,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6839 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3388,(R Z7778 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z173,Z3715,Z173,Z173⟩,⟨Z1108,(R Z5219 u124 124),Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R (R Z6066 u70 70) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z7013 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z389,Z4064,Z389,Z389⟩,⟨(R u90 Z1287 90),(R Z5387 u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2077,(R Z6458 u94 94),Z2077,Z2077⟩,⟨Z2942,(R Z7385 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),Z4708,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u85 Z1507 85),(R Z5677 u124 124),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u43 Z2251 43),(R Z6724 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3237,Z7558,Z3237,Z3237⟩⟩,⟨⟨(R u87 Z968 87),(R Z4901 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5799 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6860,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,Z7819,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,Z4992,Z1003,Z1003⟩,⟨Z1782,Z5842,Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R Z6913 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3797,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u87 Z1181 87),Z5275,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1975,(R Z6136 u94 94),Z1975,Z1975⟩,⟨Z2780,Z7089,Z2780,Z2780⟩⟩,⟨⟨Z474,Z4329,Z474,Z474⟩,⟨Z1362,Z5452,Z1362,Z1362⟩,⟨Z2155,Z6554,Z2155,Z2155⟩,⟨(R u107 Z3041 107),Z7432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4797,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,Z5715,Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R Z6774 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3277 64),Z7673,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5028,Z1023,Z1023⟩,⟨Z1847,(R Z5954 u70 70),Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R Z6944 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3860,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1213,(R Z5311 u124 124),Z1213,Z1213⟩,⟨Z2021,Z6304,Z2021,Z2021⟩,⟨(R u56 Z2841 56),Z7159,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4532,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z5482,Z1412,Z1412⟩,⟨(R u43 Z2216 43),(R Z6596 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3125 45),Z7468,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4856 u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1614,(R Z5758 u124 124),Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z6802,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,Z7743,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,(R Z5055 u124 124),Z1040,Z1040⟩,⟨Z1877,(R Z6032 u70 70),Z1877,Z1877⟩,⟨Z2652,(R Z6997 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z360,Z4008,Z360,Z360⟩,⟨Z1244,Z5365,Z1244,Z1244⟩,⟨Z2058,(R Z6366 u94 94),Z2058,Z2058⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7354 u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z597,Z4616,Z597,Z597⟩,⟨Z1444,Z5508,Z1444,Z1444⟩,⟨(R u107 Z2239 107),Z6684,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3183,Z7527,Z3183,Z3183⟩⟩,⟨⟨(R u90 Z920 90),Z4878,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u64 Z1643 64),Z5778,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6843,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3395,(R Z7784 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z180,Z3724,Z180,Z180⟩,⟨Z1112,Z5248,Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R Z6074 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R Z7023 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z399,(R Z4112 u124 124),Z399,Z399⟩,⟨(R u90 Z1336 90),Z5395,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2084,Z6466,Z2084,Z2084⟩,⟨(R Z2968 u26 26),Z7399,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4728 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,Z5686,Z1523,Z1523⟩,⟨(R u107 Z2272 107),(R Z6729 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3260 u128 128),Z7645,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u87 Z981 87),Z4927,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5808 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6869,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,Z7837,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z4940,Z992,Z992⟩,⟨Z1755,(R Z5820 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨(R u85 Z1122 85),Z5257,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1955,(R Z6084 u70 70),Z1955,Z1955⟩,⟨(R u56 Z2748 56),(R Z7031 u70 70),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z405 u70 70),Z4220,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u90 Z1347 90),Z5402,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2096 u120 120),Z6480,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u90 Z2982 90),Z7407,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z710 78),Z4750,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5700,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),Z6740,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7655 u94 94),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,Z5007,Z1008,Z1008⟩,⟨(R u43 Z1802 43),Z5852,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),(R (R Z6924 u16 16) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3823,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 (R u85 Z1186 85) 87),(R Z5289 u124 124),(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨(R Z1991 u70 70),(R Z6236 u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2785,(R Z7128 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4359 u124 124),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1387,Z5464,Z1387,Z1387⟩,⟨Z2179,(R Z6570 u94 94),Z2179,Z2179⟩,⟨(R u64 Z3057 64),Z7448,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z776,Z4805,Z776,Z776⟩,⟨Z1602,Z5733,Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z6784 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7679,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z1028,(R Z5039 u124 124),Z1028,Z1028⟩,⟨Z1858,Z5989,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z6974 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3874,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1220 56),Z5319,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2046,Z6320,Z2046,Z2046⟩,⟨(R u56 Z2846 56),(R Z7261 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4556,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1421,Z5492,Z1421,Z1421⟩,⟨(R u107 Z2227 107),Z6624,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),Z7479,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z828,Z4863,Z828,Z828⟩,⟨Z1621,Z5763,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6822,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3357,Z7760,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z156,Z3684,Z156,Z156⟩,⟨(R u87 (R u85 Z1082 85) 87),Z5199,(R u87 (R u85 Z1082 85) 87),(R u87 (R u85 Z1082 85) 87)⟩,⟨Z1884,(R Z6046 u70 70),Z1884,Z1884⟩,⟨(R Z2677 u120 120),(R (R Z7004 u70 70) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z372,Z4031,Z372,Z372⟩,⟨(R Z1275 u26 26),Z5374,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2064,Z6388,Z2064,Z2064⟩,⟨Z2893,(R (R Z7363 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z610,Z4656,Z610,Z610⟩,⟨Z1466,Z5662,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z6713 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7536 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z932 u81 81),(R Z4886 u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1668,(R Z5787 u124 124),Z1668,Z1668⟩,⟨Z2479,(R Z6850 u94 94),Z2479,Z2479⟩,⟨Z3418,(R Z7792 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,Z4951,Z996,Z996⟩,⟨Z1770,Z5827,Z1770,Z1770⟩,⟨Z2522,(R Z6889 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z192,Z3761,Z192,Z192⟩,⟨(R (R Z1147 u70 70) u94 94),Z5266,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1962,(R Z6094 u70 70),Z1962,Z1962⟩,⟨Z2759,(R Z7060 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5410,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2101 u120 120),(R Z6498 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u90 Z2992 90),(R Z7425 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4782,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1576,Z5707,Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R Z6755 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3270 64),Z7660,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z5016,Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R Z5861 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6936 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3843,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 (R u85 Z1190 85) 87),(R Z5300 u124 124),(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨(R Z1995 u70 70),(R (R Z6260 u16 16) u94 94),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2827,(R Z7140 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4488,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨Z2202,(R Z6580 u94 94),Z2202,Z2202⟩,⟨(R u64 Z3069 64),(R Z7455 u94 94),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z810,Z4839,Z810,Z810⟩,⟨(R u87 Z1606 87),Z5745,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z6789,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7718,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R Z5044 u124 124),Z1032,Z1032⟩,⟨Z1864,(R Z5996 u94 94),Z1864,Z1864⟩,⟨Z2626,(R Z6978 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z345 87),(R Z3962 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z5326,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2050,Z6332,Z2050,Z2050⟩,⟨(R u56 Z2850 56),(R (R Z7311 u16 16) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1431,Z5497,Z1431,Z1431⟩,⟨(R u107 Z2232 107),Z6646,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),Z7502,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z883,Z4868,Z883,Z883⟩,⟨(R u64 Z1629 64),Z5769,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2382,Z6827,Z2382,Z2382⟩,⟨Z3378,(R Z7772 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3710,Z161,Z161⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1888,(R Z6058 u70 70),Z1888,Z1888⟩,⟨Z2681,(R Z7010 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z384,Z4044,Z384,Z384⟩,⟨(R u90 Z1281 90),(R Z5379 u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u56 Z2068 56),Z6452,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2930 113),(R Z7379 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z616,(R Z4684 u124 124),Z616,Z616⟩,⟨(R Z1492 u21 21),Z5670,(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨(R u43 Z2248 43),(R Z6721 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,Z7553,Z3211,Z3211⟩⟩,⟨⟨Z960,(R Z4895 u124 124),Z960,Z960⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5793 u124 124),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),(R Z6854 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3436,Z7804,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R Z4963 u124 124),Z1000,Z1000⟩,⟨Z1779,Z5837,Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R Z6897 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z218 u21 21),Z3767,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u87 (R u85 Z1178 85) 87),Z5271,(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z1967,Z6124,Z1967,Z1967⟩,⟨Z2777,Z7076,Z2777,Z2777⟩⟩,⟨⟨Z455,(R Z4304 u124 124),Z455,Z455⟩,⟨(R (R u90 Z1359 90) u94 94),Z5417,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6540,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),Z7429,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4790,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1584,Z5711,Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3274 64),Z7667,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1020,Z5023,Z1020,Z1020⟩,⟨Z1837,Z5868,Z1837,Z1837⟩,⟨Z2575,(R Z6940 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨(R u87 Z1199 87),Z5305,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2017,(R Z6288 u16 16),Z2017,Z2017⟩,⟨(R u87 Z2832 87),Z7147,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4520,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1409,(R Z5478 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2211 43),(R Z6588 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3115 45),(R Z7459 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u78 Z816 78),Z4848,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1611,Z5752,Z1611,Z1611⟩,⟨(R u45 Z2335 45),(R Z6797 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3322,(R Z7738 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3660,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,Z5049,Z1036,Z1036⟩,⟨Z1874,Z6008,Z1874,Z1874⟩,⟨(R u56 Z2646 56),(R (R Z6992 u70 70) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z356,Z3991,Z356,Z356⟩,⟨(R u87 Z1235 87),Z5361,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2055 56),Z6354,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7336 u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z589,Z4596,Z589,Z589⟩,⟨(R u90 Z1440 90),Z5502,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2236 107),Z6674,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3171 64),Z7516,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z906,Z4874,Z906,Z906⟩,⟨Z1636,Z5774,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6840,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3392,(R Z7779 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z1109,Z5220,Z1109,Z1109⟩,⟨(R u109 Z1918 109),(R (R Z6068 u70 70) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R Z7016 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z396,Z4080,Z396,Z396⟩,⟨Z1296,Z5388,Z1296,Z1296⟩,⟨Z2079,(R Z6460 u94 94),Z2079,Z2079⟩,⟨Z2946,(R Z7388 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4724 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u85 Z1510 85),Z5678,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u43 Z2252 43),(R Z6725 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3248,Z7637,Z3248,Z3248⟩⟩,⟨⟨(R u87 Z969 87),(R Z4902 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5801,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z6863,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,Z7823,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z4997,Z1004,Z1004⟩,⟨Z1784,(R Z5844 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3799,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u87 Z1182 87),Z5276,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1981,Z6140,Z1981,Z1981⟩,⟨(R Z2781 u120 120),Z7107,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4331,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1365,Z5453,Z1365,Z1365⟩,⟨Z2175,Z6556,Z2175,Z2175⟩,⟨(R u107 Z3042 107),Z7438,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z750,Z4798,Z750,Z750⟩,⟨(R Z1594 u23 23),Z5716,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2322 109),(R Z6776 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7674,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1024,Z5029,Z1024,Z1024⟩,⟨Z1849,(R Z5956 u70 70),Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z330,Z3861,Z330,Z330⟩,⟨Z1215,Z5312,Z1215,Z1215⟩,⟨Z2026,Z6312,Z2026,Z2026⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7160,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4536,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1413,(R Z5485 u124 124),Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z6604,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3134 109),Z7469,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z820,Z4858,Z820,Z820⟩,⟨(R u87 Z1615 87),Z5759,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2358 109),Z6803,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,Z7744,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3679,Z139,Z139⟩,⟨Z1041,Z5056,Z1041,Z1041⟩,⟨Z1878,(R Z6036 u70 70),Z1878,Z1878⟩,⟨Z2664,(R Z6999 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z363,Z4011,Z363,Z363⟩,⟨(R Z1253 u120 120),Z5366,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2059 56),(R Z6368 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7355 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z599,(R Z4640 u124 124),Z599,Z599⟩,⟨(R u90 Z1450 90),Z5653,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2240 107),Z6690,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3189,(R Z7532 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z921,(R Z4880 u124 124),Z921,Z921⟩,⟨(R Z1646 u16 16),(R Z5780 u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6844,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3399,(R Z7787 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z183,Z3733,Z183,Z183⟩,⟨Z1113,Z5251,Z1113,Z1113⟩,⟨Z1939,(R Z6076 u70 70),Z1939,Z1939⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7024 u70 70),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R Z400 u70 70),Z4116,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u90 Z1337 90),Z5396,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,Z6469,Z2086,Z2086⟩,⟨(R Z2971 u26 26),Z7401,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 Z657 109),Z4732,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1528,Z5688,Z1528,Z1528⟩,⟨(R u107 Z2273 107),(R Z6732 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3261 u128 128),Z7647,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z986 u81 81),Z4928,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1731,(R Z5814 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6870,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z7843,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,Z4942,Z993,Z993⟩,⟨Z1756,Z5822,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6876,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨(R u85 Z1125 85),Z5258,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1956,(R Z6086 u70 70),Z1956,Z1956⟩,⟨(R u56 Z2749 56),(R Z7032 u70 70),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z406,Z4228,Z406,Z406⟩,⟨(R u90 Z1348 90),(R Z5405 u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2098 u120 120),Z6484,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2989,Z7408,Z2989,Z2989⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4773,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z6742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3267 64),(R Z7656 u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R Z5009 u124 124),Z1009,Z1009⟩,⟨(R u107 Z1815 107),(R Z5854 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3826,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 (R u85 Z1187 85) 87),Z5291,(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨(R Z1992 u70 70),(R Z6240 u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2786 u120 120),(R Z7137 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4360 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,Z5465,Z1388,Z1388⟩,⟨Z2195,(R Z6572 u94 94),Z2195,Z2195⟩,⟨(R u64 Z3063 64),Z7449,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4810 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1603 87),Z5737,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),Z6786,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3283 64),Z7682,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z5040,Z1029,Z1029⟩,⟨Z1859,Z5991,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z6975 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3875,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1221 56),Z5322,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2047,Z6324,Z2047,Z2047⟩,⟨(R u56 Z2847 56),(R Z7295 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4560,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1422,Z5493,Z1422,Z1422⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),Z7480,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4865 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R Z5765 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z6823,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3363,(R Z7769 u94 94),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z158,Z3688,Z158,Z158⟩,⟨(R u87 (R u85 Z1083 85) 87),Z5201,(R u87 (R u85 Z1083 85) 87),(R u87 (R u85 Z1083 85) 87)⟩,⟨Z1885,(R Z6048 u70 70),Z1885,Z1885⟩,⟨(R Z2678 u124 124),(R (R Z7005 u70 70) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4039 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1276 u26 26),Z5375,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u56 Z2065 56),Z6394,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2902 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z612,(R Z4664 u124 124),Z612,Z612⟩,⟨Z1467,Z5665,Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R (R Z6715 u16 16) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7541,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4891 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1672 u94 94),Z5788,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2482 u128 128),(R Z6851 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,Z7797,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z4956,Z997,Z997⟩,⟨Z1772,(R Z5829 u124 124),Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R (R Z6892 u70 70) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z193,Z3763,Z193,Z193⟩,⟨(R u87 (R u85 Z1175 85) 87),Z5267,(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z1963,(R Z6096 u70 70),Z1963,Z1963⟩,⟨Z2768,(R Z7063 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5411,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6518,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2993 u124 124),Z7426,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4783,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1578,Z5708,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z6758,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3271 64),Z7661,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R Z5018 u124 124),Z1017,Z1017⟩,⟨(R u107 Z1828 107),Z5862,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R (R Z6937 u70 70) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3845,Z300,Z300⟩,⟨(R u87 Z1192 87),Z5301,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1996,(R Z6264 u16 16),Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R Z7141 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u90 Z505 90),Z4496,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1397,(R Z5470 u124 124),Z1397,Z1397⟩,⟨Z2203,(R Z6582 u94 94),Z2203,Z2203⟩,⟨(R u64 Z3070 64),(R Z7456 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z813,Z4842,Z813,Z813⟩,⟨(R u87 Z1607 87),Z5746,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),Z6790,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R Z7735 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,Z5045,Z1033,Z1033⟩,⟨Z1866,Z6000,Z1866,Z1866⟩,⟨Z2628,(R Z6979 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z348,Z3975,Z348,Z348⟩,⟨(R u87 Z1230 87),Z5352,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2051,Z6336,Z2051,Z2051⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7333 u16 16),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4580 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1432,Z5498,Z1432,Z1432⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3153,(R Z7503 u94 94),Z3153,Z3153⟩⟩,⟨⟨Z896,Z4869,Z896,Z896⟩,⟨Z1630,(R Z5771 u124 124),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6833,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3380,(R Z7776 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3712,Z164,Z164⟩,⟨Z1106,Z5207,Z1106,Z1106⟩,⟨Z1889,(R Z6062 u70 70),Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R Z7011 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z4047,Z386,Z386⟩,⟨(R u90 Z1283 90),Z5380,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2069 56),Z6454,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2934 113),(R Z7380 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z617,(R Z4700 u124 124),Z617,Z617⟩,⟨(R u85 Z1503 85),Z5671,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u43 Z2249 43),(R (R Z6722 u70 70) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3215 64),Z7554,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4896,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5795,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2486 u128 128),Z6857,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3439,Z7805,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4964,Z1001,Z1001⟩,⟨Z1780,(R Z5840 u124 124),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z6905 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1179 87),Z5272,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1969,Z6132,Z1969,Z1969⟩,⟨Z2778,Z7078,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4308,Z459,Z459⟩,⟨Z1360,Z5444,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6542,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),Z7430,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4792,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1585,Z5712,Z1585,Z1585⟩,⟨(R u109 Z2319 109),(R Z6771 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7668,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,(R Z5026 u124 124),Z1021,Z1021⟩,⟨Z1840,(R Z5872 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z6941 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3858,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,Z5306,Z1201,Z1201⟩,⟨Z2018,Z6296,Z2018,Z2018⟩,⟨(R u87 Z2833 87),Z7149,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4524,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1410,Z5479,Z1410,Z1410⟩,⟨(R u43 Z2212 43),(R Z6592 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),Z7462,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z817 78),Z4849,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u87 Z1612 87),Z5753,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2337 45),Z6800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,(R Z7739 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z5050,Z1037,Z1037⟩,⟨Z1875,Z6012,Z1875,Z1875⟩,⟨(R u56 Z2647 56),(R Z6995 u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z357,Z4003,Z357,Z357⟩,⟨Z1238,Z5362,Z1238,Z1238⟩,⟨Z2056,Z6356,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7339 u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1441 90),(R Z5506 u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2237 107),Z6676,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3173 64),(R Z7522 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4875,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1638 64),(R Z5776 u124 124),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6841,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3393,(R Z7782 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z177,Z3719,Z177,Z177⟩,⟨Z1110,Z5221,Z1110,Z1110⟩,⟨(R u109 Z1924 109),(R Z6070 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7018 u70 70),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z397,Z4084,Z397,Z397⟩,⟨(R Z1306 u81 81),Z5389,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2080,Z6462,Z2080,Z2080⟩,⟨Z2949,(R Z7389 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4725 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1515 u94 94),(R Z5684 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6726 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3255,(R Z7643 u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z979 87),Z4903,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5804 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6864,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z7833,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z4999 u124 124),Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z5846,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R (R Z6920 u16 16) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3800,Z251,Z251⟩,⟨(R u87 Z1183 87),(R Z5282 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1983,Z6154,Z1983,Z1983⟩,⟨(R Z2782 u120 120),(R Z7109 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4340,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1371,Z5454,Z1371,Z1371⟩,⟨Z2176,Z6560,Z2176,Z2176⟩,⟨(R u107 Z3044 107),(R Z7444 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z772,Z4801,Z772,Z772⟩,⟨Z1599,(R Z5722 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7675,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5033 u124 124),Z1025,Z1025⟩,⟨Z1850,Z5972,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z6953 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3864,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u56 Z1216 56),Z5316,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,(R Z6314 u94 94),Z2032,Z2032⟩,⟨(R u56 Z2843 56),(R Z7229 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4544 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1418,Z5486,Z1418,Z1418⟩,⟨(R u43 Z2223 43),Z6612,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),Z7474,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z821,Z4859,Z821,Z821⟩,⟨(R u87 Z1616 87),Z5760,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6819,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,Z7745,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u87 (R u85 Z1070 85) 87),Z5196,(R u87 (R u85 Z1070 85) 87),(R u87 (R u85 Z1070 85) 87)⟩,⟨Z1879,(R (R Z6040 u16 16) u70 70),Z1879,Z1879⟩,⟨Z2670,(R (R Z7001 u70 70) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z365,Z4012,Z365,Z365⟩,⟨Z1254,Z5368,Z1254,Z1254⟩,⟨(R u56 Z2061 56),Z6372,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R Z7357 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z602,Z4644,Z602,Z602⟩,⟨(R u90 Z1451 90),Z5658,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2241 107),Z6692,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3201,(R Z7533 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z923 90),Z4881,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1656,Z5781,Z1656,Z1656⟩,⟨Z2435,Z6845,Z2435,Z2435⟩,⟨Z3412,(R Z7788 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z184,Z3735,Z184,Z184⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z1943,(R Z6078 u70 70),Z1943,Z1943⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7025 u70 70),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z401 u70 70),Z4192,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u90 Z1341 90),Z5398,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2088,Z6474,Z2088,Z2088⟩,⟨(R Z2972 u26 26),(R Z7402 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 Z659 109),Z4741,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5692,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z6736,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3262 u128 128),Z7648,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z989,(R Z4934 u124 124),Z989,Z989⟩,⟨Z1742,(R Z5815 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6871,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7844,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z994,(R Z4949 u124 124),Z994,Z994⟩,⟨Z1768,(R Z5825 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨(R u85 Z1128 85),Z5263,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1959,(R Z6088 u70 70),Z1959,Z1959⟩,⟨(R u56 Z2750 56),(R Z7056 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1349 90),Z5407,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2099 u120 120),Z6486,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2990 90),Z7423,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4774,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1573,(R Z5705 u124 124),Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z6743,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3268 64),(R Z7657 u94 94),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1012,Z5012,Z1012,Z1012⟩,⟨(R u107 Z1818 107),Z5855,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z6932 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3830,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 (R u85 Z1188 85) 87),Z5296,(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨(R Z1993 u70 70),(R Z6248 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2787,(R Z7138 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4364,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨Z2196,(R Z6574 u94 94),Z2196,Z2196⟩,⟨(R u64 Z3065 64),Z7451,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z806 78),Z4811,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1604,(R Z5740 u124 124),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z6787,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7683,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z5041,Z1030,Z1030⟩,⟨Z1862,Z5992,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6976 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3881,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),(R Z5324 u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2048,Z6326,Z2048,Z2048⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z7298 u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z559,Z4564,Z559,Z559⟩,⟨Z1423,Z5494,Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z6634,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),Z7481,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4866,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1626,Z5766,Z1626,Z1626⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6824,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3373,(R Z7770 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,⟨(R u87 (R u85 Z1084 85) 87),Z5203,(R u87 (R u85 Z1084 85) 87),(R u87 (R u85 Z1084 85) 87)⟩,⟨Z1886,(R Z6054 u70 70),Z1886,Z1886⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7006 u70 70) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4040 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1278 u26 26),Z5376,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2066 56),Z6396,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2921 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z614,Z4668,Z614,Z614⟩,⟨Z1470,Z5667,Z1470,Z1470⟩,⟨(R u43 Z2246 43),(R Z6716 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3209 u94 94),Z7547,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z958 u23 23),Z4892,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5789,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2483,(R Z6852 u94 94),Z2483,Z2483⟩,⟨Z3433,Z7798,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z4960,Z998,Z998⟩,⟨Z1774,(R Z5835 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R Z6893 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3764,Z194,Z194⟩,⟨(R u87 (R u85 Z1176 85) 87),Z5268,(R u87 (R u85 Z1176 85) 87),(R u87 (R u85 Z1176 85) 87)⟩,⟨Z1964,(R Z6108 u16 16),Z1964,Z1964⟩,⟨Z2769,Z7070,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z4280,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5415 u124 124),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6534 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2999,Z7427,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4784,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1579,Z5709,Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R Z6767 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7662,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z5019,Z1018,Z1018⟩,⟨(R u107 Z1830 107),(R Z5866 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z6938 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3847,Z302,Z302⟩,⟨(R u87 Z1193 87),Z5302,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1997,(R Z6276 u16 16),Z1997,Z1997⟩,⟨Z2830,(R Z7142 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z512,(R Z4504 u124 124),Z512,Z512⟩,⟨Z1407,Z5471,Z1407,Z1407⟩,⟨Z2204,(R Z6584 u94 94),Z2204,Z2204⟩,⟨Z3076,(R Z7457 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z814 78),Z4844,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1608,(R Z5750 u124 124),Z1608,Z1608⟩,⟨(R u45 Z2332 45),Z6794,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R Z7736 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,Z5046,Z1034,Z1034⟩,⟨Z1867,Z6002,Z1867,Z1867⟩,⟨(R u56 Z2640 56),(R Z6980 u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,⟨(R u87 Z1232 87),Z5353,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u56 Z2052 56),Z6340,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),(R (R Z7334 u16 16) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4584,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1433,(R Z5500 u124 124),Z1433,Z1433⟩,⟨(R u107 Z2234 107),Z6660,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3158,Z7506,Z3158,Z3158⟩⟩,⟨⟨(R Z904 u26 26),Z4871,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u64 Z1632 64),Z5772,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6834,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3384,(R Z7777 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z165,Z3713,Z165,Z165⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨Z1890,(R Z6064 u70 70),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7012 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z388,Z4056,Z388,Z388⟩,⟨(R u90 Z1284 90),Z5381,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2076,Z6456,Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7384 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨(R u85 Z1506 85),Z5672,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u43 Z2250 43),(R Z6723 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3220 64),Z7557,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u87 Z967 87),Z4897,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1678,Z5797,Z1678,Z1678⟩,⟨(R u49 Z2490 49),Z6858,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7808,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z4965,Z1002,Z1002⟩,⟨Z1781,Z5841,Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3794,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u87 Z1180 87),(R Z5274 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1972,(R Z6134 u94 94),Z1972,Z1972⟩,⟨Z2779,(R Z7086 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z463,Z4312,Z463,Z463⟩,⟨Z1361,(R Z5451 u124 124),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6552,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),Z7431,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4796 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1588,(R Z5714 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z6772 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3276 64),Z7669,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,Z5027,Z1022,Z1022⟩,⟨Z1841,Z5906,Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R Z6942 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3859,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R Z5310 u124 124),Z1212,Z1212⟩,⟨Z2020,Z6302,Z2020,Z2020⟩,⟨(R Z2834 u120 120),Z7158,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4528,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1411,Z5480,Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R Z6594 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3124 45),Z7463,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u78 Z818 78),Z4854,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u87 Z1613 87),Z5754,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R Z5054 u124 124),Z1038,Z1038⟩,⟨Z1876,Z6016,Z1876,Z1876⟩,⟨Z2648,(R Z6996 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z359,Z4007,Z359,Z359⟩,⟨Z1241,Z5363,Z1241,Z1241⟩,⟨(R u56 Z2057 56),Z6364,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2856 56),(R (R Z7353 u16 16) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4612 u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1442 90),(R Z5507 u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2238 107),Z6682,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3176,Z7526,Z3176,Z3176⟩⟩,⟨⟨(R Z908 u26 26),Z4876,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u64 Z1640 64),Z5777,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6842,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3394,(R Z7783 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z179,Z3721,Z179,Z179⟩,⟨Z1111,Z5247,Z1111,Z1111⟩,⟨(R u109 Z1925 109),(R Z6072 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7022 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z398,Z4096,Z398,Z398⟩,⟨(R u90 Z1335 90),(R Z5394 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2082,Z6464,Z2082,Z2082⟩,⟨Z2958,(R Z7390 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4727 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,Z5685,Z1521,Z1521⟩,⟨(R u107 Z2270 107),(R Z6727 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3258 u128 128),Z7644,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u87 Z980 87),Z4921,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5806,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6865,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z7834,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3553,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1006,Z5000,Z1006,Z1006⟩,⟨(R u43 Z1792 43),(R Z5850 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R (R Z6922 u16 16) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z260,Z3813,Z260,Z260⟩,⟨(R u87 Z1184 87),Z5284,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1986,Z6160,Z1986,Z1986⟩,⟨(R Z2783 u120 120),Z7110,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4352,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1383,(R Z5461 u124 124),Z1383,Z1383⟩,⟨Z2177,Z6562,Z2177,Z2177⟩,⟨(R u107 Z3045 107),Z7446,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z773,Z4803,Z773,Z773⟩,⟨(R u87 Z1600 87),Z5724,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),Z6781,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3280 64),Z7676,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1026,Z5034,Z1026,Z1026⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z6972 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨(R u56 Z1217 56),Z5317,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2043,(R Z6316 u94 94),Z2043,Z2043⟩,⟨(R u56 Z2844 56),Z7234,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4548,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,Z5487,Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z6614,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3139 109),Z7475,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z822,Z4860,Z822,Z822⟩,⟨Z1617,Z5761,Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R Z6820 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z7749,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z146,Z3682,Z146,Z146⟩,⟨(R u87 (R u85 Z1071 85) 87),Z5197,(R u87 (R u85 Z1071 85) 87),(R u87 (R u85 Z1071 85) 87)⟩,⟨Z1880,(R Z6042 u70 70),Z1880,Z1880⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7002 u70 70) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4015,Z366,Z366⟩,⟨Z1266,Z5372,Z1266,Z1266⟩,⟨Z2062,Z6384,Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7358 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z605,Z4648,Z605,Z605⟩,⟨(R u90 Z1453 90),(R Z5660 u124 124),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨(R Z3205 u128 128),(R Z7534 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),Z4882,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1657,Z5782,Z1657,Z1657⟩,⟨(R Z2457 u16 16),Z6846,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3415,(R Z7789 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z186,Z3737,Z186,Z186⟩,⟨Z1115,(R Z5255 u124 124),Z1115,Z1115⟩,⟨Z1950,(R Z6080 u70 70),Z1950,Z1950⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7027 u70 70),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4212,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1342 90),(R Z5400 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2090,Z6476,Z2090,Z2090⟩,⟨Z2978,Z7405,Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),(R Z4748 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1541 u26 26),(R Z5695 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2277 107),Z6738,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3263,(R Z7653 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z990,Z4935,Z990,Z990⟩,⟨Z1748,Z5816,Z1748,Z1748⟩,⟨(R u113 Z2512 113),Z6872,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,Z7846,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26637 ok26637)
