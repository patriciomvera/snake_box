import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s31315 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208141) (lf 5851895635134484) (lf 3589)) (node (lf 5299825683971458054) (lf 15418170064954) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740698673) (lf 8879266170172456) (lf 8740698673) (lf 8740698673)) (node (lf 15491735330976) (lf 29974100006) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 22720877189) (lf 209815) (lf 13078728568868) (lf 22720877189)) (node (lf 14642600491) (lf 6414020422152208) (lf 14642600491) (lf 14642600491)) (node (lf 7614145052117128) (lf 7050093003833398) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 24753130737704) (lf 31730751548) (lf 24753130737704) (lf 24753130737704))) (node (node (lf 28097987217) (lf 213919) (lf 16241447170096) (lf 28097987217)) (node (lf 50684589) (lf 8952243033784336) (lf 50684589) (lf 50684589)) (node (lf 54894285) (lf 7473132521691208) (lf 54894285) (lf 54894285)) (node (lf 122575) (lf 7330049980126216) (lf 122575) (lf 122575))) (node (node (lf 42284693) (lf 13770109259806) (lf 42284693) (lf 42284693)) (node (lf 21449081646120) (lf 6766965536346142) (lf 21449081646120) (lf 21449081646120)) (node (lf 111317) (lf 58486796) (lf 111317) (lf 111317)) (node (lf 33356411) (lf 22294842380) (lf 33356411) (lf 33356411)))) (node (node (node (lf 99979) (lf 217369) (lf 22322114598) (lf 99979)) (node (lf 6587436553) (lf 15418975371328) (lf 6587436553) (lf 6587436553)) (node (lf 99907) (lf 8880503120762920) (lf 99907) (lf 99907)) (node (lf 118467) (lf 14525355555882) (lf 118467) (lf 118467))) (node (node (lf 13904191757451) (lf 213327) (lf 8319476771639332) (lf 13904191757451)) (node (lf 14645746189) (lf 6063276210278416) (lf 14645746189) (lf 14645746189)) (node (lf 105037) (lf 8951011183467574) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 16386969361516) (lf 29153899) (lf 29153899))) (node (node (lf 40184467) (lf 11841665259536) (lf 31703726136) (lf 40184467)) (node (lf 46486161) (lf 8948395816800280) (lf 46486161) (lf 46486161)) (node (lf 109267) (lf 8881057708419148) (lf 109267) (lf 109267)) (node (lf 32005791920) (lf 15961199507464) (lf 32005791920) (lf 32005791920))) (node (node (lf 25677872783) (lf 13216730873896) (lf 25677872783) (lf 25677872783)) (node (lf 13081846043802) (lf 8878989950086174) (lf 13081846043802) (lf 13081846043802)) (node (lf 114397) (lf 29972569102) (lf 114397) (lf 114397)) (node (lf 32827965) (lf 23638073356) (lf 32827965) (lf 32827965)))) (node (node (node (lf 51712645) (lf 202023) (lf 25543343164) (lf 51712645)) (node (lf 23800925861) (lf 14183635393612) (lf 23800925861) (lf 23800925861)) (node (lf 7473132551373956) (lf 7894104281216044) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 14526162438192) (lf 30722597) (lf 30722597))) (node (node (lf 27821153931) (lf 211297) (lf 16377544472614) (lf 27821153931)) (node (lf 46485135) (lf 7893825645210640) (lf 46485135) (lf 46485135)) (node (lf 8318658068976836) (lf 8880505536682042) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16805829165) (lf 12116138418184) (lf 16805829165) (lf 16805829165))) (node (node (lf 40185479) (lf 15412515341840) (lf 15970863194172) (lf 40185479)) (node (lf 64317093) (lf 7049676660438040) (lf 64317093) (lf 64317093)) (node (lf 45639) (lf 29966211080) (lf 45639) (lf 45639)) (node (lf 25580319066196) (lf 11289062546444) (lf 25580319066196) (lf 25580319066196))) (node (node (lf 59064977) (lf 13770112929836) (lf 59064977) (lf 59064977)) (node (lf 8740697631) (lf 7473126884546590) (lf 8740697631) (lf 8740697631)) (node (lf 25475669) (lf 15348104454164) (lf 25475669) (lf 25475669)) (node (lf 34291441343) (lf 31972685836) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 52252295) (lf 205107) (lf 11704337454116) (lf 52252295)) (node (lf 87595) (lf 17482438736974) (lf 87595) (lf 87595)) (node (lf 9816541705) (lf 8880503657633836) (lf 9816541705) (lf 9816541705)) (node (lf 29150759) (lf 58488888) (lf 29150759) (lf 29150759))) (node (node (lf 10876100105) (lf 207213) (lf 14316489175082) (lf 10876100105)) (node (lf 16378902432910) (lf 7472850127589392) (lf 16378902432910) (lf 16378902432910)) (node (lf 7825252091006094) (lf 8950600208781376) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34019330733) (lf 8385168833792008) (lf 34019330733) (lf 34019330733))) (node (node (lf 21649238665) (lf 14040690628632) (lf 21649238665) (lf 21649238665)) (node (lf 5588619561984091158) (lf 8950594840072216) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114375) (lf 16246152157192) (lf 114375) (lf 114375)) (node (lf 130807) (lf 27959271436) (lf 130807) (lf 130807))) (node (node (lf 10280713976038404) (lf 14182432414774) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50691743) (lf 7189454224644136) (lf 50691743) (lf 50691743)) (node (lf 49759) (lf 14523474927652) (lf 49759) (lf 49759)) (node (lf 201987) (lf 5851894829828110) (lf 201987) (lf 201987))))) (node (node (node (node (lf 4650039322884967428) (lf 211217) (lf 8315626333429780) (lf 4650039322884967428)) (node (lf 60641959) (lf 17479754382394) (lf 60641959) (lf 60641959)) (node (lf 17071665) (lf 7261197358891048) (lf 17071665) (lf 17071665)) (node (lf 51747) (lf 15972892725286) (lf 51747) (lf 51747))) (node (node (lf 5921439234722948) (lf 209221) (lf 16239836557348) (lf 5921439234722948)) (node (lf 8199099917) (lf 7258445358575632) (lf 8199099917) (lf 8199099917)) (node (lf 8177645701662856) (lf 7894517940256822) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61198025) (lf 15972899016766) (lf 61198025) (lf 61198025))) (node (node (lf 14317315498638) (lf 221567) (lf 15966568216624) (lf 14317315498638)) (node (lf 46486161) (lf 7047752515075096) (lf 46486161) (lf 46486161)) (node (lf 59089615) (lf 8880644854684744) (lf 59089615) (lf 59089615)) (node (lf 62773969) (lf 6908249828777992) (lf 62773969) (lf 62773969))) (node (node (lf 29569922196) (lf 14590448019486) (lf 29569922196) (lf 29569922196)) (node (lf 8471737899) (lf 8948396622106654) (lf 8471737899) (lf 8471737899)) (node (lf 59093657) (lf 29980392460) (lf 59093657) (lf 59093657)) (node (lf 66451187) (lf 12254897001484) (lf 66451187) (lf 66451187)))) (node (node (node (lf 3412485) (lf 215327) (lf 16240655521834) (lf 3412485)) (node (lf 14103629321) (lf 17480559688768) (lf 14103629321) (lf 14103629321)) (node (lf 102083) (lf 8951009304419368) (lf 102083) (lf 102083)) (node (lf 124611) (lf 15971283161130) (lf 124611) (lf 124611))) (node (node (lf 9434640309031940) (lf 211285) (lf 8174478943081510) (lf 9434640309031940)) (node (lf 31856089765) (lf 7048438636105744) (lf 31856089765) (lf 31856089765)) (node (lf 10891856397) (lf 8954172279420982) (lf 10891856397) (lf 10891856397)) (node (lf 28087851) (lf 12112894105608) (lf 28087851) (lf 28087851))) (node (node (lf 78485) (lf 13425300239376) (lf 16793084132408) (lf 78485)) (node (lf 10770410849977362) (lf 7048714587756568) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 109141) (lf 8954175232211020) (lf 109141) (lf 109141)) (node (lf 30729779) (lf 7331424369671176) (lf 30729779) (lf 30729779))) (node (node (lf 7824008820894862) (lf 15415754145832) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17205014647962) (lf 8879264827995166) (lf 17205014647962) (lf 17205014647962)) (node (lf 113307) (lf 15348102881294) (lf 113307) (lf 113307)) (node (lf 34023009005) (lf 16378886643724) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 69127) (lf 197931) (lf 31717382204) (lf 69127)) (node (lf 31319216807) (lf 15420594372684) (lf 31319216807) (lf 31319216807)) (node (lf 101959) (lf 7190829151060012) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 16247773255728) (lf 61196997) (lf 61196997))) (node (node (lf 27824824975) (lf 220075) (lf 8389845784776742) (lf 27824824975)) (node (lf 62743183) (lf 7049675586696208) (lf 62743183) (lf 62743183)) (node (lf 16247378252996) (lf 8951011720338490) (lf 16247378252996) (lf 16247378252996)) (node (lf 12815647311435820) (lf 14315161690120) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 41758343) (lf 17343518406672) (lf 16386402865212) (lf 41758343)) (node (lf 64054436) (lf 8879264022688792) (lf 64054436) (lf 64054436)) (node (lf 48711) (lf 14522662278152) (lf 48711) (lf 48711)) (node (lf 66448115) (lf 16236883745804) (lf 66448115) (lf 66448115))) (node (node (lf 20003) (lf 14182429793324) (lf 20003) (lf 20003)) (node (lf 17062723103) (lf 8880639217540126) (lf 17062723103) (lf 17062723103)) (node (lf 32815701) (lf 29973626916) (lf 32815701) (lf 32815701)) (node (lf 17557083503806) (lf 14319978842124) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 9804452357) (lf 205113) (lf 7330053738222628) (lf 9804452357)) (node (lf 5372024290913567754) (lf 17345805088852) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14114132489) (lf 8951009841290284) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 31197024312) (lf 61198023) (lf 61198023))) (node (node (lf 10884489741) (lf 205711) (lf 14316489177130) (lf 10884489741)) (node (lf 90673) (lf 7473125005498384) (lf 90673) (lf 90673)) (node (lf 107089) (lf 8880506341988416) (lf 107089) (lf 107089)) (node (lf 25168269071462) (lf 11425702497288) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 79387) (lf 14594741413912) (lf 79387) (lf 79387)) (node (lf 25683644055) (lf 8950869717981208) (lf 25683644055) (lf 25683644055)) (node (lf 102039) (lf 58540044) (lf 102039) (lf 102039)) (node (lf 64874167) (lf 11704333781004) (lf 64874167) (lf 64874167))) (node (node (lf 30781297317) (lf 17343528368182) (lf 30781297317) (lf 30781297317)) (node (lf 25684700831) (lf 8878304097490984) (lf 25684700831) (lf 25684700831)) (node (lf 115423) (lf 29973575716) (lf 115423) (lf 115423)) (node (lf 206083) (lf 11701385712654) (lf 206083) (lf 206083))))) (node (node (node (node (lf 83589) (lf 198933) (lf 11429486808100) (lf 83589)) (node (lf 60640903) (lf 14044585826368) (lf 60640903) (lf 60640903)) (node (lf 17068593) (lf 8950047231737896) (lf 17068593) (lf 17068593)) (node (lf 6381115388755739682) (lf 16797526452262) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771718) (lf 214345) (lf 15964957603876) (lf 7048439728771718)) (node (lf 6588484109) (lf 8947295231422480) (lf 6588484109) (lf 6588484109)) (node (lf 20223499) (lf 8880230121902134) (lf 20223499) (lf 20223499)) (node (lf 61196969) (lf 15971289976900) (lf 61196969) (lf 61196969))) (node (node (lf 47003283) (lf 21915272720) (lf 7331842055243824) (lf 47003283)) (node (lf 90769) (lf 6063277284020248) (lf 90769) (lf 90769)) (node (lf 28105347729) (lf 8951425916250184) (lf 28105347729) (lf 28105347729)) (node (lf 62759601) (lf 7330599735944200) (lf 62759601) (lf 62759601))) (node (node (lf 81439) (lf 15419376713758) (lf 81439) (lf 81439)) (node (lf 8471209515) (lf 7259821627168798) (lf 8471209515) (lf 8471209515)) (node (lf 47691) (lf 29985120268) (lf 47691) (lf 47691)) (node (lf 66975467) (lf 13491852301324) (lf 66975467) (lf 66975467)))) (node (node (node (lf 5511685) (lf 198949) (lf 14317315465264) (lf 5511685)) (node (lf 7661177353) (lf 14183106911304) (lf 7661177353) (lf 7661177353)) (node (lf 13578312261) (lf 8952246255009832) (lf 13578312261) (lf 13578312261)) (node (lf 28627557) (lf 16795916888106) (lf 28627557) (lf 28627557))) (node (node (lf 4165213703) (lf 210263) (lf 22295900198) (lf 4165213703)) (node (lf 31721609898) (lf 8878025998356496) (lf 31721609898) (lf 31721609898)) (node (lf 5984022775292528652) (lf 7472306008916026) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62248619) (lf 13487288883208) (lf 62248619) (lf 62248619))) (node (node (lf 55913093) (lf 13426105548816) (lf 13494536666172) (lf 55913093)) (node (lf 49114803) (lf 8878301950007320) (lf 49114803) (lf 49114803)) (node (lf 6128983214411523092) (lf 8881882610581582) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65922739) (lf 8176261622958088) (lf 65922739) (lf 65922739))) (node (node (lf 50676383) (lf 17477338463272) (lf 50676383) (lf 50676383)) (node (lf 16794286637) (lf 7261196016713758) (lf 16794286637) (lf 16794286637)) (node (lf 108235) (lf 29967808526) (lf 108235) (lf 108235)) (node (lf 34022746332) (lf 26324529164) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 18632199) (lf 207147) (lf 11429459545124) (lf 18632199)) (node (lf 31317117577) (lf 14596220692558) (lf 31317117577) (lf 31317117577)) (node (lf 5876288089845695494) (lf 8879679023906860) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62245541) (lf 28366630962) (lf 62245541) (lf 62245541))) (node (node (lf 54337159) (lf 201065) (lf 6908254392180778) (lf 54337159)) (node (lf 50157199) (lf 7050087903559696) (lf 50157199) (lf 50157199)) (node (lf 14919441935) (lf 8881879926227002) (lf 14919441935) (lf 14919441935)) (node (lf 34019333805) (lf 6203737748031496) (lf 34019333805) (lf 34019333805))) (node (node (lf 78361) (lf 11222520970264) (lf 8317830993846334) (lf 78361)) (node (lf 93751) (lf 7261195211407384) (lf 93751) (lf 93751)) (node (lf 111315) (lf 29966233608) (lf 111315) (lf 111315)) (node (lf 125669) (lf 16237689055244) (lf 125669) (lf 125669))) (node (node (lf 85667) (lf 17343525746732) (lf 85667) (lf 85667)) (node (lf 17062194719) (lf 8951420279105566) (lf 17062194719) (lf 17062194719)) (node (lf 66437853) (lf 29976772656) (lf 66437853) (lf 66437853)) (node (lf 33356353) (lf 16245742149644) (lf 33356353) (lf 33356353)))) (node (node (node (lf 9808654857) (lf 212283) (lf 12116654317604) (lf 9808654857)) (node (lf 61692587) (lf 17347415701600) (lf 61692587) (lf 61692587)) (node (lf 5912387943877872648) (lf 8881878047178796) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64868007) (lf 32804497464) (lf 64868007) (lf 64868007))) (node (node (lf 9575653213215752) (lf 200053) (lf 16790399776810) (lf 9575653213215752)) (node (lf 8737018385) (lf 7473262444452880) (lf 8737018385) (lf 8737018385)) (node (lf 13040393801) (lf 8880643780942912) (lf 13040393801) (lf 13040393801)) (node (lf 66969323) (lf 8174200038640648) (lf 66969323) (lf 66969323))) (node (node (lf 81563) (lf 17476664491032) (lf 81563) (lf 81563)) (node (lf 16930540709014) (lf 7895888303269912) (lf 16930540709014) (lf 16930540709014)) (node (lf 25473621) (lf 29974088716) (lf 25473621) (lf 25473621)) (node (lf 64344793) (lf 13078728558604) (lf 64344793) (lf 64344793))) (node (node (lf 60119717) (lf 13426116558906) (lf 60119717) (lf 60119717)) (node (lf 34275686047) (lf 7893828866436136) (lf 34275686047) (lf 34275686047)) (node (lf 115297) (lf 16385209064484) (lf 115297) (lf 115297)) (node (lf 200969) (lf 13488094212110) (lf 200969) (lf 200969))))) (node (node (node (node (lf 83591) (lf 208149) (lf 14315704852516) (lf 83591)) (node (lf 7661178405) (lf 14182002492992) (lf 7661178405) (lf 7661178405)) (node (lf 50691232) (lf 8880228242853928) (lf 50691232) (lf 50691232)) (node (lf 117443) (lf 28364533802) (lf 117443) (lf 117443))) (node (node (lf 11279883) (lf 211277) (lf 8175853064191012) (lf 11279883)) (node (lf 14642600461) (lf 6766276462525456) (lf 14642600461) (lf 14642600461)) (node (lf 53843595) (lf 8880504999811126) (lf 53843595) (lf 53843595)) (node (lf 119465) (lf 16248990390376) (lf 119465) (lf 119465))) (node (node (lf 11415071237) (lf 11222518873104) (lf 25517652024) (lf 11415071237)) (node (lf 25950509713) (lf 7189177199251480) (lf 25950509713) (lf 25950509713)) (node (lf 54891153) (lf 7473270497516620) (lf 54891153) (lf 54891153)) (node (lf 61186737) (lf 16236078460936) (lf 61186737) (lf 61186737))) (node (node (lf 10069198377856014) (lf 11842341328936) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25684694683) (lf 8948671500015646) (lf 25684694683) (lf 25684694683)) (node (lf 63051) (lf 31733897228) (lf 63051) (lf 63051)) (node (lf 8954181570909370) (lf 16378081334284) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 18098693) (lf 207141) (lf 25543343160) (lf 18098693)) (node (lf 14107828777) (lf 17344194476104) (lf 14107828777) (lf 14107828777)) (node (lf 28642218693) (lf 7893829403307052) (lf 28642218693) (lf 28642218693)) (node (lf 30726757) (lf 29976719408) (lf 30726757) (lf 30726757))) (node (node (lf 9501844199707654) (lf 221527) (lf 13491315439654) (lf 9501844199707654)) (node (lf 50160299) (lf 8878300876265488) (lf 50160299) (lf 50160299)) (node (lf 31863445189) (lf 7895068232945722) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 9776435043336) (lf 65918635) (lf 65918635))) (node (node (lf 14430743) (lf 14182422453264) (lf 14319978842172) (lf 14430743)) (node (lf 63792787) (lf 7893826718952472) (lf 63792787) (lf 63792787)) (node (lf 8600134121530516) (lf 8952252160589908) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16807938645) (lf 8388192490790920) (lf 16807938645) (lf 16807938645))) (node (node (lf 42283665) (lf 13217267744812) (lf 42283665) (lf 42283665)) (node (lf 21732013667372) (lf 8950045889560606) (lf 21732013667372) (lf 21732013667372)) (node (lf 104091) (lf 16247764342798) (lf 104091) (lf 104091)) (node (lf 130687) (lf 26324531212) (lf 130687) (lf 130687)))) (node (node (node (lf 39657095) (lf 203057) (lf 8174203796737060) (lf 39657095)) (node (lf 8174891678910600) (lf 17344989535267) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 54365831) (lf 8880228779724844) (lf 54365831) (lf 54365831)) (node (lf 8601235784829092) (lf 15972895871026) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 2285640201) (lf 209257) (lf 8385998030921770) (lf 2285640201)) (node (lf 62750375) (lf 7894512839983120) (lf 62750375) (lf 62750375)) (node (lf 6020685853485732878) (lf 7261750335934528) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62245549) (lf 6907425195051016) (lf 62245549) (lf 62245549))) (node (node (lf 9857679021583380) (lf 13424765463576) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8470687255) (lf 8950045084254232) (lf 8470687255) (lf 8470687255)) (node (lf 111255) (lf 14526151952392) (lf 111255) (lf 111255)) (node (lf 126583) (lf 23664287756) (lf 126583) (lf 126583))) (node (node (lf 13566757381) (lf 13218609922102) (lf 13566757381) (lf 13566757381)) (node (lf 34276212411) (lf 6415398032922664) (lf 34276212411) (lf 34276212411)) (node (lf 113365) (lf 58540092) (lf 113365) (lf 113365)) (node (lf 197891) (lf 12116139991054) (lf 197891) (lf 197891)))) (node (node (node (lf 22720877191) (lf 205117) (lf 8315628480913444) (lf 22720877191)) (node (lf 88621) (lf 17488612752508) (lf 88621) (lf 88621)) (node (lf 31325522569) (lf 7190418176373814) (lf 31325522569) (lf 31325522569)) (node (lf 24753131276328) (lf 28371355708) (lf 24753131276328) (lf 24753131276328))) (node (node (lf 28089589385) (lf 215971) (lf 12255704933424) (lf 28089589385)) (node (lf 20899323729936) (lf 7895887229528080) (lf 20899323729936) (lf 20899323729936)) (node (lf 10891858449) (lf 8951424842508352) (lf 10891858449) (lf 10891858449)) (node (lf 62770895) (lf 11700579357704) (lf 62770895) (lf 62770895))) (node (node (lf 41760403) (lf 13425303909406) (lf 41760403) (lf 41760403)) (node (lf 8739122729) (lf 8952244107526168) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 29976715276) (lf 25473561) (lf 25473561)) (node (lf 33081643224) (lf 16377276024844) (lf 33081643224) (lf 33081643224))) (node (node (lf 13838864935) (lf 14044994508858) (lf 13838864935) (lf 13838864935)) (node (lf 66944671) (lf 7049678807921704) (lf 66944671) (lf 66944671)) (node (lf 30255981217) (lf 14523743888422) (lf 30255981217) (lf 30255981217)) (node (lf 199949) (lf 16236883769358) (lf 199949) (lf 199949)))))) (node (node (node (node (node (lf 5639) (lf 197903) (lf 6204151675507732) (lf 5639)) (node (lf 10351222038742022) (lf 15419384053818) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17071677) (lf 8949634914874408) (lf 17071677) (lf 17071677)) (node (lf 52837) (lf 15349988228134) (lf 52837) (lf 52837))) (node (node (lf 27017941637) (lf 211265) (lf 13491047002148) (lf 27017941637)) (node (lf 8199099941) (lf 6554757911556112) (lf 8199099941) (lf 8199099941)) (node (lf 8177095005538440) (lf 7190830493237302) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 119527) (lf 31999188028) (lf 119527) (lf 119527))) (node (node (lf 12116140825736) (lf 210303) (lf 13080339183664) (lf 12116140825736)) (node (lf 46488209) (lf 8954167179147280) (lf 46488209) (lf 46488209)) (node (lf 28105874065) (lf 8880507415730248) (lf 28105874065) (lf 28105874065)) (node (lf 66969323) (lf 8174474916549640) (lf 66969323) (lf 66969323))) (node (node (lf 58016405) (lf 14040692201502) (lf 58016405) (lf 58016405)) (node (lf 21449081638936) (lf 7048440515153950) (lf 21449081638936) (lf 21449081638936)) (node (lf 56994457) (lf 55343116) (lf 56994457) (lf 56994457)) (node (lf 32831035) (lf 22295890956) (lf 32831035) (lf 32831035)))) (node (node (node (lf 99987) (lf 220441) (lf 22322116646) (lf 99987)) (node (lf 14105727527) (lf 15419385626688) (lf 14105727527) (lf 14105727527)) (node (lf 35395) (lf 8950871865464872) (lf 35395) (lf 35395)) (node (lf 124651) (lf 15349989276714) (lf 124651) (lf 124651))) (node (node (lf 10346570253) (lf 215375) (lf 8389845516341284) (lf 10346570253)) (node (lf 23801976485) (lf 6415119933788176) (lf 23801976485) (lf 23801976485)) (node (lf 10891859525) (lf 7895892329801782) (lf 10891859525) (lf 10891859525)) (node (lf 28628523) (lf 21510494216) (lf 28628523) (lf 28628523))) (node (node (lf 76435) (lf 13423421184016) (lf 31972685880) (lf 76435)) (node (lf 50684561) (lf 6415395885439000) (lf 50684561) (lf 50684561)) (node (lf 108227) (lf 8951426453121100) (lf 108227) (lf 108227)) (node (lf 32004743344) (lf 16236078462984) (lf 32004743344) (lf 32004743344))) (node (node (lf 7821947101064334) (lf 13426111840296) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17205419664554) (lf 8949358694788126) (lf 17205419664554) (lf 17205419664554)) (node (lf 113363) (lf 15346492262414) (lf 113363) (lf 113363)) (node (lf 32823869) (lf 13492657610764) (lf 32823869) (lf 32823869)))) (node (node (node (lf 43330181) (lf 207143) (lf 26348652604) (lf 43330181)) (node (lf 22726658697) (lf 14183643782220) (lf 22726658697) (lf 22726658697)) (node (lf 8036082504795268) (lf 8879266707043372) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 15350796159024) (lf 26511909) (lf 26511909))) (node (node (lf 21378702983) (lf 213345) (lf 8175853332626470) (lf 21378702983)) (node (lf 62743207) (lf 8878988071037968) (lf 62743207) (lf 62743207)) (node (lf 15146256012484) (lf 8950874281383994) (lf 15146256012484) (lf 15146256012484)) (node (lf 12814616116631596) (lf 21510516744) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 48050839) (lf 15419373043728) (lf 16245742149692) (lf 48050839)) (node (lf 64317077) (lf 7260782894543896) (lf 64317077) (lf 64317077)) (node (lf 45591) (lf 29972566024) (lf 45591) (lf 45591)) (node (lf 66448115) (lf 12113699413004) (lf 66448115) (lf 66448115))) (node (node (lf 59081377) (lf 14041901471788) (lf 59081377) (lf 59081377)) (node (lf 17062723131) (lf 7895339352758302) (lf 17062723131) (lf 17062723131)) (node (lf 25475661) (lf 29969379348) (lf 25475661) (lf 25475661)) (node (lf 34290392767) (lf 32779565068) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 6977933276680327) (lf 210231) (lf 11704338502692) (lf 6977933276680327)) (node (lf 10488934528992266) (lf 17482447125582) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14114132549) (lf 8950872402335788) (lf 14114132549) (lf 14114132549)) (node (lf 27037223) (lf 29980392504) (lf 27037223) (lf 27037223))) (node (node (lf 10884489743) (lf 209261) (lf 16240641863722) (lf 10884489743)) (node (lf 16380783056014) (lf 7895062595801104) (lf 16380783056014) (lf 16380783056014)) (node (lf 8389164252632206) (lf 7262025213843520) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 31869737645) (lf 5992768952880136) (lf 31869737645) (lf 31869737645))) (node (node (lf 29167530633) (lf 14044985595928) (lf 29167530633) (lf 29167530633)) (node (lf 5588619561984085014) (lf 7473126079240216) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126687) (lf 16795907975176) (lf 126687) (lf 126687)) (node (lf 126695) (lf 31180509196) (lf 126695) (lf 126695))) (node (node (lf 10280714512909316) (lf 15417633194038) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 66945727) (lf 7259822969346088) (lf 66945727) (lf 66945727)) (node (lf 48719) (lf 15348108648484) (lf 48719) (lf 48719)) (node (lf 203659) (lf 11289068849166) (lf 203659) (lf 203659))))) (node (node (node (node (lf 69253) (lf 215313) (lf 13076581085204) (lf 69253)) (node (lf 31048683143) (lf 17480968371258) (lf 31048683143) (lf 31048683143)) (node (lf 8740172337) (lf 7472303592996904) (lf 8740172337) (lf 8740172337)) (node (lf 54887) (lf 16246160021542) (lf 54887) (lf 54887))) (node (node (lf 7047339141565572) (lf 206151) (lf 13078728570916) (lf 7047339141565572)) (node (lf 14645746219) (lf 7469551592681488) (lf 14645746219) (lf 14645746219)) (node (lf 104011) (lf 8879680366084150) (lf 104011) (lf 104011)) (node (lf 61197993) (lf 16797532743742) (lf 61197993) (lf 61197993))) (node (node (lf 14317315498632) (lf 199041) (lf 16241447172144) (lf 14317315498632)) (node (lf 90793) (lf 7892177451498520) (lf 90793) (lf 90793)) (node (lf 54894225) (lf 8951013599386696) (lf 54894225) (lf 54894225)) (node (lf 62773937) (lf 7330462296989704) (lf 62773937) (lf 62773937))) (node (node (lf 57753754) (lf 14594742986782) (lf 57753754) (lf 57753754)) (node (lf 8202774059) (lf 6767240414255134) (lf 8202774059) (lf 8202774059)) (node (lf 111305) (lf 28371355660) (lf 111305) (lf 111305)) (node (lf 66451179) (lf 22831715340) (lf 66451179) (lf 66451179)))) (node (node (node (lf 5509637) (lf 217375) (lf 23664291888) (lf 5509637)) (node (lf 7663276581) (lf 17480969944128) (lf 7663276581) (lf 7663276581)) (node (lf 104131) (lf 7895890450753576) (lf 104131) (lf 104131)) (node (lf 100003) (lf 15972893773866) (lf 100003) (lf 100003))) (node (node (lf 9434640309819908) (lf 212309) (lf 12116922753062) (lf 9434640309819908)) (node (lf 23667758244) (lf 7189176125509648) (lf 23667758244) (lf 23667758244)) (node (lf 14651005453) (lf 7050093540704314) (lf 14651005453) (lf 14651005453)) (node (lf 62773995) (lf 18268297224) (lf 62773995) (lf 62773995))) (node (node (lf 55915157) (lf 13213483681296) (lf 14319978842168) (lf 55915157)) (node (lf 10774259678340642) (lf 7259820821862424) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 15725791765) (lf 7895895551027278) (lf 15725791765) (lf 15725791765)) (node (lf 65923827) (lf 8175849306094600) (lf 65923827) (lf 65923827))) (node (node (lf 7824008685366414) (lf 15419379335208) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740173357) (lf 8949633572697118) (lf 8740173357) (lf 8740173357)) (node (lf 114379) (lf 14523737596942) (lf 114379) (lf 114379)) (node (lf 34021432029) (lf 16791205077004) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 3936775) (lf 199979) (lf 14319999819844) (lf 3936775)) (node (lf 31317118601) (lf 17344731347020) (lf 31317118601) (lf 31317118601)) (node (lf 20746823) (lf 7261197895761964) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 16385212210224) (lf 61196965) (lf 61196965))) (node (node (lf 54338191) (lf 221537) (lf 6274935689863210) (lf 54338191)) (node (lf 50157223) (lf 7894100523119632) (lf 50157223) (lf 50157223)) (node (lf 16247379040964) (lf 7895892866672698) (lf 16247379040964) (lf 16247379040964)) (node (lf 66444011) (lf 16239307053064) (lf 66444011) (lf 66444011))) (node (node (lf 48053911) (lf 17476662393872) (lf 16386939738172) (lf 48053911)) (node (lf 64054420) (lf 8949632767390744) (lf 64054420) (lf 64054420)) (node (lf 36375) (lf 15348101308424) (lf 36375) (lf 36375)) (node (lf 66448101) (lf 11702186289164) (lf 66448101) (lf 66448101))) (node (node (lf 22051) (lf 15416291016748) (lf 22051) (lf 22051)) (node (lf 8471211551) (lf 8951007962242078) (lf 8471211551) (lf 8471211551)) (node (lf 32815693) (lf 29974151206) (lf 32815693) (lf 32815693)) (node (lf 17556546632894) (lf 15969252575244) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 5509489161) (lf 207161) (lf 8174478674646052) (lf 5509489161)) (node (lf 10492234942923786) (lf 17345813477460) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5912387943877872708) (lf 7895890987624492) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 31730751544) (lf 61197991) (lf 61197991))) (node (node (lf 10884489737) (lf 209263) (lf 15965762910250) (lf 10884489737)) (node (lf 8737020457) (lf 7895337473710096) (lf 8737020457) (lf 8737020457)) (node (lf 10892384841) (lf 8950875086690368) (lf 10892384841) (lf 10892384841)) (node (lf 25166254492750) (lf 6696456399899656) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 8140307) (lf 15415080173592) (lf 8140307) (lf 8140307)) (node (lf 33201942183) (lf 7895475986406424) (lf 33201942183) (lf 33201942183)) (node (lf 126615) (lf 28362950668) (lf 126615) (lf 126615)) (node (lf 66973415) (lf 12116652214284) (lf 66973415) (lf 66973415))) (node (node (lf 44386949) (lf 17479217511478) (lf 44386949) (lf 44386949)) (node (lf 34275686071) (lf 8948672842192936) (lf 34275686071) (lf 34275686071)) (node (lf 114383) (lf 15349987703844) (lf 114383) (lf 114383)) (node (lf 207763) (lf 12113702576142) (lf 207763) (lf 207763))))) (node (node (node (node (lf 99973) (lf 199957) (lf 11704364717092) (lf 99973)) (node (lf 8104935117636742) (lf 14044996081728) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 11263474171670576) (lf 7191378370007080) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118501) (lf 14523476500522) (lf 118501) (lf 118501))) (node (node (lf 7048439728771716) (lf 216393) (lf 16239836559396) (lf 7048439728771716)) (node (lf 14642600485) (lf 6062589015505936) (lf 14642600485) (lf 14642600485)) (node (lf 5948486421909898250) (lf 8950598866604086) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 61197001) (lf 16246167885892) (lf 61197001) (lf 61197001))) (node (node (lf 7400970914441363) (lf 34142485539) (lf 8317004481071152) (lf 7400970914441363)) (node (lf 25950509737) (lf 6555858496933912) (lf 25950509737) (lf 25950509737)) (node (lf 59089613) (lf 8881881805275208) (lf 59089613) (lf 59089613)) (node (lf 62247633) (lf 18269368328) (lf 62247633) (lf 62247633))) (node (node (lf 10069194215795726) (lf 17339227109406) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 5660817894048293914) (lf 7470927861274654) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 47643) (lf 31193878540) (lf 47643) (lf 47643)) (node (lf 66975419) (lf 14316489167884) (lf 66975419) (lf 66975419)))) (node (node (node (lf 9705989) (lf 199973) (lf 16241460828208) (lf 9705989)) (node (lf 14107824677) (lf 14595423774792) (lf 14107824677) (lf 14107824677)) (node (lf 5840188786643076100) (lf 8954170400372776) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30724709) (lf 14523746509872) (lf 30724709) (lf 30724709))) (node (node (lf 10611335695) (lf 213335) (lf 15965226037286) (lf 10611335695)) (node (lf 31720821924) (lf 8948394743058448) (lf 31720821924) (lf 31720821924)) (node (lf 5984586550283113484) (lf 7894518477127738) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65920747) (lf 14311925749768) (lf 65920747) (lf 65920747))) (node (node (lf 109205) (lf 14040688531472) (lf 14319173532732) (lf 109205)) (node (lf 48064147) (lf 8948670694709272) (lf 48064147) (lf 48064147)) (node (lf 32939281045) (lf 8952251355283534) (lf 32939281045) (lf 32939281045)) (node (lf 8813030826419378) (lf 8387367857063944) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 59064991) (lf 17480963652648) (lf 59064991) (lf 59064991)) (node (lf 21723960603692) (lf 7472302250819614) (lf 21723960603692) (lf 21723960603692)) (node (lf 128723) (lf 15349981936654) (lf 128723) (lf 128723)) (node (lf 34022742236) (lf 27938287628) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 37556871) (lf 208171) (lf 11429460593700) (lf 37556871)) (node (lf 31319216777) (lf 14596229081166) (lf 31319216777) (lf 31319216777)) (node (lf 54366919) (lf 8950047768608812) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 29977243698) (lf 64342725) (lf 64342725))) (node (node (lf 54345359) (lf 202089) (lf 7330466860392490) (lf 54345359)) (node (lf 62750379) (lf 7190825392963600) (lf 62750379) (lf 62750379)) (node (lf 14918915655) (lf 8952248670928954) (lf 14918915655) (lf 14918915655)) (node (lf 31871310509) (lf 11288262494216) (lf 31871310509) (lf 31871310509))) (node (node (lf 3361483273) (lf 13421544225816) (lf 8599306777960516) (lf 3361483273)) (node (lf 8470687283) (lf 7472301445513240) (lf 8470687283) (lf 8470687283)) (node (lf 114393) (lf 28355622920) (lf 114393) (lf 114393)) (node (lf 125653) (lf 22053668876) (lf 125653) (lf 125653))) (node (node (lf 87715) (lf 17477875334188) (lf 87715) (lf 87715)) (node (lf 11197297584796726) (lf 8881876168130590) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 115421) (lf 55394360) (lf 115421) (lf 115421)) (node (lf 33342017) (lf 16248963387404) (lf 33342017) (lf 33342017)))) (node (node (node (lf 4757210232804084740) (lf 198973) (lf 12116655366180) (lf 4757210232804084740)) (node (lf 49108619) (lf 17347424090208) (lf 49108619) (lf 49108619)) (node (lf 5912387943877871624) (lf 8952246791880748) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60657319) (lf 32807643192) (lf 60657319) (lf 60657319))) (node (node (lf 9575653213214728) (lf 202101) (lf 8175853869497386) (lf 9575653213214728)) (node (lf 10700453749739536) (lf 7895474912664592) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 10892382737) (lf 8951012525644864) (lf 10892382737) (lf 10892382737)) (node (lf 62772943) (lf 8314937528044552) (lf 62772943) (lf 62772943))) (node (node (lf 79507) (lf 17480959458328) (lf 79507) (lf 79507)) (node (lf 16929599868054) (lf 8881050729097240) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374409) (lf 28364526604) (lf 23374409) (lf 23374409)) (node (lf 33081643224) (lf 14315683858444) (lf 33081643224) (lf 33081643224))) (node (node (lf 8033879178167428) (lf 13768902611002) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 50163359) (lf 8878991292263464) (lf 50163359) (lf 50163359)) (node (lf 25475665) (lf 14522670142502) (lf 25475665) (lf 25475665)) (node (lf 201993) (lf 13488094214158) (lf 201993) (lf 201993))))) (node (node (node (node (lf 99975) (lf 211225) (lf 15964972306468) (lf 99975)) (node (lf 5513169417) (lf 14182435036224) (lf 5513169417) (lf 5513169417)) (node (lf 25953919136) (lf 8950596987555880) (lf 25953919136) (lf 25953919136)) (node (lf 117411) (lf 29975146538) (lf 117411) (lf 117411))) (node (node (lf 44899979) (lf 212301) (lf 8316590553594916) (lf 44899979)) (node (lf 8199096845) (lf 7892176377756688) (lf 8199096845) (lf 8199096845)) (node (lf 61710027) (lf 8950873744513078) (lf 61710027) (lf 61710027)) (node (lf 61182633) (lf 16248993536104) (lf 61182633) (lf 61182633))) (node (node (lf 18969802318852) (lf 13421542128656) (lf 26324531256) (lf 18969802318852)) (node (lf 50684589) (lf 7470652178059288) (lf 50684589) (lf 50684589)) (node (lf 59089553) (lf 8880645391555660) (lf 59089553) (lf 59089553)) (node (lf 32005804240) (lf 13074970474504) (lf 32005804240) (lf 32005804240))) (node (node (lf 5155429569463331854) (lf 13423427475496) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33738815147) (lf 6556821374921758) (lf 33738815147) (lf 33738815147)) (node (lf 38427) (lf 32002333708) (lf 38427) (lf 38427)) (node (lf 129661) (lf 16790399767564) (lf 129661) (lf 129661)))) (node (node (node (lf 18106885) (lf 208165) (lf 26348652600) (lf 18106885)) (node (lf 14105727497) (lf 17344202864712) (lf 14105727497) (lf 14105727497)) (node (lf 30789702341) (lf 8878991829134380) (lf 30789702341) (lf 30789702341)) (node (lf 28625477) (lf 28366108720) (lf 28625477) (lf 28625477))) (node (node (lf 9505142734590982) (lf 210267) (lf 14315952306214) (lf 9505142734590982)) (node (lf 46487183) (lf 8948669620967440) (lf 46487183) (lf 46487183)) (node (lf 31864494789) (lf 8880230658773050) (lf 31864494789) (lf 31864494789)) (node (lf 61707947) (lf 6905913366551560) (lf 61707947) (lf 61707947))) (node (node (lf 8138259) (lf 14590444349456) (lf 15969252575292) (lf 8138259)) (node (lf 32664022707) (lf 8878989144779800) (lf 32664022707) (lf 32664022707)) (node (lf 8599858840176788) (lf 8954176305952852) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 25580319073380) (lf 8599298724896776) (lf 25580319073380) (lf 25580319073380))) (node (node (lf 50676377) (lf 13217242578988) (lf 50676377) (lf 50676377)) (node (lf 21732014455340) (lf 7191377027829790) (lf 21732014455340) (lf 21732014455340)) (node (lf 128667) (lf 16385203297294) (lf 128667) (lf 128667)) (node (lf 33353327) (lf 27938289676) (lf 33353327) (lf 33353327)))) (node (node (node (lf 43851399) (lf 197939) (lf 8314941286140964) (lf 43851399)) (node (lf 15965644998792) (lf 17344999782478) (lf 15965644998792) (lf 15965644998792)) (node (lf 60657287) (lf 8950597524426796) (lf 60657287) (lf 60657287)) (node (lf 118375) (lf 16246163167282) (lf 118375) (lf 118375))) (node (node (lf 6581132813) (lf 199021) (lf 8597104265027626) (lf 6581132813)) (node (lf 62738063) (lf 8879675265810448) (lf 62738063) (lf 62738063)) (node (lf 6020685853485730830) (lf 7472856570040384) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66443981) (lf 7329637663262728) (lf 66443981) (lf 66443981))) (node (node (lf 5047131659050690568) (lf 13425302336536) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8470160935) (lf 7472851201331224) (lf 8470160935) (lf 8470160935)) (node (lf 108231) (lf 14527762571272) (lf 108231) (lf 108231)) (node (lf 31254071) (lf 41971724) (lf 31254071) (lf 31254071))) (node (node (lf 10276865685341188) (lf 13426115510326) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 50691767) (lf 6556135522326568) (lf 50691767) (lf 50691767)) (node (lf 66435789) (lf 29980442686) (lf 66435789) (lf 66435789)) (node (lf 199555) (lf 21512089614) (lf 199555) (lf 199555)))) (node (node (node (lf 27015844487) (lf 208189) (lf 8597103459721252) (lf 27015844487)) (node (lf 6588487205) (lf 17488621141116) (lf 6588487205) (lf 6588487205)) (node (lf 29180138121) (lf 7894105623393334) (lf 29180138121) (lf 29180138121)) (node (lf 12673603213496360) (lf 29981968444) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 28093784719) (lf 199555) (lf 23638077488) (lf 28093784719)) (node (lf 20899323727888) (lf 8881049655355408) (lf 20899323727888) (lf 20899323727888)) (node (lf 13040392721) (lf 8881880731533376) (lf 13040392721) (lf 13040392721)) (node (lf 122599) (lf 11700580406280) (lf 122599) (lf 122599))) (node (node (lf 49102491) (lf 13216058474526) (lf 49102491) (lf 49102491)) (node (lf 8739122713) (lf 8954168252889112) (lf 8739122713) (lf 8739122713)) (node (lf 23368217) (lf 28366627852) (lf 23368217) (lf 23368217)) (node (lf 64606424) (lf 16789594458124) (lf 64606424) (lf 64606424))) (node (node (lf 10347921624810502) (lf 14181219474490) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8950050334534814) (lf 7190416297325608) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 15491736383696) (lf 28363485222) (lf 15491736383696) (lf 15491736383696)) (node (lf 203021) (lf 16374323247118) (lf 203021) (lf 203021)))))) (node (node (node (node (node (lf 9735) (lf 206095) (lf 11702191019028) (lf 9735)) (node (lf 48059047) (lf 17342315427898) (lf 48059047) (lf 48059047)) (node (lf 8740696625) (lf 7050091124785192) (lf 8740696625) (lf 8740696625)) (node (lf 54885) (lf 14526159816742) (lf 54885) (lf 54885))) (node (node (lf 27017945737) (lf 222127) (lf 14315683868708) (lf 27017945737)) (node (lf 6051088909) (lf 6765864145661968) (lf 6051088909) (lf 6051088909)) (node (lf 8177644761352328) (lf 7261199237939254) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61198025) (lf 32002333756) (lf 61198025) (lf 61198025))) (node (node (lf 14315164081288) (lf 211867) (lf 13492657616944) (lf 14315164081288)) (node (lf 90797) (lf 5921852599843864) (lf 90797) (lf 90797)) (node (lf 54894281) (lf 8950876160432200) (lf 54894281) (lf 54894281)) (node (lf 66969295) (lf 12112896221192) (lf 66969295) (lf 66969295))) (node (node (lf 42022036) (lf 14044987168798) (lf 42022036) (lf 42022036)) (node (lf 95803) (lf 7892865451577374) (lf 95803) (lf 95803)) (node (lf 59093705) (lf 58488844) (lf 59093705) (lf 59093705)) (node (lf 33355323) (lf 16240104983564) (lf 33355323) (lf 33355323)))) (node (node (node (lf 6836920372497540) (lf 210207) (lf 12117486886954) (lf 6836920372497540)) (node (lf 7661178377) (lf 17343120734272) (lf 7661178377) (lf 7661178377)) (node (lf 38467) (lf 7895478133890088) (lf 38467) (lf 38467)) (node (lf 120515) (lf 14526160865322) (lf 120515) (lf 120515))) (node (node (lf 9432437527680004) (lf 216399) (lf 6204154091426854) (lf 9432437527680004)) (node (lf 31856089771) (lf 6555857423192080) (lf 31856089771) (lf 31856089771)) (node (lf 10891859469) (lf 8881879389356086) (lf 10891859469) (lf 10891859469)) (node (lf 29152843) (lf 11288257239048) (lf 29152843) (lf 29152843))) (node (node (lf 55913107) (lf 13424763366416) (lf 13494536666168) (lf 55913107)) (node (lf 91699) (lf 6556133374842904) (lf 91699) (lf 91699)) (node (lf 124627) (lf 8881882342146124) (lf 124627) (lf 124627)) (node (lf 31736307888) (lf 16373517940744) (lf 31736307888) (lf 31736307888))) (node (node (lf 7824008820896918) (lf 14044989790248) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17205419664538) (lf 6768202486936606) (lf 17205419664538) (lf 17205419664538)) (node (lf 113355) (lf 15346760698894) (lf 113355) (lf 113355)) (node (lf 16807942717) (lf 15966568210444) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 51718789) (lf 208167) (lf 27959271484) (lf 51718789)) (node (lf 31317118629) (lf 14595952257100) (lf 31317118629) (lf 31317118629)) (node (lf 8036632260609156) (lf 8949635451745324) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 15972895346736) (lf 62247653) (lf 62247653))) (node (node (lf 38084231) (lf 215393) (lf 8316590822030374) (lf 38084231)) (node (lf 50160271) (lf 8949356815739920) (lf 50160271) (lf 50160271)) (node (lf 16245767640260) (lf 7895480549809210) (lf 16245767640260) (lf 16245767640260)) (node (lf 12815647313008684) (lf 21510518792) (lf 12815647313008684) (lf 12815647313008684))) (node (node (lf 41758355) (lf 17339223439376) (lf 16383181627452) (lf 41758355)) (node (lf 64309909) (lf 7471889128649752) (lf 64309909) (lf 64309909)) (node (lf 42567) (lf 15346490689544) (lf 42567) (lf 42567)) (node (lf 64349909) (lf 19074653196) (lf 64349909) (lf 64349909))) (node (node (lf 7894515137982608) (lf 14044990838828) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8740695583) (lf 8880501778585630) (lf 8740695583) (lf 8740695583)) (node (lf 32817757) (lf 15349983509524) (lf 32817757) (lf 32817757)) (node (lf 17557085609182) (lf 14319173532684) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 70153) (lf 198969) (lf 6696735035905060) (lf 70153)) (node (lf 10492234943190562) (lf 15421659725908) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 10890807817) (lf 7895478670761004) (lf 10890807817) (lf 10890807817)) (node (lf 62771943) (lf 28371355704) (lf 62771943) (lf 62771943))) (node (node (lf 6581131785) (lf 197999) (lf 13079533877290) (lf 6581131785)) (node (lf 16380783053966) (lf 8880225021628432) (lf 16380783053966) (lf 16380783053966)) (node (lf 8389164252630158) (lf 7473131447949376) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882779749193900) (lf 6203875186985992) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14864921996436) (lf 14178129583128) (lf 14864921996436) (lf 14864921996436)) (node (lf 5588619561848556566) (lf 7895338547451928) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 114327) (lf 29967784972) (lf 114327) (lf 114327)) (node (lf 126647) (lf 31717382156) (lf 126647) (lf 126647))) (node (node (lf 45437605) (lf 15419383005238) (lf 45437605) (lf 45437605)) (node (lf 34276212383) (lf 7470929203451944) (lf 34276212383) (lf 34276212383)) (node (lf 65119) (lf 29973573668) (lf 65119) (lf 65119)) (node (lf 204035) (lf 8314800894396430) (lf 204035) (lf 204035))))) (node (node (node (node (lf 71301) (lf 216337) (lf 13488899520532) (lf 71301)) (node (lf 48057991) (lf 13769707917376) (lf 48057991) (lf 48057991)) (node (lf 17070649) (lf 7894516061208616) (lf 17070649) (lf 17070649)) (node (lf 58983) (lf 16247770634278) (lf 58983) (lf 58983))) (node (node (lf 7048438653193348) (lf 211273) (lf 13491047004196) (lf 7048438653193348)) (node (lf 14641550861) (lf 7891764060893200) (lf 14641550861) (lf 14641550861)) (node (lf 20748875) (lf 8950049110786102) (lf 20748875) (lf 20748875)) (node (lf 119525) (lf 14527778299972) (lf 119525) (lf 119525))) (node (node (lf 13380115) (lf 201089) (lf 16378886649904) (lf 13380115)) (node (lf 50684561) (lf 8877339877325848) (lf 50684561) (lf 50684561)) (node (lf 30253882057) (lf 7895894745720904) (lf 30253882057) (lf 30253882057)) (node (lf 62771921) (lf 8174887233413128) (lf 62771921) (lf 62771921))) (node (node (lf 57750676) (lf 15414394373662) (lf 57750676) (lf 57750676)) (node (lf 8202774043) (lf 7048715393062942) (lf 8202774043) (lf 8202774043)) (node (lf 56988313) (lf 29981968396) (lf 56988313) (lf 56988313)) (node (lf 66451131) (lf 22832763916) (lf 66451131) (lf 66451131)))) (node (node (node (lf 9703941) (lf 218399) (lf 23664293936) (lf 9703941)) (node (lf 6587435529) (lf 14045667956808) (lf 6587435529) (lf 6587435529)) (node (lf 100933) (lf 8951421621282856) (lf 100933) (lf 100933)) (node (lf 8530729332999330) (lf 16383600024618) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 73231) (lf 214357) (lf 12116923801638) (lf 73231)) (node (lf 16241464267940) (lf 7470651104317456) (lf 16241464267940) (lf 16241464267940)) (node (lf 14649952781) (lf 7190831030108218) (lf 14649952781) (lf 14649952781)) (node (lf 65919723) (lf 18269345800) (lf 65919723) (lf 65919723))) (node (node (lf 55915157) (lf 13216054804496) (lf 16244131530808) (lf 55915157)) (node (lf 10774259140674578) (lf 7470927055968280) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6128983214411523140) (lf 8881057976854606) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64349875) (lf 8316586795498504) (lf 64349875) (lf 64349875))) (node (node (lf 42286745) (lf 17339899508776) (lf 42286745) (lf 42286745)) (node (lf 16794286651) (lf 7050089782607902) (lf 16794286651) (lf 16794286651)) (node (lf 128735) (lf 29967806478) (lf 128735) (lf 128735)) (node (lf 17419646130396) (lf 23906509836) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 10228231) (lf 203051) (lf 5992772710976548) (lf 10228231)) (node (lf 23800924809) (lf 17344739735628) (lf 23800924809) (lf 23800924809)) (node (lf 27038279) (lf 7472304129867820) (lf 27038279) (lf 27038279)) (node (lf 64346853) (lf 16795918460976) (lf 64346853) (lf 64346853))) (node (node (lf 41754251) (lf 207203) (lf 12117459623978) (lf 41754251)) (node (lf 44912271) (lf 8879262948946960) (lf 44912271) (lf 44912271)) (node (lf 106063) (lf 8881055292500026) (lf 106063) (lf 106063)) (node (lf 62248653) (lf 5851894024521736) (lf 62248653) (lf 62248653))) (node (node (lf 48049799) (lf 17474107508240) (lf 16799258171452) (lf 48049799)) (node (lf 32795871380) (lf 7050088977301528) (lf 32795871380) (lf 32795871380)) (node (lf 60951) (lf 14523736024072) (lf 60951) (lf 60951)) (node (lf 66448085) (lf 12114504722444) (lf 66448085) (lf 66448085))) (node (node (lf 26147) (lf 15419380383788) (lf 26147) (lf 26147)) (node (lf 17062196791) (lf 7895889108576286) (lf 17062196791) (lf 17062196791)) (node (lf 59095765) (lf 28364587050) (lf 59095765) (lf 59095765)) (node (lf 8989227831901374) (lf 16244131530764) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 9804456457) (lf 208185) (lf 8315216164049956) (lf 9804456457)) (node (lf 49109675) (lf 17483244043348) (lf 49109675) (lf 49109675)) (node (lf 5911824443228325896) (lf 8881053413451820) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770887) (lf 31999188024) (lf 62770887) (lf 62770887))) (node (node (lf 9575649051678728) (lf 218023) (lf 16240641865770) (lf 9575649051678728)) (node (lf 6588486161) (lf 8880499899537424) (lf 6588486161) (lf 6588486161)) (node (lf 13040393805) (lf 7473268886903872) (lf 13040393805) (lf 13040393805)) (node (lf 25168269071438) (lf 6907562634005512) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 8140299) (lf 15419375140888) (lf 8140299) (lf 8140299)) (node (lf 13081309170838) (lf 8880638412233752) (lf 13081309170838) (lf 13081309170838)) (node (lf 8670640303869078) (lf 29973563404) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66973367) (lf 22026405900) (lf 66973367) (lf 66973367))) (node (node (lf 60117669) (lf 17480967322678) (lf 60117669) (lf 60117669)) (node (lf 50165407) (lf 6556822717099048) (lf 50165407) (lf 50165407)) (node (lf 130783) (lf 15350793013284) (lf 130783) (lf 130783)) (node (lf 209815) (lf 19074674702) (lf 209815) (lf 209815))))) (node (node (node (node (lf 71303) (lf 202005) (lf 12116681580580) (lf 71303)) (node (lf 86569) (lf 14182002491427) (lf 86569) (lf 86569)) (node (lf 25954181793) (lf 7472853348814888) (lf 25954181793) (lf 25954181793)) (node (lf 120549) (lf 15348110221354) (lf 120549) (lf 120549))) (node (node (lf 3938827) (lf 221513) (lf 16377276037156) (lf 3938827)) (node (lf 8200149517) (lf 6414432739015696) (lf 8200149517) (lf 8200149517)) (node (lf 54368971) (lf 7473130105772086) (lf 54368971) (lf 54368971)) (node (lf 61196969) (lf 16795923703876) (lf 61196969) (lf 61196969))) (node (node (lf 76309) (lf 11221713563664) (lf 8598479459878960) (lf 76309)) (node (lf 23801975441) (lf 6766964731039768) (lf 23801975441) (lf 23801975441)) (node (lf 54893201) (lf 8952250549977160) (lf 54893201) (lf 54893201)) (node (lf 62247601) (lf 14311925772296) (lf 62247601) (lf 62247601))) (node (node (lf 10069198377858070) (lf 17343522076702) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5660817893911712794) (lf 7893140329486366) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 42571) (lf 31197024268) (lf 42571) (lf 42571)) (node (lf 65922747) (lf 15965762901004) (lf 65922747) (lf 65922747)))) (node (node (node (lf 18094597) (lf 202021) (lf 16378899782704) (lf 18094597)) (node (lf 14103628297) (lf 15420049113160) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336398889988) (lf 6767929488075820) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576901) (lf 15348380230704) (lf 27576901) (lf 27576901))) (node (node (lf 10611334667) (lf 214359) (lf 16240104992806) (lf 10611334667)) (node (lf 31721609892) (lf 6767238535206928) (lf 31721609892) (lf 31721609892)) (node (lf 5984586550283110412) (lf 8879680902955066) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 16236078438408) (lf 62772939) (lf 62772939))) (node (node (lf 77335) (lf 14044983498768) (lf 15968447265852) (lf 77335)) (node (lf 63794867) (lf 6556820569615384) (lf 63794867) (lf 63794867)) (node (lf 8600134121530564) (lf 8954175500646478) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 125557) (lf 8177086256685064) (lf 125557) (lf 125557))) (node (node (lf 25946308249) (lf 13425307579436) (lf 25946308249) (lf 25946308249)) (node (lf 11126791401141292) (lf 7894514719031326) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 108187) (lf 15352397864974) (lf 108187) (lf 108187)) (node (lf 17419646130396) (lf 31703724044) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 43848327) (lf 198961) (lf 6696460157996068) (lf 43848327)) (node (lf 12117354301576) (lf 15420854419534) (lf 12117354301576) (lf 12117354301576)) (node (lf 60658375) (lf 7191378906877996) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 15349991373874) (lf 64342693) (lf 64342693))) (node (node (lf 7258857692533894) (lf 204137) (lf 8174891796815914) (lf 7258857692533894)) (node (lf 62740111) (lf 7261194137665552) (lf 62740111) (lf 62740111)) (node (lf 6020685853485732934) (lf 8954172816291898) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 66444005) (lf 11288263542792) (lf 66444005) (lf 66444005))) (node (node (lf 7656974857) (lf 11841667356696) (lf 7656974857) (lf 7656974857)) (node (lf 7664854567) (lf 7894513913724952) (lf 7664854567) (lf 7664854567)) (node (lf 111303) (lf 29966235656) (lf 111303) (lf 111303)) (node (lf 66448101) (lf 22322105356) (lf 66448101) (lf 66448101))) (node (node (lf 91811) (lf 17480964701228) (lf 91811) (lf 91811)) (node (lf 50691771) (lf 8952244912832542) (lf 50691771) (lf 50691771)) (node (lf 58043085) (lf 58540088) (lf 58043085) (lf 58043085)) (node (lf 32817729) (lf 16799258171404) (lf 32817729) (lf 32817729)))) (node (node (node (lf 4758337232222555140) (lf 199997) (lf 7330466055086116) (lf 4758337232222555140)) (node (lf 61699755) (lf 17484854656096) (lf 61699755) (lf 61699755)) (node (lf 31327621829) (lf 8954170937243692) (lf 31327621829) (lf 31327621829)) (node (lf 8671741968485542) (lf 28369779772) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 21647138441) (lf 205173) (lf 8316591358901290) (lf 21647138441)) (node (lf 20899323729960) (lf 8880637338491920) (lf 20899323729960) (lf 20899323729960)) (node (lf 13040393745) (lf 7895893671979072) (lf 13040393745) (lf 13040393745)) (node (lf 122603) (lf 8385306272746504) (lf 122603) (lf 122603))) (node (node (lf 79499) (lf 11841668929566) (lf 79499) (lf 79499)) (node (lf 16930540702870) (lf 8951419473799192) (lf 16930540702870) (lf 16930540702870)) (node (lf 23374361) (lf 29975139340) (lf 23374361) (lf 23374361)) (node (lf 64612584) (lf 15964957591564) (lf 64612584) (lf 64612584))) (node (node (lf 85543) (lf 13770116599866) (lf 85543) (lf 85543)) (node (lf 66944695) (lf 8949360036965416) (lf 66944695) (lf 66944695)) (node (lf 12391577405141072) (lf 14523475451942) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 206089) (lf 14312731080718) (lf 206089) (lf 206089))))) (node (node (node (node (lf 75403) (lf 213273) (lf 16239850215460) (lf 75403)) (node (lf 14103629349) (lf 14594341644352) (lf 14103629349) (lf 14103629349)) (node (lf 25953919136) (lf 7473128226723880) (lf 25953919136) (lf 25953919136)) (node (lf 120551) (lf 28364535850) (lf 120551) (lf 120551))) (node (node (lf 44906123) (lf 216397) (lf 8177090014781476) (lf 44906123)) (node (lf 14645746213) (lf 8877338803584016) (lf 14645746213) (lf 14645746213)) (node (lf 54367883) (lf 7895480012938294) (lf 54367883) (lf 54367883)) (node (lf 61182633) (lf 16386432490600) (lf 61182633) (lf 61182633))) (node (node (lf 18977855382532) (lf 11566787350544) (lf 27938289720) (lf 18977855382532)) (node (lf 46488209) (lf 7892864646271000) (lf 46488209) (lf 46488209)) (node (lf 7895689420968080) (lf 8951014136257612) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 32005804208) (lf 13487288907784) (lf 32005804208) (lf 32005804208))) (node (node (lf 21650814607) (lf 12529536101416) (lf 21650814607) (lf 21650814607)) (node (lf 25145726619) (lf 6767927609027614) (lf 25145726619) (lf 25145726619)) (node (lf 63003) (lf 32804497420) (lf 63003) (lf 63003)) (node (lf 32831037) (lf 12255702310924) (lf 32831037) (lf 32831037)))) (node (node (node (lf 39129733) (lf 197927) (lf 27959271480) (lf 39129733)) (node (lf 14107824649) (lf 17481633430600) (lf 14107824649) (lf 14107824649)) (node (lf 28642216581) (lf 8949360573836332) (lf 28642216581) (lf 28642216581)) (node (lf 28625445) (lf 29976721456) (lf 28625445) (lf 28625445))) (node (node (lf 21378702987) (lf 212315) (lf 15965226039334) (lf 21378702987)) (node (lf 62743211) (lf 6556819495873552) (lf 62743211) (lf 62743211)) (node (lf 31867642573) (lf 8950599403475002) (lf 31867642573) (lf 31867642573)) (node (lf 8812479994762410) (lf 7328125834763272) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14433815) (lf 14594739316752) (lf 16244131530812) (lf 14433815)) (node (lf 8527424342803602) (lf 8949357889481752) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8600133718083732) (lf 8954177916565600) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 25579378755668) (lf 8389841758244872) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 59064985) (lf 13426112888876) (lf 59064985) (lf 59064985)) (node (lf 97855) (lf 8880226900676638) (lf 97855) (lf 97855)) (node (lf 8811378329097370) (lf 15346762271764) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33349183) (lf 31165806604) (lf 33349183) (lf 33349183)))) (node (node (node (lf 52240007) (lf 199987) (lf 8385310030842916) (lf 52240007)) (node (lf 15966585310344) (lf 17344989535299) (lf 15966585310344) (lf 15966585310344)) (node (lf 8106588688450694) (lf 7473128763594796) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29151847) (lf 16383602121778) (lf 29151847) (lf 29151847))) (node (node (lf 10876100109) (lf 200045) (lf 12254899627050) (lf 10876100109)) (node (lf 62750351) (lf 8950044010512400) (lf 62750351) (lf 62750351)) (node (lf 32132931215) (lf 7895069038252096) (lf 32132931215) (lf 32132931215)) (node (lf 66443949) (lf 8174062599686152) (lf 66443949) (lf 66443949))) (node (node (lf 9857679021583368) (lf 13216056901656) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5586648824694721558) (lf 7895063669542936) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126675) (lf 15352396292104) (lf 126675) (lf 126675)) (node (lf 33353271) (lf 41973772) (lf 33353271) (lf 33353271))) (node (node (lf 10280714513697314) (lf 13770115551286) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25954184863) (lf 6767241756432424) (lf 25954184863) (lf 25954184863)) (node (lf 113357) (lf 15346766466084) (lf 113357) (lf 113357)) (node (lf 199939) (lf 21512091662) (lf 199939) (lf 199939)))) (node (node (node (lf 27022135943) (lf 201023) (lf 12254094320676) (lf 27022135943)) (node (lf 8200149547) (lf 5569595485728784) (lf 8200149547) (lf 8200149547)) (node (lf 31327621769) (lf 8879268049220662) (lf 31327621769) (lf 31327621769)) (node (lf 12673603213496360) (lf 31193878588) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 23798817417) (lf 201607) (lf 13492657614896) (lf 23798817417)) (node (lf 10700453749739536) (lf 8951418400057360) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 13040390673) (lf 8952249476235328) (lf 13040390673) (lf 13040390673)) (node (lf 66969295) (lf 6696731277808648) (lf 66969295) (lf 66969295))) (node (node (lf 49100435) (lf 13426109218846) (lf 49100435) (lf 49100435)) (node (lf 7664849433) (lf 6063278089326622) (lf 7664849433) (lf 7664849433)) (node (lf 59093717) (lf 29977240588) (lf 59093717) (lf 59093717)) (node (lf 64082136) (lf 11704602217484) (lf 64082136) (lf 64082136))) (node (node (lf 10351222039006754) (lf 14182433463354) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 98881) (lf 7260785042027560) (lf 98881) (lf 98881)) (node (lf 15491736383648) (lf 29974097958) (lf 15491736383648) (lf 15491736383648)) (node (lf 204045) (lf 7331837491841038) (lf 204045) (lf 204045)))))) (node (node (node (node (node (lf 9739) (lf 208143) (lf 12114507882516) (lf 9739)) (node (lf 44387975) (lf 17343529416762) (lf 44387975) (lf 44387975)) (node (lf 17071673) (lf 7190828614189096) (lf 17071673) (lf 17071673)) (node (lf 58981) (lf 15350793537574) (lf 58981) (lf 58981))) (node (node (lf 27022140041) (lf 202053) (lf 15964957601828) (lf 27022140041)) (node (lf 14641550885) (lf 7188076613873680) (lf 14641550885) (lf 14641550885)) (node (lf 8177645701663880) (lf 7472305472045110) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197993) (lf 15350799829054) (lf 61197993) (lf 61197993))) (node (node (lf 14317311564936) (lf 219519) (lf 14317294483504) (lf 14317311564936)) (node (lf 50684585) (lf 6062590089247768) (lf 50684585) (lf 50684585)) (node (lf 28105872017) (lf 7895482428857416) (lf 28105872017) (lf 28105872017)) (node (lf 62773993) (lf 12112897269768) (lf 62773993) (lf 62773993))) (node (node (lf 29569922196) (lf 14182426123294) (lf 29569922196) (lf 29569922196)) (node (lf 8471737907) (lf 8878027877404702) (lf 8471737907) (lf 8471737907)) (node (lf 115417) (lf 28369779724) (lf 115417) (lf 115417)) (node (lf 66976507) (lf 12117457523724) (lf 66976507) (lf 66976507)))) (node (node (node (lf 68101) (lf 213279) (lf 22858987562) (lf 68101)) (node (lf 14107824679) (lf 17343530989632) (lf 14107824679) (lf 14107824679)) (node (lf 101059) (lf 8880640559717416) (lf 101059) (lf 101059)) (node (lf 120483) (lf 14527771484202) (lf 120483) (lf 120483))) (node (node (lf 9434636550935556) (lf 221519) (lf 11704606938150) (lf 9434636550935556)) (node (lf 31855040165) (lf 6766963657297936) (lf 31855040165) (lf 31855040165)) (node (lf 14651005509) (lf 8952248134058038) (lf 14651005509) (lf 14651005509)) (node (lf 29152811) (lf 11700575672328) (lf 29152811) (lf 29152811))) (node (node (lf 40184453) (lf 12803737941008) (lf 16243326221368) (lf 40184453)) (node (lf 15450533427) (lf 6767239608948760) (lf 15450533427) (lf 15450533427)) (node (lf 108179) (lf 8952251086848076) (lf 108179) (lf 108179)) (node (lf 124531) (lf 6909211901459464) (lf 124531) (lf 124531))) (node (node (lf 7824008820896910) (lf 14182428744744) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17205419660442) (lf 7894102402167838) (lf 17205419660442) (lf 17205419660442)) (node (lf 128733) (lf 14522663851022) (lf 128733) (lf 128733)) (node (lf 6849877879488034876) (lf 16241447165964) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 51726981) (lf 216361) (lf 31180509244) (lf 51726981)) (node (lf 23800925833) (lf 14595960645708) (lf 23800925833) (lf 23800925833)) (node (lf 8036632797480068) (lf 7050091661656108) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 16246162642992) (lf 64344805) (lf 64344805))) (node (node (lf 41755279) (lf 217441) (lf 8177090283216934) (lf 41755279)) (node (lf 62750385) (lf 6768200607888400) (lf 62750385) (lf 62750385)) (node (lf 16247379040970) (lf 8880642975636538) (lf 16247379040970) (lf 16247379040970)) (node (lf 6561611424266754092) (lf 13078211099656) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 48049811) (lf 17336668030480) (lf 16248963387452) (lf 48049811)) (node (lf 46745748) (lf 7894101596861464) (lf 46745748) (lf 46745748)) (node (lf 42519) (lf 14522125405192) (lf 42519) (lf 42519)) (node (lf 125683) (lf 14312731057164) (lf 125683) (lf 125683))) (node (node (lf 18979) (lf 14179340426284) (lf 18979) (lf 18979)) (node (lf 17062723127) (lf 8950870523287582) (lf 17062723127) (lf 17062723127)) (node (lf 24422989) (lf 15972888006676) (lf 24422989) (lf 24422989)) (node (lf 17557085600958) (lf 16243326221324) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 9804452359) (lf 201017) (lf 6907841270010916) (lf 9804452359)) (node (lf 10492233063875594) (lf 15421668114516) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14112033289) (lf 8880641096588332) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 29981968440) (lf 64869095) (lf 64869095))) (node (node (lf 10876099081) (lf 203119) (lf 13491852310570) (lf 10876099081)) (node (lf 16380781481102) (lf 8950593766330384) (lf 16380781481102) (lf 16380781481102)) (node (lf 8389164117101710) (lf 7895343916161088) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 122479) (lf 11425701448712) (lf 122479) (lf 122479))) (node (node (lf 14863981684872) (lf 14182424550424) (lf 14863981684872) (lf 14863981684872)) (node (lf 25683650215) (lf 8880500973279256) (lf 25683650215) (lf 25683650215)) (node (lf 126663) (lf 29969360908) (lf 126663) (lf 126663)) (node (lf 66973427) (lf 11429454825484) (lf 66973427) (lf 66973427))) (node (node (lf 23264053893) (lf 17341778556982) (lf 23264053893) (lf 23264053893)) (node (lf 50165431) (lf 7893141671663656) (lf 50165431) (lf 50165431)) (node (lf 48671) (lf 28362962980) (lf 48671) (lf 48671)) (node (lf 205711) (lf 11426507803662) (lf 205711) (lf 205711))))) (node (node (node (node (lf 75397) (lf 220433) (lf 16237689075732) (lf 75397)) (node (lf 60649127) (lf 13770118172736) (lf 60649127) (lf 60649127)) (node (lf 17070641) (lf 8879678487035944) (lf 17070641) (lf 17070641)) (node (lf 58987) (lf 16795915839526) (lf 58987) (lf 58987))) (node (node (lf 7048439726935172) (lf 213321) (lf 14315683870756) (lf 7048439726935172)) (node (lf 8200149541) (lf 8876926486720528) (lf 8200149541) (lf 8200149541)) (node (lf 28088907) (lf 7895067696074806) (lf 28088907) (lf 28088907)) (node (lf 61197001) (lf 15352412020804) (lf 61197001) (lf 61197001))) (node (node (lf 47000211) (lf 209281) (lf 16791205083184) (lf 47000211)) (node (lf 98993) (lf 8947708622027800) (lf 98993) (lf 98993)) (node (lf 54893257) (lf 8881057171548232) (lf 54893257) (lf 54893257)) (node (lf 62771889) (lf 8315624722817032) (lf 62771889) (lf 62771889))) (node (node (lf 57753748) (lf 15414394390046) (lf 57753748) (lf 57753748)) (node (lf 16524801587) (lf 7189452882466846) (lf 16524801587) (lf 16524801587)) (node (lf 111257) (lf 28374507532) (lf 111257) (lf 111257)) (node (lf 66975475) (lf 13079533868044) (lf 66975475) (lf 66975475)))) (node (node (node (lf 18092549) (lf 220447) (lf 13080364874800) (lf 18092549)) (node (lf 14105727525) (lf 14183098522696) (lf 14105727525) (lf 14105727525)) (node (lf 11428729413) (lf 8881877510307880) (lf 11428729413) (lf 11428729413)) (node (lf 117349) (lf 16385210637354) (lf 117349) (lf 117349))) (node (node (lf 4165213707) (lf 217429) (lf 8174891259944998) (lf 4165213707)) (node (lf 16241464267940) (lf 7892863572529168) (lf 16241464267940) (lf 16241464267940)) (node (lf 5984586550283113540) (lf 7261199774810170) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248651) (lf 13074970449928) (lf 62248651) (lf 62248651))) (node (node (lf 76421) (lf 13213484482576) (lf 16245742149688) (lf 76421)) (node (lf 10774259677545490) (lf 7893139524179992) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 6128138514200037396) (lf 8951426721556558) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874163) (lf 7331836686534664) (lf 64874163) (lf 64874163))) (node (node (lf 42286737) (lf 17343524698152) (lf 42286737) (lf 42286737)) (node (lf 16793237037) (lf 7190827272011806) (lf 16793237037) (lf 16793237037)) (node (lf 114331) (lf 28357195790) (lf 114331) (lf 114331)) (node (lf 34022746348) (lf 15757324) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 10231303) (lf 204075) (lf 6203878945082404) (lf 10231303)) (node (lf 31319216805) (lf 17482178690124) (lf 31319216805) (lf 31319216805)) (node (lf 19172871) (lf 7894516598079532) (lf 19172871) (lf 19172871)) (node (lf 62245573) (lf 16797529073712) (lf 62245573) (lf 62245573))) (node (node (lf 41754247) (lf 199017) (lf 12117460672554) (lf 41754247)) (node (lf 62740135) (lf 8949631693648912) (lf 62740135) (lf 62740135)) (node (lf 10892383815) (lf 8951424037201978) (lf 10892383815) (lf 10892383815)) (node (lf 62248621) (lf 5992631513925640) (lf 62248621) (lf 62248621))) (node (node (lf 6414433838244998) (lf 17480957361168) (lf 8177093504442430) (lf 6414433838244998)) (node (lf 64047252) (lf 7190826466705432) (lf 64047252) (lf 64047252)) (node (lf 6165082517612825622) (lf 28355620872) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 129781) (lf 19879962636) (lf 129781) (lf 129781))) (node (node (lf 84643) (lf 17340436379692) (lf 84643) (lf 84643)) (node (lf 17062196767) (lf 8881051534403614) (lf 17062196767) (lf 17062196767)) (node (lf 59095757) (lf 29975199786) (lf 59095757) (lf 59095757)) (node (lf 33356385) (lf 16793889441804) (lf 33356385) (lf 33356385)))) (node (node (node (lf 9808650761) (lf 210235) (lf 8385584908751908) (lf 9808650761)) (node (lf 45438603) (lf 17483252431956) (lf 45438603) (lf 45438603)) (node (lf 5912387942937561096) (lf 8951422158153772) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62770855) (lf 32002333752) (lf 62770855) (lf 62770855))) (node (node (lf 9575653213215756) (lf 199029) (lf 16378081343530) (lf 9575653213215756)) (node (lf 8737020433) (lf 8950868644239376) (lf 8737020433) (lf 8737020433)) (node (lf 10892384785) (lf 7895481355115584) (lf 10892384785) (lf 10892384785)) (node (lf 25168269069390) (lf 7329775102217224) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 15482395) (lf 17343520503832) (lf 15482395) (lf 15482395)) (node (lf 16930540709030) (lf 8951007156935704) (lf 16930540709030) (lf 16930540709030)) (node (lf 111193) (lf 28363475980) (lf 111193) (lf 111193)) (node (lf 64875241) (lf 22027454476) (lf 64875241) (lf 64875241))) (node (node (lf 45435525) (lf 13219146793018) (lf 45435525) (lf 45435525)) (node (lf 66944699) (lf 6767928951204904) (lf 66944699) (lf 66944699)) (node (lf 114335) (lf 15972892200996) (lf 114335) (lf 114335)) (node (lf 222127) (lf 13075775778830) (lf 222127) (lf 222127))))) (node (node (node (node (lf 75399) (lf 206101) (lf 22053681188) (lf 75399)) (node (lf 6587436581) (lf 14182024780864) (lf 6587436581) (lf 6587436581)) (node (lf 50691248) (lf 7895065817026600) (lf 50691248) (lf 50691248)) (node (lf 124645) (lf 14523744937002) (lf 124645) (lf 124645))) (node (node (lf 11278859) (lf 209227) (lf 16789594470436) (lf 11278859)) (node (lf 14645748269) (lf 6555170228419600) (lf 14645748269) (lf 14645748269)) (node (lf 61709003) (lf 7895342573983798) (lf 61709003) (lf 61709003)) (node (lf 119497) (lf 16246171031632) (lf 119497) (lf 119497))) (node (node (lf 11415071251) (lf 13420736819216) (lf 8601228238968880) (lf 11415071251)) (node (lf 46488233) (lf 7048439709847576) (lf 46488233) (lf 46488233)) (node (lf 59089609) (lf 8954174695340104) (lf 59089609) (lf 59089609)) (node (lf 62235313) (lf 15961199505416) (lf 62235313) (lf 62235313))) (node (node (lf 10069198377858062) (lf 17480961031198) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684698795) (lf 8878302755313694) (lf 25684698795) (lf 25684698795)) (node (lf 42523) (lf 31730751500) (lf 42523) (lf 42523)) (node (lf 65918651) (lf 16240641856524) (lf 65918651) (lf 65918651)))) (node (node (node (lf 9710085) (lf 204069) (lf 41973816) (lf 9710085)) (node (lf 7663276553) (lf 15420057501768) (lf 7663276553) (lf 7663276553)) (node (lf 5840189336935760900) (lf 7190141956287532) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576869) (lf 28366106672) (lf 27576869) (lf 27576869))) (node (node (lf 10611334663) (lf 217431) (lf 13078997006374) (lf 10611334663)) (node (lf 46487207) (lf 7893138450438160) (lf 46487207) (lf 46487207)) (node (lf 31864494795) (lf 8950049647657018) (lf 31864494795) (lf 31864494795)) (node (lf 62772907) (lf 11014210853896) (lf 62772907) (lf 62772907))) (node (node (lf 8139287) (lf 14178127485968) (lf 16243326221372) (lf 8139287)) (node (lf 63796915) (lf 6767926803721240) (lf 63796915) (lf 63796915)) (node (lf 7755433910044820) (lf 8881883415887956) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16807945813) (lf 8317823746088968) (lf 16807945813) (lf 16807945813))) (node (node (lf 25946308241) (lf 13217241782307) (lf 25946308241) (lf 25946308241)) (node (lf 21732014455354) (lf 8879677144858654) (lf 21732014455354) (lf 21732014455354)) (node (lf 128715) (lf 15972886433806) (lf 128715) (lf 128715)) (node (lf 34021169372) (lf 25517651980) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 52236935) (lf 201009) (lf 7329778860313636) (lf 52236935)) (node (lf 15966585310372) (lf 15420862808142) (lf 15966585310372) (lf 15966585310372)) (node (lf 60661447) (lf 7895066353897516) (lf 60661447) (lf 60661447)) (node (lf 60132005) (lf 14526162962482) (lf 60132005) (lf 60132005))) (node (node (lf 74257) (lf 207209) (lf 8315629286219818) (lf 74257)) (node (lf 50155151) (lf 7472300371771408) (lf 50155151) (lf 50155151)) (node (lf 6020121941324106766) (lf 7191381591232576) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62245581) (lf 6696318960945160) (lf 62245581) (lf 62245581))) (node (node (lf 9857674860046344) (lf 13423423281176) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8470687271) (lf 8879676339552280) (lf 8470687271) (lf 8470687271)) (node (lf 126681) (lf 15349980363784) (lf 126681) (lf 126681)) (node (lf 66448085) (lf 22858978316) (lf 66448085) (lf 66448085))) (node (node (lf 84517) (lf 13425310200886) (lf 84517) (lf 84517)) (node (lf 25954186911) (lf 8954169058195486) (lf 25954186911) (lf 25954186911)) (node (lf 66435797) (lf 55394364) (lf 66435797) (lf 66435797)) (node (lf 51572162624) (lf 11291506264078) (lf 51572162624) (lf 51572162624)))) (node (node (node (lf 20573393543) (lf 203069) (lf 8174890991509540) (lf 20573393543)) (node (lf 8245948021818506) (lf 17484863044704) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28104297097) (lf 6768205708162102) (lf 28104297097) (lf 28104297097)) (node (lf 119401) (lf 29980392508) (lf 119401) (lf 119401))) (node (node (lf 23794622089) (lf 203659) (lf 8319477576945706) (lf 23794622089)) (node (lf 20897309151248) (lf 8951006083193872) (lf 20897309151248) (lf 20897309151248)) (node (lf 13040392777) (lf 8881056097806400) (lf 13040392777) (lf 13040392777)) (node (lf 66969319) (lf 6204150064894984) (lf 66969319) (lf 66969319))) (node (node (lf 95899) (lf 13423424854046) (lf 95899) (lf 95899)) (node (lf 8668436843023510) (lf 8881875362824216) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473609) (lf 28366102540) (lf 25473609) (lf 25473609)) (node (lf 64612568) (lf 16239836547084) (lf 64612568) (lf 64612568))) (node (node (lf 7392742919) (lf 14043780519994) (lf 7392742919) (lf 7392742919)) (node (lf 34275683999) (lf 6768203829113896) (lf 34275683999) (lf 34275683999)) (node (lf 30257029793) (lf 15348109172774) (lf 30257029793) (lf 30257029793)) (node (lf 198925) (lf 15962004813838) (lf 198925) (lf 198925))))) (node (node (node (node (lf 83595) (lf 214297) (lf 12116950016038) (lf 83595)) (node (lf 7663276583) (lf 14594751899712) (lf 7663276583) (lf 7663276583)) (node (lf 50684064) (lf 7895340694935592) (lf 50684064) (lf 50684064)) (node (lf 124647) (lf 29975148586) (lf 124647) (lf 124647))) (node (node (lf 53302923) (lf 210255) (lf 8317827504185380) (lf 53302923)) (node (lf 14641547789) (lf 8947707548285968) (lf 14641547789) (lf 14641547789)) (node (lf 8247326714725514) (lf 8880642438765622) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 16798746208360) (lf 120427) (lf 120427))) (node (node (lf 18977856170500) (lf 13422884311056) (lf 31165806648) (lf 18977856170500)) (node (lf 50684585) (lf 8878027072098328) (lf 50684585) (lf 50684585)) (node (lf 43603) (lf 7895895282591820) (lf 43603) (lf 43603)) (node (lf 16386971771056) (lf 14311925774344) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 21650812559) (lf 12804414010408) (lf 21650812559) (lf 21650812559)) (node (lf 33737762475) (lf 7893827524258846) (lf 33737762475) (lf 33737762475)) (node (lf 6237280849675981850) (lf 32807643148) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 32828013) (lf 23637024780) (lf 32828013) (lf 32828013)))) (node (node (node (lf 43324037) (lf 200999) (lf 31180509240) (lf 43324037)) (node (lf 5334235587691431944) (lf 17481641819208) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 8036632798268098) (lf 6768204365984812) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 15349990849584) (lf 30722629) (lf 30722629))) (node (node (lf 38084235) (lf 207763) (lf 16240104994854) (lf 38084235)) (node (lf 50160295) (lf 6767925729979408) (lf 50160295) (lf 50160295)) (node (lf 31867640517) (lf 7895343110854714) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 7328538151626760) (lf 121453) (lf 121453))) (node (node (lf 41759383) (lf 15415078076432) (lf 16381571008572) (lf 41759383)) (node (lf 47008405) (lf 6768201681630232) (lf 47008405) (lf 47008405)) (node (lf 45651) (lf 28355598344) (lf 45651) (lf 45651)) (node (lf 13097123365570644) (lf 21512068108) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 50676369) (lf 13767023562796) (lf 50676369) (lf 50676369)) (node (lf 8740697655) (lf 8950595645378590) (lf 8740697655) (lf 8740697655)) (node (lf 113245) (lf 14522665423892) (lf 113245) (lf 113245)) (node (lf 6885977045520137278) (lf 31703726092) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 43855495) (lf 202035) (lf 6204153822991396) (lf 43855495)) (node (lf 15966585309320) (lf 17345008171086) (lf 15966585309320) (lf 15966585309320)) (node (lf 102985) (lf 7895341231806508) (lf 102985) (lf 102985)) (node (lf 27577895) (lf 55343160) (lf 27577895) (lf 27577895))) (node (node (lf 6581132809) (lf 204141) (lf 22832771114) (lf 6581132809)) (node (lf 16380783056038) (lf 7191375148781584) (lf 16380783056038) (lf 16380783056038)) (node (lf 8389164252632262) (lf 8880231464079424) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62233261) (lf 8314800089090056) (lf 62233261) (lf 62233261))) (node (node (lf 21649239689) (lf 13426107645976) (lf 21649239689) (lf 21649239689)) (node (lf 5588619561984091174) (lf 8880226095370264) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108183) (lf 15972884860936) (lf 108183) (lf 108183)) (node (lf 126707) (lf 25543343116) (lf 126707) (lf 126707))) (node (node (lf 5263725831013024772) (lf 14044993460278) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34276212407) (lf 7048716735240232) (lf 34276212407) (lf 34276212407)) (node (lf 129757) (lf 14522669618212) (lf 129757) (lf 129757)) (node (lf 201607) (lf 14315163262990) (lf 201607) (lf 201607)))) (node (node (node (lf 20573393541) (lf 203071) (lf 22027464740) (lf 20573393541)) (node (lf 6588487181) (lf 6062176698642448) (lf 6588487181) (lf 6588487181)) (node (lf 8177645701663940) (lf 8949636793922614) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 24753131261992) (lf 31197024316) (lf 24753131261992) (lf 24753131261992))) (node (node (lf 28093784713) (lf 212349) (lf 15966568214576) (lf 28093784713)) (node (lf 46488233) (lf 8881874289082384) (lf 46488233) (lf 46488233)) (node (lf 28105874121) (lf 8954173621598272) (lf 28105874121) (lf 28105874121)) (node (lf 130799) (lf 6907837511914504) (lf 130799) (lf 130799))) (node (node (lf 49100427) (lf 13765814292510) (lf 49100427) (lf 49100427)) (node (lf 8739115545) (lf 6555859302240286) (lf 8739115545) (lf 8739115545)) (node (lf 56994505) (lf 55341068) (lf 56994505) (lf 56994505)) (node (lf 128635) (lf 12116920650764) (lf 128635) (lf 128635))) (node (node (lf 10351220159693830) (lf 14594750326842) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8740698681) (lf 7894103744345128) (lf 8740698681) (lf 8740698681)) (node (lf 15491736379552) (lf 28363487270) (lf 15491736379552) (lf 15491736379552)) (node (lf 206093) (lf 14315164835860) (lf 206093) (lf 206093)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x363c39a21b800a7859e3e205854e4789e0131cc0c22b6486f21b808e213800a7859e3e205902a79d9e6e3d298ba0f88c7236389422238e7a2948afe39d867e7888e525518e7d39ddab68cf4d8f0029e1678f881640a9e7679b8f4a31c877643b90f23f18fce47991be3638c1e39d486f78f902a79d9e6e3d28c727599e5e256886e3f391be364486f7979d6679b902a79d8c720029e1678f88163d2886e75f867e7888e5247a8e7521bc95a01a88463d28c72295877621b910e43b58bb78f902a79da32e46d9e5e0219d7e29598b9478c7168cd91e21da55474798fc643b877546dc00a0e783e63258ca239250eb351839604b895a46d502b78f9d66551800a785868a1a09d7e78a9e2201888160e6821a1d990e643a90ee3ed8fbe3f190b642b902a33e85ea1be8235551e31e759800a785868278a9e22205870e79485a21659d7a0839dde06d843e1aa95461ed954d8d7d1fa42b631f0029e1678083961a09e2a7889e3e75988161c5a32946dd1b613351c78c784cd3f6cfda471635b47d90798d5cfc64206337002a336785635317aa34f41e91f642a634b20785e98cddd6604b84fe131491341f848347e9095002c912002857e794400b244a33612080098cdc39643f448343f823b1c49e3d002c00a75f823a24484828cb9e5e8cd9e762958c7e78a9e3e1ff8f421db8e8343b8fc64798e818cdc9120029d7e78a86827599e2278f821a1c386a61ff865242d8fb6439876614490ff15b9e01244c91278f4cfb0868651244ccfa794891279d90fe1c3868278850ff7778cfa794a3367809e2a1ff86ae0e4857a15d9e7275e8cc202784064208fc643f87a73de87a5430cfce430633778a8cfa79487fe77783921c49d668cac12e144876613191e347790e533ede3e33e8572780851275951bb185861e5ee4cfb8c4a3368ca891279d9dde08e9e2a1a09e221aa871661a87ce61f4913777800a75f823a39a8cfa78f891279a849e8cb9e5e2958e2a62e491378f8f4278a8c661138cbe2448cf139ec84e0238cae2214e4f213808e32b8889244c23a78a8c661ab9e522449e220029d7e0e791a23ef90ea46e91e23a08e762948a563078e4e797884e0238cae223894278f8e7a79b8d8e145a33715c9e0139ede3e1a89d668c4876e1dd870a144867a780803a35884ed33eddde0029d7e78a8e7a10a849e79a8c6632fa3362948a56797884e0238cae22288be33e91aa3f390d28c487018cdddde39e849e79a9e2a319842a78fa3121c090ce3ef91e23d08e8139ec23a78aa32e7978c7e39e9e6a32f844e8cda34741e8fb64678cf18cdde2a1138cbe40bc3920fe4fd73f5902d39ec00a75f823a8cb9e5e2958e7962edd667979ab679b898a256854262e986f2ec8a79477d1f64244e7b78f9d667978e6a38a9e6e2628f4a256854263098ba2ec8f6d244c3920029d7e08e9e2a0868e521aa865a42d8fb647789128cb9e5e31f8a5639e491378a86aa0e48e520029d7e086865a42e8fbe41f842a1279e6a32f83f9002c23a0e780862449e6e32883e6127867e1a29e6a78f9e2279d8c663d08e520e6800a78a4913759a336780808608e9e2a19f868a78f9e2279d85423d2839a3948c7261ba32e002c42a120849e7779e6a1aa8e764778fb641e90b6244800a196586f7888d7e08e9e2a0e79e5e262895a8d183e6120849e77786aa61b8eca1b98ab23bc634708e9e2a32583da79a97c2113a33b15b9ddd8cdc12e146a33a78f49972ac86e9262c9962d28989470e2ee0c6423b8cd9e5e32b855279b9e3e759854678083de04b8d4613ca33a75f823a788868279d8c7279d8f4a75f806204b8d4613c9ab68d18d8e05491c23ffd17e3ff63472138942221888e8d0cafe8cfcbb229c423b018884e04b83961c5821a13490923ed8fee408815208e8942294888d8cecd460e5867e1a29e2279d871631c8f4a39484d24248fb64778e758cddd661519e0204b855279b8d460e59e3e13c8c76256806a8cd9e221c584d28c7e31e424633701a884619f868275f9e76295815221ba3333fd910f47b910d8c7cfb68c7632f0e7808e32b83e58cac82a764632747b90698c8cd7604f84ed8c7cfee05451b7361909247d91b58c6d0128c5d20a412629f8a788068a0631378f881a78a630f0268cbe0ff630b2f48bf23e28b6e26f63074769125061c1860d16303111842e76e62ff2f4a2fb2c38bf90d1c2e20d162d72f5a2d58bdc3920e383968265b0f6c39b122b662f33cb8f2a316491332f8401241c9122aa890535ac84e2998ca62234d6735a8d662de62ef0b982ea01262eb4618d03480915533fcd023018cfd258c91a25862e73c58c5912dc39e0e884b58b8c25a0b362df2f588a624a89fe27062db136874d8b5c8a627262d33c98f918b3c92a26062cb0aea2c7412920a40d4747416919248347431d18b761d062c332e8d4e3754dc30a282f20d54da33688dc231662bf0bd83498aec78a8ac62b70b883498acc27a0ca62af0e5871213262ab0e383bd) (ReplayFast.packedGroup 6 0x6ad9aba1248e5e78f87fe61a97ba1be86ae119964e7779e6a2c78cd6109858603080be79c8ada3b08f7a62944c778a800a76d838e10c9dde1609d7a04c84c5397c6621e944931e9870a0029db60e3842a8e69e021249dde43f90c9124c42a8e69e021e9870a0029db60e3849279a8c6e161a36679c47a7794823a78a87a610a9e3e1ffa37a8ea906247d907a183987e1c4a3ad1e9ce5e794823a78a800a76d838e8ed84328ce9dde780858275e813278f87fe8de871259284c61be909616191fa79c90fa1e963b7794823a8ed9e0278fa37a1c497b58ede39a8ece37a78f50ff47d90628ea4e5f7949e3e8de90fe3979e028e6a33b78a800a76d84328ce4e5f8de9e2a1ff823a0029db60e39ab66ae87125ed84321199dde79a8cd61609d7a04c84c6161909679c91fa43e8e5e1a887a5397c3aa109802e03080be19e8b1e3978ad943fc60e78fa37a78a9e521ff823a61f871278090fe10aa39b8ea906247d907a8e650ff78a823a8de87fe0029db65ee987e10c871243f9ddd469d1a60f163a78e99d798e6e39a78a63af8e69e018d8cd4e8d8636f79c9d7a8c4cd4e8e9423b8db9dde1609d7a8c49e0204ca36e7779e3e15f82398eac00a76d838e8ea423b13c800a76d838e7948712131909247d823a759636f8c49e0213c9e2a0029db610ca36e1629d7a8e3c09e0e3a3ae0ff8c0630583ba8e3a3a58ebc38e41e907e47d91fa41890960ee8c0a8e9636f0029db610c84f20e39e521ab9e3e8db91f6418a3ab47883b58c2caaa2aba30943cd1d243c63a704c84cd8d8ccc28d863a32e68a718e7cb1634e8ef18c4dd6678f84f21529e6e3d1800a76d838e31e806678f83c641a91ee43ba3121dd639b0029db615b85727779e5210c8fdd8e5cbbe3d863932eb8f618dbd07a424a36d8abc00a76d85060e3a2ae1319e7204c859275e638f47790618e2e35a418638722a890d8e0c43a777637f1429d658dec00a76da37714d9d658dcc09e101636f1c484ca1318c1600184058daccce316636735384ca42691ee41a83b98abcd4e8ab51e71489d65478c00a76d91a70199d65443c12a06d8149432d09241e84ca1318c1600183fd3f1d06a47b90ee1d9423b04b800a76d80660e3906208e84ce30283c508ed0620029db6019838e4268fc642f823a77783b63edc43278a423b418800a76d8066794823a79a8fb67888cd60e8800a76d838e0f18c5e31e8c823219e6e79d9e5e396884e40acd9e3164fb7418800a76d80660e387220f18c0e1958d471a99e2908ed0620029db6019838e31b83c5018c0c2109400b78f800a7859e2a2058d4608e8c1630280621229e6a40a842a00290ca78542ff3f191a633c423b0188d461229e6a3ed8cba79c9e3e08e82fe7944eeb3ba8aae3be4fb778f8062351848a79a9e2a40a842a0029e162058fb61a09e7631990cb17a8cf23f3d0b23efd1ee46942ff16c8d4508ecfce780823a0bf4fb73f39e0278887160bfc0620029e1678a88163f39e020e5902a10a84ca47890910bec2fe0be8049363c3961c488028ca4d473f39dde780839640a806210a9e2a3638d4678886aa0fe907e3ef909642e9e3e1c5910e30784c9351c00a78a9e164798d8e3f39dde780902a018842a78f868279d90ca79b8d463d2a3623ed90e61dd50cb018800a12e8e0e79c800a7858fce78a8062432902a10a9e027778d8e35391e28d8c39641e90920ffa31f00184cd432c00a2089e153fcd1fa3fc4d8f78f9dde3309e723058fce780839640a8d8e13284ce08e81328c79e51363c00a7859e2a2058d8e018842a4248fb64328701363cfce78a8c167778cc279c86ae7949e020e5902a3638fb642484ce04ca31d363de2a77786aa7889e3e1a09e76439800a785881640a8d8d8cdde728c7c5ba75e58bb1c59e3d551cd4e79c51eb43987653eccfb20044fcf0029e1678a8fce479c81678f4fcf4799e523f383924799e5278a902a018842a0029e161689d7a8d48ff9478cfb647851e74798fb641e9e2a018842a0028fde777848a1678e45479d02a018842a0029e16478d0aa17a51bf06d85e546dc70a1d99e3d443c3921aa86553fecfde0279e523fe83fd42dd07a47d90aa1794fbb3ee8011411c3920fe83fe1ad809e79485a275e502b0028f5f3d79e153feccc21699e713f7c3921ab83fa0fd8cc20279e7216a9d793f3c596777497325f89722de40630029e160188f5f759852a78f4e8347d90b539fc2ba3f79045018c06278a4e772db898d304d0be47b909921bcf5e2d38f6d018de3e40a9e760029e162059d6621b80623028c1231f9e5e8cb854e780812e13390923ed90e678f9e76363cf421dd406378f902a79d8f4201840bb02e8ad9018c86e3289d660029e1678f881640a9e763638e7646d854e19f9e0275f839604b80621dd90e643b90f23ed8fc63f390924798ffa1338152307894239f8a522959e5e223c84e2234e770029e1678f881640a9e7602380867979d7e2958e821dd4d8f40a9e2236391b60218695)) (q (ReplayFast.packedGroup 6 0x2fe50bf0938b0e5f390be3ea97d23c38f615bee2c60ac562309b9095550c35e8ad50bf5f38bbe42f505b41696fa455cec22f687f2049cdfe3e541230488016049505b3b0905a432cf0e45597d13d7cd1a3d7505b55090ca588905a5f48ec2455c24e3ea8eee2c397cd416c26e2f38ec22f6824e3e3877a416904a48291823d88b7e2e88bb65f397c227d84c5416cbce425833241697b5432cb1e3b0824e3bb505b2f681665f187de3828f990ecccee3bd424f4558e9e5f4824e5f5905a5f38b0e43297ba0ec8ec22f693324cd8a522e983660e08e8e3a88bf65be95426ad8f5e2898a2e2848f963e297c25ef887e5f18f263c8885e05997b6372875a38e858a7f9587f37897cb3a38ea231657b33b08bda61f505b41690cb0ec824e5f58ec22f693324cd87b25ed90ca3e58f8a1de882a1f287be3958f0e5be97b25f48bce0b7a2b241290920dd920a5f396224608b8a2bc8bea2748e463238f5d432c3b243283625be50cb09397d61ec97b60ec93324cd8bce42483760df97ce588954209b90ca412920a4608dee37e8de235197c65f489ea2e284c5432c2de2f383260598e0a5f143b309397d62f683b243297cd0ecc24e5f58bda5f2877a75f96fa77797ba1e0878a5ed83b25ec5e031988741777d7ca1de88315f2d7ca5be9d7f75f905b41697b975fc24e5f59d7b1f288315f2ce9e5f48b8a09397d641697ba1ec97b60b78bc23b093324cd8ea63a38ea25f2883220f8ae21ef97b28ac904a48291822fa8f5e1918ef65508b1627e97bd6aecbbe3d95ab73788dee31658bb2c782c9416cfaa416587f3c38bbe3d98f8a3558dee35155474829181481cbde1ee82960d241870a481853fec37a433424f4168ffa09351ff3b291e72c58d2e3bd4ffb4248ffa5f350932f48b0e42451e34829205471cd2e39251b73c691a72ed8db63d951933b28296456c6621b850930e19091455cea65f247d71f583b1093cfa25ee424309382420124fb72f48fb543fcbd242450cf2f490cb2e9a2f942fcfaa5f450bb48091fd425cbce1e082de0ca50932e98bf9420c8e641ed15641ad202447505b3a797d1411d1f24564ffb3a78f9e5f44fdf455920240e47b33c98ec22f687b23e34fb72c38c793d7cec22f68d063168f223788f8935acbda3c38ec237f8f89351ce863a58c59339d1924164c7b2e88bf9303c0ca07847a7412920a44147233b086a73a984d72c08eed131caf22fa43bf01d83bd0fecbaa21c8a6d0f1cce63388ad90eccf263b68f8d018c3a2339806108ec00a76d823a78591e678a83b2794823a7859e3e20080c2788800a76d86a6115a3aa41991fa433870108ec00a76d83c608e8c7a31b9e6e38a9e690f1c3b279480c2788800a76d838e30583c677786b60fe9e7215e85927809d7a1c8809e101907e47e90968ab9e3d0fec0c278883b279483fa1c39e3d0fec00a76d838e0f19dde30580c278883b279486b63539e0215d9d7a027840641f91fa42e8c1e19543c715b85865519e0108ec3b279480c2788823a35183b279480c2788800a76d838e0f19e7215e85861649e027779d7a1c8809e04c84d642691ee4208fb60fd43c730683b279480c2788800a76d838e3309dde15b85827809d7a1c88132135909a47b90be195423b478800a76d9e3e8dd80c2788800a76d83b2794870e0e383c641891f641e9092132823a7809dde15d86b68dc9d790ecc00a76d83fa780a37e0ec43fb0fe800a76d85721659e1610b9ddd0ecc3fa0029db60e383b247b909a1319e1610b9dde16c85ae8db43b30ec906a0029db60e391a50ecd0be0309e220029db60e38c0e0ec9d7e08698ba19743b30029db63209e763219e5e0fe83b2302838e0228d6a2509d6604b91c50fec00a76d838e0fe9dde15f859616c85ae7859e0279c9d7a13da31242691ee41aa3a90fec7a60fe9e020029db68eaa38e4189d7a47d85ba8d89e711e9c3fa780800a8df9db50fec0c2788800a76d85721699e1679c8cc2411907a47d9062479a3a9030c00a76d838e78a80c278584563d787a641891f641e90ca77783fa7948fde78085a23fe9d793f7c3fa79490ca7778f5e1e9906247d9e2a0029db60309e16115a3628e3a3350fed0ca7778f5e1e9906247d909241e9e2a0029db60309e16115838e1ab8fde0fe83f67808c168c750fb2c58eed432d0ca7948f5e1e9906247d90920029db60e3859616c85ae8db9e013d7c0c23d750cb78a80c2785880a43e9e021669d7a7599e2a0029db60309e1611590c943ede2a0309e16202800a76d845613d87a641991fa42b85e9432c52206d87a63f1c5e6397e35e41947a778a800a76d80c278584568ea40c378fa37a030449304e8b79030c0c215c9e02124a3aa41891f642480c2131c58e551800a76d838e162a3a5124c0c278a800a76d843215f9ddd030e3b2030423b15ba2ae78040c303087fa1e9870a08e9e3e3f1a3a908ec70a78a800a76d8432777856e78084c642491f643987fa46d40c3794823a78a83aa0029db6) (ReplayFast.packedGroup 6 0xd262bb2f3a2b98b4cb1e8fc62b70e5a311061cbde06143472f7834576dcbda8b4487f213887d222c84e2224e672928e65089ca4e08943e70e783e5109c3a21094bff2f48bfd2fecbd22fe4bf72f48bf529eca4229e4a6f2908a6d29dca4229d493f215893d220c84e22048872138885270cbd62704c032f48c0122ec85222e44ef0e984ed271cbd627149bf2f589bd272cbd627249cf2f589cd3e6cbda3e64f8b2f68f893e4cbda3e45d7f0029db519ec3aa19e43532f7835161acbde8ad434b2f783490d3cbde0d34f8f2f68f8d3e5cbda3e552070d892054cccf0e8e6513f3b39d7d448c3a68c84dc32f78dc1131d12213151272e98bd20e09331448cba62f4964e0938b0e5ed8bfa2fd956a0d989d203597162f397d68c78a1262398926258af6225891a05989ae44f920a446901240d88e207884720d9a47e0ae50cb02089852dfccee3ba48df08a830d131d89e593824e4dc937a23791261314a6b3c88f1e37b8f5e5f28ee9131d89e593824e55a80d64dc937a918988e04889fa7619aa20e284c63b28ec23b18ebe61a98a609c8f9e78898a22df8b826268e9a43244c7918988e2bc8bc24dc937a29a9e221318a9609c918a61a91f244888e233b8eea3d68ea23a398a23e798a61fb9ab63e54a6b4dc937a2e08b8a62698a22c08a69918d3724de8b1634b8ef63b098a63e7a47a62863630a5a2fb1f983572f78355237d89e09393724de88de449c6fa61a8f5a6288f9e6298efb3b28bda37f87ea3e548df4dc937a3be988e03888de6268b022eca43e6288a6a3a68ec63af90cb8be8ee9237cefa62393724de8b8223798a63e798a23d6cbbe3a7a3623ba48df2bc8bda3b090ca0ae9e2241089ee2788f5a47698926258aaa22491265ef8ef62168cee2374efb4dc937a2c58d2e28c8ef63be8aba2b18ace3b08ec63af88fe24398a6329808203d8f9e316a2ee6288d962efa46191fc26e5c54a732c08a7191ecbbe2c58e9e3bb8eea3d88ec6349a41929ccbb2290826629c53372f69335432c26e09c9716432986991dcb4e2dd831991cca1628a9896624889691bc85e236646b2ee830d919c3262cd89ad283c8a6283890d29ccea629c62af39a8ee579cc272788caf22f082ba79c84c53d6c9d227b89e26249e226254a6b2ef8a423a6a2ae29a8ee68e98262324a41a3d688855bec26e5be64633598e35917cd2e3b9645b3a78f6f8e98f623dba419432cbda1fb90c9915c1fe04864533dba44a3d9644f2ec8315912cd968d94f6f36a8eaa3db64473b0a4433e798a590fcb024dc937a3e798a63b08eee3bd8e8a3d7643b39a8ee98c7cbd28c7506b2258962236906a44d64373b0a4333bb8ef690bce8e3d7642b41e88d5909cbce09b8329908c9e28f8641f40f82b9906cf163c48c59905cb763da641347c91218f3e3ce3ba640f3168d463af8ee5901cdaa901640b2bd82b98e4ce9e8e464073658c59900cba25f563ff1fca39931ecbd231e63fb3b2a3f73a78eed8fcceca3bd63ef3a78ee9096cb0609663eb8f09119297ca3e29763e7078912247c90158f8c89623863df2c0a2ad8f6c39e1a463d73b08eed785c69278586953f4c01245f8fd1096ceae09663d33228c598f3ce0e21b47d72f687d58f2ca3e08a8a614cdc9d227a89f662593366245e1702183e5442c8a6785501f442901d8f1d03e4055deb79e9dc210e9de98f0d20a44f63bf3c6a3bb3a78f618edc0d603796518abca428ab43fb29083f98eccab22b58eed8ebcbb63d6cdb63d663a73b18d063b963a310d9e098e6cbda3b08f8d8e4c86e8e48eed8abce9a8ab425b2908bae096639336a8d9679b62d7282a2d51b7c25e01246db1b68ad61b7637f2d38b521d2637b22c811903fe2ee0c340ef03f80ee0126377191883d8d0ca428d050e348090e18dcca3e2178a59431d20a4314e07381a3658dbc896458d20a4588a9d8d9cece3b58c598cfca428cf57d72f48a2e2c28bf55f4cbbe0c4514b47691495f3c0da0ae57bb3aba3914cdcdfa229892a26f533328d8bfd096c25a29c52070b89205416ca4a2de424f5ee90925f3824e3ba905a5f593324cd8f9e5f48bbe8d8cd068bea35f3c48f618ceca1627263373b28eed8c7cb9e2898bf58becd1a8b18c598b9c0da0ab6097217a0958b1cd963c58f598accbde8ac62bf2bb89fa2fa62b31eba2bd8abcbae29c6073290a3a1417d10a41757bb5ee824e3ba905a5f593324cd8fa23e997d25f38ba22f48b0e3468d062fd8eee3898ebe8b98f5979dcb763d85e73462903f47c903d79bcec63af8c59092c24a0125e532ef9e2b3c68f61788c92a785cdfa26f554709c87965be504b55190495becaf22f082de5be8329777cf223c78c5975fca4a3c78e65416d05a5ee81273b08bda1f1812561bca4261b57c72908baa29c57c32908a715efcbba281892a261554381c881681750cb0a5954142fca4229a505b3b0824e42f8ee62f690ca3e2905a3838e1a5ef97d23ea97ce0e08c015efcbbe3d650cb3b090c95edc382))) (q (q (ReplayFast.packedGroup 6 0xa691d9283cb0e2fd430f26f8aaa2fd424b08a8319060cdb63924103460a3160c940cf62780ce27484c634c864204098a23928db662489ee276988e2839895040c4c6033989e19089d24dc937a47e9d9203c8102043988e27889ee625989224a8bba5efa2ee26382120c38dae060824a2225d9313180ce19089d208551fb62780ce27484c6764989634c8a0e62389ee624892a7e481ea47e5f936279d9262580ce1318d32283988e27b989224a84c634c8a0e19080ce2748bba5ef898e36b8fe21318a5222283d612f4a0f0438b162835d9303389d213189e2623810e2c58d3a2438ace47953772ee91c145ec85e297895e300d13a4574a232e3885e90a8a5d033d12603342a72e991790a2c28a01240ff2ef831d033d89e0a9964e03f9376462903e2bc80ce30080ca07c8a220ab53778c48b864dd4c033f8964e2bc80fe1318b822fa91863408a622978e6a2168c02623885e4ddca2a6244c032c58d3a4dd89090a9c2a66274b7f05080490a9cfe259382a60aa8af203f8b822fa918a9048a3291c988d0a9cfe203f80ce5938b820a99d8678881f2288c26a09b83465c542a75938af22e08bea460a316294822a03384c603282a628882d20b897160c9815a1848205288c0ca03f80ce131a46a34c8a32190a07e6239f92233a07503fc0ce91980fd064cb0a30040ff03f80ce7ff819291840ff064989a593a07a03384c64dc937a08a82aa76480f20408bb203f422719982250b6d16e33c419362781928258b825938af203384c67648bea0439186462988e340a41240f8a620ab8e6a2a58b7d064d89e2e0964e2bc8bea13180ca82591863408a5e2889892460a3c28c580ce06482da5c56097294a07a03384c659393724de822a0aa9d9203c8102043a2ee623a46a825647b24a89bd825d892220a095919cba62ff646309998993f1cfc68aa63ab24689ad8cecb3626b632b0a28225230d07a236419346091868f08d02297885a28888c2624988e2ee97be26181920829896245815a26b607b033a0791c7c71e2cf4fd33c38f91308cfd230840c3030800a1a448a32288c218c3cb0a2fd63033f782ad8afc40a1ba4eaf2ec82663ab9e760c6622337e9fe33c38f8926ac91a26a5d7719f848a1b95d6719886d94ddcace3bc536f2b38ef53fbc08a22141932248896625819224a89c12dfcb7e2384a23216885e62388c334e8905033c4c610a964e4dd936e0d783825c5989e09b8af223081f607f820229c989a0338b828c49182462a3168f0a41240f82ae08b823228898927e48a32623885e7849d6275d9d662364a2306b93764db89422888a06623989622591d205b816a3ec8fee42a814e1799d513fdcd7e38e40cf5938af24dd936e6268b828c491863408a2a6249f9228c988e03380d22178a5e0aa822e87e9fe23fd9f617e4c4c65ed84be34e9e73324887d5edc3da0f5888d230c8c229c964e0e0989e2bc835e5c5826e13193764db989a2e0a312462a41240f82ae08a822e08c97b6624823a07a810204381fa220988e21788da8889f927fe9d672278ff7443812a3f08ff55edc1ae10a93724de89422ee97b603c810247057b78ea9d6641c8ffe0554fe329c9899230c382627835e5c58a725938af26268b828c49182461a3168f08d023f8988e0b698922178a5e296822a0aa8e6a8958e7a1a742db5938fe262380d203380ca09b81ae13189420b68a5e21688c25ef9896474815a184820d0b6d64e09b93764db82aa08b9f660558ff63f082da04a83253f8c0ca593826e06b84c610a93764db88be2c58d3a283890e2419896224885a4748a5e05a816e015822e03a8fba3f8521f22988fd47bcb0247b520b2e68bf9480c6fa79c51fb2718dfa91051f702b8ad947ccc9a3278ee62b388fd47bcb9a2fd51db0a38049475c95e26aa3c244c51d32f1a465472cb1e90d51b30e5a32943ac51a43a510b2829109466cbd68ce517f2f0a2bd0efcc860ef517b2f497b533ec4428c0439b0e68cf9459c4528c3432f2f3832d0fdc3920fd465b0e68659195c39a195465f0e6865d194c39a19443ff0e483fd101c39210144cf0e584cd134c39613444cb0e584c9219c846219486b21188690eec38e0ee49af2f189ad298ca3e2984a5b28f8a590cdcbce0cd43272f383250cccbce0cc4f7f2f28f7d26dcbc626d49ab2f189a926ccbc626c43c30e383c10edc38e0ed4fc347b8fc13f9d1ee3f94fbb47e8fb9409d1fa409506747e906544ed1da44e501b4769019423d1da423511747c911544dd202459510348091352cfd20a2cf50df48290dd249d1022495177440921d45cd102475516f44091b1444d10244448a345f88a1402d17e4024feb45f8fe9434d1d24344fb347d8fb145ad1f6472500747d9005308d19a3084b3f45d8b3d459d17a2cf4a9f45b8a9d44bd1722a7511745a8a9d3f2d1662a7492744b8925228d11622840133f280113f0cfc2004639b32f84030e484018c8c27a0cacbce0ca63132bc8beb2f08be90d2c2e20d6827e) (ReplayFast.packedGroup 6 0x1efcb823b087b259282de3c191ba94792aa5918b161ef96523e589fa45f8dce37e9182595a3c2225816626d51bb2f68b822f08a3e413a31644d9182245a52645f89ea594910a5954ce74dca52a46e8ce6033920f18790ff1ed882d339c0ce0d8988a61e826e2f380ce0df8a3e43f9886638987262b98e62e480da3c08eba1e8956e6208ade0b7904e4148ce644d8d0240f911648389160ae88922258f7e1be98ca373824e26f8d322808eea62f8e6a8dc58872e0a51645f9182637a5368c5908262158df55b80cd46ed1fe94a80ce0d891ba622d72a5cb8f9e93c51bb94a91ba61ed8da6358f9e63751bb09b8bce2c5a52a033937228f91ba63898726398d2e2e48f023ae87a255b98824798eea2b782de2b38e6a41390523398d0244d91164838a5a3df885a26988fe28298c955bc61e55b51bb09b8b162e08d2e46e89d262291e63ba8ace39a88fe2168a5a454a3166218ade4209879622cd2e2c582ee4798eea2b38e6a23f890e3298082032888e8c08bba09251bb34b8b822c5a5264798eea46091862b38e6a8c58d02296885a24280ca94d908246e98876228f9e621653761d8f9e61e51bb033920246e956f1ea882d43fd0fe55c8f9e55b65333b0a52f37f8f9594ac12603365272e08be9948cdfa26f4d2b34a8ee9947cf9e42096661ec9649946c85e89c651762c8f9e62d52af139841a01252ab4ab92aa3b087b2592908259187be323cf8e3e5a3d63bd8f223c78cca3238c59944ddde3e2650f1e582de460a3168c8650b2efa3bd0f6c3da12b6507326a5033558c5993fc60e20b537700693752cdc1662cd89b193ecd3a3bd64f70c982d20c664f30d8973193bc4ea1d364eb05981d9939c1660c964e32ee8b792b7c2de2b7556f0df957553fc37e53f53734dc965a2bc98d54dccaea2b8965d43fc37e55b4b130359201033d3720338b1243f80ce0de9371937cc9e22164db22e8ad9300c16647e496b2968c0225a64d72e389623008a59934cf062cf51474518325933e3160cb64cb3c98f99931c8a626f644b36aa449825c91a2cf58a73af8e654dce0964dc58a3904918a2fa589f2dc898d4dec1660cb537362780ce4dc937a6288f9e47298a592fc89626a646b2c7a46734c8ef55efcbba5ef892a8b3c88a327898d067c356066c19a0678049626ca028b358973b08ef5624cf0e623cec23e2467719d8e655c5caaa2b482cd593cb1e0b3556b32b888d4cdc9f62fa518f452918d476d1da298520b29791db34091862fa51472a589ad420c7960b7a3212cdcb360c950473c68f65033e0960334fe32178b8e4208a5d2b7c79e90941932ef8315033d8a206489d241180ce919989d033c0ce4cd9569064d04659381922b78aea2bc989a482989d064c1923f848c309b81660ab84c740f9145064d8a292f8b9241184c6064988e4768ba62ff8a262849892625885e22588c229651db628819262391da5c582e21318b92411989e2fa91863408a5a298885e08aa46a6244193411819181dcec247951db41191da433989d476d64e2e4a4be09b84c68c0822a2fa91863408a5a81d988e21798922ee91d9131c4c639aa4c334c8ee992fd046033956a59380da6238193064a076627419328b8191923c896059a48e45163038c08a61923e412238643390488d9476c31e411e0966288fe22e4964e923988e2bd91da27484c634ca4326278bea41191863ba8bba3408e6a8dc989190cc4c634c8a3e593a48e6238af647689d2033956a2fc8a120d98ef662597163ac8bc6225816609ba431411c4c634c8b92593a48e6238af603391da2748be22fa838a46282e2092904592ecb6e26464b72ef82e2092648f923a4b581dc4c634d8b1681d64b76288b164768a2e62784c634da075436c08204542db0b690d9411d64e2ba904690e8a6192cc0a604564af09ba4ab05991d1929c7e292764a33a98eed927cf263e3649b3e38f8a1de8dce0cc89b2925d14a41564939068b79923c4c634ea3ed8f2ce6a8f2648b4db8909921c7e68af64833b4866a399647f2e88a0d91cc93637989bd476e42a47664632168985911cba65f564430bd835590fc85a23f507b239828f41e8a59089c28e089643344591474149146474642b2e98a0d476e09647662fb3a6886d825d3724de8f5981fca96236607b056a2f97ffe41a3d851db62798a24769ffe90f989981de4463bd5fff1318d322e2964e2bc80ce55a989227d8bea4618d027ff988e217a43a2965fff033956a62489f61318d325938b162e28af22fa91863408eea39a8a5a2169f934db88fd476d89e62880ce55a91da4cdc9fa62393369105d9324c8985476c0ce0e291da626989e90f98a1476d89e6288bba0b891d947ec89626b51db1318d322e2964e2bc8bea033956a4dc937a476988e0368eea08e8e8e3a88f9e6298ec26ada4323918f8a2aa848e33a9ddd476c4c634c91863408b8a2f7964e2bca4422c593724de8ec23bc8e6a296885a23f8ab622a8ea25f29dde24b8b79033d126033429b)) (q (ReplayFast.packedGroup 6 0x5fdcda631646ef0278cbe0ff41db13c8ac62f68aca2f783ca6b481da153a61e1bb97f65c497fa6cd85a61679b121e586ea5fa57fb2f68bd66148bde5c49b326c28d425fe9ae2165859a6c49aca1c381662689afa5599b2207fa6455fecbda2f598522f797123308dd2473916a8d590aa0ff902e17b816e61657f713c83ca076a61e1539b321bba63a2b08ac62b28aa61e79b0e16885961699aca6b89b360278cc20ff8d42422a34e45c816637546ef07683ca2f486ee13697fd1bbc1da987854e6b483ca13c84da5fd97fa99197fa6a086ee06b81f66b2809698d85961699ae26cda64b330a34d98dcbda6018bde5bf8ac62b29b121e886e25f646ef2f698062f796fe2b18aca55281be6b2859a16886ee6c487a25f657fb2f58bde07f954a98d9aca04da6215fdcbd65fe8b562d09b2226397f5076dad20f28b5e2d68bda2f79aea99380ca6c2a65208a867e0b087526bea64a1c596fe601962609b8af20ab904240681da5528fa60df97ed076cbd65fea63627a81d9994cb5e2d08319993daea0f28b5e2d68ac62a99b0a994a64e19f87526be87168fd9801993db029939a822d68aca2d08aa66b382ce0aa8f6258f66539939b3e3d09b09993db0a6a09aea2d78b5a2b28aa61a0868a0b39b021d49afa6b382aa1c59625991db0a6cc9a822d68aca2d08aa619f86826b38f6a6cf82ce9919b01992db0a6ba8b5e2d68bd21d49afa1c597fd5fdc9da5fd66473d282aa58f6643460a52598fcac62a9a2e33bd8eee34197c9616cbda2f498622f5985227a8aca2a99082415a316406918207680ca949985a98f8af28b8964198fcbda2f498622f5985227a8b5a2d08bea2e28f6661965272b8a52598ecbde2f4970a2f697122d68b423e78f665c366372f58bde5bf81665fe6633559955e3e7956198bd81a60489da603662b0ffa62733d916e422662302981a9987c5466bc661b2b08ac62b28aa66bc9b361639b0d120c13212085e5985c2520c2661301983b51afc6be7349c721179bc96f7cb1e3bd46bf1af9c8a1199bc51afc45611c9bdd1aec6be2a686b9983cb162c7811d053c06a219a332053660704ba605982c0668aa660735385ee120c48213366030278cbe8d3c5ee8d383fd97dc7c297d65ff0dd830997ec89627889ad97dc36e95a65f32c08bae3a690bd97bcdf222b89bd924cbb692465eb23c8c92020888993ac9de93a496b2b98969979cc8a3268ee5978ca822a58bea4128329977cbba0c665db7d0a0e614fa215975c08232488f222165d307f898578bc25629b5dbb78ba10e82c844a76e5e2f78b84321189de178bde2e10da165973c64695c659b3278ca621b5dcb772845e11184767665dcb966846a10e9dc9966e59a76865cb83d85367d565c7971a1227de852288465c79719f4a1479ee9971c53614aa0ed970c07a04765bf96fa11e1429f7596fc5121419ee57c9e1d27c9853683465bb1a7a5b70878679967e5b69679f1a1439edd967c51a96765b77dfa126142a1d996ce5b2144853683665b37cb85067bb65af10e844683965ab96aa5ae87a85127e365af14585427c765ab89ba1ca1469f6d969c2c204451db2b891d9637cae263765a37ab85067a9659f14fa0c5966c45282765830d8a581965c9b22c8cb222fa65930d888353b5cf923e58ed677749bb39289ba38e658f2ec90bd962c2ee0c641832878181951e5464614b2b415914a4148bce05988964458b2a26b65870bb83152bfc41233a493b24e80490fec9ca2718ad22dc83550c7cafe0fe42632ec82620c765830b8831595fe2ee9134f8f8d98f95062c17e06280490c2c30a2d4831d381cf8e3818f91953c9fa953657b45b907595dcab22b489098caceba1b042f30bca3290c4c2e20c465730df88353f1cc6e3f151af3fa91ad95bcdba3d9429313687410a2c2920a2656b063834d959c7c20638351958c7ca3e3636f2f1a36d621d8860cd496b2e3885e25a48c322588c1957cdba15a6553954a562957a19e14d9f0d958c4f6148851e7c6655f141850a7d06553954a0e67b5851282f65539549ed214aa0c5956c4f6149851e8766557141850e885655313f84fa7b761b78879f56144a1b5953c0da78848c303688c1952cb8229865474408965950c2720ac653f2178a5d2ffca122ff653b1898569120c48242b653779f9d6e0729fb1947c8a6282890d945cd2e47993733ba8ace3a8890e4dc88fd3aaceaa21b64f336d98998edcdfa91e63033418ee9637d04a94958cb2ed8db626058bf2c58d2e23f4a6b3b08f8e29a8f9562bca2a083517b2b9917962ac136012588b06989cd1efc0ce0e187bd621e49626d54ff2d28bf51efc0ce53f87bd61ece9e20b9873583886d53fd4fe597d3964e68f5953fc37e53f565b380964b28089c5583ce2a3ba54ff3a78eea21b8d3234b8e2636d824e04894fe8ed80c227d89fa62a54ff49092463d65373020888d4aac8562de4ce737f9db51efc0ce0d89372339965a597966253f960e1ef8f9e59951bb03781e1) (ReplayFast.packedGroup 6 0xea86ce1999bba6c6868219f9ace0b39b7a97a9b6e733843e7035b5b13c806e0eea2c23048bda2b28bde2a99c7a71f87f66d683aa1b386667089b1a1a0867e72782ce6e0a5ea7219b6f295943e03b5b5b2f78bda71f87f62b18bd22b286e69869c6a16585b26d49c2a725876b1da87166598f9e65b4c132f68bde6d69c7a71f9c7272287f6113847a1a89bee6a585ae16585b21b382c26d49c2a7259c6a3049b816d6cbda2f79abe0b09ba21fd86a26fe85ae16585b21b39bda6d6847273f9cb27159b8e3049b6d6d6dcc26e19b5a70d9ca6304c21a8ad871630486516fedc126fe84467345c1310f84727045ba3731847274440ef03b90e56e4db926e863bb515944e3e794458e3cc4210880498b6ccd610962c32d68b5e13687529949d4319f855574ec0aa02985c10eecb5e2d6877a8b683ba72a877a2d78ac62b28b4273986ea1b883a210686660c6867e097804a137855503bcb5e2d580ed739cbda2f793e2515879e4be5cdf54f87825675b430599b4172acbda2f7a66a72aa34a6c3db0e5dc5cab99a8bda2f7973a6469c931e798ed708dbba71c9bc610c9bed6eedc226ee84566fe5c2310f842e6f250eb31d90e9706dc066ab9c033359be302a84256dedb8610f9b796f6dd3a11c9cdd1dae2b642790f21da87121c59c7e1b39c696e4db9610f9ba96dccac62b286e96b3dce610f9c216afdb726b39abd6dcc47611b9cd16d1d5ba3e795b16cdc9a28b05acf11c84766a85a836f49c7a10b9c01052c1b205256ff06c809603951bf180882d01bd6fe180806e1558e5f2d78ac62d08aa60c685e71a28eed01bd6fe18087fa01b84f21379ace46f83ca17985a216585a63979bc66d49bee6f69c95179c5e671f51bf6b384de5bf860201b84f26a091be6f19c7e6cda61146fc7fa39785e72f58bde6f5a61241990ae46f85e66d981ae07281aa0299aad397c7fa16885961698e5e6d185ea6ee90b28c9a611397dbe26dda61239791bd6d1c5ea42ca3268d5a6126c09b456a0dace13896fe18087fa01b84f2153882e168859616983a62d68b423d99a8271e9c923d19b916a0cb422d68f666a09b727509c1a06d809e9925a830e985ea42ca3566e48f466a09b626c098596e4d35e98f5b3f09983196c6cb422a9867e1a097c16b3d6fe180877a20b56ff6cf96fe17f83ba6b356ff2d78b5a6c6877a8b696fd6c6dcaa13c9ace18190e66ed9b92162857215f9b426e7a38e6e55acf6cf9caa01b84f215584da6b3859616985a28eea5b66c688166f49b626f698596c6dbc66c6a38a98465b76f29b5a6fe9bdb9849b4b8e29b016b3dace6cf43bb0ee9c7a1ff9c716cfdb3e99583aa72a806e13c8b5e2d58b4217f856a15584da137a64643981ae0c6825e091826696d84ae12a8e0e07a810e03ca5ea172804a9749b4a50f941e509885e6f665b70ea840a103a5b63148049995e6569999b3d1c7c71a1c7666f2bb99b5999cac62a9a4655dad7723e79769995cb5e2d6a646439a666995874a1819ace99acbde99a97371e4878e1e1973599acbda2f7a66a63f87825d1666b2f68bde1df878a5d55acf6b39c7d6d2c066984906241ca35a3ff9b1a052910e0019b4a5fe9b75999dcaa2b18aca1b886e615fa65f1658555439cb5e2d0a65e0c647734398f421dc6663206881e71c665f2f48bde996c2520e266572d78b5a2f68bde1fd84da1d466472d08b5e0c55cab72a8b5e2d6a6461d4867e994664f6ec9ba22059ba9991c4da72a663700d8c598eedd0a72588167375cab0f29caa6cfcb5a2d0a3ba6cf5cab0f283de98d9ca998edcc22089c7903bc1ea03b84de05066370e78b5e2d58ac62f68bd22b28b420c6824619f86e21b9a61a165841a050804a4d98fa64d55cab98d83ca5bf8b5e2f68bde2d087f673b831a19f9cc672a88161c59c7e1519c4598dc3ca2f68bd2987d7fe3e998055bfcbda2f796fe2f68bde98797021e79821987cbda2f787821e19711986cac62f68aca2f787f616b86e58d2c7a21e697496cfcbda2f49b3360798223e798196cad54e5578fa65595b2302697f96c6cbda2f787f616586a26cc9bed6c3c79665b5aeb1fd857e1b95ae302684016b3c81e73b5a8374285a673b585b700859673b43bb200880a73043b735384cd076ccba33d406f6b881da13c9b0a0ee806e6ba83b501bcc826cf8c6e6ca8c866c6805a01b9a826169acd0eedb0a0ee9aeb41990ae8d25ae32b08ac62b28aa66b89af26ba85726c35aeb0769af26b8a61a6c89062477a35a13c9aea353a2b613380065fea61e162857e6d2661f6d985827015b37418a35a16885961699b526fb9c966c0c09e5fe5afb02a80496b8cb5e2d6877a8b681da6be9af26c890628d69b0215b85766b89aca02783f56c0c56e6b886ae6c05b3340b83f6330809e72585aa6d45afb6be9af16c8c38e13c83be0ed83ba016806e31b8c826ca9b1a6a09ace6169b3d6becbda2f785fe1809aea6c287125bfd7ee5bf8792601585b299a5e9076c1da6b657fb33083fd)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee9d910efcbda442438f0e383bd482cae22e092096b2c27e729513f2be9ac9061c35e061493b19b913d22cc9ca27188b224e5ca70daa2b1475c91a4755c9f0bd8bde3c68bb62de5c97246a5f9722ca462148b1e3b08ad9550d43e3ea94d5200d5421ff88028155c878909f5e256a23571fc35e0b8a56971cc2e297d5c6b0dfa375717ce9e21b5c572bc8aea5335c470dfa61570fcbba0c546330df863170dc84e2158bba28a898570acbbe79d8315708cb029635bb72ec9bb5706cafa2e690bd6e5db9677a845211aa0b9704cf322de5c0f21388562645c072f59b71126c49a0f95c032dd8f656e5de7a8648436851410b28c810933eddca6e58cfa82c845a7785bfb96f9f256fbc60243f5bdb18f8d3212e463318c883d6f5c0d67885bd32dda3956f2c3ae967853a96c47331cc8b796ddceda6dd5b732ef88562919b714dec79e4de5bc727498be6329bbb6ee89da27b94616eed4862789459632c84e21598c96edcb0678b4b1b3c38bda2158a462ef82e22de49032e189da246a546949410b21388520428b1a2405bb321388562ed8db62645bab275a5196e8c856214a5216e7ca320445b977729e1a83b843685758bf213885262f5b932c7a3f96e3c2de6375b8b213a5f16e1c7ca20cc36220c5b832c08a6d6decb1e29188523b29b770a18ad9637d8de0ca5b733c69b6f0bb8b796d9cb1693e5b633a78b1e8f55b53509885e50f5b13527947e21794dd487ca0a4875ad33738cee38e5acb2e68a6d299ca662225aaf1f7a49d323cb0e3b08c8d01bce5e07e883e01b81fa3978ac70dd883d01bc06e6ab86ce2b18aa692887bd6abc1fa6a54e5f07e86ce01b80ce3979a95439d5b26738acb27c99b90b2cdf637a8c5907ec622187806e07e85721b380ce43982c91c4cf9e67841fb07e9cc601b86ce18780ce07e8bde18586222b29aae15d856e6d99c061c49702059954d6abc06e1b3861e03381fa2f58aca604856e1c49c052b2dcee71185126c4471311384321129d126f5910e6ab42cb6b49b9d07ec6ce2f6861e2f581fa6798bde5dc871218895ba4399b5107ec7126d8861e1b38bde6db9b725ce81fa1888bde2f4838a6b241fb0948aca2a982ce0b281fa4395b731de9b716dbc61e1de86ce2b18aca1ba87a21de8bd62d78b5a72a990a1d3857a15d862255f81663de9b756d8c58615b8f7a7175b5b56787965625b536d085766e75acb6ea86ae6e547131878b5e2d6877a130874e2b18aca72a86ea01b86ce0338b5e2d6877a130874e16185826b29b521c49d0a1888f7a2f58bda2f79772679816656e5b532f58bde6c6d74a6578166188958d6b2db621449ac96b4dad21449bb16c2c2460125af316c84b96bac3aa0e987516b6cd7a3165167027a34d0e4c3924595acf02a81116afe57a33c5aab0e984ee31280496a8ce521975a976a29af26c2851e6b65a8b6a29bc614a9bd16a2c52214d9c7963ad8e23e998e91b3c6ce6c6509b3f990992d5e3fa1fd46cf1b38ac62a9a6522d586863bb4b571fe8b5e2d68b5615c8751616c2de909510f32584a2304c07e0f94b7f1259c012d5cac62f68aca2f79ae92b0d16a467476b41c8fea03946cf1b39cee2069cc51b3c8062039cc11afc4fe98146071d487f501be64601b860218190e5199c4e2137a38e98d84250eeccde109406f397806d03bcf9e5a5406f03b806e10a86be7088cd60ee80aa43f84250eec3ba1999bc61189a95199c46e1159a890eedc726f2845a6a840ef8b08bde2f683ba1999c7e1fd9c7a03ba64e01b84f22f48b56708859616b85b21b39c2a6d49c961da9c69199e2c20ee806e1998b562b046672f68bde1fd86666e84b5703ba64e0ee8b7e2d59bb52dfc0ee6e4806d2d5cac62a9841a16585ae3bb83de0e78b5e2d5868a089985a2df4ac30ee806e708a65e73184566f540ef8b083ba01b8bda2f7a65203b8c121fd86666e89c7d03bc0ee9948bde09782468b083ba01b8b5e2d58bda0e88ac271e9c7e71c87f61b3859616b841a71a9c2a050871601292b61bf93e12b0c0ee9948bd22f7838a8b083ba01b8ac62b28ac26af86666b386e298685960838e261584ac313c806e0ee8bd22f780ee994826644383a209782460e2842a2d78b562b08aa66d681fe02a811e6aa9ba223f85962138b7d6aac0aa0e8a2c20ee806e1999aaa13785960129cc620598596aac06e0eea2c21998b5e2d581420129b1a616cbda2f48aa66db510f0fa9cc273b985a6c2847211b85ae16c9c3e73f9aaa6d89d0a8ada5ea4289cf63ff806a44340ef6c680ed6d6c1ea4395b1b998a6396b3c67e1b39bd673184626ab4c132b18aca708867e1b9466710a8bda2f787f61999c7d03bc4f201b83ba8b08c1210a8bda2f79b5a03b87f6199dcc610f846e70640ef01b9b7a0ea86666b39cc6115846e6f59aae6c6868219f80ee97a943e7459b8a2959d0d6decaca2a99b7a09482cd6decaca2b186e60e88b5e2f68bd22a982c208980ee6dbd4565118f9e8fe944d6b3c06e2b28aa6) (ReplayFast.packedGroup 6 0x26099fe67c94522e28a06679989a9dac6229da589b0df94522bc822a70d8a2a03282ae40e903e340918a9188bea24c89e201280f6670498309b8bba962825e09191b684e837e3e7898267b4a072eea58a097a13a70d82ee6268a05260cb820df944a2bc822a70d8a2a0bb8bba188818a260820e67880ca0ab903a40f8d02462a4622fa8932278804a03d99bd9ddc9ea8c5a3c29d68f7a2cd643f3ba8ace39aa43d9dcc3222f8956e0e26763035a7619dbcb025f15d6734b89054abc6622eea58a09782461f39d6670da6d64ab87419dac18a08367670389201034c0d208c82ad9d8c6fa0ae62c309b918a40f91828c5a2c19a7cf2e379a69d9d7cd1a3ba675b8f0a316059a33b0cc832e2a5a33938fc26e0cc4983380a69e2db8a0291ea5ee214a2f236b89823248e3d9a7cbd624a8a029a7a479347c25e0c64d0b3478d0a316675724c81414aaca464aa675337e8b39077c5de077674f568a74b27a99b19d1c9fa27895a990fe43e59267439cd83199cfc61638e5d0f0ea9d0d592cb8229646df27a99e5139c4e61b751470568b3b24a96492ccc9ea059a3c28c58b3a2cc914593dc16693d673b0b790820c9815a0599942596c92a59667372ee8b7226464632ee822a9188a5d2cdc9ea2cd6733059a7299cbc29a1ba422709182259cacb362a589b58b0e2c20ab67274328319931c0de23849ff24a89fe9316723476822a9a1671f03681e19c6cbbe36d892a280898d2c8d0568c5914a4608b2226b67172f5a5ee41667131878e45955cb6e2638a1e2dd8b6e95583199c3c9ea2e18bea460a3168f0a70d4cdcb864cd589b280892a97b8bd6229a4724168dae21d9899416cc5a8bc90592c9cb262fa670f2468166451670b0c9a707056a6819c0c92a7726597415a3164529182965652324a8a0294866ff5a4951e5b996da0b789ea637618f2eca13b099a58979aca16948474779aa13a10da18d0cdc7460cd46cb19286c99becc9e22366f70bb9ae99bcc5a215565572648a670228a65422d17242257bf1f3a555281ca065ef66ef09e878a0cc66eb081821605689d226b5cd31e49cd103fc25203f66e71e0879265e66a7198a6a59b8c4426c866df1ff880a816634b7d5a3499b6c15a8b76083200a0819b5c3aa0e987418ebcf0e8eb519b0658e0246666d336f863a15a66cf22589d623666cb1f79db59b1c0b610966c33e2893a6ad66bf453905e0c966bb094a5fd432cbba2dc90ca8bb66b72dc83159acc26e09e96759abd5f6572885e57662cf8b389858c6e31a07866ab0b793799a9c7ce0a44bff2ff8dfa2848b4a2d389be2b38f8992fc9d692f4edb1028eda1fa86e99a8c8726ed669f2ad8b7990ce432462669b3168d9a24b84ea35e64cf36f898d441e4ce441669728c8e499a4c89635d5c931e89c91914cf0e914668f1f3840a18585c935dc1662468d759a2cc9e21f66872efa5899a0ce022714d770cca49699c493f35d893d99fc9de258667b059891a2e58bce0b787823c1832e864904e2a3913599de2722569f7599cc9de26b4c0327c891a300666b2ae8f89999cba60e0a58581cc7de3394afb2bea071079c9f2079630b40481e12ffcdfa2848bfe8c28bf5864cbce86466633b68f89864c91a05989de86483262a2a65f44d904d995c91a23564532efa45277a66532dc831995bcf0e95b49ab246a3c22cf8a8a26a664f03882b9992c3c61095c133148c4a2159c11991c61e20f551758d80de54557b723b88ea5ed556b023956998fc88221f8e7a0208c9212f663b966887d8f1e3c607865bb96e869198dcd6213b661b0e783a61556607981879e1e5994d981d9a61e898f5980c3ca15565fb0b78f061ca653b0f2a539974c63620f5b5b3958f3155edb5a1e787a255e65bf029811196dd6ea21796c1969c26e939658f3b68f958d0c75e5a35d172f39d1529ecbb28d08a7995acf0e3d965672ec8b79955c4da17165473808196271653f35f896993ec13617264d322a8ce9265c3de15a42e72ab8995089c2e608964a35678166664638f0bb86628df83198ddc61e20d496736081462595dcb2829dc98d3c41e33a4a7b39e8a79743c39e1a34b072c19d0d8d2e2ee06462c309b822a93d62b37d58881734c78a1e098fd5cdd7367349755864c91a059832692589ad759c7ce75961475cc98d20599575348cd0e3489ddd82ee0f2249a1ad7d5c25e0c25f272148a462b657b75ed84bd3e6c58615f8f9979edf562959e9979dc3aa0e886e578be20a8878a568035e1b89ba262253a265734c7827345deb3c39de337f8f89235ca3e2e391350a3c28e2355dcb380a4c5745c2de9345d131a7868e39686794c9d3264ca8049743c2568cf57c32e997c1742c2961f983515f0cafa09997c173fc2961f9986973dcb8e94f5cd31df87865d15ccf111a6013f8cae63f84a232b98a2147ccc8a47c5cc70e8a38d730c78e8d25c8b01ea5a5476cb82476492713da555212c84a2494ca72f69c89299cca62995cb32efa585729c36e959510b)) (q (ReplayFast.packedGroup 6 0x460918a465a3169d6a412407877a04182de420a6aa1e0832664699fe09a8a862a38a963b28b8a74586e21ba8916102841a60894522ee968a23699c1041d1829d6877a462a4128c588762c7837612a8bba4de82863b29e761b886ea8b48eee33b86860b3868203280aa01ba4f66de8a868f891c204196495cde3c28c5a7315a2cb1e2ee8a1e34b98be3bc86860b3810647051bb17891b95a1d196407918a90488da5fb564b9b999554dedcd2724996d26dd056965914a2a089b54b8c1668c5a3c29d6877a3e58dce9ca48db03781e223685da216a4aa03351f30a88875451dcd25cd507b2c591f141acae29524de72b8964919dced219d4c0f2b99cf5199c3a21994be72c5a5152cac9e62ca4263098a57d2cdcae641e4a5f275906921dc1ae0c88be20e2812606048732e2917d060ca5e06082de0c88be206b838a29c8b364b992e25ba8ae221da71a30396de5b0816621ca2fa0cb487729c8a5e2cd96ea2e08ae24b892e606081ae2f9937a45f89d227a96c25b78b1634b88752f9c3222f8838a460a316420920e59e4b379af8af209b8a7229781820c88be206b838a2cd8a1e47fa73a413a31634091824de89ea9c08d2e2c59a5e90f91e52cdcaf209b8b3624a8a0297b8de6451904e414a316340903e460937a2f989fa51f947a688a4625f286963ba8d32346983631680d619a82ba1be99254dee5262fa8b8a69d514709b82de9c24b372bca3e68c58b364608b8a6baa3112cdda2e21c9a692a6c79e0b7816627a8a992c8cd123b94a5f9af8a5d2a6d37a9788b21297cf9e060879e3c281ae12a8b3629c96e629791fe59da6b24208eba9bf905e27f92123738f7d297cb821e78f0a0b781ae5af8a5e5a1917e63796da4608a9a8c591e23df91460cb56872bb82de21c93792cdc1822b7905e484879e3c283222f881ae0e28a722cd968627f8dce3df8eb2479568728798be47f8d2e2b7905e4848af23e7879e3c2968627a94b664f8eba3df8dce4798eea38d8ec636697c95a1e3164608f9e9499a5a059a4ca9654b370c88be206b838a0608a722b7a3164608af23e78b3624a8a0297b8de65a189fa036a52653594d25f28eea99080c15a1caf22b78b36379892a280a5ee414903e4138d0209b9a1e2e0a4625a1947251d86963ba8d32346983231680d619a82ba1be99215a1d47251d97c92cde3164608b3627e88729499a592cdda122cd9a1d379ca023668de61878e413a5caee21c4b3727aa52521cc9fa059a769060c4aa06088722cd9979303cb164698db62d98b5a2db8b7621b92ae3a5a4912cdc3222f881ae0e28a1e34b9412505861e3918eea37d8dea5f2487312a81825a5826e12a8872303a71a6678b3666448730368af209b84aa2ee99aa2e2917e84e999224a8a029c1a2c1060c4aa3e781825a4a71a30396865a2816627aa526460a3c29dda77a2a5a715060c4aa06b83222f8838a9a7826e21c8d2e9b6861e06066db47f8a1e62f8d2e2c58f9e666940a63e87a29b6918294989ea663887724aa5ee27f921e37988763168ebe47966db3e7a3169dd83329b6998d9a7c3222f881ae0e284aa29ca69d9dfe4768e5669f3e7a69e9afcdb6717669f09b81ae65d999a27e80da2e0a13a6638a021878e0208e8e46990cd3204857f303597f18f9d85a8bec77a187882d4dbcaaa4db48732c08a1e34b88727e44c0f36da2f92cdcb8284e44ab46d84a926cc9ea9dea641238c1669af89b112ae07212a83760dc8b369a794f253d960667f8c0e69a816627aa77e6548eca8b4a46a4798cee619a71217880de2bb88968f988e19dfc9ea05999fe09e878a0cca77a460a52669da6a29c48aee9dac8962c8669f2cd84aa0dda69e9da8fa65138c0e678669f2cd84aa0dd83723e995b605989ea9a799163b2a2d291a91e633b981e9c480de2bb8896238911a8f0a77a9c5cf7a26d669f27a81663e9827a3ae87a20cca776460a52667ba6a29c48aee2ca64ab36f89912cdc4aa0dd83722e28faa3e7945656e945230399e627a8b362a1827a2fa991a4628eca8b4a41291a91e633b982267080de8f84c0f0bb8bba24a8a029a7a7163468dae3808e352cdcb1e05989ea84e99c2287a6a234b99f29499182465a3168f0901e2cda4aa3738892391890e1748c0d9dec9ea9d6514737391459dcc2ee977676b5128fa653c671366f8fa668b64cb373a71184ec9ea0598aee45f88964608b228f091d16bad17e27a9a154abcd064ab589b1f7a4c960acdfe623555b14c9edd4abcec63bd4a5f54789fa5af498355680da60a44ab2608fa63eaa07246d83222f887fa0e28bba84e9a765bd826e2e08aea2978fde12a4a5f2eea58a097824608a9c3628a82ee9528a5e9188e6a2168b6e24c892e2629aea0128dae36fa76a03c83e61a48eea19b8d0631644ab2eea58a08a82b20ab86fe1bd80ca2eea58a097824670d8a2a188a76a4ab83a20e784aa4ce498381ca7720df91b626096b2281cf9e5ab49830df91b62eea58a097824684e9c3628a826e) (ReplayFast.packedGroup 6 0x3859fe1570cb1e8e44a978af9cf673495f249e92763e995fa3b09fe288897b22a58dce57890fa57489da5708aee92fa2df4638be98b0cdba71762bf73d9cd257c8b869af95d1734dcd273dd5f63e895fa37f9cf583cca12283515b3b291592fecba62fe60832e98b0e2fec3662fe5cf749d927a76d8ec27f895f673d8b0e6255db73d78f1e6235cf73ea95f162ec27e09498b9333cf623ba8eee333a419700cbbe7005cd32e8927a49d8b0e9165b8f2c38ec23b95b6336b8c596d2caee22589e290c8be96bacea23228ee9200e082200a6de81b5adb1ea84ed5adcec23e555172918a4a2d88b666b64983545898203880d6570551754596b5324cc9222250a326890a16b8cdbe26240bf018842602f8ad90f0db4a0f04acb2b295b169dd9ba27999dd688c02a006811967fc1ba7ac599b00a801a044596f967a5b215085167b4596b882a11a10ba171428c1328ad817640290a1658cc6e0f0465b1aa8659642c4320f040070ff800613358732dd83555f3c6f695056872bd97cd592cb8627da311556cd0223755430d78345534c2e20d554c30dca61508dc21a08d493724d89cd1f8c7e20bda49e76d8ad616a8355196e35a3a09ae23068659237c8de303492b2ee892a280a4cd4dec09601481b203a49a70729d89236c9a623650df93e84ed429cd7213b50473a798713c3c27a6e34d532f782e24aa4d273b18ebe3168d469d74b3f37e98912cccba62fd4a8f2c78eed2a2c0aa121811d2a1e0e2843844682849b70b8834d269c9a626d851e1489f7d26dc9a67d3853697649a714e853e1499f41236c8da2699ed6150a5d9269c52e55648db83c9eee14aa1250f1c3c693646c73ae86c521ecbbe411487718282ca38e487391d8f65212cbc62e1a0951cae5b65b4472727ea71d0efca8a26991350ccc9ea9de89b60cbd1820cc43272e983862fe425b3b0a469095d0923e880cd060c1069c68182041825a2c783762f581ae0c982863b2a46a479968a27ea52667c8a426ed82562b6887a8de82cd0c9c106060837612a83260968b1e1c990824138d020cb968a9a88d2e67c921e216a43a379432f27ea52629c99f1096c106460a3160ef82de0968ec237ea7523e5815a1de832d096c8760dd91828c583be465901e462a4120418bba9c690821c9825a3b289fa4799689096d0820b7892a28087260a18eca479968a2bb825a1e7a7060cb47276468f9e645425b09699c224a8a02380a47a271889205688da0cb98221dea2bd0efc8760dd810612a8bba1c98ec224aa5229d483be91a8892056995627e8aee5a1472712a88760dd81060c9d96e3e7a71a65a425b8b789fe16d85ba1ba410721d810627a89fa0968fa63ea83266d88ec24799a110c9c9ea2c794c2531a39269a425b0dd84aa50d995e50b99b234ba2d209691ca679425b642908241792121e58f0a3e78eba6788f7e3739649041c87604183261c9872a9498faa212825a52994a22a5484b52d94be472472b21c87260c98106460a3164208faa35a8efa64f472721c832604188760dd89422a18726460a5262cc47270b78ec28c590de420832e0ca990a057826a2a387ea4cc86e2678864a2e28f06745872a1c98d521d7884921cc4aa0c993f64fe810621c998e2a5d7b28eb487312a832621d83763ea995d0c9c1063b088760dd81660c988720b787820cba75a3a589b64608dce9498faa3e28f0e2a5a6a255094d24724a973b08f8a3c38a7268748730c981660418ec221d84aa2a5a75a460a5260cc8faa3a589b63738f8a3c388712a5c1062a1cec21dea52d21cd9769a899990c9c1660418ec221d8b1e0dd88720b783269d6832e4608e9626da5263738f8a29c943e50e99b62a58ef50c9c8720b781660418ec221d83761de93322cfa5263e58dce26d83262a18bea2e28a7267b487321d837612a8b3e9499962096a6a265a88726554b3f0418ec24b891812a5cd263449ddd041c8760dd81062a5a5262cc8fa6697825a9a89a6a21c9a152ccd9da096a6a2678887266c4a9712a88760dd81062c99182462a3169048b320b790820ca8a862a58b3e3e999428b48cee34c8d2e614a4c6685484b21290a61334b3f8c59082642a2d233b8d3234b981293199b12ccc4aa21d8376041995e3e999912c9cb261e787826794b276578792664410721d837612a81662c9825a041a5262cc937a0cc8e9626d8dce2cf964b2878d2e36d8e352cfda223e999b52ccd99e3e99961041c16621d83762f38bba460918a465a3169d68b32904901e1de81060b7937a420a6aa1e0832628f8ae22e0991a09a8a962cf8eca1ba8916102982223691e66704b2705988760dd964a9498b264de83323a5968a9a899f367c8fa63ea9a7567cd9ee3e799f15a2e7123e78faa670537b1e7878229c99f12c9d64a949816621d837612a937a5a283323a5a2d234b8b255a2ca726678792658537b94981660dd84aa4de83323a58b269a8999e6588fa26664b2765e8f9e9c443330cc832e2a18b25592c16621d8376))) (q (q (ReplayFast.packedGroup 6 0x9b939540acdb240a538b168882d4e1cb4a27342b72b982b6303538306d9d4526bc896217891a9b3a3ea26b537f6e293912a7cd3238e424f2258a3e21791622a7911a452824d4dce3da78552ef76a844282952eb01f811d491c43287f52433a4a4813dbceca31c4e970d79c3d31ccb0e9194b9b3a98af90c9c27e90c424f9b380ca95640ff093a08203f42570a58eca921424f0938c7203f8326095972d0c9c24e03f8b0e8c78b9a5c6971e4bb92ea91f8ba23db93922748a362848e6a5c995265c88b8e2178ae62468896296a4d6454915e8f0a30699c81b29b3424f31c80fe2c3824e8c7938a4e18e960338fa20c998c1093c24e31c80fe2c396463e8939a491924255c83272e8a459093c24e31c80fe2c3a42a0c980ce3e893724df8a12633537f03f8b0e90a8a124e3537331c80fe2c383260338fa22e989424e9937259493824dfa391594cb9a03f537303f97d662c424f25080fe0938b9b2c397d628b8d2e4798b9a4dc424f03f824e3fe9651093c24e03fa42a3fe8a12595424f27c8c02453905e407824e591ce96033424f05980fe2c3a6ee46e824e59198c73b2a465591c0fe3fe9645599caf68b955772bd88c14e9c8968f9539b44980fd131c166279889609b84c65a153972bd80da923512f0e8839e12b50bb28f912d31ccc7203f8b0e2fe80fe2c382a690a8ffa3b08ef62f48a123868e323be98d25ec8f4f00c803e06aa2dd31cce9603380fe2c3a42a3fe8ba60a98bfa599973209ba31e28b8a12631880e55d43c731c83c50a3cae621789d6225828d3a5d09203fd0ba03f8f4e4e98e953d3d39a4e58f5a3a540ff3a58f4e03f4bb72eda4f163ac61e1ea8839639cb4e35e58e31ed88393d3c37642e4e973d398e6033a6ba42e432f0598e969de832d62ecec63af9877392a506391566334ba4890dac36a62e565f0df883d4e8de0a773842e76950bb4e88f4e63980ce29c90b94e8d3a259753a70338f4e4e953a33d393a203393a73e993a64ea8f594e8c7fa9918eae1ef539f411883d4e4cbae2c08e9a3db50bb1efa6453d3cd6a3d390ba4e793a23ba8dfe76d50bb3d3939e4e8a42e3d398766388ec2479939e4e88a523bd9bde2aa96623a38ea242e9ab633a87ea104939209358e34e793a229a58d727e98dd61dcf4e35a9875634c036011829e7c958832c08ef561fce4628a8dc95cae166117a15542ecea2777987e6234ff77349dd13d3cff63d393964e691c93d3cefa3d38ff73eaa5293d3d1565caa0726208f0637f939a4e58ec2049988e5ad9db63bd80ce3c88eea2aa8b021d68e6a63598d22e497ca4138cea42e857e3fd8f4d636c0e290258d35889082591587729c98d9297c85e2975393638987662c98da2e0a76627489e227b98ce8ed98c14e3d3924e3a3910c4c35a0c458b71eaa5cd0d4c2729d8434f0d4834e2b58b7695858a727d8b11441cb8e629482744188253f7c26a72942b73f782b555dd66609b80ce62d83228c78bf60a989d22849576631a14620498e9631d57662d98c69a498d163ac0da8f19685639d8ea3ea8fa263951af2e18be945cc8be9a29ba9403c09623380ea46b8cfd3ecc17645c900d196c44a19643970e581320258fb145ad16a37543931148cbe2338c769898391967cd7e7ab605310e8cbe027a6296a8c21a6a85eaf8149eba7ab85167b2634732fa345126c07e126604f020a4dd56fc95207395bd809e59e8098536813659f144850a80b4a7b0998a79814e59e8148512824659f150851a8136597965a59e14a84fe813659f7ae84fa7ab65978129eb2144a059964cc46372657f8cb8a758ced142413a339922cb16922656f80fa02a10d9d8193ee4fa3035d0b0639d09956c896246a6e9952c91a25965432efa56d6fadc6e71986aa6fa651771d8f4a72664833c4a48193ed1528f0a4bd93dcec292964db3689c5d933c53279147a720987a65884fb70e08fb5932c0da5a1882207864c70d698b9924cb0e3bb633f099a33d91ec26e1bfa2bd918cb163bd527b0d8927990fcb1624348732ef887190ec3aa0e886d9001ccc2353800582be43a82b84521d1643b0eb846a1d164330d683458d1e3460ff63e71e4826e35d63af76d8e358dec9ee94963773299455434c472434634b4488d6212484ed8ccce9e930554309f95418bedeb206c9d816ddcb9625941538cc8151053c8ce05352f72f69b7547dc2e24be92f68bb42830a091f582fc51a82f62df0e883a6170519337e988d1f4c7d246462cb92f8aee2e1a2dd831cb022224927831a55a249a19d831e0e6849850283162bf0358aea8b29859888c01e19e5cf70489d851eec7ae1ee8679734c462112a0a5629c9f22cdc85e2cd4eab36a8ea9621c896279816662157b33869db546acc5a8bc8e8e19b98a5434c81633c870643491a957ec35e061a34957dc2861b855f31eaa4fd20cc7ae20c55af3609f7d49ec7c28dd527749d95f22a5909256b527749d95fa2a5812656b527749e92763e78f5a57d55e31f0a591574e44a) (ReplayFast.packedGroup 6 0x4c5a5f24c9484b009804601080363e79325042c10a51189e22138a26513a5f250f8b822ef837270d94266d4891a2129132454895e37988de35f8e6a905484b213a5f250f8a3e8f0a4be7258dce056989255094564be8f0a0b78849289ca2670d9425042c10a5074b5709f8f9e8dd4a272469446276884e6ed943e3e7a37609f810a4be965650748e33fe8826238909282092f9238c8262d68a262d5a47e27490924af88e23ed9261238c84e97c943e2e3826e24682de2a588e23bf8f0a373988e51548d724682de2f18b8e2358a964138ade4a74b574248b55377c9d65954b5751382de4af8f062e58a9644992612a5c26e8644a27209934e4249425209cb5a2138a964b391da2098b0e55c971a2d592de4aca5f291f8eca37792d2274826a425904e0a9922e059971e28992c55c7c2de2f1891a2358efe3c2a49a4b9571b2d68a964b391da20995723fe86a22c38bd20b78bc621392de634a5f23b092d24b990823c2904e4d3a6564b155732098b0e2f492ce2a58b5655c98d23b08fa24b955733e88efa4b94b573fe88274b391da2d58a962d6884e4b68826246957253b8d6a539a67a4a1810a51b89d65959bb653356572e58a3e2178ae6745965344c915225796473cf8a5955cd5723e892a955ccf0a24682de2f18b8e235904e8aea6aa4f292863b2a2d20428a8e33b946e39a828d209ca962d592da4b391da2d6949270d9286059882653b8fa26ec94e5209cb1e0b7878229188520968d6a4bd935653993ca1bc85e21d68825549cfa253b52cf2d58a9693192cd531e2c203f54bf3e894e5521cf0a3c194f54b3e0824b651db2d593222a58ffa4a94b574768faa4b3932a3e98b554b3d4863ea87820b78fa650d94c652f92cd531d8de09a827a32993da6e494f552fcec22139dea6ed94d5521cfaa2a591da4a982de1e0884e4b7943697c8fa64b492e6637933209e87ea4ac51db3ea8a964768b1a4b7945b09f8ca5476cfa62a5a4c64b94a972138a965168af23e98faa52194f64b3a5f26f1a526462903e92d91da48297ce39a93da3b290fa6ec9b11521d1562a5545b2a5a082516946329c94cd516ca968208a3e2ba945a53994622d6946e22582a22f1802600d94864f294ae4a1811627980da08e9bb228e54af0d79d09521cb1a53b82e209c86f63ae916240d82b25a1822a4a1835e5f4546334ba3ed516ca968208fa245594ed50dcb5a27889d26f198be51d539b8c1a6cd406ca2e62f4a972d68a964e68faa406932e4c88ec20a88bda2c39459406d39a3ea8b5a50d901a27498be51b89e627592864fedc36524501b4e68faa2d694362a594ee5889056406905240f904e0b78f060a887fa0108036518949270d81aa4a1838a05993fa7ef8a1e51b54633b08bda2f1891a23594ce2c0945b3be98d150dd622415901a414903e41382de3c18bc62c38ba690a82a6274945a24688d650d545b51893fa4d397d651654634d3926950de67a29c92754e6d39a588a31646082de1e0826e2d68a961fe884e50d946297c9c5652191ae4e5548735a94ed4e5c84e97c94864e5948d521c84e97c948670d94a7213a5f24e59275521cb5a010803606b89ea059832e04181aa9499fbe2879465518c2a22d6804200d94e62bc91ae5269c3606a9292059946146bc9da46b546353981ae27aa70e0cb838a52694762879fbd50dd39a5889056406905240f8b5a2c38ba690a82a627494364a493fa5f5947550dd39a00d80422c382a606a87822d68a961fe870a35a929e059a3fa1fd93da1bd9fdd4e6cb5a2a5932a2d5cd6a4cb4a973e98fa21e18f0a3dc870a2f18b5658882de4139052415903e4068a9653992aa3a7886e36da6565244a972c38ba690a82a62748fa22f1884e5f5934e4e693fa49a9292246a5f22358a954fec26e059a4c94e6cbc62139476516a5f224688d65194b570a887fa213802600d932a4c8a5f22c38fb6289a4024c59236045930a4c080da2178b56793534f2c3a31d4c3ca3262f52cf21394de97c94f54aac84e539a5f253352732f48ba60bb92a9377ceca3774b5b2d6943649c952652b52734e692ce2d69436213802600d8bd22e995725318fa252f91265f5a2fe2899b7297c927251881160d994864fe94a6036930e1e1a47a217934e7938f6e1fd55732e98bd24e692ce2d6943601180362c38ec27c995722fe82a609a93fa4c3829e49c9622414903e5f58f6e518934e1bf968555cc7d692998d1289ca26632539b4e68b5a50d95273e98faa5318d6a52f53c32f49b714e6cffa52b4ddf2f48b0e7c94b5b37794a6314804642494ae4e694be3a78bbe35aa50a53193fa2d693c219e869609492ce09c9526960930d549c79a0b793952d6d39a52f8e9e8e58b5a94293fa71a927235a94c642494ae37794a64819b7a8fe930e4b38b160b7879e09b98d6518539b42494ae3e7812653153976f198dd377c84e97c8b0252f8ea6706a3d637794ad4e4ceca2f782967c94ddf3e794c5376caee9084c173768c16377538f)) (q (ReplayFast.packedGroup 6 0x3394160da8fa64f843133cd927a0338e960c4432f2c589090c4cfaa4f8426b49a826a033956e494426b2d680ce49492620c489da213a5f249d9e5239aa721041dc36041826a0cb91b64a4432f70d832e3ea92610cbdc3604187b23e7929d0c4cfaa4a4426b041826a0cb84aa0c481061c9a0724cb47273e79bb24ca46b33e992f90cbc10681c81066ec98ea3544313041945a2158a467279aca354426b09a810670d8b5a2158a4601080360c49c9e6dc81aa4a984aa6d0431304189aa28992e509ac10626a8856291826a7278832354426b00d9c3601081aa2d6810600989aa476811609a83120599b4275b9b7203694763e7947d0c4d32e4c080da6a19b72212426b70d810626a8be212a838a4cb87fa46d8f9e2c4410770d80ce4948b5a0098c4a291804200d91da4fa8bba042936a13b826a4f883124ad811603681062f782e20d89d7a9679c1236d9d95041c0ce4948b5a010803606a92f2059810675b43132d680ce49489ea213804200d836a6ed837606a92f24ff9b42059832e2e09b7a7eda13a1ac93ad09ac10a4da8bba47693ea21385de1c9822a47d8baa4ad93fe2e0826a0c492f11c9cfca42e93fe2e087264ad826a4bc945a329cfa6505426b84e8fa609a8ca65054727460a3c28c5889627aa4ae1c982e24bc50bb21390b93f2c9ea2138faa9498fc91c9caee27a88c24bc918a465903e40796665f3872609aa07a4eb51f747693ea2ee889627a884e291822a2ea93fe94991828c5a3c21b3a4ae4bc82e26ec915670451db28798bd42ee5f2425cfaa5034fcb503a5f24ff4eff1f196b52eacbaa6e04edb4ca8faa4be4e9793d8d533548fa63ea94f5354d44e3e7945526acf262f6885629182ee938496709ba2bd240cdba38e48e32dd8315235e1d2869851e834483b0d8860e20e48271bd96851eecdba03f462728a9ae1095cffa4af410b2ee884e215a4a9033c82604289aa03387ba23586265138b8a23892be2d689ea8c491828c582564ed908245592f9095ceda095826a4be82de93948e34af8b5a27a934603592023be93b5235c12603347bb23880ce2098126511462735a80cf26a810a23888262d686261ee80ce23589022594b130609329259c70a2c492de2bc896629c932a5358b822a64b1327a870a1ef49673128c523cc909652649032d689aa1ee8826238810a3e78625235cb5a26a87ba20988e204286262358f9e51348d720980ce9af9425033cb5a26a87ba20988e2042862621388d63e7944e97c943e3a7a2c221b80ce35f814624048d72d689aa1ee89ea20988e204286261c287be2598eea33b8d2e2898b8627a8af28c4918a9048f9e51d88d68f849671c2882604289aa2d687ba27a87be2e188e21898ea62598f9e51d88d6535885e6d24a273e792dd259cb5a238810a26a882618987ba1c281ae27a87be213802621480362c58d2e242811218f883e0d88f0a93f877a2898849235d2de03694751efc84e0098c4a0108c3297c9c5e3a7a2c29308eea4e784ee0f98e266fe87bd1eecb5a20988e204289aa1898c520118c3251192da25992aa5399c5e3a788d64c8987a8b0a4c21ee9371235cf0a06b88d636d9491259c8e22598826511810a4b68b5a26a862629c9c5649e810a23892da26a8b5a4c882de1e7826e9aa90ba4f291fe51b98863dd8b29259cb92518462751592e653b89ea1c28c4a3148a72537a526460a3163a594863cc94f6189949e2ee8d524cb82de969462727aa52646191022e081ae24688d6259932e4ea92064f68b124d986265784e9729c94de06b8bbe7178e9e8e58efe36d949e235a5824cb49e34c3946526ac9aa3a589e2049929d278dc6a26ace9620992625159c3635a88e220994465098b862d6930e50789e204292be2f1944e3c191564be82de8c491828c589aa9098dce1de96b53a5c10a238882647694464af92622bc922e4be94ae4ed82723ae92fa5118b5a00980360d791f63a594262f1884e3e7944e97c8bbe50f8a3e4c3941e225955a3f2523746091ad48bc10a20991da4af88e24b19445476d1da71a927a48d51db47688e22d6922e4b392c64a190ba4fe8b962e392a942eceba09b879e0b78f0a2f18ade413905e4848f7e0ef8a7271590ba53352cf23892c64f2522f48b91da23892c64a1861a63852c709b879e0b783222d68af23e7a4268c5918246b93964a49c36526522f476826e1e782de238837e4a18f9e5299291476c10a48b861a71c92a64b191da4ac52c71e6810a23892da0b7827a3e7884e4b7943697c98de4b451db1eda571425cbba3544b571f191bd29fc0fe6f2996d1e5cf9e4cb410b9ae8a7e04288e22098b5a009803651192621e592fa47d835a2d58192513479751189ea21382de09e87966379bb650f4a7f0428b1e23888261c28b5a291885201080369ae944649893b60a192f66de93928dd9ce64be81aa3c29b4228981825094a272e1891a27a8bc60b781668cea70e29f9135042c8e22098b5a7118109237c84e00980460108036) (ReplayFast.packedGroup 5 0x3f7824d0bdc26a05a82d71f69c7d05bc0ce4fc816e93d949d05bc0ce4fc82f63e9a5f6509416b09a8106033836a05a92f29b2932e55b86b105acb5a033810609a930e6ee836a0cc8bc612a85c69b285d205a941e50994564ed88962bb827a1e88eba46b91828c591622cba32105ac10609a930e6ee80ce2d68bc62108fa6527922651f93da2e188962bb827a1e28bea460918a8c590c68f0903e474a32205b816a2cb82d618891623ad87ae4b9a7661bd97ce0ae80563ee801241f90c25fe865e1ae47af51f8aee5278b862fa91828f0884e0dc9bb66c4a55a0329b49174e6ca4c385d22bc826e1eb87b23e9949e51f91ae22591828c5a3c2474815a9a347b309b8fa6527947e4d98b8603886fe78847af09b8af20a8802630c803650794262258b8646b9182462a3168f0a41218891d2056a68e5ef934604783e6038a3e2788879711c846676845d317492be1c9c2861f39159174e6ca3e98d526e492e5171d3e23298ec277a909512ac1264c384aa62d93e912acbc62258aee62d93f250591ae460a31671192b609ba5ce1de87b690993ae2cb8eba45843334c383329b2956e12a947e3e9941d12ae2ca1748fa6509436b4c380ce2d68dce0cc836a03385d23e998b6509436b4c39bba2d698b629c8dce4c3836a12aa3c246091ae9498aee27844ab373930e92f8dfe3e9947d0dad41e50fa4be463a5250ccd3f24fa83132bba4be8f0923509ac1060338b5a010803609a831206a836a12a85c60cc93f250392f22e18f9e1c943333738b5a1e587b23b0a49e1de83323b645c7171940e9b2879755b8d51171c4aa3e785c64bca6ca4cb472727a93f25058ec24b89182592917e4ad93ea34b9bdd171c9ea17194163b081264b893e24608fc9171e0721c98d521748c4a30c85c613c8d820518dca7a447271ea8d51174d3f281c949d171c61e04985c650584da4ea44ab05992f24caa0721e5436b00d804206a826a2f880ce2d6884e214836a28e8b1634b890a03284aa05985d112ac4aa174e50a4bc44ab213a5f294289ea4fc93fe949918246597364078dce93a81e205185d224093690dac84e97c89ea62f836a0599ffa6da9b724fc93fe21793e90dacf36213930a4bc88de4c0885e7479b710c4c10612a836a0c48726526836a6b283121c992de1eb826a2e187d24f498a620e935d1c9c7ae61e44ab041836a2f79b720418d5293d836b0c480ce5038b1a0c480ce5038b5a09a89ea0da84aa1ef93e112ac0ce329436b))))) (q (q (ReplayFast.packedGroup 4 0x3682550b5c24e0418b0e2d6884e44f822a3fe82a64af92624069576507426b4248105093c0ce093826a0b58efa50542d709a81060938b5a2f49b7a213802600d87d64b9934e4068f6e527947e4d9811e27586fe03884c64a78a3647b9b12797426b041824e0338b5a3e8826a2f49b7a2c382a6406934e4f092924b7949a4e9947509acb0e8fe940d093c1060338b5a09393ae09a816e4f6426b4d393be40693ba449924a225a3e63fe92b1093c10605a80ce2d6827a1e2824e09a82d6503a47e4d3901a28d93f24faa69249442d73e8941509acb0e2f48ec23fe98d1093e0720418b5a093826a3fe810509acb0e4f092de09a82a64a4426b1bd84c64069475093c1062c38b5a3e88ffa4b9824e0a9929d093c6f6131901a51f416f3c99271041c106033940605b94ee1f78106033940605b8ce653b416f041816e51180ce55b940505bc106033940652f86ce6dc416b05a810682080ce5018bde6dc94e693d952505ae082041927a5114107041826a05a816e09382d60338b5a50582f64f887ca0db818e0d342f70bd930e4fa42f7276a2ca3739892425424f2d6810609a816a05b80ce0bd8bc62138fa63e793e2503930e191836e97c93ea4ff8aee0c48f76) (ReplayFast.packedGroup 2 0x82c42d710b843a491426b2af8b79095c9de952424f3538716132416f2b3a43d05ac9e6230410742f868a29b40cf041909205a80ce09392f2041816e4cb92fa2f49b723e89329093c1062e981062c382a609a81062c38bf627482d62d6824e498816650f81064d3901a509941e2b989ae)) (q (ReplayFast.packedGroup 1 0x843845282842f795b83120bda0210c4c44210f93a10bdc45681042d70bd82d62a1843e113a0ed0bdc2f65ca8456119a15d0bde0a28278472) (ReplayFast.packedGroup 0 0x313))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,5378642594998538279),(2,14315832778760),(4,7172055114212445188),(24,26757124263),(27,114340),(46,4439367835568381575),(47,2273100658525699920039),(48,16795505303560),(51,105667),(52,5047133658358754309),(59,4582211976780084248),(63,88108),(64,24262142864398),(65,15147331848357),(66,53839533),(72,13766483845257),(73,130753),(82,4829407945452687876),(83,970258182476773200905),(84,11440149518095364),(90,1588051654918547473),(91,17004903895688),(96,4582881094558301713),(97,41755271),(98,6836920374337156),(100,66404506),(102,6836922119429764),(103,1792762621682012202116),(118,12674015933009960),(119,4902735617156455436),(121,4902630614198654984),(126,114353),(137,93843),(141,18973426985476),(142,27952979976),(144,6836921314907270),(146,57750549),(147,10492578945062955),(149,5985184684474391057),(150,66933401),(152,14663329333382),(154,8811378326975639),(160,4439367835569164935),(162,6836922120737924),(163,2093335735418264137),(164,25550480557),(166,6838365632402564),(169,59093137),(173,785376304128700459016),(178,16662251275426),(181,15966584522793),(182,21523315869736),(185,29175148198),(188,23932512403),(189,6203878974492713),(190,6838640511356036),(191,27295751915560),(194,82068),(195,8389372021939914),(196,4185192337487710217),(199,28642218644),(201,41759374),(202,19662099985430),(203,15969948371080),(205,13479879285156878),(209,21516594318),(210,49888921),(212,9857678891561489),(213,13078081645710),(227,20075359784997),(228,7504533933577),(229,7009926146103710212),(230,21035958691349),(236,64598121),(237,20493313791498),(238,16448426692230),(239,3848347807923899764250),(240,2003119425784651268),(241,2272956331818542517910),(246,15973700686502),(249,15691170269828),(253,20210784423430),(254,8388202041261710),(255,20217226874374),(256,10351222039006726),(257,20217230544390),(265,15829951401606),(288,978832084474884268047),(292,4511425704497862283),(294,15691842407049),(301,31182898824),(305,2784589441151505),(307,20492642702858),(308,10492234943190538),(309,64612565),(313,3501384561233044614),(315,16105367230090),(377,33074268821),(385,1201790395155363347905690),(393,27566103185),(396,50682513),(404,21035958691346),(405,21043475934259),(406,13690644608066569),(409,1144918902398055750640772),(413,17212682106551),(414,16655125669522),(425,126165),(431,3908838338076685),(433,5588936221332884502),(434,5590769657777507350),(438,25549431974),(439,2346454227525201854481),(443,20217629527567),(452,4546889616250412096),(455,3810949247288091113011),(456,130773),(457,49114777),(458,2346562741221358864920),(460,2309849960702910756523),(464,25550480554),(465,2143575159334322085929),(474,5279627789579062276),(476,26678876468268),(485,3176313734648058376),(489,600638190227451559449),(494,66443820),(500,49114783),(504,34274629279),(512,25547587649),(521,5046604515971968017),(537,11406618723912196),(538,11406619797654020),(539,66447596),(540,66443412),(541,4367803924678793890),(542,66443451),(543,15696548434117),(544,14595962014340),(545,15695473642116),(546,15696547383940),(547,15696548432516),(552,276136600307456582733022214),(556,2198916836179791387780),(558,15833181032070),(565,3753199043803634218),(566,31721605165),(568,65910944),(577,15970888681608),(580,153383),(585,8315629300906029),(586,54368941),(589,16386830994574),(590,34289608379),(591,14183645927050),(600,5984022775561750540),(601,785105595571998831121),(602,2093475991198667276),(604,4511953607518947994),(608,3826100923738925065),(610,31730014916),(613,31721609861),(617,5638853448966669),(619,813190783305485917192),(620,3418735867608593),(621,25543392910),(622,16248989376655),(623,16383207118022),(624,14321487285390),(625,16383207117966),(626,16383207115918),(627,16383071587470),(639,31998188233),(641,4546394286262091800),(643,59095248),(648,1876493624525753364),(662,11970670340647492),(663,850138490570293909512),(664,11970670340647444),(665,32935873173),(666,34276474018),(668,213),(669,16796599290004),(670,32805066917),(671,31720559780),(674,7048372756222596),(675,64612505),(677,1126911498020117295633),(678,1173118888356141088273),(679,32005775529),(688,188265),(689,50684057),(690,2069644981265318058560),(695,19670831480345),(702,32808217236),(703,8671741968485545),(705,64072345),(712,16937801068745),(713,4582918421183233567),(714,2649236575264828042257),(716,59093200),(717,1071787896534285455880),(718,31998188174),(719,66976463),(725,66945709),(735,31320526473),(742,59091604),(749,34011454148),(761,28508788937),(765,30256771280),(766,59093151),(767,66962127),(768,11757019470249489),(771,23376050819604),(772,15691170269833),(773,49156775502),(776,276136600307031751799606276),(796,64602793),(798,34016178336),(803,17553716509858),(804,16040144767620),(819,4566243507313935522),(830,8174891275718697),(831,48345944104),(832,213845),(834,8530729728574626),(839,57750661),(840,8989294794986146),(841,17419240834210),(842,64080553),(849,8918513877615778),(852,17488621174881),(857,8425243860378778),(858,130813),(861,1425851497592925201),(867,4337527182861),(872,4566173758381447842),(880,25543124622),(886,11547633910583816),(887,1154455513346898949663),(889,23380216818244),(897,8989225404431522),(911,19662099984910),(915,28506688165),(919,114368),(921,17212950832818),(925,17280321822925),(926,27432946341),(927,15240887951174664),(928,199475),(938,129765),(939,129749),(949,8988400770710690),(954,125160),(958,130743),(959,66968769),(963,1750392832942435871),(979,8388060434480272),(982,66421922),(983,17556008436898),(987,59076265),(991,13449173917031486),(994,34291182830),(995,4602061611485199522),(996,34291178686),(997,34290130110),(998,17557085577895),(1004,12918026827207686),(1005,66437777),(1006,7081983121665035268),(1007,203625),(1008,7154040715702963204),(1009,969608712437626052612),(1011,185137),(1012,34291965118),(1013,207637),(1014,208749),(1016,1876493624525727752),(1017,203529),(1018,207625),(1019,15695473642133),(1020,201485),(1021,2996169743513440806),(1022,115353),(1023,207629),(1025,199439),(1026,207631),(1027,1893942316100227588),(1031,221969),(1033,201493),(1034,8530935482505890),(1035,20217230544935),(1039,215833),(1041,129713),(1042,181023),(1046,566865534806481813436712090),(1047,221983),(1049,201509),(1050,23380216818196),(1054,31869739209),(1056,38401764895),(1058,188199),(1059,217897),(1060,115393),(1062,153353),(1064,2002451198124236294),(1065,17273598334602),(1069,10383794400940048),(1072,204595),(1073,211767),(1074,3754221039612924550),(1075,115360),(1076,1895107529598591512),(1078,7050432593597062),(1079,2199384611858842474150),(1080,213819),(1081,2069717323639313965632),(1082,14647842317),(1084,204605),(1086,64612553),(1087,50687664),(1088,213837),(1089,2093335253306581512),(1090,27971127435),(1091,31317904009),(1092,208709),(1093,7588219999861902358),(1096,27295045803),(1097,115345),(1099,31184736931),(1101,7516303143849202714),(1102,217933),(1105,8949636802314815),(1106,217935),(1109,130719),(1112,7444104811786046486),(1113,1839195711235432463),(1114,26746802457678),(1115,208745),(1116,1121159965490272785437244),(1117,208769),(1118,997784500822728020500),(1119,24202299085329),(1124,66974927),(1126,54365329),(1129,66450637),(1130,8248979201029794),(1131,24202298039885),(1132,4406249018893),(1134,4902736169602916878),(1135,50691245),(1136,7753915220167812),(1137,31730012848),(1138,34276459673),(1141,1016519721563463126084),(1143,199467),(1144,211839),(1145,126153),(1146,26671762928684),(1148,7223873141223953),(1150,11757088458445326),(1151,103095),(1154,6677218756628),(1155,98999),(1159,15971963998916),(1168,66447031),(1181,28491950096),(1182,98975),(1194,15419367800916),(1195,118488),(1210,7048441475699334),(1211,2996169743511343652),(1225,2327141174671534258206),(1228,66976446),(1229,24202298038801),(1235,115405),(1243,118983),(1244,16798200715432),(1245,7226149638837894),(1246,9293627406424585),(1247,66431650),(1248,5638851964182024),(1249,16384951946382),(1250,25950246543),(1251,1876317633397928465),(1254,7659221030466258952),(1257,1172794100384710537745),(1328,78481),(1329,129580),(1332,25543126158),(1343,30255718603),(1349,4295746193206367394),(1361,1749476389053805076),(1370,28507736741),(1371,99003),(1374,4582214040905596432),(1387,8312112098073100),(1391,1885175847345810840073),(1392,34008024217),(1396,8989432770814626),(1400,50684063),(1404,50689705),(1405,16930540709017),(1406,17412108402321),(1411,64084657),(1416,19662509981209),(1425,6129301042529086020),(1426,24202295128593),(1427,20574709896),(1428,1946769572873640204342340),(1429,1154455548531271038495),(1430,54368910),(1431,50684049),(1432,52791432),(1433,9856644067895313),(1441,9856648229432337),(1442,8954174712627784),(1453,66968766),(1470,1749582148462719508),(1471,4757210232670917124),(1477,26749511816),(1485,14538715573272081),(1498,4583551736135057438),(1516,17554794185890),(1517,3826420063579496617),(1518,66450645),(1520,64078549),(1521,16796599294612),(1522,16867739141282),(1525,59095241),(1532,1848031001423823249929),(1533,2236333553466789681826),(1546,130810),(1558,19662107328025),(1562,25543392918),(1563,32805062804),(1564,17274131786894),(1565,2264093812076487205026),(1566,66421438),(1567,1192235793889485412980881),(1568,64606421),(1570,16383071587487),(1571,66974958),(1572,66976494),(1573,66965720),(1574,34290130107),(1575,16247379040923),(1576,22621751128144),(1577,1750638916444369425),(1578,3500820990655270020),(1579,14111153134728),(1582,4458192573890650274),(1585,56716969),(1590,9856648233628182),(1591,1750392832935080982),(1593,8390129952855210),(1602,10280716258265604),(1624,20080190573060),(1626,3537025986808805417),(1638,11565311006345),(1660,8954176323240532),(1663,6203455488139791),(1672,13766481745545),(1693,2069753352429886537745),(1696,7858231926880297),(1698,15348108646925),(1701,29976774701),(1704,21043878585877),(1706,3356741605425482884),(1707,66972859),(1709,8988677133927586),(1710,66450668),(1711,20148926335016),(1715,5922471102452356),(1716,31721578089),(1718,8246431608559242),(1722,121573),(1724,8425033529643656),(1726,3500680253165605508),(1728,20218434833935),(1730,6836920775150724),(1731,2346201817042747686455),(1734,1903479960583683470351),(1736,20218434833929),(1738,4583551737482203152),(1740,4584539102151475240),(1741,12885122160547343),(1743,57780890),(1745,4583551734256009232),(1750,8954181571695802),(1752,4367839246761165986),(1753,64590505),(1755,8811378329097403),(1757,5985183859571448337),(1758,29847547545),(1761,66945695),(1763,34289602785),(1764,66416281),(1765,4295601049061874729),(1767,3772092912580758660),(1768,34280152771),(1770,3753896878680609340),(1772,66427587),(1773,55937177),(1778,31719971365),(1780,66447515),(1781,896327230841352891409),(1782,25948408968),(1783,64606361),(1784,15829951401609),(1786,7436158243466800),(1787,50687661),(1790,14316511207469),(1792,66443419),(1793,34011449019),(1795,31733160643),(1798,32808217284),(1800,64072388),(1802,66447520),(1807,53821594),(1815,129772),(1818,98961),(1825,16244123400248),(1826,5922058382938758),(1828,3465321331036290591),(1834,15350261967935),(1836,66418336),(1840,6768202503454263),(1841,15896651830404),(1843,3697732239499279),(1844,5851883828957705),(1847,2346092744527199895056),(1853,3608801691962470408),(1855,48054431),(1859,83604),(1860,12806293366930),(1861,7444350964144305695),(1870,16378902418055),(1872,12324454093973),(1881,27970078856),(1885,4439752590419635349),(1887,14311925762056),(1892,15146256009355),(1901,17555471565986),(1902,8174203805159465),(1906,54367433),(1911,8989294401258658),(1912,66974966),(1914,66976502),(1920,25550483114),(1926,4258729892171250748),(1928,1750639122732821512),(1930,34021161147),(1931,4402421487757457456),(1940,66447547),(1946,17551302691985),(1947,17005177570466),(1948,16040145817797),(1949,33065617046),(1950,4401715867710414860),(1963,31720030253),(2005,82053),(2020,15971964261060),(2040,34291969262),(2047,4566243645827679394),(2057,11704364718605),(2067,16313948932745),(2068,3701240690919951),(2076,130747),(2077,130761),(2079,5911824443227778568),(2080,115359),(2085,3811453721503374023194),(2091,2143575159334315774473),(2094,4257602202076471341),(2095,1626381703966952278029),(2097,15697218472580),(2108,59095247),(2129,2346453526043103352847),(2147,109243),(2157,8597104265027629),(2184,16655125669509),(2215,8177093504442433),(2218,10280714513697284),(2219,33078489205),(2220,14595962014368),(2221,20493313791503),(2222,19662508932634),(2224,129709),(2225,34021168860),(2227,3970641080187719812),(2228,60911257),(2229,31998186126),(2230,16036109831814),(2232,16936454948002),(2234,181077),(2235,13353362459780),(2236,8847113526539938),(2237,22860613667),(2238,6203462870114831),(2239,59095200),(2240,125159),(2241,217929),(2242,14501465305652232),(2243,30256767177),(2244,24202299088921),(2245,211743),(2246,10103418794548232),(2249,203557),(2250,5588936221332890646),(2251,26486067365),(2252,129705),(2253,64073911),(2255,64073941),(2256,2069391371005626440216),(2257,7228977335814),(2258,2310120247737564354731),(2259,8671741968485559),(2260,20280848439336),(2261,203559),(2262,199463),(2263,34021172956),(2264,24603604110),(2265,8989020060222626),(2266,4458087161577702562),(2267,7444104398663094806),(2268,6128983214411520585),(2270,24202297252425),(2271,29712021170),(2272,1921456566119264700936),(2273,8178677569393288),(2274,151333),(2275,25550483092),(2276,34013807778),(2277,66450676),(2278,10351428197436934),(2279,33081627305),(2280,3175323067016826405),(2281,64081624),(2282,11757088459230222),(2283,8988401848124578),(2284,125079),(2286,8954177934688320),(2287,66435259),(2288,211791),(2290,11979542804607061),(2291,66447599),(2292,4367839247170372770),(2294,64054435),(2295,66431636),(2297,1172794100178552107537),(2299,129768),(2300,60928183),(2301,66448600),(2302,66433207),(2303,66974879),(2304,66437833),(2305,8918308121838754),(2307,2337736673185939686562),(2308,215881),(2310,8918925657080994),(2311,14818675486108680),(2314,115408),(2317,34282243234),(2318,49901219),(2319,15970888682632),(2320,13081841052814),(2321,115401),(2322,8989434124272802),(2323,55918746),(2324,34291942562),(2325,7367300252774537),(2327,33081635017),(2328,64606409),(2330,64574105),(2331,3026854291336740506632),(2332,31595798214),(2333,128660),(2334,785159744526801973777),(2335,66437840),(2338,31191304328),(2340,64612577),(2341,171807),(2344,2346454017659806170639),(2348,7047339143139972),(2350,17280321821380),(2351,22967089928777),(2352,125097),(2355,4256187252598905352),(2356,8671741968487078),(2357,1071499419523797518348),(2358,8918307172866722),(2359,16313948932740),(2361,10068163423644689),(2363,17211460253338),(2365,66942623),(2366,3876132708717076),(2367,50691241),(2368,4367909821669803170),(2370,129723),(2371,47394352671),(2372,4602343361617167522),(2373,8599510254410288),(2374,3753896878814827068),(2375,15971963998856),(2376,34279889606),(2379,66972862),(2380,130750),(2381,6203463698489870),(2382,31726066345),(2383,4273499685822697996),(2384,66976429),(2385,27971654801),(2387,1750638641696484369),(2388,23666968621),(2389,17281533982925),(2391,34003311268),(2393,8811377389573274),(2394,34291964124),(2397,15969947823752),(2398,185125),(2399,4403127721062910612),(2400,57770655),(2401,57767584),(2402,57767572),(2403,34288008375),(2404,8883192468707500),(2405,23666966573),(2406,66439877),(2407,22859012653),(2408,5992634740136460),(2410,16243342474285),(2411,6203733590430247),(2414,16800081865892),(2415,5921439236297348),(2416,7048439730082438),(2417,15966583967789),(2418,4401716971380695085),(2420,50682528),(2421,31326309001),(2423,53818516),(2425,33079806680),(2426,31328406153),(2427,31058927306),(2428,66431684),(2430,5660923447027979295),(2431,50672276),(2432,23667758249),(2433,4583551327031819807),(2434,10280714513697293),(2435,14934711012484),(2436,20072003291661),(2437,82073),(2438,46226083),(2439,4583551325144642600),(2440,7258857692533897),(2443,2069753493177038569512),(2444,4584539098923946000),(2445,16311525660298),(2446,17414535352517),(2447,7473132551364777),(2450,2051487103507484191878),(2451,5047132831447527958),(2452,57775764),(2453,7516303142908893722),(2454,7894515137981072),(2455,5174431337616544794),(2456,34291178679),(2457,59078289),(2458,34291178707),(2459,3826102565609973824),(2461,7331833062660668),(2462,2254584679219609105),(2463,5984022706571452940),(2464,27971654798),(2465,66418324),(2466,16315023724741),(2469,16248987803793),(2470,1182827972285276602594978),(2473,49114797),(2474,10071468409634321),(2475,2328115997146575047184),(2476,8878989144768023),(2477,57775776),(2478,98969),(2479,129741),(2480,2356472141179077097122),(2481,15829951401615),(2482,66968763),(2483,5911824375046506504),(2484,27560069265),(2485,49903267),(2488,20218437193225),(2491,19662508932622),(2492,13149087811727),(2493,65631907),(2494,16315023723140),(2496,54368969),(2505,2032896069147661767302),(2507,2272451012005798155396),(2509,31729223835),(2511,32005804201),(2512,16247378249876),(2513,3717731401039385152),(2514,1903624281370101055505),(2515,1903624284602066309184),(2517,14110350187659),(2518,14536653850295825),(2521,1750639125022396953),(2523,32805067412),(2524,53835412),(2526,14537822081400337),(2527,66447508)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31315,get4 s31315 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31315 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14785227e1513f972a21d235e12e83d852a7bd44f7235913e14184f544fd13e84751ef36a8db697c9e6e02290fa9374c673198cc9476d4024f989ee4fb51d32aa8aae33a500f7a69d520aa9f3d017c05e4035087215908546dcb4a2d48141465e20a7d185128684fcf3f385f5463ddf6877a6e2853517b7569f829b89f0545bc48a335a6c5456d0ba16f513f23584fa83a44f787484f688350f3214885626f80cd149c52603f450314080fd42fd0be43c9f3e14b9f6943cc54214aa20142fe1f67d78532890479b981973e5d3879a5ea49132e38911421c85242180cd42ece0203382c942dcbc699550973a7a30129be1b629b9f8613fa1e129bc52a13e9f35289cb6e97ba419140ca26140909613f8a6d425c502876852a7cb450314b85321409f19421ca162704d272c792ae3518d262a34fcb79b8eed149c5263f246eb3b2a3b21ba4fcb3f2908614fa0bd421ded61439f0d41fceca1ba507727d984541cd1e6048506f3418d45419cabe2ae86e1418c85e27b920940bc4da03f501b3b0a461402c0da5c14fff58c885e58d4fef198841a1b6466f19b8e653facfaa5f748872218a750cdc9be2708dce05683363df4fdf4798d2e05b4103592826e0404fcb149a0b93e6cb163b0a45d1f9c2961f9819d3e3cd46906a395359caba3599e6d2bedc1a3fb8af93e1cb1e8fd4f2331d806a2194edb5739a16059977d3b4cca2154849a25d8552393a32e127890d3adcc6e11aa2a93a5c50a1449bcd361cf1e3c89ab63e34b2b2caa4e533dcc922644beb2fa9dd1339c01e046463b18e80fd2b0cc623508cf22b08dd1332c09e8d14ca732a9ddd2facbea85e4c8f3ea973d321c7821e298f9320c556306e55203f4927156892603f4c0778384528844beb11aa0a52f4dc060334bab1fa8c8d278cb1e8cd49ab26a89e274b4b5b15380fd2bbcd422568d85291c3a62928a462bb4b2f3d29d3d2c6cb622908b4655a8e4e23a898d2c4c4e203f4aef358a3d11bbc4461bb49ab25489a92a4c43e1aa8cc240b48832d9a6691ffc3e203f43df0f780fd1efcf4a6a9476b0b09bad1d9d11240081551c3caba2a886af1a28ef1186c3ca03f45e79b8844242d40030009bbe100caba2a885e603a43f710f86aa5f743c307aa5bd000c00270c4203020a6f903acb6a2d18319039ccca2928a46322a501000c0027099c3a14783ae15580fd000c0026f98b6a2d98b622ad8aba2af85863e6858215f9c5a2739b4e71083561d380e618682020f080ea5d543c33dea4a1080c0e618686022da8b660009be615f8abe16083567109b4e2ad8b6216189ce2ae8f9a70e83c21e7820285143c303986022af80026f985822da857e0d58aba2d98f9a70e80ea5cc820314d9ae503ac0026f98586716857e3de9c41039dc3a0009be615f9c421ff8b6a2d9874e2af85820d59b4e2ad8b6216189ce7168aba3e69b1a0398f7a5dc40e72c9879e6e689a20599c4e08095b9026c09606f80e901dc8221c140030008432290840241c8fea01d8c863208c6e7129c62714a5ea6b99a92019809a1c380ea03988be0aa8a666df4077000807616284020fd86aa70b8a4a1a88a4e19e9c3a1c2906e43c83c101dc4020fd86aa70b8a4a1a88a4e19e9c3a1c2906e43c80760f0dc26205851e1d9407710c84021ab9c4a01d9b4e0f09c5a16380010fdc402418a35a000843240b83f6330809e71685ba6d346af41d916e41c8fea3ff800210c83ae2909ae6019876a70e85361ab9a92026870e03a88be220894205546af290a5ea7148cbe1ef86ae22f8cf51abcb622908b461ab47bf29088ee220897615980fd1c3c1b21c3476b0008432020808a6a49b7e02682aa1da87be1c3c1ca6d3858a70946af8b38881100c432100400310c800241f9066100dae6984853670e400371086ae10c8a421c38e8241880028e684027148c0664280760169c4a97a9a91000c4322908002026990a6589a923219c5297a9c491c3dc3a71086ae2ae8abe0fa86ea10c8b6a2d98a4a293874e19e9c2e40b870e30686551dac43601682aa1da99092a2c4363309b022a1d08a3754177421900a05d4a6f13e9f7d289ca2629b9f0e1459f4129bc542146a19d289df4e86b85128854527149852214c84fe83645271499eee13d9f2d149c5021499ed1278c95a74649ab2559d2524fca4295949132b9a371240cace3e189bd237c8ca56f48c327c9e5d212cfa2690483b7d9883a7da484366f885e67b483b2539f6120cc66a1b944cf35384cd1cdcd4e04b84cf6c8891213347331cd87311f7df8284a853e8a547d73b4a3691f2de7a7d143bf2a483bd1efc0525bf424f13e824d095cb96095428f2e3828d05acaf605a47b32e198a500fc04200f47af0df9f551e8c07e2a246cf04f893d1aedba203346b33c9a6c107bc1ee9bc46772d3a555197c35e08440d32ba80d1191d7b698f45d32e3917900fc03e4dd45c71e49c91132c35e0c244ab28791c50dbcf2a19d436b236856a03f434f2ee8bb2223433304b8151) (ReplayFast.packedGroup 6 0x7ae84422088bf22fb980a6039526041885e3fe9635621dd5a7919dd27899e3a10f8822256980d61cdd5a791895a78e583b75681d200257fb2089c85318c1ca7e09f7e3189f055f4d7d275681b675c450315885015fde4ce75657d306f81ca7a257cf0729e495f1c86e1a288715efc1a60e253c320493c15eecd4679b97b73bd8aaa33a578304681222c782815ccc412777447711d844285e40b302c81a95c9d7265cbddd25cac43e7895727110846e85857230d08389412d04a59253a317a93a2036963b3e7983517ad63a3e79641001ddf67929dd217a90b242aa35647780055c7e3529b84cc775c84767fb441b1068cc55c6d71a790846e88f571b11d847278957072179e395bfcd82581445b1169daa11da121116c45e1169e414bbd2ee116842e77442430908111330ccba330a1790e3db028e2838d494c85249456f7253a2095b1c1d606f9fe92a1ccc22a19b215aac3a68bc90a5318cd4231856670aa823558ce41a6ae5613559954e3e89561422ccaa42e43ff02983fd375d7ba55a48eb23a8e79331c2260124c639b8908a37545ef06f85ed219e35a2a447673288552126415301a815221946ef01a853225687663c8417704a86ee02781750ffc1f2046414f318895a053414b04a8149028ccc602883fd50de6ca37b8de25f2893a40a9435564cd022444f9767399ea21799b91fcc7f237f8f9552ac9d652a53a303596311dfd3a2669877e653554b56480e2552560b542969a0379629402d00a58480de582500b035900958cc0da60b562f54680de5ae552f5de885e5e747871e1952d57dc2de9974f3335c8f3153cc0da2bda41240f94f1574e59e8244f6324b91226b68f6156fc52280b55777d7a0fe142a1bd4e5e0924e5a02d55cdf5e83f853e890555b30ba591550e12a7e0850a87749a72699eb9549d52655380e2568552703680d660254f381f9665537e1f6148a0fd536de0e88388ca8824c7b1828c79535de0e06c9fd552fccc20ff908a37454af256a085529c3ca12b514b0069149523d7c639e548b39aa53d452c9328b3505745290554e7c0da03796413cac0da0379625375ccc237548b343c88b13adc8524e7405b0168eb53c8c95a3c8466f3ca866d00fc02a00f51732509171434ccba434548743ca3ad51dcc6e8145467032a0ad518c78291e538f279938d4e0e5368be81be4e042cb8bc82ca9a6514b45291f90a1c2860b34ecf3b39de147ec91a47e539f30c8c524e7545b5748e2e1ae455f36c855d18ac62a03f5457214885649448879db888550dc5a6158541f3ea93ff3e996054e4d39258053fb3ea94f14fbc0ce28590f147ec9d647e43db44b90ba16c83d9157c3e215753db5f2a4c147bd3ee4f64baf03586fe0ae4a9f97c884e8f78e9a2eba2c647b8a9d4fccfaa63e53ef3e899f269b53eb27ba7654f6d9f269c49c327080cd4f5cdbe03f49af2b989d626b418b03381894f4cbc6825530f4c386914f0c82288c53bf3898e320da53bb79ba2e14ebcec63af90294eaceca92453a31e3878663d539f42e885662280cd4e5c53e7ae53933e895fd4ddd3763e88fa669253776938faa694462718980fd4dacd2e4874e8734b8b164874cdb34b8b1643e890e3918e8633698754d1cfa24d1532b4ca8fa23e999494d1cfa65bb532b6548faa65353235bd8faa5bc46f31bd86f259053173b295f54c3e3ca1a345ff17fa6014c2c896275a3c28ea4dc737197f5288c8962758a2146bd18646b4f973e58f922b598714c0c56203f455b4c0a06d149c55a1495303208a0594bdcfaa4b644b700c83a2008839e12d84ae1908115382ce0a0339ab54bcddde62341e303689e6078512b10ba11d39fce7e44a52e3300a4969aa52d3285a5454b3c9f208e52c755aa489444c41240a486b44488693d8cb6e2dc8749381cb4a2db8f610cdc2de3c2879e0cd4a272808bb69668a25361cd8638152b742097994accb6e26152a753794da0125273072a055471cdbe471526b3669b61494c9ce0334fef62e8ee9369cda6138c4e21584c7b36f8e39212c84a68f8c7a6918f9e690948e5228f5931ecc7a5e08fee04999c931ecc7a6e199c9212e0825e0884a42499c931ed2525e0926a49c8c7a691527349497823e9926b8209a3d494c84a68f8fee3e99a453fbc84a68f8c7b3ea9251212d48e5228b0e2129a463b0a42a5ec8ef5212c84a3fe96c62c38fee31ea47e900992a0e08a1268086f649d84c668c525335a9a413fbcfee3ed92753fbe0825e08fee1788f6e60e4fef1e4a47e274a4023db8a12680983a68c80de059a75a8c244e71f382263fba38e1399e013f7ca1e3f74fff3ff962d1b5c6d6494a1221509ee9494c53a14f9f791b5dfa685085368a346d310e9dcd0f1c6d21b583c5041ce7a041524b1b38b79491c43a8585237351886d489d2266cc522f3e997e9489d2266198fa661752273e88faa6184a075ac8a065aa520b67c99e9481c95620e52033e993d547dd44a5148f9e510513f4d88fa64d448d7235913e)) (q (ReplayFast.packedGroup 6 0x85c4d6785ea0a6119a1612b6c9ce0cb8a392a2d61221791ed22ac8aa22b8a39255e0724298f9103cce3215983a615d857215b860a18780fe03ca2968a19f7e7fca26e85f81ba04a89a20278f7a3ec8c1503cd0f225580f276d80b929fdf0614fa0a5159c56629f4a378a18957847853e7dd40f324989569759f827b79d5a7a29f0635080f1249e676255894e7dc40f32688a8902fc1562498e4a28b8a3603ca21288580be3fe836a3599f42140990a2b64d67055892639280be37a8df628480ce635492705580be386a429055c0be0558ede140415702f8dea37d892638080ce48d8dfe03c836a8859c7a055a21239296f67d0850263485aa2ee8a1e28a9fd63f2990a2c7a73635956f738080ce37a892637c41570daa2163868d2e055a20e3f296f5642cfca048a20a0539e0d63adb6628280ce79b414f04a81b205358e32568151635c9264f658d302e895a2fca209633d68a6894ccb7f58cca856415702e988a05558cb10d9e0d535d4d67d058c316985012b6c5aa7f542c70709fd50afc2c60af8ad9249c39e0e9892562ec39e4ee58b700a801a04758b33a284d560ec1d660e40f303c97c60da57fb5fe842e111a1215fee0a6117a179422c39e4224cab3258caa6e357f732595d332a8ee9359c39e3ba8d663bd54af31aa34503cc0be52b80f1546c38a57454af1408d6e37d836a2ee9c0e0558eea0e78bba70397c903cc0be37f80f14d2e08e8119cce7ee4cc73ea951903cc0be1408ede03c49bb548951e3e7951903cc5020da80be62d8e4a03ca69628b80ba26e8bf21678a2e16a85a65fd881258c934a6cc49bb28b988a35b839e4f681072c592ad03cc0be62d8e4a140836a39e80f204189ba06b912602e859e52b85a65fd8812584a27a7dc853233157f7898a26e2569f6d584cbee2179209331d7fa89d49bb62d850226e8ffa048859e16a97d2584847633197f67749cce79049bb62e8e4903cc36a39e80be62d8e4a1408dce26e912628580ba16780f152bc1f67ae94ae82447131c499e503cd88a06b89d20da839e12e9c8603280f207c81fe20882620c28bee482822a2178fe262c97fb7f99cce85c49bb0da98b6392850235b839e26e8a120338df337d93d926ec36a39e8e4a1408d6e02e8a3a26e8df20e7988a3ba8caa3168e8a5fe8bee482963221798bf7dc81b67f9541f58c941e4e458b7140836a3868d1a34ba42a041887e02e98b662f835e38085a616a9e1a08388124438bee48284da6ea8b272c9976162fc5aa08458b762d88121699e19359ccaa35958bb3808a3962dd6324828bee27ca51962cc85e93ea27a36099e10d1c28a0d1588b35494ee5398fa28ee572f72a9ced5b1c28a0d556336d195b54d2d63206d934958cdf7a1119f054d2dfee1119fcd3ffdaf220b41d707581ca7dd4edf169882d35cd6c678f81c675c49838299fc68488c6684b492f1cf8e6219e48eb10a86821c1870287c82aa1aa9e0e121a1591cac07e6b343c70a686e502fc36a3908e3a02f8a0203381573418d2e24b40bf0da815638e8d3234b810639088ea8828c96885839e87d80be5cb965e20f882e0dd81227839f4214097c62568596856844a4d295566109db64e840bf87d8e3a3418d2e34c8e428869c7671e91262848ffa2e98b0e8bf80ce048963276d9e0e26080be803830214086ce35c8b7902fdc7671e82aa2958ffe1caa21e1128f7a3b7a15a88183c602f572f3908e3a23aa20a885839e7d085025f1895a02e9db65ad937721585a249440bb4dd972d02cc13606a80b202e4fcb29c8e4d35ce2f235c9b5a3f258872ee886e21c8f66299a4b9055ce420558a020338a1e38e836a341892f32598862ee839e29c8e4e264a73624b831a79b8c5a5f2867e39958872ee8b6e91d899202182662225727623900391d8c631a28ee91fac7ea96343ff2aa8aae0dcccea944415738e836a0558e4223e84a20dc965e9ae81210dcc4a2390807e23e83fe51589d20328c9633b839e76d9c5e041837207f8a360c2822a156972e4828fe22fbd68a66e43730ff9456046812202b8ffa2c78a3a24d93b9055cbee597836a2fb8e4228c8e7a2748a364fb8d3206b8c960e78d0676d963204183720554aef3ea8fa669441577d790be789a2468909c8688d80520558c764008fda2bb437339e8cee1408822482972e0dc820616697266cc437320883722818c6208a988660699ba11b8fe1621d0625a2572f67499d63e799cd318cc620aa9871318e01e7a7895a80641072c08bb20414bf329c95692fbcd2e0da8e7a2fb8e422fc909228e4bf30da850234c8bee20b8c62325839e3908d0628485962fc923e76d963298c4bf35cb846e2fc4c6316897d12fbcd2e0da8e7a3188d32140988a3908a3a39e97d21668bee6214c6334c836a34b8c61629e4766234c63266850239e8c62622d88a7569e467899e3a208895a569588b62288224f085962fc4c635f4859a3189885622d54e569846e7214bf38589c8611095552fbce7a0729f067d79f72) (ReplayFast.packedGroup 6 0x185809e018876615483ae38aa32e38b89064118bee4898fb22319d7e233a28111dcc0611d57cf5f39f8160ec4fe77d57fb853843e86f518f7e09f1a8ad9e8911dc476774517b7a79f722959f8517dc5f642ca35645e84fe463563b58e9dd2858846e85657c75f484fe877a1ce5f1a1d55f4df827dc9f7a5f1ccc25f14a87856a19e8869e0e3538a855c6d83a7839f42073a20d5b1cca20e78d963e353a38d980f23e2490326f890222ba5114d9d9ba27599dd0dce3660dc4d238d98d21027c09e320535f0dd81154d5c0023a59b05027c6160274d436ba8dc9040e44a7f8409f0278c81001c5be1f1806236ea63213c87aa1f085c205687fa040935661793524eb8ac647993a20019e0d040c06236f8dba13c87fa3508e264d98f9e4d7935a5c3980204098414d9cdbe36e93664d897126019846040d3ae0b79bde04085e9350ce4634b8d42883823a85d971e8a24d4327e8d41596e1227de850a87555d3845a1ca1429f6d027c61e027545b8099eb94cccd2e2b181214bbd21e34b981a60389ee602523b3ea956144acbbe44a521f2ef913e44acd0641b9ffd41de20e44aa175155d7fa856a5ae884409f027855641d50a357492ee85650770278c1931bc9f660348a73519ffd027c09e162806238a8e2e182862203f814e3598db64cc8c6e48e9bfa36d90764d4983e4df89f2277982e61288a690f8b16080921d41dcfa641d4c6f606954e603982227da2663dea289305c31a0b88389027c60a03f809e7f49fc61429e89027c6220188e2e38a814e428923a305a1828a4809e84a4c1731b89a2305984a596a2d660f89f260b4c172688fa627e8c164738fbe8d58cfe6c0a17948ed23a5578faa3e995625169565428d81a55390a231be176847a282027c09e31ba345428c9f627a980e2ce9811053c06238a814d364e21a8679fd6428a20d269c9a68164ce3338a6c535cd71a884a1f611e9e0d116c45a8399e0e11aa211017de0e7f5a20a017a2110b1cd720b19e0d362cc9612283e600580860a1a2d9329d6c63294c0b3628c0a36454d75f494d5348cd223e257c731a8cf15cac0da76242c70b1a20d5bfcad66f756f746786aa8d6a3995b1d6c67dd81b27fa56c707381c27a2448306f8481301cc061118442790563b58e84425ca563b783844a87d562f56d80de66f55d34bb98ca839551b126910e57454bf2c08b163934e772d38e7548dcb52627435709f8355482cbda01fa0765e050eb34b8bed41ccf7a67e4ff76f790713c5c58615f96b5374e37e9614b0786fa242143a0fd055c1563fda161055c15610d9cd283f415776a843278940630188b06055856e1594b072c1806305580622ee860a185a32e264898a2dc8e3231883192c1c15618785660e980620558616188857a15c85762c18e3628798860538d675ad92252c1cbba7038e32263898a2dc89320c5831a0228d2e5b18c922998b060e24d4358e9831255c8c62554bef6338bed101c39e101414f359814e88f84328484ca778f9d5a06e9d7129fe2928ad9fed02fd8d2792406302f861e01847df2318a7d018c0be01885861f74a7f89d89572349e391f7c0be18580be182895602f87de01848c723188ca79047df8cb87de387857a37f80ba489920a329495702f874e01849277a29fce7fb8dd27f148e33748cbe6359d59237d90a8a347df21b8bbe3d98f12422874f15e8565053c14e359406301897c602f861601880be182874d1dfc77e8489daa11ea0fd1dfc77e1188466790477f88f846a789474f2ef8f663c5887a21b9c0203f819221c85661f784ee15d856e00a8042188857214f8a7e7228d420278f7a1d386d62fa94be302a3451d3c5660e9906d053c44e10ea0fd018c0be187806103ccb4e238406303c80be182861618880fe8cb895602e88de38d96f6018856e15d920a3ec987243aa17a85f9f060539fcd018c0fe02e96f68cb89264829872329858215fa5aa018951a58ba576534406302ea2d26ed8b1e01891ee2b6890a2178b6e2dc96125a2874e1df4ca743a8ca5482d5d212651ef47b9209249e27a7dc851a87348df38c910e34b892661ca2867df88de89e50eb3ec9872114a28e2569f79255c0be43a8622182857615c87f22558f9204e8b4e91da65a0c550eb02f860a03f8622623915691d82525464ca7853a17e7c190ea85c44073b0988e3ba936e33a8ca503cc0be03c8405090c0a601e8241374ccbe31b8cf295ea6092fad2362fa453f7fc9e8a14f9fc5350e11689b86b714f9f6d101c56615d857215b860a185861e18880fe1b58a7e32f992a10ea12684a9fc67b7a116350809e3de8dd2473a35610186a21ada0fa65880ba05196fd658c9563e4803a24b592b5ad80ba5bde6325bd95af05195ad29fca7e85f590b848850e875523748d843a1149da917ac5ea58f58cf5a298ce3e89a29635cc6e11a9abe01658d377da2b675c562f58b89ba038968a571562f03780d65a2962d5bdd85e6198fa660752378489e4210da1793ece27678e8452))) (q (q (ReplayFast.packedGroup 6 0x76d80b261f452301088822f685564288c8a389a3660848f8a3c79dde3428cd20af98b5128e07298d442f027a07251580fe018800602783420758d620e984ee76d855639180b23728a1e68894d6553923a55743430e981024dd8fd107bc57651583a615c8ed5075c006027814f15c96b502ce5c63178c9a23588663328522260409f0188006075809e02c814e3918a2a358854e3288dca17d806200181d602780b20538e4628a84ba358854e32881ee372414f07580b239180620018d62027854e32884a2053842e3728a1e0d084b910bc006018854e3288d620e9882e6b6804210b414f12881d600180620278ca235883a6172988a79b814d128c0b20018062027854e3288d620f9801a16f80b2075809e00180621538ca20f9807e11d801a98d8026397922636d8e9e78a8b4612840b318580b1053d7b64f640b30188006027854e3288d620f9801a021a636411a772372409f075814e12b814e018854a36f80fe0758e460809a9628080ce25e896e2878a2a1558db636b800635883a6489a63279b9bde048809e53590de0bb905a33a8aaa49e80b1053c61618780621528db6053438f813934a856a0e68869fd60e3a209152c54a07584ae19b48677c18c667a2466f15285ca19b8866075855618c9225219c06219b800613c85ca075854a15592261fea63221983a64e28ff651593ad219c5561f097ce20d81ca5c79f0520dddaa77488e279047c3155a15a83988e2884466f17280620018d62350454b018800635885ca1528d41053c14e48945f707f8281172c1d68fb44a301880060758dba6ca94d604da6367948d620e98daa79b8f1a3d58d4633a82ee22b924910bd7ba3ba41d700181d60188e2643c82431538c8a35883a634c8d0679b83e631697ca006866e98d41ef0f9801a021a68698d41eb2de8f5224b8691075cd320188e2607581ea38a824210b837e20d81ee084442f075806238a933207a42430188e2a07a81d6001824234d965e0188d6238a834320b9ada006802a4d7883d090c1ea0d08062389800638a81d60e990f2090837e1f04343018824238a81ea07580062eea5822b18d6266681226b689fe98885c9090c0fe0188e2a07a81d632280063588dca6a5820271a8e2643c8e2a35883a62ef82820dd999a1289ada9a1824217242830649cb204e84ed07ac1d6018800635883a63898d0638a90f229183426a0907617d828207a8dbe97580ba65a895210b41eb17d80623588c8a3728e2a38990f20e987c207a8d0638990f235883a63228c5a2198b023a2a33d219cd620e98c8a38990f279b8d063168e2a97a910a98d96aa172872e5f28e651f0c21270f80a6432428334b8bee3228e2643c9e6e34c81225e08b1e0a0807a1f08dbe02e89f227b939258c47c338990f23228dca181cbba9c945f70188d620e98c8a38990f244a442f7d09f0610b9edd128cdba35883a613ba34a00a801a3c48d0a04742036f39c761489b05075c20242880620018d3238990f20d084a236e81ce075a631128c00608090a20188e2643c834235884a2083813616fdada20b44a300180623898d3235883a61288db6073a631128ce2643c8c8a44a8dc90d0cd2e0188e2634c8c8a35883a64898db64df921e60392ee9a298169469809080ce2a01841d70df8215073c202073a20e0759e3d073c1ce0749e0d080df420759d59027cd626b681365354007128809e01880061d9834239185be0f2800602780620d084a21d98e4616fa4c21fe80fe1a28ea617d897608045f71a0842a18185f6856a21287da20a8038cbe31a82da23a45f713f97c6853a1de86f85f686e46077d09f827c19f5e5f49f5a17dc86646745bf1d9807e328839e0f9883e07f8ff64eb80360338a0a04644a30278062001876601f8342128883e1708ac60f040070d081260019c6a0d04007018809e0d09bda16f85f611da3ee98c80066f694d68fb8e4611d8ca203f83e68cb8016006882e1f081aa2668a022a18dca5f197ce34f919e330916917dc61e0d045bf018809e0d09bda38a8e265c685be58ea63116fce2a389971a43c87fa0e78db6365937e36e8c0641b956a49d80fe0219e2e45e85f613f97f90d0c09e632839e0d085be4fb9db610145bf6238b6e3b0888201f920a128825a101901a92c92510d0c09e632807e3ec88c60e7806262285c216f80a60d081f23918d3234b8d06443811e40a93ae3a38a8d0d0c0a6622807e0e798ce63483424eb91e691aa4b10d0c07e02998ce3ba988a0e780fe1a2868296597220d0a4768bba2d218158d301f8ca20e783e698393ae3bd58cf34c8d2e04658cb3ec88c602798ca11d84ba5c99225632cfb223180620278ca20e78d323898d0643c92f258e92253eccfb28fb4c073288dba8cc83e511dcc0611da159627cbbe305cc160c258933a79c29621e20a254a20d3ecd89223180620278ca234c8db63658dba38980fe44390f25c6963a48792ee17da20d231c0620278fb22315873021a77d3ecce2a38b90f210148c7) (ReplayFast.packedGroup 6 0x2f83a20188ffe20b85963918eea10a94d605280fe01789763a98645052d4d639184be6ba87fa10a84f23678dbe0f398ea93781d902fc062383945638a8d323228006335802a0e88d2e02f80aa0488b7e63389e201f8c8235885963168e5a4c540bf0188e2a38982c600183a2383945676d80be00a941e0188e0e5158c8a125800502fcd32001806238a90fe8b68016322852234c80060e88062383945676d802a1528e2a38990fe2df82c698ca2da02480be320859646f40bf01884f238a8e260b187fa383854e36485f242a90ae4778ff246380be014846e0529fd9152c06234c80063838cd651583a290192423228e2a36ea2da00585230f9850b142882d125c3a23659129083cd4638141ff36a8f8d00ac62200a406705d99cd00ac1fe515806600183a2018820e0408efa125802a361859632083e6005807e10998ae128cc3a372402b3098ca21098c8200a84a1125c1fe001806236c94560e8820e367a3663e29dde3358d861659726320445760e9d59083dc6a07f94560198062115820e3918a2a0db8c823588d4228a8a160db8c821b380fe6a582020188eea3d58f5211d436f00183a20188ca20f9807e35c922642582bf3658059083c45603f81fe515806600183a20188cd63228e26083821202a910e2df8c820809a9635887d60db8dca34b8b3a22e82be97086050dbcc8a3588c5a3228d621f58d26479906e62d836e98d445771a81fe515806600183a20188dba36f922602e93ae4798bee1159bde35c8ef61e8a04e2c08a8a125a209115c06236e9c6a07f945600183a24eb91e62fb8dbe02e80664898d9e36c8cd6389902a08398b29758a8a10ba236115a11a1e88b1e4ee449789d845e84641ff01980060188e164218e0e384820e02a859e6348c81019c61201940b302c9d5905dd36627b89da66c406701980fe1488006018817612184969548e463588a2a07f8d4201880fe9548d620a04177018852201980fe421842a06b820e62b8e2628c84be39e805e0188ca23588dca00183a21048059017c05e05d810e16a88223f38c6a33f8cf22338cba792410f1559f71019c522421842a06b80060e8806213c8db23678dbe1528486125810e8138e4607f883e15680664e88dbe36e80ba4eb988258440677dca11a89d8066882454b01885220018dbe13c842a06b820e3898a3212f8e7a153805e152882216ae2467d786be86f454b10a81ae320820e1228a3239e81db01785fa42c90aa3ef8fe6477918e02f854a1558c6a23381da4de9ff5155e27e1afa1cd152ca7e87540670198fc5148c0620018cde35590860e893d9142c59632044f76ba92f112ecaaa2b3a5e5016cd463ba40070018dfe01644b327789f667744776dba349101c8ce89c40b377d850a76a405b00180623858e0e01694a601880b20018e0e3ba8e8e42240b3018805a36e80063838e1615580b236c838f3ba8e8e42e40b34d693623e79351016c062001805a385882e16e80620018e12027838e32880b201f83e60e78d5637c438f018800638580fe954805a0188e163b740b301880063838e1612e80b105de1d613f9f7902cc06200180b232881763858e12383805a5c684760f987ae98c41770188006383a3ed02cc0620018e16383847603f8e1212c80b295481ce16a820e98c40b300180623838e1612c847603f805a3848d5636a8db671aa55297181ce0e9923e555937e79b9276336a63a5548956946405b05d815a01880063848e0e16e85aa38080ce1018dba36c8dbe02e838e03280a6016839e01f98d242e93ae02ca46a3bd91e63ba888e47b8ab22fba4b21a0834226b86e206387424518b25101c00638080ce37d817616a80623858d560e38c820e78ca2101438f0018e020338df60188e0e3858d5611d805a0e7838e0e78d468f3442f6219f410d0e2667db8952898417701880063848e0e3858d56027805a0e78ca20d08dba36f80ba79b90ba02c956a4798bee05d8a8a7f94343018805a328839e0018e120278d5637d8342101c07e4f683e50d0c3420018062383805a0e78d56384809e37d8e1611d838f4f692250d0c05a0188006384809e37d96c6018405b01880063838e1612b805905dd1ee2fb8a8a45ca20a7dca17289d98be05d41d73e7944902ccb023a28ee5027c85221589c1016c0060188e0e38585560168e0203380624898daa35583a637d8f8d016c0620018e0e38585564898dba03f8db636a8e1235584f63808df6033a62e2ef913e22940070278efe0018062016854e328809e35883a610b84a2515801a0f980b2101405b027800610b805a0758062001809e0e98d6251584ae02ccc8a348405b01880b236c809e001842e51583a6358a3663e29dde0758dbe0d09db63918a3213c85562498cb606b805a07f838d016c5561f0883617b916642ca0a685ea326016442f16896b50d0c06202c8dbe36c800602781d635883a6515a3663e29dde76d8e4622a837102cc062001809e0d081d635883a603f84a2010813610b8522)) (q (ReplayFast.packedGroup 6 0x1b2930d087c69e0878691219cea65f048374609649204cb862e088491e8d74658787a25c447eb94396491f7c26e277a75a35d90362a082b91f5cf9e56747c35a4975256699a21ec91f266047af2ba8a611e9cb8627d9bd51e8d78e1ec953d1e1e57e1a7478319f948e29d42cf5bf82cd138c4e215a474300b8ce51cadb923a78f863afa5ba3b1a3b21818696593867a443804693646e31ea91bd1afca0a1af46cf4718be5138c3e21388c591afd1e634b8fed1a9e37a8ba891119be4fa6b48a21191d26247246139d1a74d181c3aa8f645fb96e8ca24dc45f73e79919075c1d651441df2e38b35052c9de07740bf05280bd17cc9323d845c717191a516fcaba16f45ef32e8ac113dc75613d43bb27583b9175c4861ca45cb3158eb50f6c6160f645c76ec8a2516fcaa23bd4333146833116dced255a407711c8075066c1a6033819916acf2e93b459f954a63623644072178405156c9ee637455727b95a1153cf322de454b36f8a2a48d4523188850f28a8e423918d0649a450b3a88d2913dc78217586fe1e9433b3b0a4c234c9de23a898963618f820ce44bf57280e255844a3804a226295a22d125cae299b448f28f8b9244d445b27e89f666b44574ad99450d0ce720d043bb2178b8e0ee442f4c29131102ce6a10244271bea64d107c91a22589d64589132257440f1bf84070388405015c056599410f2b9810d102d15224441df059a75a4048146077428f33b8e6a0a344072bd8e7e9b343ff33b8e6a44143cf34083c79308e6a24443bb22591d50ecc91a37741e753c901603681e50dbcaf603689f291b4343226889e308433b5cc83fd0b1c3b24e341e305982be07841774518175078d01207842bf5cd8f7a9d640b32e480b1098de766be83c5083c0aa04741f78179ebe0729d8d073dd8649c9eb505dc1766c3991906bd5ba02fc0be54c41771719cc25ce414b1e48785043cb8e29740bf1e7958d02ccb9621240637529d6a1439d4d017d39e60d402b153a32d001c00600a8582001802a1668c82001802a02f805e02c85ae018810e0528efa338a52d052cca23048d9e01f80b60e8988a98393b9043c0be017807e001802a02da3ee983a3fa45b405f001802a16b859a07d80be16d8062320820e10787ea0528d663b2805e47f86a635c8bee3898e4e53681ce4f09631017c20e07d800600a80be16d87ea1668c82107814a3b285ae359806206591fe1a98d722fb8e2639394da4f0805e03f810e0388a062c78d89017c1f662280060e880623678dbe40a81f602e988a02f800600a85b635983a20188d7207f98b2389809e017817689c414b01881ae00183a20528061083c02a00185ae07d80be16d80b68b6820e35c8d65083c02a001859a32080be0188ca202da2da9b18c420e885ae36181f602f806236e836d07dc00602c8029076cb864fa414b490a405027c09e02e410f1159e0d02fc02a001859a043800600a859a320806200183a2104848a076802a16d8e4616b96b605280be07d89a6200963107dc00600a85ae16d96b601883a2104848a076988a3ba840a16681f61a0868a1d0972e083838a069833a0c68bba6ba8dca3578d5a28e893e4b1420f91a8ad659341f736793ae36f81fe91a97be28e41db0af81af0098c05052c00600a85ae93f40bf001802a16680be043c48632040bf001802a16b85b65ad80b206580ce06b859a10a80b60e880be05284be3918a2a28c81f602e8e7a200810e0989611043c10e882414b001802a8fb80bf102859a45b8c8102cc5ae20b405b30984a100ac05a00180b212380aa052806238b857e02f802a08381220448b1601e808223f8ad20c294d20e240b305280060168586515856e15f80be00a83a20188e2e185860a32980fe3c59b2a02ca32e24181da58c8bee1f7a29e1018009076cca23659e6e07640b3329965a6fe80b2574954211a88d23de9fc657389a28b595ed076cdaa0f98f86021989d052c61e016c0be001805a05281da083c0aa8b48b1e4ab8425076c06200183a200a80be016814a076945602a98d23208d6204881ff6ba9e6e47941db02a859e0eea2d21ca8c81052c1fe076805a02f8006535820e052845a3208596359414b02f805a07f802a052900260a414b5358149083d45600a80060e88062040814907fc05a04980be00a94d607f8d7298c41ff02fa3ed076c05a02f802a001806216c8e1237f82c620b814b35c9b29017c0ba55a842e2048341016c06200183a200a80be01781da515841213d8e460528eea6ba84861038c823588c5a79b805a2928e563a2a46a4798ef62fb91ee4368aa607f885e02e8dbe25b897a11d41ff88298be50741db121859e320414b1218509027ca8a2fb405f01880060e8802a02f8412027814a01794d607696b650741db535806200183a200a80be104809e052945601785963208ca24bc802a507414b391945636a8db63658a9e083a40e2aa8b169a28ad9027c05e001841200a83a20188e1237f809e0b1941e35581fd017c006) (ReplayFast.packedGroup 6 0x8c58ade2f493e10f6c11a04280ce4af84aa4b684ae4b78b3e0f644af042811a4af80ce4bd84ab2e9a0f10f6cfa64b9435b010859e38b83d9046c35a04680a221380262158c4a30c860e0f983da3728bba38b89850d6c0a200980460108c3200d835a1409aaa0f695f20f9435b04680a23128c321588dc9046d89201180a22f48c527178e9e046867a8cc85f9046ce9e9dfa3b28fb80a20098c323b2987a20a811a75d83e5042e6160d6837604243cb2078005046cbd2010859e03f410b0338bd66de8c52011810a2f4867a152410b04284aa43c410b0de8602042825291d884e6ed86122c780ce213802600d936a46483ca18b8e3204682cd0f2c0ce2c7884e4da802600d850215a83ca046964e2b580ce2c7884e4da89d22f59b7a6f78e1a51585a2136817612b8006027881a89246132c780ce213802600d936a3848e2638b94560b3811a17f859a529460321380ce21586022ee8a0226146033128c3237286020f6c0fe15983da236460330c8c4a37280ce00983e634c8e029cf42cf2c782cd158c0ce2808e0243c454b0948e9e1a544af51192fa4ed943e3c393e112ace02033448f51987468e09d7d019c61201944571159e821509fc9115c53a14d9e91109c42614e85367b244277a9854280e441b13e9e962959f21104c52a144a006295a1a10fcdeb27ae851e7a943ef1a087810f8e02696894590f6c57a15d9455017c05e55943d32bd8425028c63202843c71529c3d065cb4a9ad418b0658189028e2c202843bf31d98e10cde35e96e42938c68e3d03be43a106a72d028dbee028838697440a322a80a22d580ee65295865d0829264c91be974877a0dd967659291828c5985a1b898f90a4c7fa060a5d103bc0a22d580ee65393c65cf93ca5608f0218083d259c91be1b8877a63d82de616904e34083c664b8b962a5993a1af991e29c99462448f4200140ef3e780a22d587fa5d1958a9ae967a46fa5d21b8877a06098fe64d904a61640b308c822e3f040a302880b213c87fa001877643d91763eb40b322a80ee09c82a20288b5629c863646f877a1b882922f28eba3c083c602c83e20f683364c7931a5e697865c2974e28f8aea1be83520018f4240d903a43191e24588d021b186c23df891229683ee0fc864e1c7871a35283be21888a10cdc3e202c82720cd999661594ce532884a11586fa03587de4149a5640f86be5a19a190cdc33612343db18da4c234c83ca3a383da44b84ae38e85ae1048d9e51593d9123ca3e3c097fe60f82de22690822a580063d08916413984a7728d02244982d0cdcaea1be80d60d48966001903a501940265f8d021f78f4266289120cd43e302c8f0254d95d649d95964208a3e0b7889a41390b60018f422458d02579891277295c50f1d1be18d8dbe0428da698684aa94e899615a856216881220f88fca13785964eea7362aa8ab297780c66c242931b891be1de8a725ea960269c99a64208a3e2e48aea0a48f060b7889a41390526938a962458d0240f9a66772835268a83c661842932ba8b925ea82921e699a6220904e41490e2340903e0d498620f285fe4c384c2192a5f90a4cbba18082910cdc6be65c40ef22a80a22d5863646fa5d21de83765bc92d64b696162f28eba3c08a725b886e25a382de42080063d0904e4178d0212392122458f7e37380ee5b2891242d96ba1af96d503bca7218d8bba36f8c7a12a899633d40a322a86ce09c8af20cd80ee2f08b5613c87fa5eb953a3ae91be1de8a725e78a3e2e080061dd90ee43da3563f687a25e2964a1ec9182461970e431916234083ca02886c91e8ca725e78b8218d953a0a884f22508dbe30284aa94e87a65c346cf22a833603b961a0f4c37697443373e783350a4c7aa136889e0a4433722a8a722e280ee2d5932e5e8a6ba18d91be0018f463d083365e387a21a983d2479977d0cdc6369ae961e54f8dbe12aa53a1e9971103bcb561fe832218080ee0a88af21b38a721b883361eb883e06088121f08ade2a6a316460964a45f949a5259a361af9a051f0c60220f940a1f0940e60083ca142a4c234c84ae3a3911221d47af1eb91f220f43372bc827a2f0960655e959a49d8eba0b78f0a2b78a3e2e098de414889a44589d22458892267833657a47af66a87ea69446cf03b86022d587fa2e28a721b887ae0018f9e3d0882e20f877a06086ce8c491828c5a77a42087d666746cf27489f627e86ce68247d7504941666199921a986be65e47af2e2827a55e92763e787d628f8f060b7908222680063d098de41389d234087ae379822a25188a6577489f750a58903bc6020c88b561fe86e203b8a7222ba6ba20f889e5b981828c58ae25b391824cd40ef1b88b561fe8a72974a6ba03b90823e7a31654896ea46081822b893365b448af9ae951d1e9c27210a86fa1e980d6048a54e5dd8dbe78c48a7229a5dd22ac60257848a736f9235227d692586908259d489b2f395f661643d33af8d3244b93ae21d8e3a0f485b212b48835ea908265346cb)))) (q (q (q (ReplayFast.packedGroup 6 0x5824a8f2c18a8e830853a8714a8f1418516844473f1cf8f31230c7ce780465f7059c1e3d29bfd074cb662d88a8e2cb9cf9071c65e0719e7e0749fb1071c1c667f484366f99d221095b6607962e23044d303792cd068ca1238081a21344aa709782460124a9f76e85fa2a78462114847a8284a9f1189dba769844e76643f360289f2603430f0c383f214a95bd0c3c3f2816853680a41a33808a122e981a23478b720c341a306883a60338ba61af40cf091825e0334a9b862a13610d9e59194ca022d644d327289c62aa94fd003d1de3a08652195800e30784d10bec2fa1d44a8f74d9d322de4a8b8229ec214da0312a1d276568885e5694a7f12c963117dd91617d991129dc07a6e7a5c129add9e835a0ce2338bed197e0627b081b67ef45572b289f6155418f063865d26dc57615c89b5298ce2a8b44a5f35889550eee4be0ee91423cf959119bcae242d91ad174c91a1748d7e19b4a4735b84ed1e1cca20f993d51cace9e00d44f394282521caa3ed0fbcb023a987861a5869e34e83ed010c4f2010456313c955903fc56203f43c70f180fd167c4f216748a722980fd1e1c4f21e140a302880fd016c4f20164a3713c951911dc4f211d4a2713c8c110a0c4f20a045f313c85f1228c8a203f4a2331e80fd157c55e03f45ff17f80fd224c89203f488322080fd282c4f28d24a0313ca63520ac82a03f449b13c849927fe54203f49e313c90a51e8c7a203f492b24a80fd270e6d203f49a79a980fd268c4f2443466719980fd267e55e03f499b13c9371265c4f28cb498313c9121192c64a03f455315480fd151c54603f44df13780fd0f9c4f20f9496736780fd182c60a03f495713c8dc913bc4f213b494736c80fd24fce9a97ca59a2be489b3c288990eac3aa0e782521a344e313880fd24cdc025229bd124bc1467da492711aa1e5236daea3a7871e8e5478f1d680050e4c78e8ca41eb1d8800504fe16e78da26289a839289b413b02880fe2498536106852a6f088da9548d626a2882e6b687b600e813a04f8bbe07a492702880fe106a5522368d6200180a20e1828114bdeb214b9ec9106ce9e10647cb1f29f3a13e9f111f2c52a144a1950aac2aa128c4a214a84fa75342ab0aa852a14487c90aad00e13e9f160aa9e95240d50658980de5a047cb86682aa80144a3754851277b441b028886e32898720f940ef03b841a14a852e7e69faa2959ea1104ca6e1049e2e45e84fe8028a56873441b12885421f24413104841a1f2473b150a2a1088c2221ce9d1103bde2e45e8532807a27a295a299009c02603b44e300984e10cec0260ce45230098521143c02614342630098261090c0260904373009837107fc02607f48eb0098901040c02604048e30099731235c02662e48c70098ed50d1c0260d148af00992f122ac0264ee48a30099435227c0264f642cb00982c9224c0264eb48830098dc521dc0262ea48630099269139c02613948570098f8d214c02679b47e700987e5067c026067484f0098d8520ac02640a4813009a4051fac02661d428b00982891f5c02657047c30098f591ebc0265ec47ab00995f91e9c02646a47a300988751acc0261ac479b009a4510a6c0260a642fb00982f91e0c02629a4777009a4491d1c026472471f009a4191c6c0268e446e3009a4351b3c0265f246cb0098d451b0c0263d746bf00991c11aec0268bb464f009a2f1192c02636846370098c59012c02601246331d7800518bc62e118c53a1189e3210c9de5118c46210da16918bc63218b844a172a11118bc62e82d463376f862f1509d4a7b3844a7b64613184a142141a1ed184c53a145a0d5183c44e7b34603119843a7c045fb17e846649145fb829844e83f44af28d84ae14e85427b945cb14e85427b6456b009828a61a456300992ae40a454b8d096ed136e0de14d9f3112be13e14d9fa1109c4264e543db86a9f2a14aa1d50bcc2f2066435b3c9a6f50a4ce2e159415b0e9839e9868c19046cf1a9bd410b09b8e3e0a49052208a41d033c0260e998a9011c536835404396e937288883e500dc02621b9aea2e88b0e333402721480ce466856201183da010811a0569446152946e042802600d81160338c523158c320d684ae53b91923828f2651596b650197221d697290d6c54a010815a51b804652489f20f680da042802600d81162138c3253992aa2f4885e797a3328b083e60d680fd12bc15a010811a3e89445056c4aa033404701080ce12a9285010c11a0108f3635480422e283da0468c523158c321ae8e0a27494565ad815a1dea312460a31638f8faa136404303384ae010929e2cf9291010c4ae15a83da2bc80263148046315804230c803617e94f65268e0a4cd94565ad9182056877a8c58e3e172932517ec4ae15a8be2152811a04280ce2138026011804200da5f22cf92a651f949e418822a627456b033884e2148bb694894f512bcfa612b454b033884e3a144af12b811a136c5ca4be44af0f68af20468fa6498944e6ec94264cd9182) (ReplayFast.packedGroup 6 0x434919e0aaa35a1758a9223a407704e861e320804e028868a1a082361f280720c2837e0e18c821a29e9617c821a7c3a476328815a024805a158895603e84a20aa80564088fd619690d623a807612285dd03ec9a202980fa02b87ea24d8a39024c09210a8c82328815a36588563758d0e105893217794ae23a413b028861e320804e1a2a4761a0823614a87ca01c8ca2056895e08f8bbe04e8d962158dd60c6842a0f58cb634389621aea1aa024841631aa14a5bd8cf108fc04e1878c82028868a91d868208d852a1f280720c2837e0e1a5fe3288956355a1b23a9988e55a896208f82fe26e81465b48f9e5b2423f028895e14a8c821fe82aa2688a26175823e10aa14a32e8c6a1aa82d90bfd51e05196cd08dc61e320804e1a2830a0e1800501cc61e320804e028868a0c2838601c84fa00140730f6861e320804e1a09f3a028861e320804e1a283da7a69f420c2838697fa476328821a1c585f20bf8956355882e3a9988e238956a465884601c823628984a2403805617a9022112839623a85ae7a142377a6807217c9f42320842a34c85de32e8c6a33c919e4688e82409839a08d86aa0aa848623a42ff013861e3209f42028868a91d8ca205687fa3cd8d961068856375876e10a8cb6343919643b85de31a82fd0f6c0a21878c82013868a0c28386144800508fc3da14484fe884404f028861e320804e93087a1013c61e0288c82328804e93083e5013c0a21878c8229ea5fe55a84120c2837e49d884a0518a6e0e1804e01f83d6270900e4659e9a754823e58d8c7e037886a40c49c302885da58d82aa00149af5748512237496346584fe14aa1cd257c52a144a19923ac8ea7be493346584fa7c848e32389f31177df2a1779f7923adefe13e9f05238df5213e9f81237d5d27c785067b847e31f88a0204d87f1147daee1479ad5236c8da537853614aa0e1236df3e7d7851e7b648d71a4872e96e44db55084da14485067bc48d3617875e5ff48cb1d7958d1e5c47a1e5453f14f9f5d1dfe1367e3853689b46d717286d6119847a752877e1509dbd231c8d22329f95145dde677485167714897328860f22183e5180e0367b1853682345fb17e860214d8512204844e826460314f8602183404313b8c2a3118041221c0860c248232af8ab629389c11e4cbba1e447a332880860f945cb1729571011d65a01185121e8481383087af7c5853686f44337bb84327c247a31419ee91e4c6ba0c5461318488dd1cfde1e1509d510a4c292320462f3588ca225545f37c59f3e13e9f5d177c4fa7d245cb1729f6a14da11114fdf161419ed912ec56e2a7415718b8155011c0467ca4457115853d10bcb1e4ab441f42e8e39102c6fe63643d33b08ba62c38a0e1eb8ef506cd1922db8dfa52181b226f43cf4648b6e37e8a1679a948606cc4ba06c439320680050aecb0222142b709c83d10a3c5f2028424b398873d08cce9e21b9096079c60623641e32f1841d06fcc2e23541b70e888e106cc8ea23141639a2956a0da415f277885e06d81ca06f842e2584117457939a457913a454a3c22178b8e99f81b247e40234158e3d004c1e6092826e3e88ba65f591262f2934e12a8b0e004802257695ea5728af62258a720a392769ab958628f840e3ae9562458840a93040230048b0e449934e00892661c640234d391262e997d6079824a12a8b0e004893e49d802228f87922e3891a226a50a4938719008d26e1c640132e98a0e2748b0e12a824a07987923e897d64d38012008893e21281165208719045caea059810a03680d68cc9825008da0668d81e220884c5004cba628389d212a81e609287923e885de1e88af6036810a058815e00894b652c94ba0368af609b8a72696811666384e664f86f60ae82b640d903a08c822e4318d02004839224490c26a841175188ade61383ce413402303684aa2e997d63fe91264d3893e98e872a00c802204693f6528811653187565c147a32c384aa2e997d6684945e1c645df2e98a0e27481e6092826e1e493a68f9a75a0528a8240d8bae5318fa22e997d61e89831092c1e61e48fa22e997d64498ffa4d3824a54796ce5af84aa2c389f25b688960598d769d6a6b240498c646e963d092d4c612a81e61e48ffa449934e1ca92c248a814a4b241e73e8a0823fe81e658692a21ca41e70928eae09281e682093121ca424b0798fa28208a725e741e72048af63e88ba65f591268208ffa4d38a52079953a5e2952e03689f22e384aa2c3979224681b6043a6ce051911a44780fe182a3c2440812292f895e7848dce35f9e7238e41e72048ba6449a0825318ad217789ae27c885e051893209281e526bd34e4c18729204cfa22e997d6820977a4bf87291c7c8121c78f6506dc9ae06d810d2b4d2321ca47a33fe8ba65f58b0e03fcd32142a4c23a384b603f87a10a3ceca29c92763bb828e3bd4acb20a860a138470310e9dd50b6c2da1c049c30318049189c62639389c12b1c7625814987265898a26187862dc8d1d2b0d526)) (q (ReplayFast.packedGroup 6 0x21d9276540a2ba4138bfe4d3951242d950d049c0f6049952104ac0f635a952103dc0360148fa63e895fe001a50a56580eb1d594c5014c06a4968f7200d96321f58e9e8cc8eaa4df886e381954e36d8d96569885243e85560488ac22a1a63a7978a3a3898e2e3848ee67989e127998aaa1118f7a2739dda16b9e4d00dca7290a9276004806a00d95b64d395a62848a2e56a95a22a183ba3dd80aa014a08254c40e72e59651014d27656d83b2014958d02acae628f8b968db81e24549645014c27a09b957e1c9950900dc01201a934e56992564968be200a8f3691fa40200d937e3eb89d228495a239a92762a1921648695aa2b989129358a3e4019152457a3c28c191fa92fa6ce025812a3dd80523ee817209da36d01ac06a2ef80aa1068e9e94283361ed987902ac06a02a8d167178e9e07940ab8fb8069026cd6e38e406b4248f72187a6ba26e920e01a956e0268d32930912e142936e3a390ba38e804e36688622148afd026d09200180a298c86fa23680a242f804e36b8d9a1e187a2289801a13b82a901ad5823e7958500ac06a4a6802a026928e3ea8126497409b01a8d6a4a6406b00a92223e787c24a3402b4a0802a497922200483d24a6402b4249281003c00e2ae8aa200a88f202a402b026800e03a802a0008a4255a839e2658a4a220897601a8b6a2ad8aa224380e633580f6977412f112873503dcaba2af867e1b981c903ac00e2ae8aa22c680ab1ab800e290956a2daa5dd01ac00e265808e290956a32b839e2da8a4e2ad8aa216d806a1518b1a23b80aa1618582545a75673140ab2da80aa164a75620840ab2ad8aba08f409b2da8b460c68aba1a2a39d01aca4255a8b622ad8b462a885b6263400f22f813a03a868a0bf80a2186821a01a800e02a809a720a51603d895a6bb40f767498421bf82525b3409b22f813a03a868a19f82fe186821a01a800e02a8d7e1ff839e2da8a4a2d1809a03d847211b843e074865e3358636050812e2c49515050c7be6b1412f2df85b241940f7026800e0bf861a02880ea1a2813a03d823660340f702688be04e80ea1a282fe186821a01a800e02a8d7e205880a73c9cea31d930208d81f2054812a1689b5d026c8be04e80ea1a282fe186821a01a800e02a80a222f80f62059cf26c1895a02640f735f99d2607847211b80f66c59d226ac88fa26a40f7253895a6c79b2623e9a7d02ac0a272f9c6e7329ce23d29afe25699d2026d84217886ed01acb6603a82fe1a28b463da839e292864a3448331003c0ea19f8aba2af812e41986e60038596000400f2ae8abe03a867e04b86e61a8821a0bf861a1a280860e784c2003806a72f9ce27359ca2394871602a865603990c2736909e093400f7269c767198716003877101ac0ea19f84c22ae8abe04b86e60bf868a02188be0e78ab62a8809a740806a24288fe03d876a175406b1308aba2af86e64198b6a2d88a4e03985ae050826201a409b2ae86a2021839e2a888160b69cb63bc84c22ae8abe1b990662da8b6229380e672e85ae353814209880990b6c8161c5800e47a412f0b6812e00042db08682fe1ff861a02880ea19f80862d69d027239cd672d88160b683f670542db2928a4e19940ab2ad8aa224288fe03d80aa7229ba504bc39e03a80861a2867e0bf861a08682da13093022ae8aa23bc839e2928cd620a409b6a69b5611b848101adcf26c19aa67419b5e01a812e11b83b642680990b6caba2a88ef2130930203981ca1308b6a2d185c209483c20c541cb0e181ca71d9b066ff9aa60b69d050e1dafe71b9bf66a79cda0b6c12e11084cd072c0a20b681ca6bd42db2d98b6a13087521c583862059bea0b643875fb98ee6fa86aa11b9a8d072dc666a69bf272e81ca20585e50b6d7da63b86fe0949669086c2fe1ff861a03a867e1a2813a22f839e2da8b662ae8abe2d1854615480021d48f6a0e182da1b9821a7409cd672d9b2e70587161aa98f25f689aa11288fa6b042db3358586545421b0b69cf20869b050b6caba2af86e60e5839a3d283d60b69af60ef9add0f5dcae70283bf1c586aa63e439b74a82da6ce43976bf82da73243332ae83310e1c70e03a43332a88ef10bfcaba2a880ea1a28ef203a868a0218aba325a39e0f942db01a895a0cc8f2108fccea545423707c895a74a8f4a73c41f36c18f4a6ce40f72da8b6229380f607c8142012421b04b83bd04ecb6a2d1831a2d88b462648aba04e868a8e787a104ec39e2da8b622928aba2d18aa22648882977868a2c840fb1278ef5024c53e144881101dce961419ad501cc9ae8328536237404f187804d015c51e080404f08c804e35880a215889563288c9a20b87b6235404f1878c8201380a21a2868208d87ca01c813a7a59f0e32887fa17c807628984a20aa805611b8fd6435870501dc61e320804e0288ca20568076355895637d86c901dc61e320804e028868a1a082361f2807204e83d610a85f27c3830a0dfa5fe328815a23880761af834e24c8d321778cba31a8cf2) (ReplayFast.packedGroup 6 0x18c06605c838500ac172020806201980060888a72188861e025802a1de88065ad963202c823a770827a41c40b3201877a5ad963209d80de43a82cd018c5863878061025c4f2627402b088862218282ca38a8e1606a807215f858a6e582ce00a9d9e1449d4900ac48e011a2f6114a0028269fc2070809604c9b3600a927604a80b247341ab15c856e06a42cb0b28572840430303881290b2ca8e18242771de88065ad8a06035963106ac1aa84c422338c8e2e274860a12e810d020c172019860a0208e2e17240830889d0e2c78a7222a827697a80820e38d9a22342770198172088842e1a78e8e2c79d0e1b8904629c8622187861684182761d0809e0b29d1109dcb1e34b9f91088c62218581222c58d2e08889d24db830223f42231888172001860a18783061888616048860a1878e2e287a476627856660a80ba15c826a201822209d96310c1cc1662784ae6fe8bba2974303188861e020834e305424f15c85765344173019860a1858a260f9860e0218006185860a09f899629c8172093a47660a8622182861e185904659883f621083020518aee69243034ff95fd093c172185860a09f899629c8622187876259883f609395a62a18556895424f05199ce66b845a037800905cc616182827e2658a7205c8762188861e5989f620fd8a863e5845a7d94173185860a09f89960e78a7205c87d6598824e7d8427f2658bba0c6898638ba735093e47660a861e0274173185860a2658a72188861e305989e2ee96627559f629ab80d605c422367499f656d99161ec96ad087c57615941ab82a845276b4157188861e185981a55389ea27e824e604a702602410f2a38e2e88ea10a141a1c1019c3da019837a0e583fa0f0821e019a44621983961888616048860a187856609a856e068880e0558ac2603980a5539816604814604340670f681fa4118396188860a1878616019838a0f082e245581ca159857637094d22ac8abe06a898274483060c08b7a3a38e6226641ab0e985aa22a40670e583fa0f68396182861e019849a0b09d0e1a3856609a874608885760d583f205d406718283da08790460e58622187861610a839e26583e606a8746598808615e85765c5964e09f84160fd89ca0018176019873a7e2406701987561d8843f6688fa666a442b18290460e5861e18585660e9856e1d18156489441709483960bb83f20fec57206a85650fcdd0e16a83990f0c21e0f6860a1858a260f98086265966218786220e581aa15c856e0e7884e0fc83f615d857a0e283fa188861618783c10fccffa2e9a0829628a0e05d8e3204f83f22b09d5e1509e590fcc0121d586f263f41ab18286160f98086007801a005840207e8622187a47660a83f23fe8ba682084aa2c3a58a283829e06a87f6388a64a17343f318286160f9808691d839e0e58416387842a0e68d7a0fca65110ac416387821e0f6860a1858a260f9808626596620fd839e0e586221878c162d283f222a8aaa26f83c1105c21e0f6860a1858a260f9808626596620fd839e0e5838f0e38e350fdc6221878e2238c8a3a4db82ce0e28c1606993850fccb4a63943db0f6861618386090f6c396109860909ac77e09a854214e9ee109ac6b6845421f0e5826a0874303260854d09ac1fa0f6856609a8bba094868e088831909ac56615d85724d38622182861e19d8bba305868610983020e2874a534898209a43db4d38622182861e1858996289868a2628e320b383d72ee8c15087c39608783d239d421f0f4982a181934e0e59046188860a187861626289961a7821e159808a15e857622c84ae38d839258c8d2e09843d338c8ee90efcbba9d043bb094869d0e5c3960e9856e3588e1638a960e6ba83b34db885233a86cd0e5ce2e3858e2a4118622182861e0e59aea4dba42a0ef805a25588ae91c83b290f8a360ee9bf90ecce2e38a936e91ca42a188860a18786160ec8a361e882ce0f0c3920cd43b36fe83920ec43bf38ba42a38a936e6ba960e0e58e16188861e3668bba07f88526f798821b38c164528cea091825e73143bb0e48a7e02e43b70fc954d0eccd9a91c80650e6cb1e22a439738a9046182861e1858c3631389564d3839e0e8804617e83924d0409302495750e1c5ca182434b88ca24e14ea1010cdc0660bf4333553981a06097010c9c01a0f942ff0488ac208e42db11690e509ec9fa27a89f62fb87129c080b909dc1463609eed098da7627ea749093cc6e606423f03d95b908dc1ba7eb42030d2858a0c9406333e860a385857a184806211a843a145406308082361149d9e146806108de09a1469ecd086c44e11e9d99053cdfe0538565080e0b6850845276f41f31298ef5074c1d224041e7838a3a285541e304a826e09c9529015c056080852a14d9bc1074d54a3ca97f105cc1725af41cb15c856505cc0de58f41532c3a42a0f4815a38c9895050d9763ca959904ec0f6581412b049950a04a951e33180f6548a07254181265428b0e2fe94fa0b7812a5478f0648a8a72))) (q (q (ReplayFast.packedGroup 6 0x2e98622820934e182861e1858a0e8bf97d62748e2e38ca45609a845600d80822b080720519d4a756853a75a40833fe8ba6820934e00488060208bea051984500dc03608f95662018be9020c0825f58eda048939e756880675740831158e2e7a3407367181665d7406366b89de66c405301180621594047187860a188805201c80821598e2e6fe81720558e2a0118e1606a857e17e408301c8052188860a187857a15c857615b808238a8e2e06581ba0e280062a2860204f826222f81c279f9eaa51d9ea5070c53608d41bb15e808215c81ab07b8f92094a47504fc62218780f65ad95b9020c56e15d857a0e980720148622182861e078845602081c212b819604f815606a84ae172800606e84b2098843210988f23d182c2262887267441c3187860a188807207081e1020c60a187862201c81e202084ae070ce3202ca2d20254083182800615d845615e83a6014862218789d202081ab03d948656e408307081ba75a853a75240730b8813215d856618282e204c858a15d800601c81a601486221878e1638b84da6fe8f7a06a8efa02041ab4558095014c60a06a80520b881331fca3620254053182813206a8e2e38586221878196072838a0018a8a0f885723588282014a072374866202541cb04c8e16094a4760728f9207bca6202541cb18285720e48091065c9c62d28b7207b819506ac576001819e162807104cc60a04c8565067c806001414f3b281432c38ef502cce2e0534097046800607e80960078622182861e185803a38b8dae41e812202c80ba2fb84d258c80f62b140b3188861e18580b20ed82fd00ec142019801e34681aa3a8803a32c41430078c3630a8c262ac8ad634686ce3b9403b00e87da087a44100ec1aa0078c2e30a860a00e867a050808a1a6403b00e84ee15941430b8801e30d81ca06740675fd801d002c122019833600287561d8814107ec20206ac01e5fd81a907be65a0c641ab046801e188860a18781aa3a883ba078c38a10941ab0078e2a3268ee905cc38a0f8411b046a42904fc74e38d411b00783d230d8c2a30986cd043c6ce3ba40973aa801d019c05209888ca56d40531d58762566998e27a99a100ac7561d89409007c066007802a01480960eb8622182861600185061eb857a15b811a0438e361188d2e048410f0e98e2a35883b25834097007860a00a83ae01980061418812019801e0eb860a18783a615c839a1d184ea358834a0808175014c05200a801e0eb806618786165f786161879342055813e6078622553981a182817258a839a001810e13a809505ccb8a2bc82728c4a54e7889186462980a0329102340903e2c58d2e94782b2604822a095980e287831e241a43e605885a2b3a2ae379413f188861e1858e9e7178d961f58e2e21490fa0bf405300a805202c8005014c01e182805238b9bca0148e2e00a801e0eb860a04cc572001880609a411b38b8385014c01e00a8066014904618283ae0018506204860a00187621d5842e0e9857a0e688ae13a843d014c01e0eb8066182805214e811a04c813e15c856e2018a9904fc3ae2a34133182850638a8132201813e15f892677e413f04fa15210d9e0504fc46a10e9dc504cc57215b880604ca18610d9e5504cc46a1c0411b182853a141862218581222c58d2e0468e1604c83a615b8d622148ee693486cd04cc53614183ae011880610e9f1e15f9ef9046ce3615e858e201a1e9014c00600acb0e00783ae019860a1728e2e2cc401f0198622182861e185802a2c3801e014a446046839e2898ffa2b088aa75585421449e323589df1046c60a046934e1728a5e02440533fe80529118ac20489da9014c99628980522b09e25014ca2e759401f007802a019862218280521d88012054934e29c8ffa90a84aa8208e2e28b813249d812a57b81e25738406577413356b9a0a5b4978e1319a39014c11a054934e188860a0049a52581995212aa08269a97ae1e28149007c02a0198622182861e1858052007411b91f8e2e7174053014806338ba429014c1524d39c5e0188012014981e6038f4624b40636088762619401f00a860a1878616007a42a38b8e2238ca126159a12a84885ee15c8f7a845401f2c3815207e89961008a260f98016007808690a8e2e38c82ce2e9a08296287f605d829e992813d00ac616187860a188802a018800602c811a3a784f29af8e067178d961c6885638b8b1697b8335046c61e185860a607875e04697ed02cc60a18786161d5876202c9802046e07248940b33a78d6a794a61d025c75e5fb40634d080061d587624cf811a4d6402b188860a187861629c8172001802a094825e0188e2a38b809600c83a20e98c4e044848e02c888a06a89562ee860a18781324ac982906ae50a9af91da1d585565084097018802a091825e094806605c80061828096024413329a85126fe9d4a2318bed02cd36e90f409738b8e1638a8622187861615d8d6207b88b202581fe048409715b81aa1239b962018f7a020d9fa1b795b9) (ReplayFast.packedGroup 6 0x72c03e645863263b4187449813206141c300f99160018f4204f86a6640418700fa07206a409700f912604c994a64481ea00f91266448132652878e63d93c606a863a02541833ea967505ec13e648406b00f813201a93b24f38faa44993c504fc03e81d81a901ac03e01aa082132807a061813206aa60e1b8406b0d780a201a820a081813e18e93be38b86d504fc06a0d7820622189b604f406b132818601a413305e81323ed8d6a06087aa48093c5060d73e3e9974505ec03e04c93b21ea973904cc03e04c817a3ed991105ee50a04c8fb600180ea63d413304c817a3e9a50a35a98fd05ec03e04ca50a63b413305e813200f870a0c881760b78fa600f93b24df990e530a6be1c6966e6418b1609b855a640417b00f8be22ef800695a89fe77a87564ec877504cc03e6468be2049c0ea00140a300f81265f897de48b80a25f9933a1e6412700f8125028c03e02897e2049d7de00481525fa40a300f8fe9025c8a21e0406f895a25e256883901ac17a2a9401b3a9801900fd09200f404f3ba8ef63b186cd00fd56e01b806a00f80a2013863e025403f01b803e8cc841900fc82e01a806e20f83760018ca201380a204c87a2289803e28082aa128854a1f183760df81260d887fa0608fde402413301a806e328804e366839e34c889e4db8c3e06b406f01b81030028c8101bc06a04c80a201a800a0138a0200f81a601b8bba0158a0a20b86921f1824901ac00a02890be597882e20f806a14085a6165836a38e80a22689bd901ac5021de87c61ed85a638e8e4227480a20da89a20d880069ae9c5e04087fa29c8d2e01aa6320728f9e5c381c260041cb601875e619406b072806a04986fa56241cb0d880a21fe85da1cf81d240281c3060875e0b7a6b20ca98de8c5884a20d96e5040c00a483803620b81c204098c238e410320f83760288006152810234c88d21be90bd070c39e21b841a2ef8eaa3a48082343871d040d94a1d798f501dcdb6159400300080764d54073424807102acf1e3b3407305480722e997d63fe812a820934e08f80125739606577953e09b8a7212a927657b885e103956631c8eb202a40732e997d63fe812a820934e040886e95a887a39a823e01c801257395de54f959e616904e340891224f9275040cffa04a810208f84aa820801254f826e2e997d6573934e57795ee3ab9276217840e8cc9565040e0822ff8dfe040800a3d3406701f80661218c260f941a7326868a3209a960158d62070895607281a61a1828e076868a0708c823588c9a2ee8955069c1ca1a28c823588c9a07089560159a960568bba3588c9a06987c621341db1cc882d072c68a3208d6232681c2255934e0159a96056885209788aa1b38e8e23681fe2aa8ab23b88df60e48afe33aa5c614397821668422165879653487922138331070c68a0158f526a58c823d5a3be282401b0068ee9010c39e01b403b0228c91006c03a00680420708e41006c0423468d3238c93be14083e602186961cb8019070ce1e6304043010803a20b4043010803700d8369010cd1a181884e34c83e626580860fb803a00680ee21b811a47b401b00e8c9634c83e6006850229189e2010a66226580ee0fb920e4ea886e47b41470519dba07086d276941c311a831106eca064d1932106bd0ba2148afe18d41ab4ca85f5069c4ee6d68982124409b0268501068cdee20a41974f7875e512417305ca092819852a7b2417305c854214b417381685327ae415720e8952481a259051ddba119821904fc35e0b8834646d831504ccdb601340b387ea1fe2339e09020c00a10740671219be1017d5b201795a608f925a29c927601980825688f9a3a38ea291d8e0a623408308f925a1d1812a55f86a60768e6a930954d019c23e3b0822a41891e6568405f017806608f925a1918389019d15608f405f08f8ec270f8b76778401f2588931002c616187860a1888036265803a38a8e1638b8ca21d9801e241806602c90462558d623578082002a68226f8582017400b230814e002405f00e80b200d8ca218290462558d5e016861622583e6005899638b8e2a1d9890600787a2188861e2aa88ba0a1a68216281a6017838902cc03a00d861618280971e8827d019c03600e8ca238a801e053800500ec03a019857215e825291d80b23e4809500ec0b200e411b2e9a58900ec03600e801e32a809502cc06615b85721b6806600d856e15c86821ba403b019856e15c8036188861e00e80b20e286da19f830902fcc2a13b40b30a5824d017cba60b98bf5014c05e01495ce03596c1019c0b20198b522d38622187808202f838a8ff81320258582162833e41f40bf185860a00d97f618340670198083094a47600d860a60a8b1e28d82860254067020806600d408302c80360e78622182861e0898c1609780820e29ead02ce42a38c814e04640830b887e501cc0be73781ad014c05e4e78301011caae2aaa34d00dc0462e9805215c803694b8aae02c8bf500dc0463fe8052068856e15d8572)) (q (ReplayFast.packedGroup 6 0x1881b101cc2064e0805d018c2ee0ba830a16788861e883e602f8501017c062942805d018c06235a805d018c0f6018959e08f8126017406303d92961ca805f0188072017813a054878e3ea9595018c0723b0835a0bb989a025806101cc072017406304a82a201880a291397c2095412b04a8ffa017813a3ea807249f8745028c05e018813a0a88faa01c8ec205482561e3959649f80060bb893a028989a1ac876270f86c28ac81a2067405f08f81523be805d018c22282080621a8805d088c072054813a088829a93d807304e8fa23ea80725804063820813a01882363ea9581018c226018823d089c13a3ea9cfe0d982261f49595089dcfe0d982261e38139088cfaa04ec13a088915654e422303f8ec20889aae566422305495fe0a795860888322095812a1bd954608a83090a7c06208881520a7956203f812a09586fe47f84be73d429f4a283390a6c78e56542972c28051055e30e014406f055806d00fc03e0b641ab00f81a908fc03e08f405f00f805d0a3c03e2b0428700f9769075c03e075417700f8175027c03e027428300f91ed06ec03e06e427f00f8e5d09ec03e50c427700f942909ac03e50b426300f9341096c03e510425700f8389093c03e4ae424b00f99c5091c03e5d7423b00f942108dc03e55f422700f95b1088c03e56d421f00f99d9086c03e679420b00f96a1080c03e65741fb00f976107cc03e5a941ef00f943907ac03e67841e300f99f5076c03e5a741d300f96b1072c03e63b419700f995905bc03e59f40fb00f9965024c03e5d9408b00f974901dc03e5db404300f977100dc03e1fd401b00f99f9000c0022d48b6a2d78b7600280420068c820bb8a09006c042366801a2658d3200d4043002800248d836a2878fc900dd4be013401b000934e0e783a601d80060bb8029003c29a20c40030068036003808a0e980420008971003c03e0038e5e25c408b00680363668c9e076934e07b864238a85be214897291a81c900dc03e006897e36d8d9a3278976076934e00d80fa074816e3c9808a0e98006024881a47d408b214864e0c6808a07a81f2078416f327800600a804e91d808a07a402b00f802a06540fb38a81d100dc01a00d8e4e0e78d9a07f4037099a475006c03603e8a1e0068e4d03ec0360768d3252fa4c239280fa3a98a3605b8e4d076c996076800a07bda960da805625c41db00281d907acb1683141e38e9a38629941db26581d304f8c81003ca420038e4d02ec03e02e41cb00f8b422f7838a0c541b31ee9c01052c6a601440e7275891a28f8ae621793d203940eb09684b5018c7ee94c4053018805203a40ff0ea8745014c15207880fe07481da4d39a0a014997a51e80624338b0e12a83821c681ca573a67a68b40ff07480fe076405301880ea01481e2018934e81c9a0a43384aa0d98382072977e573814a1e281ea64940ff07881ed014c06203a81fa06ca6660a881e2018934e01c81522c384aa5df9a0a07289a603f99261bc80521e287dd06cc1e206c8ffa05496c107ec06282080e907be0825df41eb1f3a6d613941e3018801203a41d30188be203a41b303a806300f806266f941a1f0406300f81b267080623e781d906cd15606ca07200f80622fba50a06cc03e65581d201881b2568975a076941a3be9902420905240f8a721d1833a125969a0d49809074c03e018975a0b781b256881da50699c25a2879e4df99b626c81ca171845a637826e13c969906cc03e06c806207682325a241b300f975a018941a0018ec21e683ce29c99be0728f3a06c9aae65541b300f99b601881da0b7875e19b862666b406300f8b0e01882a6568406300f81526708b0e4d399ae12a81ca2468ffa5a6a0825d6941a0188a721c699b666f8aea2e38f022a582de65581b2139903644c99026dd835203f980906cc03e12a934e018815267081ca82082be5d6419f1ff8cb103ac1da001819e03a81d20768006067a4f603ad15600f8fa603a419f00f81da3e983920678faa00181e206c80eb5a280ea65e41b307a99765de94721d587460b78a725af9a1e5be826e637822a27488a606c9a0627681c907ac9fe1d593e61e641e381c81d1076c1da65c81d2076a07265c41db00f99ba076878e68941db0769a2a51a8799076c03e66e8f7200f800603a8bed074c03e9428bed072c03e66c81ca68381520049a15072c03e66c8faa684803e51799b23e9879a68541c309c882504fc36a36d813e092a476069869104fc36a36b83a64d38b763c78e0a1d186c239187e204f418722d842233a418300f922505ec03e28a83d504fc03e28a838a70f409b259809904cc892026885101ac03e01a862a449813206a815a0ce413318a87ba267868a21b40a39b28f9a025cdee37886cd01ac03e04c806a44980965d08c8e5ce409700f94c2025966e449967204c8181025c03e29c912604c80a202581ca061817a643813e0708626641417b3ea826e32198fa616905240f840a05e41cb025912604c80a206181ca13d93f1) (ReplayFast.packedGroup 6 0x68dee1b891d23ba83920f28ec24798052629825e299820e00280b1005c002005800700783920f28002003a0723b091e600180320e8839e743802634ca5c200a800a079402b4cf875a4d64027743839e0e8803200780020038ec247980ea97081464d48faa4d6401f000800e81c8ec247980521c8800600780320e8839e00a8606743825a09381ee39a822a41a915e8c1802603a82629708145009ccee34c82620388dda09a892a08e89ee077401f0008016000801a37b988e1b891d294c800a1658e46025a475006ceea3a8810e37888ad005c0aa1b0400f03f80030078eea000801e00380163a88e8e42e8a2202e803e2148ea60a08e6a4798149005c1d63e993f9003c01e000800a00d803a38e88924798036000801a2c4801e002803a38e89460e681ba029818200980162888e460038a72014a4560278162038802e798403b00680022c4803600780b5006c0360078002002855e00f801a043402f784845e76c401b00d800a000855e007803e0e681ba214800629c8df60618e4628885fe0a481820eb8ef62fc81064ba8046474805202781aa0fa80e209c86fa0ad802e77f9d6240d881e36390c61b18019009c0360078002002902e00e80ba0098052157803e04187a500fcc46259808100ed02e0028a224f58dea37d85261ff87a5009c8be002894229c8162027803a25088be0078a72027800a058828200980360018f463d0803e0128e468a98df63a387e9012c94222f800240b870a007800a0018a5225a816217f8292157809a140813206083de1e9839a384818606e811e03891b277f403f25088be00283ca0e48a72058809e87e4037538825a3e894e9009c01e000800a2748e4a39189664f5894637d8e021e994aa02e401f000800a3468d060568aca31187a6000800a34b805200780ba33b8a720a081620278026001803601289f2017815a3418aca3a389d20638b8e28f804e3d0a22a2449f9e207915225280fa745803d013c00a34b805200780ba33b8a720a081620278026001803601289f201789d206394c206e89d62e38a3e66881e269e9a625e988064b48916226404b01480060778f4200ec1e20f2839287e40372b98b8e27b98a2239402734c818234b805203780e201794c206e401f000800a4f5850200280024f5902e0038369000c01e0e9802635880363228e26018895600084ed00dc036007802635883a6043403700d801e009827e0028df60168e4625b897a015813e11d403700780260e9800a003824232880a601e4027007800a0da80260038d6e37d804e01c401f00285020028102007a4c226587a261b84120a0401f00281a600e8ea63a3800a001839e00d8d2e3418e4e218801d00dc03a3a9800a001804a3568d9a55a8036007c09e00740374db8e8e42286820e78ea200291fe0cb807e0199d3a170915a0be82f200d404b4db800a3a3908a0e7803a3a880060e6895607f81ae06e852204882a900ece8e3a8800a0e990ba0098d6225586ce0e68d0605e8e45009c00a0da8e3a00384ea013400f0e7800a00197f60288d2e3418242014800e39a868a3a38ea6138828239390be0ef839202e86a6078875e03e400f5fd80a2090800a00383de021808e02b400f5fd80a234c818234b80520908d0633b839e00283e61378b1213888520e681ba038800e08a867e39984d62d38b6e0a0803a26480ba3f889d227c806e390805e1be85a60098069003d7f60288d320e783e62c48d0600282421388852003804a2aa81bd003d7f60288d2e0ae8c920a08d32060839e0f98b120e681ba341800a09084e221484de003869619a81aa05d86fa805a24a295a251003c036165800d012ca4a1378d3234b827e0a2869619c804a06694d216580c6132978102bd86e03b8281028c39e00280a602880ae38e80b737d810d02bc6520c98b59028cc4602840a7930936e3a381ae028cd62020404f0e78c96013407b40b84ea0e780723098c3e37d83e60e68082391808605e862d01cc39e0434063322804f34187a500fc28601d40032ee8002764402f0ad80e2410908e11f4017005802e029830a01e815a0948aa605f811100bd0ce0c2801601e80f2018815a00b803e08483c628c82660948a7608380ae01389663898e1225183720608c620b5404f01489d2032822a0da868a3ba8cee386988e0a08fe202e403f017802e0c28016056825204881c623e88f6026804d00bc30a0c387a205c4017005803e0c2825e00b807216885021e18c8100fc0a20c2825e094826600b807243385a2140a6fa001881600f40a300b80727609eb216885ae16ea596812a03e04ba06900bc802433830a0998252097802e1408c821e1956a00fcc821a280960859d66017803e0a380c100bc30a097807201890ce0568136033856a02d802e19f836a0bd830e251884e06040971408c823898c61005c01605681ce01780720c2817e2a940170738016017402f01c80b60568dd21b6801601781f61e08175005c07200b80160568189018c192))))) (q (q (q (ReplayFast.packedGroup 4 0xd9622414903e070840a6508f6e6144037005802a00380023fe84aa5b7826e2e9805a2bd80260369a3a008801e08a82ae40e8d023038056697402b000a08212a81fa00381525e540270138001004c0928638011008c2ee004401f0468011006c01a00789763278a7200e401f002836a000801e2199569007c0022e7801e32b808e00d8ea632b808e00d97c2000401b0098001004c0020138002006802201480d601781520049805008c0020548ba629c805e008934e00498fe661999e00a8059017c00290a84aa00982022c380220728eca006a0820b18089014c05200880023db801205498fd014cd32000802205381c9008c052001805e02286a205d8002017801a2e9934e12a804e01681960808166008405f00680021bd8ba6004815282084aa013805a5d584c6664405b0098155015cbb26cf401b006800205b80120549695013c04e43340538208001007c2960078bf5013c382017404b2e480e5011cae6045403f2e3815d00ec8be21f403722f888900cc9d6174402f131880e042402b2c3a3f20ff93a9009ca2e014401f2868051006cffa00040174d38001003c0120004007054800308c801e000800e00186e20058eea0068ea237b91d262381b6) (ReplayFast.packedGroup 3 0xa800607480260088ba601681da30091423408a0e00692e2007822a30381f23a99c2100ac002054801600980022e9805a008802a00381662798ffa5b48c02453905e407a6ee46e967a3db964100ac16627980da2bd802d008c2320008152005802a00084aa3fe8036082826e2e9805a2bd8026036824a00e8022007822a0ab903a3408c0e015821d00ec01600084aa00d81ea0868ba6016802609289f200a8ffa082826e2bd80da09d827a2b7904e4148d02904903e0ab8a720879656244836e034822e247892239b834100dc02a0008ba60168ffa12a802600380065b7826e)) (q (ReplayFast.packedGroup 2 0xa801e08a800a00c801100ac016001800282082460088ba6016802605480423c2802a08a8a72024885e0118c0d00ac016000a082001823201d8ba60918022016831a0b4804a2e68091001c0022e9805a00880260018af609b816a4e3822a33b801e0b78b2a3ac8141001c0160008ffa) (ReplayFast.packedGroup 1 0x4800e0548a0e08c97ae5e3961e2e58af629c97a200f885e0118a5a3038e6a3d0801a002822a78b40130058006000a08209180222e9805a))) (ReplayFast.packedGroup 0 0x1600080268208ba63fe805a0088006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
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
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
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
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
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
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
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
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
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
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  intro h16 h64 h70 h78 h87 h90 h92 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31315 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 5 5 (by decide)),(zp false [9,17,18] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z960,(zp true [28,47] [16] 1 0 (by decide)),Z960,Z960⟩,⟨Z1627,(zp true [19,28,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R Z2486 u128 128),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z179,(m.conC 5 (by decide)),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z179⟩,⟨Z1099,(zp true [7,11,26] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1885,(zp true [26,31,35] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R (R Z2654 u56 56) u60 60),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z399,(m.conC 7 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z399⟩,⟨(R u87 Z1229 87),(zp true [7,47,62] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u120 Z2078 120),(zp true [35,37,41] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u87 Z2823 87) 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [14,35] [32] 0 1 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1435 u26 26) u60 60),(zp true [14,19,31] [] 0 0 (by decide)),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (R (zp false [5,27] [46] 0 1 (by decide)) u70 70) u92 92),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk45.2.2.2.2.1.1,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u70 70) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 3 (by decide)),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z995,(zp true [31,47] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1678,(zp true [19,37,61] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 38 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1115,(zp true [7,19,21] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1943,(zp true [26,38,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,21] [16] 1 0 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R u78 Z486 78)⟩,⟨(R u120 Z1246 120),(zp true [11,19,62] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [37,41,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z758,(zp true [19,31] [16] 1 0 (by decide)),Z758,Z758⟩,⟨(R Z1513 u94 94),(zp true [14,26,61] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3171 64),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 2 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1016,(zp true [37,38] [16] 1 0 (by decide)),Z1016,Z1016⟩,⟨Z1779,(zp true [21,28,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z330,(zb 47 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z330⟩,⟨(R u87 Z1180 87),(zp true [7,26,47] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1990,(zp true [28,37,61] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2754,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,47] [32] 0 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1342 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2972 u26 26) u60 60),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z818 78),(zp true [21,35] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1575,(zp true [14,37,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3252,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 24 3 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z1042,(zp true [38,62] [16] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z1841,(zp true [21,37,61] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 53 4 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z360⟩,⟨(R u87 Z1197 87),(zp true [7,35,41] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2044,(zp true [31,35,62] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2778,(zp false [3,17,54] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z602,(zp true [11,37] [16] 1 0 (by decide)),Z602,Z602⟩,⟨Z1383,(zp true [11,35,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [26,38] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1606 87),(zp true [19,21,37] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3321,(zp false [6,17,18] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 7 0 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u87 Z969 87),(zp true [28,62] [16] 1 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1634 64),(zp true [19,31,38] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.1.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z188,(zb 33 5 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z188⟩,⟨Z1103,(zp true [7,11,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1889,(zp true [26,31,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u124 Z2662 124),(zp false [30,51] [46] 0 1 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z403 u70 70),(zb 62 5 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z403 u70 70)⟩,⟨(R u87 Z1233 87),(zp true [11,14,35] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 Z2083 120),(zp true [35,38,61] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2869 120),(zp false [3,23,33] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [14,41] [16] 1 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1468,(zp true [14,19,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 2 (by decide)),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨Z999,(zp true [31,62] [16] 1 0 (by decide)),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,38,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 41 0 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1134,(zp true [7,19,35] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1956,(zp true [26,61,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,28] [32] 0 1 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),(zp true [11,21,35] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,(zp true [37,61,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk49.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z775,(zp true [19,47] [16] 1 0 (by decide)),Z775,Z775⟩,⟨(R Z1517 u94 94),(zp true [14,28,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.2.1.2,(zp false [6,23] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3189,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z88,(zb 20 0 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z88⟩,⟨Z1022,(zp true [37,47] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1784,(zp true [21,31,37] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z335,(m.conC 10 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z335⟩,⟨(R u87 Z1184 87),(zp true [7,28,35] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1994 u70 70),(zp true [28,38,62] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2760 u56 56),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,61] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.2⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [11,28,61] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨(R u90 Z2979 90),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1582,(zp true [14,38,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3261 u128 128),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z156,(zb 27 3 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),Z156⟩,⟨Z1067,(zp true [41,61] [16] 1 0 (by decide)),Z1067,Z1067⟩,⟨Z1856,(zp true [21,38,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z369,(m.conC 3 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z369⟩,⟨Z1201,(zp true [7,37,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2049,(zp true [31,37,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z618,(zp true [11,41] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1403,(zp true [11,37,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z922,(zp true [26,61] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1610,(zp true [19,21,61] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3325,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 9 0 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨(R u87 Z981 87),(zp true [31,37] [16] 1 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u64 Z1643 64),(zp true [19,31,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2505 49),(zp false [18,57] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,(zb 35 2 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z192⟩,⟨Z1107,(zp true [7,11,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk45.1.1.2.2.2.1,(zp true [26,35,61] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u120 Z2667 120),(zp false [33,51] [40] 1 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7] [16,32] 1 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u120 (R u87 Z1237 87) 120),(zp true [11,19,21] [] 0 0 (by decide)),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2088,(zp true [35,41,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R u120 Z2876 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z724,(zp true [14,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1477,(zp true [14,21,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,39] [46] 0 1 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 0 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨Z1003,(zp true [35,38] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1748,(zp true [19,47,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z305,(zb 42 0 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z305⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [7,19,61] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1965,(zp true [28,31,41] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,31] [32] 0 1 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u78 Z503 78)⟩,⟨(R u90 Z1281 90),(zp true [11,21,61] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,(zp true [38,47,61] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z806 78),(zp true [19,62] [16] 1 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1534,(zp true [14,31,38] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (zp false [5,27,33] [] 0 0 (by decide)) u70 70) u92 92),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 20 4 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk1.2.1.1.1.2.2⟩,⟨Z1031,(zp true [38,41] [16] 1 0 (by decide)),Z1031,Z1031⟩,⟨Z1807,(zp true [21,31,61] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u87 Z345 87),(zb 51 1 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨(R u87 Z1188 87),(zp true [7,31,35] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,(zp true [28,47,61] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2769,(zp false [3,17,23] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z565,(zp true [11,14] [16] 1 0 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),Z565⟩,⟨Z1360,(zp true [11,31,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 (R u90 Z2987 90) 124),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1591,(zp true [14,41,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.2.2.1.1.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨(R u64 Z3268 64),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z161,(zb 28 1 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z161⟩,⟨(R u87 Z1072 87),(zp true [47,61] [16] 1 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1862,(zp true [21,47,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 57 1 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z378 u16 16)⟩,⟨Z1218,(zp true [7,38,41] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2054,(zp true [31,38,61] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2815 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,62] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1409 u92 92),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u124 Z3092 124),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u90 Z927 90),(zp true [28,31] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1614,(zp true [19,26,47] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2435,(zp false [17,54] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3352,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 5 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨Z991,(zp true [31,38] [32] 0 0 (by decide)),Z991,Z991⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp true [19,35,61] [] 0 0 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 0 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1111,(zp true [7,14,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk109.1.1.2.1.2,(zp true [26,37,61] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u124 (R u120 Z2672 120) 124),(zp false [51,53] [40] 1 0 (by decide)),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z474,(zp true [7,14] [16] 1 0 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z474⟩,⟨Z1241,(zp true [11,19,37] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u120 Z2094 120),(zp true [37,38,41] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2885 120),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [19,21] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1506,(zp true [14,21,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3153,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 4 (by decide)),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1007,(zp true [35,61] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1768,(zp true [21,26,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z321 u23 23),(zb 42 5 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z321 u23 23)⟩,⟨(R u87 Z1176 87),(zp true [7,21,61] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,(zp true [28,35,47] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1290 90),(zp true [11,26,47] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2204,(zp true [41,47,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2963,(zp false [3,39,54] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z814 78),(zp true [21,31] [16] 1 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [14,31,62] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.1.1.2,(zp false [6,53] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3211,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 23 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1038,(zp true [38,61] [16] 0 0 (by decide)),Z1038,Z1038⟩,⟨bk107.1.1.2.2.2.1,(zp true [21,35,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2574,(zp false [24,51] [46] 0 1 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z354,(zb 51 5 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),Z354⟩,⟨(R u87 Z1192 87),(zp true [7,31,47] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(zp true [31,35,38] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2773 120),(zp false [3,17,33] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,26] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1366,(zp true [11,31,62] [] 0 0 (by decide)),Z1366,Z1366⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2999,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z899,(zp true [26,31] [16] 1 0 (by decide)),Z899,Z899⟩,⟨Z1602,(zp true [19,21,26] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3317,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,(zb 29 3 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z173⟩,⟨Z1095,(zp true [61,62] [16] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z1879,(zp true [26,28,37] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R (R Z2650 u56 56) u60 60),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z386,(m.conC 8 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z386⟩,⟨(R (R Z1225 u23 23) u56 56),(zp true [7,41,47] [] 0 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2062,(zp true [31,41,62] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u120 Z2819 120),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1418,(zp true [11,47,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z945,(zp true [28,37] [32] 0 1 (by decide)),Z945,Z945⟩,⟨(R u87 Z1618 87),(zp true [19,28,35] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2479,(zp false [18,24] [40] 1 0 (by decide)),Z2479,Z2479⟩,⟨Z3373,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 6 0 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z962 u23 23),(zp true [28,47] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1629 64),(zp true [19,28,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z182,(zb 31 0 (by decide)),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),Z182⟩,⟨Z1100,(zp true [7,11,28] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1886,(zp true [26,31,37] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z400 u70 70),(zb 62 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z400 u70 70)⟩,⟨(R u87 Z1230 87),(zp true [7,61,62] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2079,(zp true [35,37,61] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u87 Z2828 87),(zp false [3,20,51] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [14,37] [16] 1 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1439 u26 26) u60 60),(zp true [14,19,35] [] 0 0 (by decide)),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.2.1.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 11 5 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.2.1.1.1⟩,⟨Z996,(zp true [31,47] [32] 0 1 (by decide)),Z996,Z996⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,37,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z263,(zb 38 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z263⟩,⟨Z1122,(zp true [7,19,26] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1944,(zp true [26,41,47] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [7,21] [32] 0 1 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u120 Z1247 120),(zp true [11,21,26] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [37,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z772,(zp true [19,31] [32] 0 1 (by decide)),Z772,Z772⟩,⟨(R Z1514 u94 94),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3173 64),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 18 4 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1018,(zp true [37,38] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1780,(zp true [21,28,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z331,(zb 47 1 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z331⟩,⟨(R u87 Z1181 87),(zp true [7,26,61] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1991 u70 70),(zp true [28,37,62] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2757 u56 56),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1343 90),(zp true [11,28,38] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 Z2973 124),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 Z819 78),(zp true [21,37] [16] 1 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1576,(zp true [14,37,47] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3255,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,(zb 26 0 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z139⟩,⟨(R Z1063 u23 23),(zp true [38,62] [32] 0 1 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1849,(zp true [21,37,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.1.1.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z363,(zb 53 5 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z363⟩,⟨(R u87 Z1198 87),(zp true [7,35,47] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2046,(zp true [31,37,38] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2779,(zp false [3,18,20] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z609,(zp true [11,37] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1385,(zp true [11,37,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [26,47] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u87 Z1607 87),(zp true [19,21,38] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3322,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 7 2 (by decide)),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z972,(zp true [28,62] [32] 0 1 (by decide)),Z972,Z972⟩,⟨Z1636,(zp true [19,31,41] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.2.1.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(zb 34 4 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z189⟩,⟨Z1104,(zp true [7,11,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1890,(zp true [26,31,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u124 Z2663 124),(zp false [30,57] [46] 0 1 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z405 u70 70),(zb 63 0 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z405 u70 70)⟩,⟨(R u120 (R u87 Z1234 87) 120),(zp true [11,14,47] [] 0 0 (by decide)),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R u120 Z2085 120),(zp true [35,38,62] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2870 120),(zp false [3,23,39] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [14,41] [32] 0 1 (by decide)),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1471,(zp true [14,21,31] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨bk109.2.2.2.1.1,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 3 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z1000,(zp true [31,62] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 41 1 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z273 u14 14)⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [7,19,37] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1959,(zp true [28,31,35] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u70 70) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,31] [16] 0 0 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),(zp true [11,21,38] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,(zp true [38,41,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z776,(zp true [19,47] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1521,(zp true [14,28,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.2.1.1.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3201,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 1 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨Z1025,(zp true [37,61] [16] 1 0 (by decide)),Z1025,Z1025⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,31,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 47 5 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),(zp true [7,28,47] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1995 u70 70),(zp true [28,41,47] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2762 120),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,62] [16] 1 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.1⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [11,28,62] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 Z2983 124),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,47] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1584,(zp true [14,38,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z158,(zb 27 4 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z158⟩,⟨(R Z1068 u23 23),(zp true [41,61] [32] 0 1 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1858,(zp true [21,41,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z372,(zb 54 5 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z372⟩,⟨Z1212,(zp true [7,37,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2050,(zp true [31,37,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [3,18,30] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [11,47] [16] 1 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1404,(zp true [11,38,47] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u90 Z923 90),(zp true [26,62] [16] 1 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1611,(zp true [19,21,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3326,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 1 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨Z986,(zp true [31,37] [32] 0 1 (by decide)),Z986,Z986⟩,⟨(R Z1646 u16 16),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 35 3 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z193⟩,⟨Z1108,(zp true [7,14,21] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1913,(zp true [26,35,62] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R u124 Z2668 124),(zp false [33,53] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z455,(zp true [62] [16,32] 0 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z455⟩,⟨Z1238,(zp true [11,19,28] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u120 Z2089 120),(zp true [35,47,61] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2878 120),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [14,61] [16] 1 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1489,(zp true [14,21,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 1 (by decide)),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.2⟩,⟨Z1004,(zp true [35,41] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1754,(zp true [19,61,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z309,(zb 42 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z309⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [7,19,62] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1967,(zp true [28,31,47] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,37] [16] 1 0 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1283 90),(zp true [11,21,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,(zp true [38,47,62] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2942,(zp false [3,33,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z807 78),(zp true [19,62] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [14,31,41] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 20 5 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1034,(zp true [38,41] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,31,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u87 Z346 87),(zb 51 2 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨(R u87 Z1189 87),(zp true [7,31,37] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2008,(zp true [28,47,62] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨Z2770,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z567,(zp true [11,14] [32] 0 1 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z567⟩,⟨Z1361,(zp true [11,31,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [21,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1594 u23 23),(zp true [14,47,61] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3274 64),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z162,(zb 29 0 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z162⟩,⟨(R u87 Z1082 87),(zp true [47,61] [32] 0 1 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1863,(zp true [21,47,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 57 2 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨(R Z1222 u23 23),(zp true [7,38,47] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2056,(zp true [31,38,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 Z2816 120),(zp false [3,18,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1410 u92 92),(zp true [11,41,61] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R u124 Z3099 124) u128 128),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z932,(zp true [28,35] [16] 1 0 (by decide)),Z932,Z932⟩,⟨(R u87 Z1615 87),(zp true [19,26,61] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u64 Z2449 64),(zp false [18,20] [40] 1 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3353,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 11 0 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨Z992,(zp true [31,38] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [19,35,62] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 37 1 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1112,(zp true [7,14,47] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,37,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2673 120),(zp false [51,53] [46] 0 1 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [7,14] [32] 0 1 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u120 Z1242 120),(zp true [11,19,41] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2095 120),(zp true [37,38,61] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z750,(zp true [19,21] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1507,(zp true [14,26,28] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3158,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 5 (by decide)),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z1008,(zp true [35,61] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1769,(zp true [21,26,61] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 44 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),(zp true [7,21,62] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1981,(zp true [28,35,61] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,6,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.1⟩,⟨Z1293,(zp true [11,26,61] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2205,(zp true [41,61,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R (R Z2968 u26 26) u60 60),(zp false [3,39,57] [] 0 0 (by decide)),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z815 78),(zp true [21,31] [32] 0 0 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [14,35,37] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.2.1.2.1.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3216 64),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 0 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R Z1039 u92 92),(zp true [38,61] [16] 1 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.1.2.1.1.1,(zp true [21,35,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2575,(zp false [24,53] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z356,(zb 53 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z356⟩,⟨(R u87 Z1193 87),(zp true [7,31,61] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,(zp true [31,35,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2774 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z589,(zp true [11,28] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1371,(zp true [11,35,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk43.2.2.1.2.2.2,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70) u92 92),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R Z904 u26 26),(zp true [26,31] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1603 87),(zp true [19,21,28] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.2.1.2.1.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3318,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,(zb 29 5 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),Z174⟩,⟨Z1096,(zp true [61,62] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨Z1881,(zp true [26,28,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2651 u56 56),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z388,(m.conC 0 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z388⟩,⟨(R (R Z1226 u23 23) u56 56),(zp true [7,41,61] [] 0 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2064,(zp true [31,47,61] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1419,(zp true [11,61,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [28,38] [16] 1 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1621,(zp true [19,28,37] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R Z2482 u128 128),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3375,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 6 4 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u87 Z967 87),(zp true [28,61] [16] 1 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1630,(zp true [19,31,35] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.1.1.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z185,(m.conC 11 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z185⟩,⟨Z1101,(zp true [7,11,31] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1887,(zp true [26,31,38] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u120 Z2660 120),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z401 u70 70),(m.conC 6 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z401 u70 70)⟩,⟨(R u120 (R u87 Z1231 87) 120),(zp true [11,14,19] [] 0 0 (by decide)),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u120 Z2081 120),(zp true [35,37,62] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u87 Z2833 87),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(zp true [14,37] [32] 0 1 (by decide)),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1466,(zp true [14,19,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 0 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z997,(zp true [31,61] [16] 1 0 (by decide)),Z997,Z997⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [19,38,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zb 38 3 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1125,(zp true [7,19,28] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1947,(zp true [26,47,61] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),(R u78 Z492 78)⟩,⟨Z1254,(zp true [11,21,28] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [37,47,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z773,(zp true [19,37] [32] 0 1 (by decide)),Z773,Z773⟩,⟨(R Z1515 u94 94),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3176,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 18 5 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1019,(zp true [37,41] [16] 1 0 (by decide)),Z1019,Z1019⟩,⟨Z1781,(zp true [21,28,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 47 2 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R u87 Z1182 87),(zp true [7,26,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1992 u70 70),(zp true [28,38,47] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2758 u56 56),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,61] [16] 1 0 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.1⟩,⟨(R u90 Z1353 90),(zp true [11,28,41] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 Z2975 124),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z828,(zp true [21,37] [32] 0 1 (by decide)),Z828,Z828⟩,⟨Z1578,(zp true [14,37,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,30] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z141,(zb 27 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z141⟩,⟨(R Z1064 u23 23),(zp true [41,47] [16] 1 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1850,(zp true [21,38,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z365,(zb 54 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z365⟩,⟨(R u87 Z1199 87),(zp true [7,35,61] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2047,(zp true [31,37,41] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2785,(zp false [3,18,23] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R Z614 u92 92),(zp true [11,38] [16] 1 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1386,(zp true [11,37,47] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u90 Z920 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1608,(zp true [19,21,41] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3323,(zp false [6,17,53] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 7 3 (by decide)),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R u87 Z979 87),(zp true [31,35] [16] 1 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1638 64),(zp true [19,31,47] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zb 35 0 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z190⟩,⟨Z1105,(zp true [7,11,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk45.1.1.2.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u124 (R u120 Z2665 120) 124),(zp false [33,39] [40] 1 0 (by decide)),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 63 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1235 87),(zp true [11,14,61] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2086,(zp true [35,41,47] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u120 Z2872 120),(zp false [3,23,51] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [14,47] [16] 0 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1472,(zp true [14,21,35] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 4 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1001,(zp true [35,37] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1731,(zp true [19,41,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(zp false [20,54] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,(zb 41 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z300⟩,⟨(R Z1143 u94 94),(zp true [7,19,41] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,(zp true [28,31,37] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R u90 Z501 90)⟩,⟨(R Z1278 u26 26),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,(zp true [38,41,61] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z804 78),(zp true [19,61] [16] 1 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1523,(zp true [14,31,35] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3205 u128 128),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 20 2 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1027,(zp true [37,61] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨bk43.1.1.2.2.1.2,(zp true [21,31,41] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 48 4 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),(zp true [7,28,61] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,(zp true [28,41,61] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2763 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,62] [32] 0 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,31,35] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,24] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z2984 124),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,47] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1585,(zp true [14,41,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3263,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z159,(zb 27 5 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z159⟩,⟨(R u87 Z1070 87),(zp true [41,62] [16] 1 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1859,(zp true [21,41,61] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(m.conC 9 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z375 u16 16)⟩,⟨Z1213,(zp true [7,37,61] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2051,(zp true [31,38,41] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [3,18,33] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1407 u92 92),(zp true [11,38,61] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z924 90),(zp true [26,62] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u87 Z1612 87),(zp true [19,26,28] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,33] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3328,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 2 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨Z989,(zp true [31,38] [16] 0 0 (by decide)),Z989,Z989⟩,⟨Z1659,(zp true [19,35,41] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 35 5 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1109,(zp true [7,14,26] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk109.1.1.2.1.1,(zp true [26,37,41] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u124 Z2669 124),(zp false [33,57] [40] 1 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z459,(zp true [7,11] [16] 1 0 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),Z459⟩,⟨Z1239,(zp true [11,19,31] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R u120 Z2091 120),(zp true [35,47,62] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2879 120),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [14,61] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1492,(zp true [14,21,47] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 2 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.1⟩,⟨Z1005,(zp true [35,47] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1755,(zp true [21,26,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,24] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z315,(zb 42 2 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z315⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [7,21,31] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1969,(zp true [28,31,61] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z512,(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z512⟩,⟨(R u90 Z1284 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2202,(zp true [38,61,62] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2946,(zp false [3,39,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z809,(zp true [21,28] [32] 0 1 (by decide)),Z809,Z809⟩,⟨(R Z1541 u26 26),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3209 u94 94),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 0 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R Z1036 u92 92),(zp true [38,47] [16] 1 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,35,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z348,(zb 51 3 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z348⟩,⟨(R u87 Z1190 87),(zp true [7,31,38] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(zp true [28,61,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2771 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z579,(zp true [11,21] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1362,(zp true [11,31,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u90 Z2990 90),(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [21,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1600 87),(zp true [14,47,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u64 Z3280 64),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z164,(zb 29 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z164⟩,⟨(R u87 Z1083 87),(zp true [47,62] [16] 1 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1875,(zp true [21,61,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2626,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z384,(zb 57 3 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z384⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [7,38,61] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2058,(zp true [31,41,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [3,18,54] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,21] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1411 u92 92),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z936,(zp true [28,35] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u87 Z1616 87),(zp true [19,26,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2457 u16 16),(zp false [18,23] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 1 (by decide)),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨Z993,(zp true [31,41] [16] 1 0 (by decide)),Z993,Z993⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [19,37,41] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 37 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1113,(zp true [7,14,61] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,38,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u124 Z2674 124),(zp false [51,54] [46] 0 1 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7,19] [16] 1 0 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u120 Z1243 120),(zp true [11,19,47] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2097,(zp true [37,38,62] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z752,(zp true [19,26] [16] 1 0 (by decide)),Z752,Z752⟩,⟨Z1509,(zp true [14,26,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 Z3162 64),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 0 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z1009,(zp true [35,62] [16] 1 0 (by decide)),Z1009,Z1009⟩,⟨Z1775,(zp true [21,26,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z328,(zb 44 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z328⟩,⟨(R u87 Z1178 87),(zp true [7,26,28] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1983,(zp true [28,35,62] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2731,(zp false [3,6,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨Z1306,(zp true [11,26,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2206,(zp true [47,61,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R (R Z2970 u26 26) u60 60),(zp false [3,51,54] [] 0 0 (by decide)),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z816 78),(zp true [21,31] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1572,(zp true [14,35,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(zp false [9,18] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3220 64),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 1 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R Z1040 u92 92),(zp true [38,61] [32] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,(zp true [21,37,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.2.1.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z357,(zb 53 1 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z357⟩,⟨(R u87 Z1194 87),(zp true [7,31,62] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2032,(zp true [31,35,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2775 120),(zp false [3,17,51] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,31] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1381,(zp true [11,35,47] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z905 u26 26),(zp true [26,35] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1604,(zp true [19,21,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,18] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3319,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z177,(zb 30 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z177⟩,⟨Z1097,(zp true [7,11,14] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1882,(zp true [26,28,61] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2652 u60 60),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z396,(m.conC 1 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),Z396⟩,⟨(R Z1227 u56 56),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2067,(zp true [31,47,62] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u120 Z2821 120),(zp false [3,20,30] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1421,(zp true [14,19,21] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [28,38] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1625,(zp true [19,28,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2484 u128 128),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3376,(zp false [6,33,39] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 6 5 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u87 Z968 87),(zp true [28,61] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u64 Z1632 64),(zp true [19,31,37] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.1.1.2.2.1,(zp false [18,33] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z186,(zb 33 2 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z186⟩,⟨Z1102,(zp true [7,11,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1888,(zp true [26,31,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2661 120),(zp false [30,33] [46] 0 1 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z402 u70 70),(zb 62 4 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z402 u70 70)⟩,⟨(R u87 Z1232 87),(zp true [11,14,21] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2082,(zp true [35,38,47] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u120 Z2867 120),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [14,38] [32] 0 1 (by decide)),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1467,(zp true [14,19,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z35,(zb 14 1 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z35⟩,⟨Z998,(zp true [31,61] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,38,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 38 5 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z269 u14 14)⟩,⟨Z1128,(zp true [7,19,31] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1955,(zp true [26,47,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,28] [16] 1 0 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u78 Z496 78)⟩,⟨Z1267,(zp true [11,21,31] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [37,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2893,(zp false [3,30,33] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z774,(zp true [19,38] [32] 0 1 (by decide)),Z774,Z774⟩,⟨(R Z1516 u94 94),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3183,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 19 3 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z1021,(zp true [37,41] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1782,(zp true [21,31,35] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 47 3 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨(R u87 Z1183 87),(zp true [7,28,31] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1993 u70 70),(zp true [28,38,61] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2759,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,61] [32] 0 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.1⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [11,28,47] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk43.1.2.2.1.1,(zp false [3,18] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,38] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1579,(zp true [14,37,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z150,(zb 27 1 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),Z150⟩,⟨(R Z1065 u23 23),(zp true [41,47] [32] 0 1 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1853,(zp true [21,38,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z366,(zb 54 2 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z366⟩,⟨(R u87 Z1200 87),(zp true [7,35,62] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2048,(zp true [31,37,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2787,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1397,(zp true [11,37,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z921,(zp true [26,61] [16] 1 0 (by decide)),Z921,Z921⟩,⟨(R u87 Z1609 87),(zp true [19,21,47] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3324,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 7 5 (by decide)),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u87 Z980 87),(zp true [31,35] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1640 64),(zp true [19,31,61] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.2.2.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(zb 35 1 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z191⟩,⟨Z1106,(zp true [7,11,61] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk45.1.1.2.2.2.2,(zp true [26,35,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u120 Z2666 120),(zp false [33,39] [46] 0 1 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 63 5 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u120 (R u87 Z1236 87) 120),(zp true [11,14,62] [] 0 0 (by decide)),(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u120 Z2087 120),(zp true [35,41,61] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2873 120),(zp false [3,23,53] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(zp true [14,47] [32] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1473,(zp true [14,21,37] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 5 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨Z1002,(zp true [35,38] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1742,(zp true [19,47,61] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2522,(zp false [20,54] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z302,(zb 41 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z302⟩,⟨(R Z1144 u70 70),(zp true [7,19,47] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1964,(zp true [28,31,38] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [7,31] [32] 0 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1279 u26 26),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,(zp true [38,41,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z805 78),(zp true [19,61] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1528,(zp true [14,31,37] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 20 3 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1028,(zp true [37,62] [32] 0 1 (by decide)),Z1028,Z1028⟩,⟨bk43.1.1.2.2.1.1,(zp true [21,31,47] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 51 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1187 87),(zp true [7,28,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1997,(zp true [28,41,62] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R u120 Z2764 120),(zp false [3,17,20] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z559,(zp true [7,62] [32] 0 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z559⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [11,31,37] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,61] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1588,(zp true [14,41,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u64 Z3267 64),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨Z160,(zb 28 0 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z160⟩,⟨(R u87 Z1071 87),(zp true [41,62] [32] 0 1 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1861,(zp true [21,41,62] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 57 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z377 u16 16)⟩,⟨Z1215,(zp true [7,37,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2053,(zp true [31,38,47] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [3,18,39] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,61] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨(R u124 Z3080 124),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u90 Z926 90),(zp true [28,31] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1613 87),(zp true [19,26,31] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3339,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 4 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z990,(zp true [31,38] [16] 1 0 (by decide)),Z990,Z990⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp true [19,35,47] [] 0 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 36 5 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1110,(zp true [7,14,28] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.2.1,(zp true [26,37,47] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u124 (R u120 Z2671 120) 124),(zp false [39,53] [40] 1 0 (by decide)),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z463,(zp true [7,11] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z463⟩,⟨(R u120 Z1240 120),(zp true [11,19,35] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2092 120),(zp true [35,61,62] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2882 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [14,62] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(zp true [14,21,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 3 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1006,(zp true [35,47] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1756,(zp true [21,26,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z318,(zb 42 3 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z318⟩,⟨(R u87 Z1175 87),(zp true [7,21,47] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,(zp true [28,31,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,38] [16] 1 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨(R u90 Z1287 90),(zp true [11,26,31] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2203,(zp true [41,47,61] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2952,(zp false [3,39,53] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z811,(zp true [21,31] [16] 0 0 (by decide)),Z811,Z811⟩,⟨(R (R Z1542 u14 14) u26 26),(zp true [14,31,61] [] 0 0 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 23 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R Z1037 u92 92),(zp true [38,47] [32] 0 1 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z353,(zb 51 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z353⟩,⟨(R u87 Z1191 87),(zp true [7,31,41] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(zp true [31,35,37] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2772 120),(zp false [3,17,30] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,21] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,(zp true [11,31,61] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.1.1,(zp false [3,30] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u90 Z2991 90),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z883,(zp true [26,28] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1601,(zp true [14,61,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨Z172,(zb 29 2 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z172⟩,⟨Z1093,(zp true [47,62] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1876,(zp true [26,28,31] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2628,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z385,(m.conC 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z385⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [7,38,62] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2060,(zp true [31,41,61] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2818 120),(zp false [3,20,23] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,21] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1412,(zp true [11,47,61] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨Z944,(zp true [28,37] [16] 1 0 (by decide)),Z944,Z944⟩,⟨Z1617,(zp true [19,28,31] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2476,(zp false [18,23] [46] 0 1 (by decide)),Z2476,Z2476⟩,⟨Z3372,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 2 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Z994,(zp true [31,41] [32] 0 1 (by decide)),Z994,Z994⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(zp true [19,37,47] [] 0 0 (by decide)),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.1.1.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1114,(zp true [7,14,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1939,(zp true [26,38,61] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2681,(zp false [51,57] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [7,19] [32] 0 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u120 Z1245 120),(zp true [11,19,61] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [37,41,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u120 Z2889 120),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z755,(zp true [19,28] [16] 1 0 (by decide)),Z755,Z755⟩,⟨Z1510,(zp true [14,26,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 1 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z1010,(zp true [35,62] [32] 0 1 (by decide)),Z1010,Z1010⟩,⟨Z1778,(zp true [21,28,31] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,30] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z329 87),(m.conC 4 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z329 87)⟩,⟨(R u87 Z1179 87),(zp true [7,26,31] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1986,(zp true [28,37,47] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2734,(zp false [3,9,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,47] [16] 1 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨(R u90 Z1341 90),(zp true [11,28,31] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2971 u26 26),(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z817 78),(zp true [21,35] [16] 1 0 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1573,(zp true [14,35,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2329,(zp false [9,20] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3237,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 24 2 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R Z1041 u92 92),(zp true [38,61] [32] 0 1 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,(zp true [21,37,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z359,(zb 53 3 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z359⟩,⟨(R u87 Z1196 87),(zp true [7,35,37] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2043,(zp true [31,35,61] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2776 120),(zp false [3,17,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z596,(zp true [11,31] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1382,(zp true [11,35,61] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.1.2.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z906,(zp true [26,37] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1605,(zp true [19,21,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3320,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z178,(zb 30 2 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z178⟩,⟨Z1098,(zp true [7,11,21] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1884,(zp true [26,28,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2653 u56 56) u60 60),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z397,(zb 61 1 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z397⟩,⟨(R u87 Z1228 87),(zp true [7,47,61] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2076,(zp true [31,61,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u120 (R u87 Z2822 87) 120),(zp false [3,20,33] [] 0 0 (by decide)),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [14,35] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1430,(zp true [14,19,28] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,27] [40] 1 0 (by decide)) u70 70) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3105,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z959 u23 23),(zp true [28,41] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1626,(zp true [19,28,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2485 u128 128),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3378,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
