import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s25347 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13424771230766) (lf 3589) (lf 3589)) (node (lf 14641550885) (lf 14522670142502) (lf 14641550885) (lf 14641550885)) (node (lf 30922343558) (lf 9019451219403796) (lf 30922343558) (lf 30922343558)) (lf 32947153589)) (node (node (lf 11278859) (lf 47737884) (lf 11278859) (lf 11278859)) (node (lf 25682075303) (lf 17622166470718) (lf 25682075303) (lf 25682075303)) (node (lf 114327) (lf 9023988852385828) (lf 114327) (lf 114327)) (lf 9024618900871356)) (node (node (lf 14588969297028) (lf 34136456236) (lf 14588969297028) (lf 14588969297028)) (node (lf 25414690469) (lf 8175849306094600) (lf 25414690469) (lf 25414690469)) (node (lf 124647) (lf 8389846321647658) (lf 124647) (lf 124647)) (lf 203051)) (node (node (lf 84517) (lf 66123872) (lf 84517) (lf 84517)) (node (lf 8202775069) (lf 8316999649232908) (lf 8202775069) (lf 8202775069)) (node (lf 16805844557) (lf 9023442317793340) (lf 16805844557) (lf 16805844557)) (lf 213345))) (node (node (node (lf 83603) (lf 55658068) (lf 83603) (lf 83603)) (node (lf 25413638827) (lf 14525087119402) (lf 25413638827) (lf 25413638827)) (node (lf 11688645605230604) (lf 6907566392101924) (lf 11688645605230604) (lf 11688645605230604)) (lf 126647)) (node (node (lf 9434640312965636) (lf 23126890526) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 8386960926002318) (lf 5991119685426184) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 63051) (lf 6697285060158502) (lf 63051) (lf 63051)) (lf 9024756338244798)) (node (node (lf 78361) (lf 24474840116) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 6624851241478156) (lf 8470160935) (lf 8470160935)) (node (lf 26511909) (lf 8386823469955120) (lf 26511909) (lf 26511909)) (lf 220469)) (node (node (lf 13838864935) (lf 17622152314888) (lf 13838864935) (lf 13838864935)) (node (lf 33872508084) (lf 6626363338413070) (lf 33872508084) (lf 33872508084)) (lf 17074802255) (lf 203117))) (node (node (node (lf 51712645) (lf 21246262296) (lf 51712645) (lf 51712645)) (node (lf 6626779844921484) (lf 14525357128752) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 6128983214411523092) (lf 6908253586874404) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17625267687640)) (node (node (lf 37558921) (lf 33864349726) (lf 37558921) (lf 37558921)) (node (lf 5514450355327091730) (lf 9018487536109576) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 104091) (lf 8389845784776742) (lf 104091) (lf 104091)) (lf 198921)) (node (node (lf 41760395) (lf 47749174) (lf 41760395) (lf 41760395)) (node (lf 93877) (lf 6203875723856908) (lf 93877) (lf 93877)) (node (lf 61197991) (lf 8601228238968880) (lf 61197991) (lf 61197991)) (lf 202053)) (node (node (lf 14105727527) (lf 12938342332430) (lf 14105727527) (lf 14105727527)) (node (lf 34275686071) (lf 6274108103346196) (lf 34275686071) (lf 34275686071)) (lf 62771889) (lf 211325))) (node (node (node (lf 52240007) (lf 14588952221720) (lf 52240007) (lf 52240007)) (node (lf 14911036943) (lf 14526165583932) (lf 14911036943) (lf 14911036943)) (node (lf 61011) (lf 8386821859342372) (lf 61011) (lf 61011)) (lf 129661)) (node (node (lf 7400970914441363) (lf 55617576) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8201201173) (lf 6626774849970184) (lf 8201201173) (lf 8201201173)) (node (lf 48719) (lf 9019316733239338) (lf 48719) (lf 48719)) (lf 215325)) (node (node (lf 15281266963598) (lf 55617608) (lf 15281266963598) (lf 15281266963598)) (node (lf 25416263339) (lf 8174887770284044) (lf 25416263339) (lf 25416263339)) (node (lf 120427) (lf 9023578414570546) (lf 120427) (lf 120427)) (lf 211285)) (node (node (lf 25144153739) (lf 14523474927652) (lf 25144153739) (lf 25144153739)) (node (lf 102083) (lf 6626364143719444) (lf 102083) (lf 102083)) (lf 65923827) (lf 42807320)))) (node (node (node (node (lf 69253) (lf 47269428) (lf 69253) (lf 69253)) (node (lf 8200149541) (lf 15349719791654) (lf 8200149541) (lf 8200149541)) (node (lf 11547632701049864) (lf 9020138414176276) (lf 11547632701049864) (lf 11547632701049864)) (lf 64342741)) (node (node (lf 44898955) (lf 38940) (lf 44898955) (lf 44898955)) (node (lf 32123999911) (lf 16799286225004) (lf 32123999911) (lf 32123999911)) (node (lf 25473621) (lf 8174478943081510) (lf 25473621) (lf 25473621)) (lf 9024618093459644)) (node (node (lf 14592728181380) (lf 24473267246) (lf 14592728181380) (lf 14592728181380)) (node (lf 32930883221) (lf 9023160460562440) (lf 32930883221) (lf 32930883221)) (node (lf 120483) (lf 9023439901874218) (lf 120483) (lf 120483)) (lf 216367)) (node (node (lf 5263726381305709572) (lf 14521856968712) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16793237021) (lf 9023160997433356) (lf 16793237021) (lf 16793237021)) (node (lf 12814616116631596) (lf 8600955240108094) (lf 12814616116631596) (lf 12814616116631596)) (lf 220075))) (node (node (node (lf 3412485) (lf 49219) (lf 3412485) (lf 3412485)) (node (lf 31855040165) (lf 14526160865322) (lf 31855040165) (lf 31855040165)) (node (lf 11759152057324558) (lf 8596416264948772) (lf 11759152057324558) (lf 11759152057324558)) (lf 66973367)) (node (node (lf 73231) (lf 7471065300229150) (lf 73231) (lf 73231)) (node (lf 20897309677608) (lf 5780425768183816) (lf 20897309677608) (lf 20897309677608)) (node (lf 114397) (lf 6909078489036838) (lf 114397) (lf 114397)) (lf 17347443297)) (node (node (lf 40185481) (lf 47224884) (lf 40185481) (lf 40185481)) (node (lf 10915272581729302) (lf 9017388561344524) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 61196965) (lf 8316592164207664) (lf 61196965) (lf 61196965)) (lf 220471)) (node (node (lf 31052357287) (lf 14523468636172) (lf 31052357287) (lf 31052357287)) (node (lf 8471211567) (lf 8315625528123406) (lf 8471211567) (lf 8471211567)) (lf 62772911) (lf 205711))) (node (node (node (lf 43330181) (lf 23393754136) (lf 43330181) (lf 43330181)) (node (lf 8316454338906252) (lf 16247773255728) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 32941386389) (lf 8597103459721252) (lf 32941386389) (lf 32941386389)) (lf 33355323)) (node (node (lf 73353) (lf 47212584) (lf 73353) (lf 73353)) (node (lf 32662973107) (lf 6626087655197704) (lf 32662973107) (lf 32662973107)) (node (lf 25475661) (lf 8601226896791590) (lf 25475661) (lf 25475661)) (lf 199949)) (node (node (lf 12803069781130) (lf 33870641206) (lf 12803069781130) (lf 12803069781130)) (node (lf 95803) (lf 8385306809617420) (lf 95803) (lf 95803)) (node (lf 64868007) (lf 6697973865543730) (lf 64868007) (lf 64868007)) (lf 213321)) (node (node (lf 14103628297) (lf 14521860114452) (lf 14103628297) (lf 14103628297)) (node (lf 25683648159) (lf 8174064210298900) (lf 25683648159) (lf 25683648159)) (lf 121577) (lf 217469))) (node (node (node (lf 70153) (lf 24441802780) (lf 70153) (lf 70153)) (node (lf 8468059663) (lf 16247776401468) (lf 8468059663) (lf 8468059663)) (node (lf 60951) (lf 8175853064191012) (lf 60951) (lf 60951)) (lf 16807942717)) (node (node (lf 11416121877) (lf 28476215336) (lf 11416121877) (lf 11416121877)) (node (lf 15717393941) (lf 8385993467518984) (lf 15717393941) (lf 15717393941)) (node (lf 114335) (lf 6909079025907754) (lf 114335) (lf 114335)) (lf 220447)) (node (node (lf 25443869) (lf 40012) (lf 25443869) (lf 25443869)) (node (lf 25684694683) (lf 9019312706707468) (lf 25684694683) (lf 25684694683)) (node (lf 29152811) (lf 8316593774820412) (lf 29152811) (lf 29152811)) (lf 218453)) (node (node (lf 6556273527833738) (lf 14525085546532) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 13576213061) (lf 6274932737073172) (lf 13576213061) (lf 13576213061)) (lf 125557) (lf 17948)))) (node (node (node (node (lf 99973) (lf 48842298) (lf 99973) (lf 99973)) (node (lf 14645748269) (lf 16385209588774) (lf 14645748269) (lf 14645748269)) (node (lf 31460263050) (lf 9023162071175188) (lf 31460263050) (lf 31460263050)) (lf 34021427893)) (node (node (lf 53302923) (lf 66123804) (lf 53302923) (lf 53302923)) (node (lf 25681546895) (lf 17624993693812) (lf 25681546895) (lf 25681546895)) (node (lf 25473561) (lf 6697147621204006) (lf 25473561) (lf 25473561)) (lf 6886012574028577854)) (node (node (lf 40185491) (lf 45649966) (lf 40185491) (lf 40185491)) (node (lf 47532693) (lf 9023985094289416) (lf 47532693) (lf 47532693)) (node (lf 30724709) (lf 6908392636441648) (lf 30724709) (lf 30724709)) (lf 203057)) (node (node (lf 30783392389) (lf 14523467587592) (lf 30783392389) (lf 30783392389)) (node (lf 16793229853) (lf 5851894829828110) (lf 16793229853) (lf 16793229853)) (node (lf 34019333805) (lf 9023580830489668) (lf 34019333805) (lf 34019333805)) (lf 209251))) (node (node (node (lf 9705989) (lf 66160252) (lf 9705989) (lf 9705989)) (node (lf 23801973389) (lf 16383600024618) (lf 23801973389) (lf 23801973389)) (node (lf 109267) (lf 6696735035905060) (lf 109267) (lf 109267)) (lf 126697)) (node (node (lf 41754251) (lf 24469072926) (lf 41754251) (lf 41754251)) (node (lf 46489261) (lf 9017388024473608) (lf 46489261) (lf 46489261)) (node (lf 113307) (lf 8597928361883686) (lf 113307) (lf 113307)) (lf 131837)) (node (node (lf 14863981684872) (lf 33870116916) (lf 14863981684872) (lf 14863981684872)) (node (lf 64843443) (lf 6625950753114124) (lf 64843443) (lf 64843443)) (node (lf 64342725) (lf 8317004481071152) (lf 64342725) (lf 64342725)) (lf 219451)) (node (node (lf 15829952974498) (lf 14525347691532) (lf 15829952974498) (lf 15829952974498)) (node (lf 17062196783) (lf 8316450161850382) (lf 17062196783) (lf 17062196783)) (lf 34288293551) (lf 199029))) (node (node (node (lf 10228231) (lf 39882776) (lf 10228231) (lf 10228231)) (node (lf 8468586027) (lf 12943174170674) (lf 8468586027) (lf 8468586027)) (node (lf 8600134121530516) (lf 6908391025828900) (lf 8600134121530516) (lf 8600134121530516)) (lf 66451179)) (node (node (lf 90765) (lf 47737896) (lf 90765) (lf 90765)) (node (lf 32664022707) (lf 9018624975064072) (lf 32664022707) (lf 32664022707)) (node (lf 32815701) (lf 9023989120821286) (lf 32815701) (lf 32815701)) (lf 208141)) (node (node (lf 8194894349) (lf 28502960186) (lf 8194894349) (lf 8194894349)) (node (lf 8202774043) (lf 6907838048785420) (lf 8202774043) (lf 8202774043)) (node (lf 14119899689) (lf 9020142440708146) (lf 14119899689) (lf 14119899689)) (lf 215373)) (node (node (lf 14376787499) (lf 14523470733332) (lf 14376787499) (lf 14376787499)) (node (lf 13150432353438) (lf 6274245542300692) (lf 13150432353438) (lf 13150432353438)) (lf 131817) (lf 213375))) (node (node (node (lf 4758337233296296964) (lf 34124353564) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14914706983) (lf 17617452574268) (lf 14914706983) (lf 14914706983)) (node (lf 111303) (lf 8317002870458404) (lf 111303) (lf 111303)) (lf 6849877879488034876)) (node (node (lf 4973805503337735172) (lf 24472742956) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15717386773) (lf 9019449608791048) (lf 15717386773) (lf 15717386773)) (node (lf 54887) (lf 8597928898754602) (lf 54887) (lf 54887)) (lf 204069)) (node (node (lf 18979) (lf 66649164) (lf 18979) (lf 18979)) (node (lf 6697975103968410) (lf 6909074999375884) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 62248619) (lf 8387374836385852) (lf 62248619) (lf 62248619)) (lf 214359)) (node (node (lf 8245948290253962) (lf 15971281588260) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5840189336935760900) (lf 8174888844025876) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 16807930421) (lf 41436702)))) (node (node (node (node (lf 99975) (lf 83532) (lf 99975) (lf 99975)) (node (lf 14641547789) (lf 12117466701866) (lf 14641547789) (lf 14641547789)) (node (lf 11688645605233732) (lf 6203878945082404) (lf 11688645605233732) (lf 11688645605233732)) (lf 33353271)) (node (node (lf 10346576397) (lf 12528165343262) (lf 10346576397) (lf 10346576397)) (node (lf 6697148857535630) (lf 6202088480577544) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 111257) (lf 8385997494050854) (lf 111257) (lf 111257)) (lf 34560931519)) (node (node (lf 48049811) (lf 45662254) (lf 48049811) (lf 48049811)) (node (lf 32932981413) (lf 8383657542163468) (lf 32932981413) (lf 32932981413)) (node (lf 28625477) (lf 6697973597108272) (lf 28625477) (lf 28625477)) (lf 197939)) (node (node (lf 15692243223684) (lf 15349980363784) (lf 15692243223684) (lf 15692243223684)) (node (lf 34006726325) (lf 9018488341415950) (lf 34006726325) (lf 34006726325)) (node (lf 34019330733) (lf 9023997979191400) (lf 34019330733) (lf 34019330733)) (lf 207209))) (node (node (node (lf 18106885) (lf 33874049096) (lf 18106885) (lf 18106885)) (node (lf 25412586125) (lf 14523746509872) (lf 25412586125) (lf 25412586125)) (node (lf 109141) (lf 9018903611069476) (lf 109141) (lf 109141)) (lf 125657)) (node (node (lf 45956751) (lf 41457694) (lf 45956751) (lf 45956751)) (node (lf 91699) (lf 6625950216243208) (lf 91699) (lf 91699)) (node (lf 108235) (lf 8316590822030374) (lf 108235) (lf 108235)) (lf 206083)) (node (node (lf 7616011) (lf 17341499883572) (lf 7616011) (lf 7616011)) (node (lf 64843431) (lf 8314800625960972) (lf 64843431) (lf 64843431)) (node (lf 29151847) (lf 8389847126954032) (lf 29151847) (lf 29151847)) (lf 209815)) (node (node (lf 6587436581) (lf 14522663851022) (lf 6587436581) (lf 6587436581)) (node (lf 17062194719) (lf 8390117441460238) (lf 17062194719) (lf 17062194719)) (lf 67493613) (lf 203659))) (node (node (node (lf 43848327) (lf 39895064) (lf 43848327) (lf 43848327)) (node (lf 6589009423) (lf 15972895871026) (lf 6589009423) (lf 6589009423)) (node (lf 45639) (lf 6697971986495524) (lf 45639) (lf 45639)) (lf 66975419)) (node (node (lf 40708755) (lf 24989692968) (lf 40708755) (lf 40708755)) (node (lf 8527424074368146) (lf 6907837511914504) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 32815645) (lf 6908254392180778) (lf 32815645) (lf 32815645)) (lf 213273)) (node (node (lf 16530959) (lf 8881055292500026) (lf 16530959) (lf 16530959)) (node (lf 25685227187) (lf 9018900389843980) (lf 25685227187) (lf 25685227187)) (node (lf 24753131261992) (lf 8389847395389490) (lf 24753131261992) (lf 24753131261992)) (lf 215375)) (node (node (lf 5372024290913567754) (lf 17622155460628) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17480430476446) (lf 8174201649253396) (lf 17480430476446) (lf 17480430476446)) (lf 17624191848624) (lf 221567))) (node (node (node (lf 40178309) (lf 14591636559900) (lf 40178309) (lf 40178309)) (node (lf 5444222897720151054) (lf 15972899016766) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 126675) (lf 8600951750447140) (lf 126675) (lf 126675)) (lf 34560404157)) (node (node (lf 24333593221) (lf 45128748) (lf 24333593221) (lf 24333593221)) (node (lf 49638067) (lf 8316449356544008) (lf 49638067) (lf 49638067)) (node (lf 120549) (lf 9020278805920810) (lf 120549) (lf 120549)) (lf 202023)) (node (node (lf 84643) (lf 66649166) (lf 84643) (lf 84643)) (node (lf 8809037429298330) (lf 8597924872222732) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 65918635) (lf 8600954971672636) (lf 65918635) (lf 65918635)) (lf 218459)) (node (node (lf 6588487181) (lf 16383598451748) (lf 6588487181) (lf 6588487181)) (node (lf 15696546595972) (lf 6626913899537428) (lf 15696546595972) (lf 15696546595972)) (lf 64349909) (lf 83496))))) (node (node (node (node (node (lf 5637) (lf 45696558) (lf 5637) (lf 5637)) (node (lf 8199099917) (lf 15347303863334) (lf 8199099917) (lf 8199099917)) (node (lf 14112033289) (lf 8175713477752852) (lf 14112033289) (lf 14112033289)) (lf 66448101)) (node (node (lf 11279883) (lf 48788508) (lf 11279883) (lf 11279883)) (node (lf 32124526247) (lf 16798746208360) (lf 32124526247) (lf 32124526247)) (node (lf 126663) (lf 6204154091426854) (lf 126663) (lf 126663)) (lf 9024618900863164)) (node (node (lf 14592728181394) (lf 23105409068) (lf 14592728181394) (lf 14592728181394)) (node (lf 25414690453) (lf 8386955540200456) (lf 25414690453) (lf 25414690453)) (node (lf 118467) (lf 8600952555753514) (lf 118467) (lf 118467)) (lf 207147)) (node (node (lf 7125357093) (lf 66649184) (lf 7125357093) (lf 7125357093)) (node (lf 16793237045) (lf 8387368393934860) (lf 16793237045) (lf 16793237045)) (node (lf 16805841485) (lf 9023579756747836) (lf 16805841485) (lf 16805841485)) (lf 215393))) (node (node (node (lf 99987) (lf 55674452) (lf 99987) (lf 99987)) (node (lf 31856089771) (lf 15349720840234) (lf 31856089771) (lf 31856089771)) (node (lf 14918915599) (lf 8174203796737060) (lf 14918915599) (lf 14918915599)) (lf 66973427)) (node (node (lf 45423243) (lf 6415534129699870) (lf 45423243) (lf 45423243)) (node (lf 90673) (lf 6202225919532040) (lf 90673) (lf 90673)) (node (lf 38427) (lf 8175028698899494) (lf 38427) (lf 38427)) (lf 9024755801373886)) (node (node (lf 6564361) (lf 25011713076) (lf 6564361) (lf 6564361)) (node (lf 10911423350197270) (lf 6695219986180108) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 62247653) (lf 8597929704060976) (lf 62247653) (lf 62247653)) (lf 210231)) (node (node (lf 5299825134215644166) (lf 14521858017292) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33872508076) (lf 8174475721856014) (lf 33872508076) (lf 33872508076)) (lf 17074789935) (lf 207213))) (node (node (node (lf 39131781) (lf 39866392) (lf 39131781) (lf 39131781)) (node (lf 8316454742348964) (lf 15349990849584) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 29181184661) (lf 8174890991509540) (lf 29181184661) (lf 29181184661)) (lf 128635)) (node (node (lf 46472845) (lf 34132786206) (lf 46472845) (lf 46472845)) (node (lf 5516420680164066322) (lf 5992768952880136) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 128667) (lf 8600952018882598) (lf 128667) (lf 128667)) (lf 206089)) (node (node (lf 49102491) (lf 47750198) (lf 49102491) (lf 49102491)) (node (lf 93849) (lf 6626088192068620) (lf 93849) (lf 93849)) (node (lf 64872167) (lf 9023440707180592) (lf 64872167) (lf 64872167)) (lf 206149)) (node (node (lf 14103629321) (lf 15349713500174) (lf 14103629321) (lf 14103629321)) (node (lf 25684696735) (lf 6625951826855956) (lf 25684696735) (lf 25684696735)) (lf 131823) (lf 212349))) (node (node (node (lf 43855495) (lf 21216902172) (lf 43855495) (lf 43855495)) (node (lf 8468059687) (lf 15350799304764) (lf 8468059687) (lf 8468059687)) (node (lf 42519) (lf 8597928093448228) (lf 42519) (lf 42519)) (lf 17346914925)) (node (node (lf 76309) (lf 49192) (lf 76309) (lf 76309)) (node (lf 15719492147) (lf 6697143594672136) (lf 15719492147) (lf 15719492147)) (node (lf 65119) (lf 6626916852327466) (lf 65119) (lf 65119)) (lf 218397)) (node (node (lf 15281266961550) (lf 49224) (lf 15281266961550) (lf 15281266961550)) (node (lf 25416263323) (lf 8315625259687948) (lf 25416263323) (lf 25416263323)) (node (lf 29153899) (lf 9023990731434034) (lf 29153899) (lf 29153899)) (lf 212309)) (node (node (lf 31590275755) (lf 15348108648484) (lf 31590275755) (lf 31590275755)) (node (lf 104131) (lf 8174476527162388) (lf 104131) (lf 104131)) (lf 64349875) (lf 39880216)))) (node (node (node (node (lf 71301) (lf 51210292) (lf 71301) (lf 71301)) (node (lf 6588484109) (lf 15349988228134) (lf 6588484109) (lf 6588484109)) (node (lf 11547632701048840) (lf 8175850916707348) (lf 11547632701048840) (lf 11547632701048840)) (lf 64342709)) (node (node (lf 53287563) (lf 39964) (lf 53287563) (lf 53287563)) (node (lf 25681548943) (lf 17623919951980) (lf 25681548943) (lf 25681548943)) (node (lf 23374409) (lf 9018903879504934) (lf 23374409) (lf 23374409)) (lf 130687)) (node (node (lf 77335) (lf 8949360842271790) (lf 77335) (lf 77335)) (node (lf 49638053) (lf 8601222870259720) (lf 49638053) (lf 49638053)) (node (lf 8530729332999330) (lf 9023989657692202) (lf 8530729332999330) (lf 8530729332999330)) (lf 220463)) (node (node (lf 24338844293) (lf 15346490689544) (lf 24338844293) (lf 24338844293)) (node (lf 8201198109) (lf 8601223407130636) (lf 8201198109) (lf 8201198109)) (node (lf 6561611424266754092) (lf 9023167708319806) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 197987))) (node (node (node (lf 9703941) (lf 99936) (lf 9703941) (lf 9703941)) (node (lf 31859235499) (lf 15971283161130) (lf 31859235499) (lf 31859235499)) (node (lf 11759152057322510) (lf 9018628733160484) (lf 11759152057322510) (lf 11759152057322510)) (lf 64868023)) (node (node (lf 10615528971) (lf 8948808938970142) (lf 10615528971) (lf 10615528971)) (node (lf 40815057964) (lf 5850794512885768) (lf 40815057964) (lf 40815057964)) (node (lf 113363) (lf 8175715893671974) (lf 113363) (lf 113363)) (lf 67501821)) (node (node (lf 40184457) (lf 47225908) (lf 40184457) (lf 40184457)) (node (lf 50163379) (lf 5851894561392652) (lf 50163379) (lf 50163379)) (node (lf 64346853) (lf 8386960908909616) (lf 64346853) (lf 64346853)) (lf 210235)) (node (node (lf 31050256007) (lf 15348102357004) (lf 31050256007) (lf 31050256007)) (node (lf 8471211551) (lf 9019312975142926) (lf 8471211551) (lf 8471211551)) (lf 66969319) (lf 209263))) (node (node (node (lf 51718789) (lf 24199063576) (lf 51718789) (lf 51718789)) (node (lf 8316454742345868) (lf 16385212210224) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 32939281045) (lf 9019315927932964) (lf 32939281045) (lf 32939281045)) (lf 32298555)) (node (node (lf 90767) (lf 24178092072) (lf 90767) (lf 90767)) (node (lf 32664021683) (lf 6696456399899656) (lf 32664021683) (lf 32664021683)) (node (lf 32817757) (lf 9023439365003302) (lf 32817757) (lf 32817757)) (lf 203021)) (node (node (lf 3899402765) (lf 34139077686) (lf 3899402765) (lf 3899402765)) (node (lf 8471737907) (lf 6204150601765900) (lf 8471737907) (lf 8471737907)) (node (lf 60657319) (lf 8175717504284722) (lf 60657319) (lf 60657319)) (lf 214345)) (node (node (lf 14105727497) (lf 15346493835284) (lf 14105727497) (lf 14105727497)) (node (lf 34275684015) (lf 8314801699702804) (lf 34275684015) (lf 34275684015)) (lf 62247601) (lf 219517))) (node (node (node (lf 9808654857) (lf 24979722268) (lf 9808654857) (lf 9808654857)) (node (lf 14914706987) (lf 16385215355964) (lf 14914706987) (lf 14914706987)) (node (lf 6165082517612825622) (lf 8316590553594916) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6849983639570143324)) (node (node (lf 11415071237) (lf 28476217384) (lf 11415071237) (lf 11415071237)) (node (lf 8201194005) (lf 9019312169836552) (lf 8201194005) (lf 8201194005)) (node (lf 33866329) (lf 8175716430542890) (lf 33866329) (lf 33866329)) (lf 198949)) (node (node (lf 25443865) (lf 55617612) (lf 25443865) (lf 25443865)) (node (lf 33738815147) (lf 6697281570497548) (lf 33738815147) (lf 33738815147)) (node (lf 62773995) (lf 9020281221839932) (lf 62773995) (lf 62773995)) (lf 221525)) (node (node (lf 8245948290520738) (lf 15349719267364) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 10353936901) (lf 6626776460582932) (lf 10353936901) (lf 10353936901)) (lf 16807945781) (lf 83484)))) (node (node (node (node (lf 71303) (lf 51213370) (lf 71303) (lf 71303)) (node (lf 14642600461) (lf 16797526452262) (lf 14642600461) (lf 14642600461)) (node (lf 10354461197) (lf 9023436949084180) (lf 10354461197) (lf 10354461197)) (lf 34021419701)) (node (node (lf 7118946179815563) (lf 66649116) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32128196263) (lf 5779876012365832) (lf 32128196263) (lf 32128196263)) (node (lf 23368217) (lf 6908253855309862) (lf 23368217) (lf 23368217)) (lf 6886012574026480702)) (node (node (lf 41759383) (lf 45652014) (lf 41759383) (lf 41759383)) (node (lf 64318117) (lf 5850382732893196) (lf 64318117) (lf 64318117)) (node (lf 27576901) (lf 8175030041076784) (lf 27576901) (lf 27576901)) (lf 204081)) (node (node (lf 12392634598532) (lf 15348101308424) (lf 12392634598532) (lf 12392634598532)) (node (lf 11122461266434076) (lf 5992632319232014) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 66444005) (lf 9023448223373416) (lf 66444005) (lf 66444005)) (lf 199017))) (node (node (node (lf 18094597) (lf 66668158) (lf 18094597) (lf 18094597)) (node (lf 31856089765) (lf 16385210637354) (lf 31856089765) (lf 31856089765)) (node (lf 108227) (lf 6907841270010916) (lf 108227) (lf 108227)) (lf 131829)) (node (node (lf 45948555) (lf 25005945886) (lf 45948555) (lf 45948555)) (node (lf 46489261) (lf 5851894024521736) (lf 46489261) (lf 46489261)) (node (lf 114379) (lf 9020140830095398) (lf 114379) (lf 114379)) (lf 199555)) (node (node (lf 79387) (lf 34138553396) (lf 79387) (lf 79387)) (node (lf 50163367) (lf 6696319497816076) (lf 50163367) (lf 50163367)) (node (lf 64342693) (lf 8598479459878960) (lf 64342693) (lf 64342693)) (lf 220475)) (node (node (lf 15828877395078) (lf 15349981412364) (lf 15828877395078) (lf 15828877395078)) (node (lf 17062196767) (lf 8386818906552334) (lf 17062196767) (lf 17062196767)) (lf 34288291503) (lf 202101))) (node (node (node (lf 10231303) (lf 39884824) (lf 10231303) (lf 10231303)) (node (lf 6589011471) (lf 12943177316402) (lf 6589011471) (lf 6589011471)) (node (lf 8599858840176788) (lf 8175028430464036) (lf 8599858840176788) (lf 8599858840176788)) (lf 66451131)) (node (node (lf 90761) (lf 24452820008) (lf 90761) (lf 90761)) (node (lf 6556824359486610) (lf 6204150064894984) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 24422941) (lf 6274935689863210) (lf 24422941) (lf 24422941)) (lf 205077)) (node (node (lf 5119330265992800268) (lf 48807994) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16524801587) (lf 8174475453420556) (lf 16524801587) (lf 16524801587)) (node (lf 24753131276360) (lf 8175854943239218) (lf 24753131276360) (lf 24753131276360)) (lf 216397)) (node (node (lf 5370334616419582986) (lf 14523739169812) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17480431529134) (lf 6626089265810452) (lf 17480431529134) (lf 17480431529134)) (lf 67490481) (lf 215423))) (node (node (node (lf 9293627408781830) (lf 12392604915740) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 14910508559) (lf 17620555333692) (lf 14910508559) (lf 14910508559)) (node (lf 126681) (lf 8598477849266212) (lf 126681) (lf 126681)) (lf 34023009005)) (node (node (lf 4974933052512019460) (lf 25009615916) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 10844766129644580) (lf 6697968228399112) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 58987) (lf 9020141366966314) (lf 58987) (lf 58987)) (lf 207141)) (node (node (lf 20003) (lf 55617614) (lf 20003) (lf 20003)) (node (lf 8809175004832938) (lf 8175712404011020) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 65920747) (lf 9020693538703420) (lf 65920747) (lf 65920747)) (lf 217431)) (node (node (lf 88621) (lf 15972892200996) (lf 88621) (lf 88621)) (node (lf 30657317570) (lf 8315626333429780) (lf 30657317570) (lf 30657317570)) (lf 13096641922902068) (lf 42810398)))) (node (node (node (node (lf 75403) (lf 99916) (lf 75403) (lf 75403)) (node (lf 14645746189) (lf 14523476500522) (lf 14645746189) (lf 14645746189)) (node (lf 11687544079550476) (lf 6274247689784356) (lf 11687544079550476) (lf 11687544079550476)) (lf 126707)) (node (node (lf 9432439138292740) (lf 12803044298782) (lf 9432439138292740) (lf 9432439138292740)) (node (lf 8386960926004390) (lf 6624300948789256) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 47691) (lf 8597103728156710) (lf 47691) (lf 47691)) (lf 34291441343)) (node (node (lf 41758343) (lf 33868544046) (lf 41758343) (lf 41758343)) (node (lf 32930876053) (lf 5780426305054732) (lf 32930876053) (lf 32930876053)) (node (lf 28625445) (lf 6909079831214128) (lf 28625445) (lf 28625445)) (lf 202035)) (node (node (lf 8034429470852228) (lf 15971274248200) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 34006726317) (lf 6203875992292366) (lf 34006726317) (lf 34006726317)) (node (lf 17349179197612) (lf 9023998516062316) (lf 17349179197612) (lf 17349179197612)) (lf 209257))) (node (node (node (lf 37032581) (lf 20411594776) (lf 37032581) (lf 37032581)) (node (lf 31859235493) (lf 15348380230704) (lf 31859235493) (lf 31859235493)) (node (lf 15725791765) (lf 6274934884556836) (lf 15725791765) (lf 15725791765)) (lf 131817)) (node (node (lf 23529856651) (lf 41458718) (lf 23529856651) (lf 23529856651)) (node (lf 7933291059) (lf 6696318960945160) (lf 7933291059) (lf 7933291059)) (node (lf 128723) (lf 8598065800838182) (lf 128723) (lf 128723)) (lf 207763)) (node (node (lf 15481371) (lf 25012237366) (lf 15481371) (lf 15481371)) (node (lf 25683644055) (lf 8385169370662924) (lf 25683644055) (lf 25683644055)) (node (lf 27577895) (lf 8600953361059888) (lf 27577895) (lf 27577895)) (lf 222127)) (node (node (lf 5513169417) (lf 15347297571854) (lf 5513169417) (lf 5513169417)) (node (lf 17062190623) (lf 5851895635134484) (lf 17062190623) (lf 17062190623)) (lf 122605) (lf 215971))) (node (node (node (lf 52236935) (lf 33862776856) (lf 52236935) (lf 52236935)) (node (lf 14911036967) (lf 17620552712242) (lf 14911036967) (lf 14911036967)) (node (lf 61017) (lf 6909078220601380) (lf 61017) (lf 61017)) (lf 65922747)) (node (node (lf 47000211) (lf 36904) (lf 47000211) (lf 47000211)) (node (lf 8527424342803602) (lf 8174474916549640) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 66435797) (lf 8174891796815914) (lf 66435797) (lf 66435797)) (lf 214297)) (node (node (lf 5155429569463331854) (lf 17342305189946) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25685227179) (lf 6626775386841100) (lf 25685227179) (lf 25685227179)) (node (lf 24753130737704) (lf 8600953629495346) (lf 24753130737704) (lf 24753130737704)) (lf 216399)) (node (node (lf 25144679083) (lf 15346766466084) (lf 25144679083) (lf 25144679083)) (node (lf 8949980942916766) (lf 8385307883359252) (lf 8949980942916766) (lf 8949980942916766)) (lf 30729779) (lf 83523))) (node (node (node (lf 20437077124) (lf 45636636) (lf 20437077124) (lf 20437077124)) (node (lf 23802500775) (lf 16247776925758) (lf 23802500775) (lf 23802500775)) (node (lf 108183) (lf 9023164218658852) (lf 108183) (lf 108183)) (lf 34021432029)) (node (node (lf 28628560517) (lf 28499290156) (lf 28628560517) (lf 28628560517)) (node (lf 47539877) (lf 8386818101245960) (lf 47539877) (lf 47539877)) (node (lf 124645) (lf 8317003675764778) (lf 124645) (lf 124645)) (lf 208167)) (node (node (lf 85667) (lf 55623764) (lf 85667) (lf 85667)) (node (lf 8809174868251802) (lf 9020137340434444) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 61707947) (lf 9023167439884348) (lf 61707947) (lf 61707947)) (lf 221531)) (node (node (lf 14642600491) (lf 16797525927972) (lf 14642600491) (lf 14642600491)) (node (lf 15696546595972) (lf 6697282644239380) (lf 15696546595972) (lf 15696546595972)) (lf 64349877) (lf 99880))))) (node (node (node (node (node (lf 5639) (lf 51207214) (lf 5639) (lf 5639)) (node (lf 14645746219) (lf 15348109172774) (lf 14645746219) (lf 14645746219)) (node (lf 11547632701049924) (lf 8316450967156756) (lf 11547632701049924) (lf 11547632701049924)) (lf 66448085)) (node (node (lf 37558923) (lf 14593515615260) (lf 37558923) (lf 37558923)) (node (lf 25681548967) (lf 16798749354088) (lf 25681548967) (lf 25681548967)) (node (lf 126615) (lf 6626366559638566) (lf 126615) (lf 126615)) (lf 9024618898766012)) (node (node (lf 7471476828873860) (lf 24204830766) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32932981427) (lf 9020274242518024) (lf 32932981427) (lf 32932981427)) (node (lf 118435) (lf 9023165023965226) (lf 118435) (lf 118435)) (lf 208171)) (node (node (lf 5263725831013024772) (lf 34157427836) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8202770973) (lf 9020687096252428) (lf 8202770973) (lf 8202770973)) (node (lf 16805829165) (lf 9023992073611324) (lf 16805829165) (lf 16805829165)) (lf 217441))) (node (node (node (lf 6836920372497540) (lf 49187) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25412589221) (lf 14525355555882) (lf 25412589221) (lf 25412589221)) (node (lf 11759152057324614) (lf 8314941286140964) (lf 11759152057324614) (lf 11759152057324614)) (lf 64874167)) (node (node (lf 45423237) (lf 6556271619103774) (lf 45423237) (lf 45423237)) (node (lf 6589012521) (lf 6624438387743752) (lf 6589012521) (lf 6589012521)) (node (lf 63003) (lf 9019453635322918) (lf 63003) (lf 63003)) (lf 8989227831901374)) (node (node (lf 9857674860046344) (lf 12806007059508) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10915272581735462) (lf 6906326220285964) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 64344805) (lf 9020142172272688) (lf 64344805) (lf 64344805)) (lf 214327)) (node (node (lf 5299825683971458054) (lf 15346491738124) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33872505004) (lf 6626775655276558) (lf 33872505004) (lf 33872505004)) (lf 12886153764588590) (lf 209261))) (node (node (node (lf 43326085) (lf 20426280984) (lf 43326085) (lf 43326085)) (node (lf 8315629705185420) (lf 15972895346736) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 32940337813) (lf 8315628480913444) (lf 32940337813) (lf 32940337813)) (lf 33356411)) (node (node (lf 73357) (lf 45111336) (lf 73357) (lf 73357)) (node (lf 5516420955041973266) (lf 6203875186985992) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8811378329097370) (lf 9023164487094310) (lf 8811378329097370) (lf 8811378329097370)) (lf 208137)) (node (node (lf 49100435) (lf 28501911606) (lf 49100435) (lf 49100435)) (node (lf 92825) (lf 6696456936770572) (lf 92825) (lf 92825)) (node (lf 62770887) (lf 9023578146135088) (lf 62770887) (lf 62770887)) (lf 209221)) (node (node (lf 6587435529) (lf 15349981936654) (lf 6587435529) (lf 6587435529)) (node (lf 34275686063) (lf 6696320571557908) (lf 34275686063) (lf 34275686063)) (lf 122545) (lf 213919))) (node (node (node (lf 52252295) (lf 41434140) (lf 52252295) (lf 52252295)) (node (lf 6319525391) (lf 15972898492476) (lf 6319525391) (lf 6319525391)) (node (lf 60999) (lf 9020140561659940) (lf 60999) (lf 60999)) (lf 17346914877)) (node (node (lf 11415071251) (lf 66123816) (lf 11415071251) (lf 11415071251)) (node (lf 7126927893) (lf 8174887233413128) (lf 7126927893) (lf 7126927893)) (node (lf 48671) (lf 8175029235770410) (lf 48671) (lf 48671)) (lf 220445)) (node (node (lf 7824008685366414) (lf 66123848) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33738290867) (lf 8385994004389900) (lf 33738290867) (lf 33738290867)) (node (lf 28628523) (lf 6909218880781372) (lf 28628523) (lf 28628523)) (lf 214357)) (node (node (lf 25144678027) (lf 14523743364132) (lf 25144678027) (lf 25144678027)) (node (lf 100933) (lf 8315214016566292) (lf 100933) (lf 100933)) (lf 64874163) (lf 51195928)))) (node (node (node (node (lf 75397) (lf 47793718) (lf 75397) (lf 75397)) (node (lf 14642600485) (lf 15972892725286) (lf 14642600485) (lf 14642600485)) (node (lf 20748875) (lf 8598063384919060) (lf 20748875) (lf 20748875)) (lf 64334517)) (node (node (lf 44899979) (lf 55617564) (lf 44899979) (lf 44899979)) (node (lf 32128196267) (lf 17624188387438) (lf 32128196267) (lf 32128196267)) (node (lf 23374361) (lf 6274935152992294) (lf 23374361) (lf 23374361)) (lf 17347436095)) (node (node (lf 14430743) (lf 25010140206) (lf 14430743) (lf 14430743)) (node (lf 49638037) (lf 9023435338471432) (lf 49638037) (lf 49638037)) (node (lf 117349) (lf 6626917657633840) (lf 117349) (lf 117349)) (lf 198961)) (node (node (lf 30783396517) (lf 15346759126024) (lf 30783396517) (lf 30783396517)) (node (lf 16793233965) (lf 9023435875342348) (lf 16793233965) (lf 16793233965)) (node (lf 66444011) (lf 9023442586228798) (lf 66444011) (lf 66444011)) (lf 202083))) (node (node (node (lf 18092549) (lf 66143868) (lf 18092549) (lf 18092549)) (node (lf 31855040141) (lf 15972893773866) (lf 31855040141) (lf 31855040141)) (node (lf 43603) (lf 6204153822991396) (lf 43603) (lf 43603)) (lf 126709)) (node (node (lf 10615528967) (lf 24200636446) (lf 10615528967) (lf 10615528967)) (node (lf 40815057960) (lf 6202638236395528) (lf 40815057960) (lf 40815057960)) (node (lf 113355) (lf 8316453383075878) (lf 113355) (lf 113355)) (lf 67501821)) (node (node (lf 56963733) (lf 28501387316) (lf 56963733) (lf 56963733)) (node (lf 48064167) (lf 5992632050796556) (lf 48064167) (lf 48064167)) (node (lf 62245573) (lf 8598067143015472) (lf 62245573) (lf 62245573)) (lf 212283)) (node (node (lf 31052353159) (lf 14525079255052) (lf 31052353159) (lf 31052353159)) (node (lf 17062196791) (lf 6626913094231054) (lf 17062196791) (lf 17062196791)) (lf 62770863) (lf 218023))) (node (node (node (lf 51726981) (lf 24467500056) (lf 51726981) (lf 51726981)) (node (lf 89647) (lf 16797529073712) (lf 89647) (lf 89647)) (node (lf 8600134121530564) (lf 6626916047021092) (lf 8600134121530564) (lf 8600134121530564)) (lf 66976507)) (node (node (lf 46471817) (lf 14592710305832) (lf 46471817) (lf 46471817)) (node (lf 32662447763) (lf 8174200038640648) (lf 32662447763) (lf 32662447763)) (node (lf 25475613) (lf 8601364335746086) (lf 25475613) (lf 25475613)) (lf 204045)) (node (node (lf 7612941) (lf 48795706) (lf 7612941) (lf 7612941)) (node (lf 8471737899) (lf 6626363069977612) (lf 8471737899) (lf 8471737899)) (node (lf 8671741968485542) (lf 8386823738390578) (lf 8671741968485542) (lf 8671741968485542)) (lf 211277)) (node (node (lf 87595) (lf 15346762271764) (lf 87595) (lf 87595)) (node (lf 34275683999) (lf 8596276678510612) (lf 34275683999) (lf 34275683999)) (lf 131821) (lf 210303))) (node (node (node (lf 9291426234108932) (lf 20508) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14910510607) (lf 16795921606716) (lf 14910510607) (lf 14910510607)) (node (lf 111315) (lf 8598065532402724) (lf 111315) (lf 111315)) (lf 6849983639570135100)) (node (node (lf 11422413333) (lf 23398997036) (lf 11422413333) (lf 11422413333)) (node (lf 15719492133) (lf 6626912288924680) (lf 15719492133) (lf 15719492133)) (node (lf 12393708112099416) (lf 8316453919946794) (lf 12393708112099416) (lf 12393708112099416)) (lf 199973)) (node (node (lf 25442841) (lf 49228) (lf 25442841) (lf 25442841)) (node (lf 25145726619) (lf 8175025209238540) (lf 25145726619) (lf 25145726619)) (node (lf 65919723) (lf 8176268602279996) (lf 65919723) (lf 65919723)) (lf 210263)) (node (node (lf 8245123388097674) (lf 14525353983012) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5840188786643076100) (lf 6697145205284884) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 15733664309) (lf 34332)))) (node (node (node (node (lf 75399) (lf 83528) (lf 75399) (lf 75399)) (node (lf 8199096845) (lf 17620549566502) (lf 8199096845) (lf 8199096845)) (node (lf 14649955853) (lf 9023986704902164) (lf 14649955853) (lf 14649955853)) (lf 8883330578753716)) (node (node (lf 72205) (lf 28476217372) (lf 72205) (lf 72205)) (node (lf 32123997839) (lf 5850244757067784) (lf 32123997839) (lf 32123997839)) (node (lf 111317) (lf 8174891259944998) (lf 111317) (lf 111317)) (lf 6886012573489609790)) (node (node (lf 40185479) (lf 45653038) (lf 40185479) (lf 40185479)) (node (lf 64318101) (lf 6202226456402956) (lf 64318101) (lf 64318101)) (node (lf 27576869) (lf 8597242509288496) (lf 27576869) (lf 27576869)) (lf 207153)) (node (node (lf 15692245060258) (lf 12937537026056) (lf 15692245060258) (lf 15692245060258)) (node (lf 11126790997698604) (lf 6625951021549582) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 62245549) (lf 8601373194116200) (lf 62245549) (lf 62245549)) (lf 201065))) (node (node (node (lf 9710085) (lf 66684542) (lf 9710085) (lf 9710085)) (node (lf 25413638797) (lf 16795916888106) (lf 25413638797) (lf 25413638797)) (node (lf 124627) (lf 8174478674646052) (lf 124627) (lf 124627)) (lf 64344793)) (node (node (lf 41754247) (lf 8949633572697118) (lf 41754247) (lf 41754247)) (node (lf 90799) (lf 5992631513925640) (lf 90799) (lf 90799)) (node (lf 128735) (lf 6909215927991334) (lf 128735) (lf 128735)) (lf 201987)) (node (node (lf 8141339) (lf 14592710318132) (lf 8141339) (lf 8141339)) (node (lf 50163351) (lf 6907425731921932) (lf 50163351) (lf 50163351)) (node (lf 60132005) (lf 9020691928090672) (lf 60132005) (lf 60132005)) (lf 198973)) (node (node (lf 15829951136902) (lf 17622153363468) (lf 15829951136902) (lf 15829951136902)) (node (lf 8470158879) (lf 9020137608869902) (lf 8470158879) (lf 8470158879)) (lf 17486886587566) (lf 205173))) (node (node (node (lf 37556871) (lf 39885848) (lf 37556871) (lf 37556871)) (node (lf 14911036971) (lf 15349991373874) (lf 14911036971) (lf 14911036971)) (node (lf 8600133718083732) (lf 8597240898675748) (lf 8600133718083732) (lf 8600133718083732)) (lf 66975475)) (node (node (lf 23659616392) (lf 48788520) (lf 23659616392) (lf 23659616392)) (node (lf 8527424343074466) (lf 6626362533106696) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32815693) (lf 6626779413372970) (lf 32815693) (lf 32815693)) (lf 206101)) (node (node (lf 81439) (lf 33871689786) (lf 81439) (lf 81439)) (node (lf 5660817894048293914) (lf 8315212942824460) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 24753131276328) (lf 8598067411450930) (lf 24753131276328) (lf 24753131276328)) (lf 210255)) (node (node (lf 5372024291182269986) (lf 14525081352212) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17480431529118) (lf 6696458010512404) (lf 17480431529118) (lf 17480431529118)) (lf 119473) (lf 217471))) (node (node (node (lf 9293627408781828) (lf 45111324) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 14914706959) (lf 17622165946428) (lf 14914706959) (lf 14914706959)) (node (lf 111255) (lf 9020690317477924) (lf 111255) (lf 111255)) (lf 34023004861)) (node (node (lf 4974933053048890372) (lf 45125676) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 10844766129644564) (lf 6909074462504968) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 6381115388755739682) (lf 8175853869497386) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 208165)) (node (node (lf 22051) (lf 49230) (lf 22051) (lf 22051)) (node (lf 8809175004832922) (lf 8316449893414924) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 62772939) (lf 8319479992864828) (lf 62772939) (lf 62772939)) (lf 210267)) (node (node (lf 6588487205) (lf 16246159497252) (lf 6588487205) (lf 6588487205)) (node (lf 28505900164) (lf 8597101312237588) (lf 28505900164) (lf 28505900164)) (lf 6705727163172169780) (lf 41453086)))) (node (node (node (node (lf 83595) (lf 83534) (lf 83595) (lf 83595)) (node (lf 5408123594653059084) (lf 15348110221354) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 11688643591178252) (lf 6626091413294116) (lf 11688643591178252) (lf 11688643591178252)) (lf 130807)) (node (node (lf 9434638161548292) (lf 41439262) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 8385998717799566) (lf 8172413332232200) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 63069) (lf 9019316196368422) (lf 63069) (lf 63069)) (lf 9024756340350174)) (node (node (lf 48053911) (lf 34136980526) (lf 48053911) (lf 48053911)) (node (lf 8597930391455892) (lf 5991532539160588) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 30722629) (lf 8175717235849264) (lf 30722629) (lf 30722629)) (lf 214325)) (node (node (lf 85543) (lf 15972884860936) (lf 85543) (lf 85543)) (node (lf 34006723245) (lf 6626088460504078) (lf 34006723245) (lf 34006723245)) (lf 122479) (lf 199021))) (node (node (node (lf 39129733) (lf 39860248) (lf 39129733) (lf 39129733)) (node (lf 31855037069) (lf 14525088692272) (lf 31855037069) (lf 31855037069)) (node (lf 6128983214411523140) (lf 6626778608066596) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 131801)) (node (node (lf 23529856647) (lf 28495620126) (lf 23529856647) (lf 23529856647)) (node (lf 15449483827) (lf 8174062599686152) (lf 15449483827) (lf 15449483827)) (node (lf 108187) (lf 9020278269049894) (lf 108187) (lf 108187)) (lf 209815)) (node (node (lf 15482395) (lf 8949636793922614) (lf 15482395) (lf 15482395)) (node (lf 8668436843023510) (lf 8596275604768780) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 29150759) (lf 9023165829271600) (lf 29150759) (lf 29150759)) (lf 198981)) (node (node (lf 14103629349) (lf 12113708605454) (lf 14103629349) (lf 14103629349)) (node (lf 25684700847) (lf 5992633124538388) (lf 25684700847) (lf 25684700847)) (lf 62773937) (lf 199555))) (node (node (node (lf 39657095) (lf 34131213336) (lf 39657095) (lf 39657095)) (node (lf 8468585999) (lf 17622163324978) (lf 8468585999) (lf 8468585999)) (node (lf 45591) (lf 8175715625236516) (lf 45591) (lf 45591)) (lf 65918651)) (node (node (lf 47001235) (lf 38952) (lf 47001235) (lf 47001235)) (node (lf 92725) (lf 8385581150655496) (lf 92725) (lf 92725)) (node (lf 66173652) (lf 8315629286219818) (lf 66173652) (lf 66173652)) (lf 211229)) (node (node (lf 15277104901262) (lf 38984) (lf 15277104901262) (lf 15277104901262)) (node (lf 25685227163) (lf 6697144131543052) (lf 25685227163) (lf 25685227163)) (node (lf 119527) (lf 9023166097707058) (lf 119527) (lf 119527)) (lf 218447)) (node (node (lf 23533541003) (lf 14522669618212) (lf 23533541003) (lf 23533541003)) (node (lf 35395) (lf 9018626585676820) (lf 35395) (lf 35395)) (lf 6669628066400871474) (lf 13423691717656))) (node (node (node (lf 71179) (lf 12805997094940) (lf 71179) (lf 71179)) (node (lf 25682075307) (lf 16385215880254) (lf 25682075307) (lf 25682075307)) (node (lf 114375) (lf 9023439096567844) (lf 114375) (lf 114375)) (lf 34021431997)) (node (node (lf 28635902613) (lf 45137964) (lf 28635902613) (lf 28635902613)) (node (lf 47539861) (lf 8597924335351816) (lf 47539861) (lf 47539861)) (node (lf 117411) (lf 9020691122784298) (lf 117411) (lf 117411)) (lf 197931)) (node (node (lf 87715) (lf 33878505556) (lf 87715) (lf 87715)) (node (lf 96829) (lf 8316587332369420) (lf 96829) (lf 96829)) (node (lf 8812479994762410) (lf 8390123615475772) (lf 8812479994762410) (lf 8812479994762410)) (lf 207763)) (node (node (lf 8199099941) (lf 17620549042212) (lf 8199099941) (lf 8199099941)) (node (lf 20746823) (lf 8315763772384276) (lf 20746823) (lf 20746823)) (lf 34021435093) (lf 45172268))))) (node (node (node (node (node (lf 4650039322884967428) (lf 26218106926) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14641550861) (lf 15348377609254) (lf 14641550861) (lf 14641550861)) (node (lf 11546531175368712) (lf 8597925945964564) (lf 11546531175368712) (lf 11546531175368712)) (lf 66448053)) (node (node (lf 40704651) (lf 36892) (lf 40704651) (lf 40704651)) (node (lf 23533014671) (lf 17623383081064) (lf 23533014671) (lf 23533014671)) (node (lf 8670640303869078) (lf 6696735304340518) (lf 8670640303869078) (lf 8670640303869078)) (lf 8918858818762940)) (node (node (lf 14592727393412) (lf 6556823522405422) (lf 14592727393412) (lf 14592727393412)) (node (lf 32930883237) (lf 8600947992350728) (lf 32930883237) (lf 32930883237)) (node (lf 124651) (lf 8601227433662506) (lf 124651) (lf 124651)) (lf 216365)) (node (node (lf 5263726380768838660) (lf 33855422540) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16793237037) (lf 8319473550413836) (lf 16793237037) (lf 16793237037)) (node (lf 12815647313020972) (lf 9020693807138878) (lf 12815647313020972) (lf 12815647313020972)) (lf 218465))) (node (node (node (lf 68101) (lf 83552) (lf 68101) (lf 68101)) (node (lf 23264578189) (lf 15349989276714) (lf 23264578189) (lf 23264578189)) (node (lf 11758050531118094) (lf 8385310030842916) (lf 11758050531118094) (lf 11758050531118094)) (lf 66973415)) (node (node (lf 23122482308) (lf 23395327006) (lf 23122482308) (lf 23122482308)) (node (lf 20897309677608) (lf 6694807132445704) (lf 20897309677608) (lf 20897309677608)) (node (lf 6237280849675981850) (lf 6697972254930982) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 131713)) (node (node (lf 40185493) (lf 47222836) (lf 40185493) (lf 40185493)) (node (lf 10915272581735446) (lf 8313701114325004) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 61196997) (lf 8175854674803760) (lf 61196997) (lf 61196997)) (lf 219447)) (node (node (lf 24607805063) (lf 14522663326732) (lf 24607805063) (lf 24607805063)) (node (lf 97855) (lf 6697144399978510) (lf 97855) (lf 97855)) (lf 66969323) (lf 197999))) (node (node (node (lf 51714693) (lf 23125317656) (lf 51714693) (lf 51714693)) (node (lf 8316454742348940) (lf 16246162642992) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 29718055573) (lf 8385997225615396) (lf 29718055573) (lf 29718055573)) (lf 32831035)) (node (node (lf 46472841) (lf 45636648) (lf 46472841) (lf 46472841)) (node (lf 25146780339) (lf 6274243931687944) (lf 25146780339) (lf 25146780339)) (node (lf 25475669) (lf 8390120662685734) (lf 25475669) (lf 25475669)) (lf 198925)) (node (node (lf 49100427) (lf 47759414) (lf 49100427) (lf 49100427)) (node (lf 47802520) (lf 8174200575511564) (lf 47802520) (lf 47802520)) (node (lf 62770855) (lf 9023990462998576) (lf 62770855) (lf 62770855)) (lf 211273)) (node (node (lf 14105727525) (lf 16385203297294) (lf 14105727525) (lf 14105727525)) (node (lf 34275686047) (lf 6907426805663764) (lf 34275686047) (lf 34275686047)) (lf 67492585) (lf 215421))) (node (node (node (lf 6977933276680327) (lf 24172843036) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14910510631) (lf 16246165788732) (lf 14910510631) (lf 14910510631)) (node (lf 36375) (lf 6909215659555876) (lf 36375) (lf 36375)) (lf 17346910781)) (node (node (lf 7121154581) (lf 66649128) (lf 7121154581) (lf 7121154581)) (node (lf 15717393957) (lf 8315624722817032) (lf 15717393957) (lf 15717393957)) (node (lf 130783) (lf 9019454172193834) (lf 130783) (lf 130783)) (lf 218399)) (node (node (lf 8141337) (lf 66649160) (lf 8141337) (lf 8141337)) (node (lf 25684698795) (lf 8597100238495756) (lf 25684698795) (lf 25684698795)) (node (lf 29152843) (lf 8175856285416508) (lf 29152843) (lf 29152843)) (lf 217429)) (node (node (lf 31590276779) (lf 12941295122468) (lf 31590276779) (lf 31590276779)) (node (lf 11428729413) (lf 9018901463585812) (lf 11428729413) (lf 11428729413)) (lf 8813030826419378) (lf 26212339736)))) (node (node (node (node (lf 83589) (lf 51211318) (lf 83589) (lf 83589)) (node (lf 8200149517) (lf 16247770634278) (lf 8200149517) (lf 8200149517)) (node (lf 20223499) (lf 9020275853130772) (lf 20223499) (lf 20223499)) (lf 34021427925)) (node (node (lf 44906123) (lf 49180) (lf 44906123) (lf 44906123)) (node (lf 32123999887) (lf 17624990548084) (lf 32123999887) (lf 32123999887)) (node (lf 25473609) (lf 6626778876502054) (lf 25473609) (lf 25473609)) (lf 6886012574028586078)) (node (node (lf 14433815) (lf 8949635720180782) (lf 14433815) (lf 14433815)) (node (lf 64322229) (lf 9023572777425928) (lf 64322229) (lf 64322229)) (node (lf 28627557) (lf 6697286402335792) (lf 28627557) (lf 28627557)) (lf 201009)) (node (node (lf 30781295237) (lf 14522662278152) (lf 30781295237) (lf 30781295237)) (node (lf 16793233949) (lf 9023985631160332) (lf 16793233949) (lf 16793233949)) (node (lf 62248621) (lf 9023992342046782) (lf 62248621) (lf 62248621)) (lf 207203))) (node (node (node (lf 5511685) (lf 66123843) (lf 5511685) (lf 5511685)) (node (lf 25413638821) (lf 16246161070122) (lf 25413638821) (lf 25413638821)) (node (lf 58963) (lf 6626366291203108) (lf 58963) (lf 58963)) (lf 131831)) (node (node (lf 10615537167) (lf 6556821374921758) (lf 10615537167) (lf 10615537167)) (node (lf 40815056936) (lf 6906325683415048) (lf 40815056936) (lf 40815056936)) (node (lf 128733) (lf 8386822127777830) (lf 128733) (lf 128733)) (lf 131839)) (node (node (lf 56963721) (lf 47235124) (lf 56963721) (lf 56963721)) (node (lf 48064151) (lf 6203738284902412) (lf 48064151) (lf 48064151)) (node (lf 62245541) (lf 9020279611227184) (lf 62245541) (lf 62245541)) (lf 215355)) (node (node (lf 12530342511750) (lf 15349712975884) (lf 12530342511750) (lf 12530342511750)) (node (lf 8471207455) (lf 8175712672446478) (lf 8471207455) (lf 8471207455)) (lf 66969263) (lf 214387))) (node (node (node (lf 3936775) (lf 25004373016) (lf 3936775) (lf 3936775)) (node (lf 6589011495) (lf 17622162800688) (lf 6589011495) (lf 6589011495)) (node (lf 7755433910044820) (lf 6697284791723044) (lf 7755433910044820) (lf 7755433910044820)) (lf 66451187)) (node (node (lf 72329) (lf 24184383528) (lf 72329) (lf 72329)) (node (lf 25146779283) (lf 8314937528044552) (lf 25146779283) (lf 25146779283)) (node (lf 24422989) (lf 9023576803957798) (lf 24422989) (lf 24422989)) (lf 206093)) (node (node (lf 16005653) (lf 48797754) (lf 16005653) (lf 16005653)) (node (lf 8202774059) (lf 6696731814679564) (lf 8202774059) (lf 8202774059)) (node (lf 119401) (lf 8597929972496434) (lf 119401) (lf 119401)) (lf 212301)) (node (node (lf 7931189803) (lf 14522665423892) (lf 7931189803) (lf 7931189803)) (node (lf 34275679903) (lf 9018489146722324) (lf 34275679903) (lf 34275679903)) (lf 121521) (lf 211867))) (node (node (node (lf 9293627404848132) (lf 25186332) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8468057615) (lf 16797532219452) (lf 8468057615) (lf 8468057615)) (node (lf 114393) (lf 9020278000614436) (lf 114393) (lf 114393)) (lf 6849983639568037948)) (node (node (lf 11422415381) (lf 24204306476) (lf 11422415381) (lf 11422415381)) (node (lf 15719492117) (lf 8175024672367624) (lf 15719492117) (lf 15719492117)) (node (lf 52837) (lf 8386822664648746) (lf 52837) (lf 52837)) (lf 202021)) (node (node (lf 83491) (lf 66123852) (lf 83491) (lf 83491)) (node (lf 33737762475) (lf 9019450145661964) (lf 33737762475) (lf 33737762475)) (node (lf 62248651) (lf 8317006091683900) (lf 62248651) (lf 62248651)) (lf 213335)) (node (node (lf 8245948021818506) (lf 15349987703844) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5840189336398889988) (lf 6908251439390740) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 16807938613) (lf 99868)))) (node (node (node (node (lf 83591) (lf 99912) (lf 83591) (lf 83591)) (node (lf 14645746213) (lf 17622160179238) (lf 14645746213) (lf 14645746213)) (node (lf 14649952781) (lf 5992772710976548) (lf 14649952781) (lf 14649952781)) (lf 126583)) (node (node (lf 10342373899) (lf 17345794844700) (lf 10342373899) (lf 10342373899)) (node (lf 32128196239) (lf 5990982246471688) (lf 32128196239) (lf 32128196239)) (node (lf 56994457) (lf 8315628749348902) (lf 56994457) (lf 56994457)) (lf 6885977045520137278)) (node (node (lf 41758355) (lf 28499814446) (lf 41758355) (lf 41758355)) (node (lf 25414683285) (lf 6624438924614668) (lf 25414683285) (lf 25414683285)) (node (lf 30726757) (lf 9019454977500208) (lf 30726757) (lf 30726757)) (lf 208177)) (node (node (lf 15691169481860) (lf 15349711927304) (lf 15691169481860) (lf 15691169481860)) (node (lf 25416264365) (lf 8385169639098382) (lf 25416264365) (lf 25416264365)) (node (lf 66443949) (lf 9023585662327912) (lf 66443949) (lf 66443949)) (lf 202089))) (node (node (node (lf 18098693) (lf 28505319496) (lf 18098693) (lf 18098693)) (node (lf 31859237549) (lf 17620550615082) (lf 31859237549) (lf 31859237549)) (node (lf 108179) (lf 8315216164049956) (lf 108179) (lf 108179)) (lf 125673)) (node (node (lf 45948551) (lf 41455646) (lf 45948551) (lf 45948551)) (node (lf 90797) (lf 6203737748031496) (lf 90797) (lf 90797)) (node (lf 114331) (lf 8175853332626470) (lf 114331) (lf 114331)) (lf 203659)) (node (node (lf 7616019) (lf 8881054487193652) (lf 7616019) (lf 7616019)) (node (lf 48058007) (lf 8174063136557068) (lf 48058007) (lf 48058007)) (node (lf 118375) (lf 8319478382252080) (lf 118375) (lf 118375)) (lf 203069)) (node (node (lf 8104935922943110) (lf 15346760698894) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062194735) (lf 8175850111400974) (lf 17062194735) (lf 17062194735)) (lf 62773993) (lf 207221))) (node (node (node (lf 39654023) (lf 28494047256) (lf 39654023) (lf 39654023)) (node (lf 8468586023) (lf 15971285258290) (lf 8468586023) (lf 8468586023)) (node (lf 45651) (lf 9019453366887460) (lf 45651) (lf 45651)) (lf 66975467)) (node (node (lf 13380115) (lf 24983401512) (lf 13380115) (lf 13380115)) (node (lf 8527149196461202) (lf 6696731277808648) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 24418845) (lf 6697148158074922) (lf 24418845) (lf 24418845)) (lf 211225)) (node (node (lf 8140303) (lf 34140126266) (lf 8140303) (lf 8140303)) (node (lf 5660817894048289818) (lf 8596687921632268) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 12673603213496360) (lf 9020279879662642) (lf 12673603213496360) (lf 12673603213496360)) (lf 213327)) (node (node (lf 5372023466279846922) (lf 15349983509524) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17480431525022) (lf 6907564244618260) (lf 17480431525022) (lf 17480431525022)) (lf 131761) (lf 219519))) (node (node (node (lf 40178311) (lf 23105394716) (lf 40178311) (lf 40178311)) (node (lf 5444222897855679502) (lf 15350799829054) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 108231) (lf 8319476771639332) (lf 108231) (lf 108231)) (lf 34560404205)) (node (node (lf 28628560531) (lf 45127724) (lf 28628560531) (lf 28628560531)) (node (lf 10844766129637396) (lf 8175711867140104) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 118501) (lf 8316591358901290) (lf 118501) (lf 118501)) (lf 197927)) (node (node (lf 26147) (lf 66123854) (lf 26147) (lf 26147)) (node (lf 8809175004828826) (lf 8386818638116876) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 62772907) (lf 8389848737566780) (lf 62772907) (lf 62772907)) (lf 212315)) (node (node (lf 8200149547) (lf 16247770109988) (lf 8200149547) (lf 8200149547)) (node (lf 30653383812) (lf 9019313780449300) (lf 30653383812) (lf 30653383812)) (lf 66448115) (lf 51199006)))) (node (node (node (node (lf 99979) (lf 99918) (lf 99979) (lf 99979)) (node (lf 23801976485) (lf 14523744937002) (lf 23801976485) (lf 23801976485)) (node (lf 11688645605233676) (lf 6696460157996068) (lf 11688645605233676) (lf 11688645605233676)) (lf 126695)) (node (node (lf 9434640309031940) (lf 21231587358) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8386960926004366) (lf 8313150821636104) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 63059) (lf 6626916315456550) (lf 63059) (lf 63059)) (lf 9024756340341950)) (node (node (lf 48049799) (lf 14591908161582) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 6202638773266444) (lf 93751) (lf 93751)) (node (lf 30722597) (lf 8316454725253168) (lf 30722597) (lf 30722597)) (lf 219445)) (node (node (lf 7394316839) (lf 16797518587912) (lf 7394316839) (lf 7394316839)) (node (lf 25416001708) (lf 8314938333350926) (lf 25416001708) (lf 25416001708)) (lf 17074804303) (lf 200045))) (node (node (node (lf 43324037) (lf 10878088920088) (lf 43324037) (lf 43324037)) (node (lf 31859235469) (lf 15349722413104) (lf 31859235469) (lf 31859235469)) (node (lf 6128138514200037396) (lf 6697147352768548) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 119513)) (node (node (lf 11978432910470) (lf 41467934) (lf 11978432910470) (lf 11978432910470)) (node (lf 15450533427) (lf 8314800089090056) (lf 15450533427) (lf 15450533427)) (node (lf 128715) (lf 9020690585913382) (lf 128715) (lf 128715)) (lf 220075)) (node (node (lf 41760403) (lf 47747126) (lf 41760403) (lf 41760403)) (node (lf 48065177) (lf 9018488072980492) (lf 48065177) (lf 48065177)) (node (lf 62771943) (lf 8390122004863024) (lf 62771943) (lf 62771943)) (lf 200005)) (node (node (lf 6587436553) (lf 15348102881294) (lf 6587436553) (lf 6587436553)) (node (lf 25684700831) (lf 6203739358644244) (lf 25684700831) (lf 25684700831)) (lf 122601) (lf 201607))) (node (node (node (lf 43851399) (lf 14588952219672) (lf 43851399) (lf 43851399)) (node (lf 14914708015) (lf 15349993995324) (lf 14914708015) (lf 14914708015)) (node (lf 42567) (lf 8316453114640420) (lf 42567) (lf 42567)) (lf 8954181570909370)) (node (node (lf 47003283) (lf 39976) (lf 47003283) (lf 47003283)) (node (lf 8201201189) (lf 6274931126460424) (lf 8201201189) (lf 8201201189)) (node (lf 49759) (lf 8597104265027626) (lf 49759) (lf 49759)) (lf 212253)) (node (node (lf 15281266963606) (lf 40008) (lf 15281266963606) (lf 15281266963606)) (node (lf 33738816187) (lf 6908250365648908) (lf 33738816187) (lf 33738816187)) (node (lf 119525) (lf 9023440975616050) (lf 119525) (lf 119525)) (lf 221519)) (node (node (lf 31587130027) (lf 15347303339044) (lf 31587130027) (lf 31587130027)) (node (lf 101059) (lf 6204151675507732) (lf 101059) (lf 101059)) (lf 64875251) (lf 39863832))) (node (node (node (lf 3938827) (lf 47212572) (lf 3938827) (lf 3938827)) (node (lf 32124526251) (lf 16797532743742) (lf 32124526251) (lf 32124526251)) (node (lf 126687) (lf 9023576535522340) (lf 126687) (lf 126687)) (lf 9024618900871388)) (node (node (lf 12389946041476) (lf 33868019756) (lf 12389946041476) (lf 12389946041476)) (node (lf 64318131) (lf 9020136803563528) (lf 64318131) (lf 64318131)) (node (lf 120551) (lf 8319477576945706) (lf 120551) (lf 120551)) (lf 199979)) (node (node (lf 91811) (lf 34146942036) (lf 91811) (lf 91811)) (node (lf 8202775085) (lf 9020274779388940) (lf 8202775085) (lf 8202775085)) (node (lf 121453) (lf 8601229849581628) (lf 121453) (lf 121453)) (lf 211297)) (node (node (lf 6051088909) (lf 17622159654948) (lf 6051088909) (lf 6051088909)) (node (lf 60657287) (lf 8597238751192084) (lf 60657287) (lf 60657287)) (lf 34021435061) (lf 51206188))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e9d0a275599f3568b5e35049d770791fa2758eba73e599b30f8aba32057b7696987e1739a1d3adc80224349d71cc82861e19cfa46291e2476833e1d3920230c82263ad89d626f89d20ae815273f91f1275c74e275573764197361369931275c2264788ffa27482ba05a835e2754eb724c822646291e2476833e4808ffa3ff89d235882ba05a91f20d78b46275942a6678eb630f8c622da998a27c838e0ca98553addbaa24349d7476920247c8b460548932462833e4778c3226689be3fe86fa2758e4a194864a23188ce2158eaa3ad8f9e3d68dba3b08faa34b894a70f9d1666685d217397b661380927085d174779c3e3588ffa74588f230f8b6a27c8ae62b5832a26d91ee47d81de21f88820a9882e1739849745cb7e3205c3f2f48c0a70f91f5393ce4e4509d13329878e743c9ce3558c3a34f5d0b73e9d071e389ce70a4e4f3939201228cc0a2284ebb2749c29045c9d20454e4f46291fa45082862748ca60b69c1e42391e20899c2a0ae874e1e1815247691f20cf8b4630c89c6392864a194857223386f2215839a3af84f2385ce763854e4b2718e4e3928f123dd8eba3e988522508d2d740c33e1945cff2d18d2a384c4ee3ea8f5a3845cfb0b6908d73dc9d208e82860b25cf325789621ba5c3f0778881707c9d270f47831e09c1d73bc0f203b804973acf8a3965ce721687ce21e5ce33229c4d391cf9e3915cdf2d89cd5736c7fa3b6cf9e3b688d5735cc463138a15734cfaa733cf5a3ad5ccb15d86e5731c9d21e38115730c91e2765cbf21a898972bdcae3485cbb2af8a1672dcb1a3288cfd72cca520ca48a326d88a1374ce763745caf71689d972ac9863415ca717698ad728cf763925c9f3c18db73dd8db5726cc3e30d8a153d9cf723d95c9732b8caa2855c9302181fe723c0360535c8b21a8caa2f34dab2188da9721c4da6905c832738cb21e38d4971fc862228489b21888993c3cf123c35c7b06d85a571dc9ce1e78b5e3515c372af9c3571ccb622d98a15305cbf63058a1571acd5e30e89ce2fb8c063269c6971bc58e1ba5c6b34e9c672d38b562855c630a081620ae4e5339d8e51717cae20f65c5b3bf9c573e78f99714c28627481161ba822e08e85ad713c9c630c87723485c4b0d486793e1cf8a3e15c473e39c422204ecb3b28cda3dd8f8d205c8163b1cec63a4cf8a3a45c433dd8ec970fc77e08e811570ecf8a3e84db33b18f8a36c5b5b6d68f8570dcc3a2738aba2858cae2d38d3970ccbee3018a15373cf123734dbf3e28dbd70bcc8a3365c2b08981150c2c0720c25b7704485126dd5c270378def37b8f7a3605c231858325707ccb2706cc5234f5be30bd8a966f85bfb0bd9c1a19c890e2a59bf9706c2f60d89bdf30f9bdd705c0860535c133448dd5703cd1a2d25c0b2b8811211683dd6efdbbe3765c070478989700cad213681060eb5bff04184ca0eb5bfb03283656fdcdfa3755bf30bf85fe2f185ad3a1cefa3a15bef090868d6fac08607f5be703f81356f8c0ca0da5bdf2a5890d225c0962254f2f3888f723cb428b0a3828a0125bdb12f854d6f5ca722aa5bd36e785591f8c7ba28e88761f84e331859bc5344cf7a38c41eb2fa81ea35d8f6d340cd022578d111fdc7be1fd5bcf032890d3dacf523da5bcb6ef8f3d6f1c2f202284720c94f4b2b282ea040882e3d25bc302f8365364cd926efcf7e3875bbb0d7836200989fe0f8560729982f218983293d2d6060eb4d7b35e8f496edcf7a37b4f3b0bc809a29a83312c5ca2e1ee806620b87e22f88b1537ccf3a2c44d673598ded35bcd6e37c5bb36e98aca3828f2327a8d7a3c85baf1f080c26eaca8a2005ba72b283a96e8c54e6e7cdee3de8e196e6c1020fc83a537fcf7e37f5b8f0bc84f66e5832e27b89f26e35b9700480160d989fe0f64e6b06b85811c9c2a204084061c983a637e8e69363cdfa3635b931ef809a29a87ed1fcc7be0268a6a1fc4dab24a88a535dcd7636a4dfb3de8df96e3c36600983d9367cefa3675b8b3658e833dc8e816e1cbc616c5b830bc809a29a832d377cf723775b7f2bd81220f75b7b06d8bc61b085b1359cd663c98aa93c6cd6e3c689e96ddcaee0f656072c495d337e8f7a3ce55bb0ba80a6132834556bc0a229d8345553d54e56b95c613595d156bc4aa1289605553d5a656e84be56b5547551958656984ae56b554755195961289589551c4c612795c5550d54655095ae129954d550c4ba1289541551d5c655184d25695b730468ae20f8557b2a38ad62da53670e0837255e53634d893662435b6f27387b24f75b6b1bc8cbb32e8cb62855b676d082ca6d8c28201248971ef889629887f52b9caea2b989892adcf8a3b14ab32ad89de2ac5b5f3b28f763705b5b3e28f016d5c81a20d4d7f3eb884a35f8eb96d4cca60ed87361bb5b4f32c8d416d2caee0f846e709d87021aa46e31b989861b85b472b28b0d6d0c22e09f82c92ccc52a0db4b232c88b3228541170a182bd043c10e04589896cfc1b616b5b3b0b88309) (ReplayFast.packedGroup 6 0x2f34d2330c8d212d9dcce3c24b632d98b6270c5d4f1e682bd205c7ce267881621f5d4b02387ed751c90a0af5d43314879a3525d3f1e39d3574ec02a07f5d3732c8d3d74ccc8a3475d2f31285922f35d2b2508d1d749c2860b25d2300d81fd3b1cec621e5d176668ca23415d0f1fe884d73fc0821fa423f042814d08cc23e08c5cd3734884973dc7ce21f8832730cea63b35cbb2159cd23495caf21f8ab63c089d970dc99e1f39d2221f5c1308b8049348cc8a3485c0f0b19bff0ae82861e95bbb3bd8aa96ecca621fb5bab6ce9ba76ef855d6e6c81a2135b9728a9b396dec22e0704eef054884d1a9c6a63b94d7335c8eed6dbdc121615b6729387ed56bc09a29a83354d9cc9a34e50eb20688493e7c89a3e2c0961fb4f7f29387e5003c00e36545eb17a90e93dec07a020889d3ddc23e3dcc0b6243423308c80493d7caba72e42eb0ba9bb11c9c2ea1c94f5b2749b653d5cc326ea4f533579c353d3ca727034f4b1038f493cfc9d26db430b29083093cdc2fa6ee4f1f0b99bfd39ac37e4d946071819b790bbc2ee39a4f170e195ad3c4c2ea6e64e770ba9ba52ccc2fa6e547db0bd8b31161c2ee161458b0bb8589160c2ee16043470b983450ebc2ea0eb43a70ba83a50ecc2ea0ec43ab0ba83a91eec7ba1f647df1ee87dd0c4c2e20c4484f270884d220c85a220487b2168879276c9be2764d232718d210adc9ca0ad4d272718d25347c9c63474d2f2718d2d215c9c2215484b2708849214c9c2214430f0b8830d399ce763994e4339d8e413bacf123ba4dc73c48dc5003cf720034e7f3df8e7d376cf7e3764efb3df8f3d3a9cf5a3a94e0f3d68e0d2eecf762ee4edf3dd8edd38ecf7638e4ee33e28ee13a7cf8a3a74ee73e78ee5395cf9e3954e7339c8f553bdce723cd4e8b39c8e89361cefa3614da73d48da527acf7a27a4ef33de8f4d2eecf5e2ee49eb3c589e93bbcf1e27a494f3bd894d3bacef22534ee73ba894d3b8ceee25348d73b988d53b7cee22354d6b3b788d5003cd6a0035c8b29d834b0b9834971ec9be7305c6317f8bc606e865e16b5c4708982bd34ac9c634a5c0b0bf9c791f8c06e1f85c030ba9c016f0c2f66f05b770be9b756dcc2fa6dc5b870bf9b856d3c9ce6d35b4b0be9b490cdc2f20cd43330bc83311f9c7be1f94bcf21a8bcd070c86e070432b0bc83290cbc2f20cb43270bc83250dac2f60da436f0bd836d0f4c2fa0f443670bd83650d8c2f60d8435f0bd835d22ac86222a489f218889d229c86222948231f188211fac7be1fa47ef1ef87ed200c7c220043e30be83e10f5c2fa0f543df0be83dd0f6c2fa0f64d4b2738d4934ec9ce34e4d432738d4116cc2fe16c45b70bf85b516bc2fe16b45a70bf85a516ac2fe16a5b3f0bf9b3d0b1c9d20b142bb27482b90afc9d20af4d3f2738d3d351c9ce3515b8f1df9cf56dfcc9a7435b433119c89480c2fa70251ff0be9b7d47ec43e6e351f32749b4147ac22209842cb27482c9479c87609251e31f3880d477dc1e1a351db2068831450c02a082508f70a80493ffc1723fec2861e182c327482c13b4cb1a73549d754d96860e196e517ad1fa47a89d647f82da423868a477871e1a191e21d282d2450822627485ea24a886226c8ffa3ff918a74591da6fe833e3b491e6071829a098819e5a14ed32478d4e3578ed24808c8a47c5c2b2749c61479d1da08989d217a892a21889d647f8ffa462868a1a19bfa1d291de478871e0cf9c2a5e98d524809d064799c7a15d993d47dcbe271145eb17a91f5711c85a26c871e7115c5b70f8f953a4c7fa6d5880e3a48e9d17ad1fa0b6908e47e91ea27591fe17a891621689b20b491423b491e61c48c8e1a29d264779c4733681de7115c2b53991da46286866fe91e20cf996547cd1e626f920273f91f22d189da7168d253b4c9d226f9d0670a9c1e480874e4788c8a30c9cad17ad1fe35492021a291de0779d261c7885a24589b22208ed23c48e3e17a82d24509d061a191e615d91e1749cbe21a291dd748cec62025d1f058816a0125d1b186868d72cc2f272c4ca33288c9e2854e973dd8e95742ca1670c8c363205cfb2c99cf9372ce763725cfb2c68a15393cc9a1e78e4d71ac61a1cf4f9b3e789c63e68d2138dcf7238d49d747e89d673e5c3b6f8890d396cc92271875a30c8d2135fdc3a39649d73fe8ffe2759c6a35f91f971acd6224c89ce3268c3a71a8d3a3208b6e1a2873e3404d7f2758d7e74251ef324875a7324d7f47c89be24c91ea1fe8686479920273f8c923fe8ffe4788c3247b881a74591da2d18d7e34b5d1708989d215a81720ae827e0a09cee0989c1606a5d0b0b49141706c9d21e69c19740ceaa3a3487f216887d73fc226274874e1d882c605c91d9204c7fa2045c5f07188a324a88a135cc00e3be8d711e0c9ce1e049d747e82d22755c3f3c48ed13aacf9e3aa5c230be9c5d6eac76e74049d72759141687cc3a3559c6a667cc827229c35393c9ce66749d72758e4d228c86222848bb22e88b619449d7)) (q (ReplayFast.packedGroup 6 0x504541f5078cd25095f8302c83657dfc3620d78a8202c93397dec0b20d74dff37f8555537c452537551702c95132a08365537d51253a94d23318626537551318995163338cca5445f775278cce5245f4f7d3947d7dcdf7212190c643794197dcc9ce2db957a506df727dd93b60e394197ddc3820dc93e57dcd3c6522837a5025f4f5278cca5265e1325a8952784464b131864a55e94091a9c6a64e3d38e12f84e14e3df4e52146a74e394fa12e94951a8c6a21a95f6f24792c177fddfe04d5f6b25b896a27389d21ea87b20ed86f17d9c0322855f630b491397d7c7721d691657d6c9ce274921a453876648e5f570a68135234c50e2345f2b0289f297d4c7564ab44e312684ea138937e23494097d3c49a13084b64e288d25055f4b1d787624615f472a383650d2c0a20d25f4327480aa05f5f3f2b483ad7ceca722ab5f371b387a97ccc6661ec5f2f02984e67ca514727389d245187b1487c7564875f2b29e8345451d08a1eb513f27389d245151370b491c5437c9ce2bb8a8e2da50c72738aee29f8b69422c96e25a858e1bc507f2ab8ef637d50771a2907e4229076437507f274907e431508b0b3908941fc9d244f82da41f508b0b4908941dc2d641d50d744d82d24355f272a39bc1234c9d2234546712689d212884ba519938e234c11a02f817d192d48650e84d6525464719288d21915f2324c80f56e2c11a14383d904ec0661ee9b8a04e5f1f0159b39790ca727905f170409f15790ca2a7909f1b0189b397c5cad212a855237f83ad6e7c0a66e75f1314783d9364cd9204f5b9f29d84b21549b9e0d149df27789e22c45f0f3a28d89349cb4634946772428d3a34f8a8e14986760db5f0b2f185ad7c1c92a26d8c0a2265f0329380821fd5cc32459cc17bfc91e7bec9962765ef73ea8fae7338f0e21288b22765ef324b80f207d82617bbc91e0845eeb5ad987a10c9a3d7b9c3d60f881121255ee30209b657b7c44e022814d7b6c45279d5ed713f83d960cc9b61fd558b2968a623405567562838e0e08396559558b60c83920de958960cd83255b5ed3625842a5b45ecf624842a5b35ecb7b299d662e83ea68e5ecb7b283ee10498697b2d8860fe99b576ccaee76c5ec77b198ba5b9841668e5ec77b196c2104966d7b1c42a1079885563dec60e4837a5635ec765183765775ec301e80f57a5dec27a5969a10096617a5c40e7a55ec35ba98be0ff99d97afdebe101842a61b5ebf5aa83fa59c5ebb0de838261e5eb700f80220535eb300b80327355eaf66b987e0fe9a317aadeaa7ab98d610898b17abc4121069ad17aad87e694842e68c5ea7297832d7a8c37a0e0987d592c06a01c80625925e9f14483617a6ca660ca5e9710c985d7a4c08a0c94e433b58e4217b5e8f17398297a2d89659f842663e5e8713f9e832bb83d560cc38660c5e7f00d820d79ec89a0835e77297832979cc0860835e6f26b81320a947db2a387d979ac9b62c98c1e33f5e6726489d9798c092026889d797c95e25886ed796c3b61214adf2b78821734c76e7345e57021808e2275cd32d187fa2069cd234b5d1f78b9d1e6d8de2e0b182c208d9b61794dcd63515e4f059816e0125ddf0229ddd792cc8e3365cdf34f9cde3505e4727d85a9790caae78fcef637a5e3b0a69b5578dcc920845e330a182c178bc27e08b82bd78ac5c61935b7b09f9b79789caae0379e233618f31787d1ee35f8e59786c81a2145e1704c9641784cb2e3425e0f0ed86e1782cca61ba5c1308d9c11736c9c27365e072d78bb1780cb2e3405a9315d87561c19a91730c99e1f39cc177fcdde3655dfb2c28cdd483d20e77f9dfa66a842a5a55dff0fa8416104969977ec3fa0ff96b5483d20e61e965e1019859483d20e596841e6175df70fa841a10499d977cc3fa1009a3d483c3f20fb9661457da465b3840666f51430049141452c0922998335451d14a45187761d8915d451d1461d9920d452d16a1d68772452516b1da87521db916977bcb2e1215deb02587f5779c99e2205dbf2638881292cca22929dbd773c3fa10499c1729ddce7799ca66a85de717185ce6325dcf6409dce6c25de330c821308489d9777ca5e7774e533948ed5777c47a0cd47b727489ce1ed55175458cd25485ddb1f3887d716dc5a70b5dd700583d9774c45a7085dcf16f9ac5772c3b61bb5dc70f18a15770ce523ec4dff37f8e1d3e6cb5e35142133e68efd081c212006820573dc91673d5dbf2918d0176ecc8a47d5db72bb85120f65db304483d91f1c7c62625daf2d79b4d76aca7e7255da77258d39768c08a0cd5d9f2b58a15766ccb21ba5d9771f889a33f81f6764ca5a1fb5d8f200890d730c87a7308841762ca621f95d872c987ed760ccb23525d7f08a826175ec94220f4ed32c98ed175dc81a3b95d7330d8bcd75bc8e6242826175ac08e1fa5d6729887f5758c7fa43a5caf26389121f39cad757c2ca05ec17605e80491f6c0be1f65d5b32987323434df327a8df1755cd563269d5330e8d393c2c5a2) (ReplayFast.packedGroup 6 0x25b896a27389d21ba86f21999339501de3e2aa53d70fa93d54fdc01e05353e7534947e10693d54edc08a7a953af27c832d4ddc1120f45363294935f022832d4d5c6664d2ca820d8458b2ed85894d0d3424d5935e10493494d0d3424f1841e4f55343105842a51f533f29492794cec50a1ec527b01f832d485cd8637952070fc9f1512fc82e481446b12f856611a513f0ef83ba4e39f660da50df437933a0e293e5437c38e48550772a3836939bd5d26d1496725a89662d48af9134cfee0b48fdd11ac4d249e907627389d244f846a18886821ea90de4f7446b134927a11a89ce27486821a287aa39b513f134927a27389d244f9485422c06203f9dfe0c44d074d882d7341911e0b59079341c2ce17fc2d242c44d325a846a25b84be0ed86f2422907625485fe17d848212193ae31d8d0613493424cf838a4f593fe4ed93f54d0c1824dd44d3254896a3419f4e134533f254896a341932e4cf93424edccca13453af23f88de4e6cb9a320538f281835601253274f193260e494894ddcb6e4dd853a4e2ca820da537f0da85394ddc0b202a853949ec46a12f896e25a874e772927911ac72e49e84694dbc2d24c15363274933345f90ca0b690814c6d2a60b491054c5d17a1f3916d49ec682487c9ce274921e7d7923f7d49185487c9ce27491624a5916b1d99275451c5f219e446b4518469454c29a6f951471cb89d2273913f1a087a93d2ca323d2446b11a86164f7446b12f849a41d83e616e861a17c861e4eb94aa53f806a2ed81ae28f83123758dfa344858618f846a52190df0e383720e294f25059332431ca823cfc0b20da446b0f988fa23f8902237844211a846e513936253d8102160caca0eb44bf12f872e41d83e616e861618685f218785822748e3743d8b8f48c872b0b4914d160c9d227387ae160863e1a693de53f93ae52a8a3e01a8bb606b9b6e0c4469b274869a1dd8762459469b27389d2461875e4ab458327489ce1eb858245a913e4a545834f794fe4eb94aa28f806a2ed81ae0c48dd634485860cf9416138835e3cd94fa02f944e1369389134c9d24c091820b4912112fd07627389d2160869a134872a0d8835e12f8a8202c87b24df472b1ca85f6134869a160907627389d21ec896e25a86ea2e394160e084b612794f253e90c65134b8f27389d212b916a44f9412503869649e44bf12f84e251944d31a6872a16084d241d8b8e16e896e25a89d225488de17d86261889c7e3cf86ea38d941653f93ae52a837e0e08bb606b933253c9f0253b806e21d8a3a454923e0b481e93cfc9ce27487b12e3c9ce27483620d78a8202c85f61ec896e25a86ea38d937d1a6c67e2e3872a25b896a27485f618886661ba869a39bd4be4eb829e41e90ca0b5911d2e3c72a134896a23f890225485f6189867e19e91461148d0e4c088d344882da42d472b1a0907616085462349f867dc84d20f989ce2748b8e0dc94221ec85ba25b896a50584be38d86921ba872a17f85fa39b94264e68dde28f806a0c44b8f41d858223493b627389d21ec8b8e3cf48d323483620d78a8202c90de4f992170e59315437c38e0e29f7d234c66671b869a4f7838e0e294f25459331160d07625b896a27389d215b947e1a087b2521921e1a686ea17d9f72525938e160469b27389d24859f4a16044e32a38361134c4e215b84d24e1947e7e386821a646a702f835d1a6d07625b896a52f869a38d86ea1bb83c217d88d27d090dd1a6c4ae12894122349445138d0761a99f8e138936e1a6931a4dd9bc22a08a8e064937e16084be519537f4cc839653c531b2e39502513849e7e44b8f12b85811a6c96e25a86a67e3936e1bb84e215b90764df93760e0931a060848e2e394f21a694594dfc0be1a0835d4ddc96e25a86ee501869a505536f13886a641d88d20469f4243794de114931a319941d4c6c37e0e08c764ce44e31a99f8e15b9076138921e234811a5029f424c9838631d9489487d48625b896a50e86ee1a6c69a485c9ce2748582192d1661dd92ad138c56e7e39486273949e7dd9f92138864a50e44e315b907653784e27dc9495437d0de0dc837e4c550df4c6838a4ed46a715b84d27e3937e4e2921616084ae1a990de4db52174e2896e25a93761bb84a27d644d315b84d1455cac62c4458327389d27d69c6e137d23a453877248444d37e3896e25a84de1bb84d2160915652145837e384de134896e25a86ee16091571a08e3727389d244f91564879215160df8e41d94be16094160dc83824f794f218994fe3328cd25408b8e53d45837e384de51394be41d83e655e94fa7008e0238d858253f8cca33495022e694f5160c5ba18993de18a85fe0e3838a4eb94aa7df81ae1a7863e160557b52f90762739f7255e94f6334862653f44d313484ba129944d134d4861349439137df8e0549f961a990de137941612e9409137c4de12c94857e5c68a48c90f60b690917e4c9ce7e25c6f25b896a71b5f8f27389d21a087b17e2d23235492397e1d3d651f8372))) (q (q (ReplayFast.packedGroup 6 0x6a8a0fe5e785c262b60ff17585be6005aa363298121729aa183ed5fe2019ae5184c6126cf512b2638992266912944cc2d244c521748582e14c3c9ae26c930d83ddf7e0d88a824375f0f04683e16d3c78e0a19d366d3890a4f582c91eeca2620180027c387b983cdf72123832583bc07e83aca520cc60e704683d1838c86e218820d837cbc616a427b09e821e1d582b5836cc9a3569c197e6c6367e6606b0278e7f01480dd1f7ca423768e7e1f7830d7badeea81a60d72bc83dd52de05e52d60d33aa9c5621444ef0cf84ed833dc563aa8b467f2dfca34760cb0098365534d4d230a60c71899f49830c38e7c660bf02984b20d1566b02c80f5592d64a82f963601b966982fc05e019978d7bae0be7ba841210596e97bae0be5b1842a7ba60bf10b843210696b581ae0be81a965e10d9ee981ac42281a60bf622967210798bd82edbde76360b730c865182ccaf20f560af15994262ec60ab1ce94fd829c9c22649d75828c9b63268cfd07fc1b207f609f218886a30a485321588522329d29826c2260b1609732c8d39824cad213583a9823d0fe49782d2456608b006801216b8a020da47df07687dd821c01a00586c211283de28385b1820c052287882e81fc8061ee607b1028e750cdc6ce6d240c3114833502ec0ba030890e096892a4504af72bd83d9406c686406601b4be8d524bf5dbf4b28d524b34f0b2449dbd312cc4a3c25c372459c3508bc27e08b4eb76668eb544fc2f644f5d9726d9d953d7cd623d75cd330c9cd1714e01a71460771839d832f18c291e2c78a76060732d7949181bc48e7dc848181ac42659860672958c29818cc8a337605f21b886a16b605b3578781815cd5242d6053463815e46f47c721987c5813c406670604b6bf99e20fd9a457e9cb9a7e960472659c2d810c35214d5cbf2858cba72f603f0b48fd5796cb3a14e45631589e5980ec6fa1cd9e6e17a5f532649f5180dc56217a5b436d09c6580cceb23a5a00980bc70a17a5c4b1de9c4980ac1d22204eef04a8eed043c10e05348ab6e488a9311cc4634f602715285e9808c0920835fdf14581821205bb32279bb271f4eef3bb81a9163c58e7f7601f0df9f29806c2fe0be86e1805d2f60b49119804c56e125600f0b492c5802c7fa20360070b49111800c0be0da51eb47a804935cc56e17a47d71f58d717ffcb3a758475f1d792397fed1067fdc2da4275ff30b4910d7fbcf0e71e4ecb2688ec97fac0aa0125fe725786f54ebc08a044844e4eb83d9300cc022f35fe33ba8e617f7c77a1cb9e0d7f6c3b6122516b1dc91697f5ca5a1f95aaf6ab981e17298dd308cc222ff8a157f1db927f187ed7f4c6ee7f3caf62085daf1e29dad7f2c8ca43a5fc729684853e6cc521e58f997f0cc5234e4ecb0768ec97efc3ea6325fbb20680e97b5c9aa7b55c273c580a27095fb77338ecd22fc81a3aa8ee622f90e97ecc08a7d25faf6f783694ecd3fe4ec85ca52e5fab2b883e17e9cb7634e5fa356287e57e7c6227e6c0920cc5f9702483357e4c1b616c5f8f4ef810d7dfc35e0d880c66f74f7b3de87ed7ddc41263e49372b883dd210c2f20be848120ec83a24d884117ec1b617e85ad7dcca5e0cc5f67298808e1fd5f5b3148d45237c8de2625f532068b467bd8d297d3cae20f5433729783357d2ca660cc5f4367999c210498717c5c3b614d5f130e799e57b5cc8e7b55edf2c78a157b5c70e77e5ea732282117a7ca5a77a5dff1b8865a14d5d7b0e786ad24ec93a75e5df36228bba66e47c31f088662435de72649c79776c146052804947ac92e07b91e9774ddd269e8b926a15dd32e88b9a69b56cf6a998161749b11390ce42779563f5b3887658f5dcb08881c16c5da36620842e698560b5829b160e498dd3b1da3669188765f5480b3e89cea1aa40eb216899e3b840e73b18809000c0e600080e9753c7860455c6f08e87920b15c372679dd96e7c3826e7481724588156dbc91670d538f0bd938d1a6c69a7d6422f08b82b92eec3ea77c485f2178bb9540c9ce540548b26394896d1ca8e7a746770318675574caee7b555cb0449edd566c07e0c9430b08e9d4d0b8c2e20c246070bf8605452c636452557b1659b41311cc4e3119c967198d41212c7fa21255670a182b9545c81a743550321987c224c8c3a24354ff3038d013b2cbe23b28881537c9863424e6b55994de39a98460e2959953ec3027a5842e7af54f71b4898953bdee612154df55995ca621837664a54d324a889d52acfca0b68fdd527d0361f39045524cd5e754548b24489d9511cb3a2a78bb14fbc78a74d53d70468aee7c453bf4fb93d651184124ef53d70fb93d54fbd47e4f183fa50e53e74f993ee104842e52453ef4f184224fb5467473913a1dc91a1516c08e29687f5513d3fe53a841252754272d68b522854d071a28d05508c012005817d507ca82294832e0048365505c3d20f580164eb54130449dd1503c2fe0be86f1502cbce28553272be8a153c5c2e63c550df43793254cec9fe0f646eb) (ReplayFast.packedGroup 6 0x1efa16e7c18fde40b9d623aa898d084d00230c906e22d89922708ede248821a27682123bf893e3b687fa3ff900d3b7d06e22d8fce24787fa26489c227682123bf8f0624f8eaa5458ede054821684e9d261e18fb93f3d00e87f8fcd400c8b67078ffe400506f1d388b62648ffe78c8eba3ee815224889da3bf8eaa545900d22dc9922d18d1e32288b67d4884a1d39e32054a12241b48b726488b623289da2d990e9409cc3a357a095347c9922069ef67f28d1e3bf88b627647c31f0902585bd0623549069843cc3a3579d3d829c33e15299057a5c15271b5e3b6799a4a0fd9b0152ac79a706823a0b247c31f094aa41554fb53e9e95527e22a61f98620fc966541cc8ae3b8506f1ef906e7c190711f0d03e40b90561efa10e4189f06411885a3f782762638eaa71587c235390368299d623218c922ce9d5241a47c388d89321f082264078e5a85b498f41590462638e9a3b0904640d949e78e9c3588ec98633f62370b48fed843d0563f7a10e415891e40b610f2658c8e24c82d23fb87c2089901e85b875a84360331f3891a7509d62091a03188ccc3a3579c751f1cca61f148333348831540c22654047c727482861f1620f24ba20d1f0cc42274823a1f0622f25d896a2434813247881188ae22a10583fe66b622b5ae83ea5a762272b89b89537c96253762234db9185292ca4a3426207117a1e97b7cb2a7b7462f024862e0c96077299a0753b9c9c22068ee68814db32458db270d5d038318c8167ac7fa1f3881a8029d02213558b18c9f4935ad58a1ef9f05235c9c21fe885a26787ce35a8eda2358e9e3a39cce67a558b24a95890b9c2e629e8f21791de460cc621f55c837e60e621b01f80f5885c76e7d462133ea9cce758620f07e88a5882c79e826c172826400f0038135881ce9a20f620308982be0ae81721e961ff0899d4d87ecc3234a5c8f0219c8e08059eb80280d222e576f1e69f595d1d74612984ba67a57475db84a25d1467719da0bb6f3a0b9039c9161f387fa03961f7310890d35fcc3232491ee35f8d2d87cc57219146132f1861187bc95e2be61eb18c9e99879c21a3d55b230169b2176acc3a7af9daa34f61e3647974a13299a93a4c7ce3a461df27384e27dfa1db25d9d51875c38e60f61c30cfa1c11a7d906647869e64661d314984e1873c66613861cb02587e9745dd8633f558b7c18c0a26d958a7454c4f0d884e23139365871c3621a9835e28180126d861c31d4994186fce5e728864586ec0d6074881586dde767a68d0136ccdb209261b32d19d4186bc09e20180de7888ab186ac6b217c85a9866e19a4984a4f2939d49141c5067d147df24b8899162c1ae16240e33ca8f321f78d8603861a729d8345868c08276449072418c81430cc823108c3616b41eb20b8876430406f21d806e06b8bb617481e9867cb2e845618305e8f59750e18270d5b570c289867504eef05c9c6d3acdc1224348bb1fe881a3bb9b55220ceae3ac8ab672888ba2205cbb2d19cb9848e1225225a1f24c9a1d667cc3a667619b3549265865c932864cc3a357a12a3205fb730c884977ec81a7ed5d2b26c872277e484b71e8b463bf8eaa7159d2a212618f074887d862c9b62288c0a861df0633f80967645d7b1d89d79860cec23aa9d6174dcc3a74d602b269a02985fcc3a74f613326d8989842c22670aa10a73b5f9b255890d2d8cb627554aeb2ba8821797c99284c46e31d88b463248d2d183ca667e686e2797860e2f18f3a534607f2999f996c8ca2681f55bb0a18cb21e386ed359dbb637e95ba2788f1d0d1cd660d1561f5879b2e2019b2185ecb2e358a11585dd20e12085e985cc17a1459e2d85bd50241a51ff47f8ae270183dd85ac2fe0be86f5859c86a16c616308982b904ec80604e615f7a89921856c22a3dc42530da82526f761571039859854c2f60be8539853c78282c9e8234e418706182b92eee14e77d8bba66a614f61e98be0fd985d852cb8284a61470a082b9850c0ee0949d8d84fcb7e84a4bf72858cba2fd859675c5bfb7df866e6fe613b08995657f2ceaa7159fc984dc07a0835b5b2479ed66d69e65202c5762028e5975ec2761c29d791aacc8e1c482761aa61332d1881a7bd8d2582acb2e358a0a984bc0ca0d9612b3d48caa52461270e68489848e0d23bf611f6c098ca10099e5846dcd64d961173298736342611308e82bd7cbde668298efd153c54e3888d6e7cb5ebf30e8d454c9c50e2a09bc125cc86621a897225d93256ffc8ea19b97fd6a7c45e185832962ac1022b283b15ffdbe20da80c624357f36ff87b15e6d79a6a797f217685be5ff580f0a6829e598579b5e6980e63185d2626580f17085de62a579b5e0978617197995fcda9e5fc85ce6035a9f17885d61729a9d7a5de967af843610296592efcbbe2f28639079c1ae079521701692160374df737d8e0a0d1800a0eb42cb26182c97eddc367ed884d843cd52778610b064827e0ae610708a816a0ae610319585a5078c1ae07860ff0dd838a64e5aa3)) (q (ReplayFast.packedGroup 6 0x13a8506024a06e40245070c39436510841e04a939e0a890e6433a06e0e580124e29455118d44221a886e16c943e13a830e50d837e1188467515810a4ee8f3a5148806465446304293ba2188a521188c6e7e794524668de251a44630428f3a4ee430f04293ba0c3845e25e897621a886e11885f616c85ae19586ed118c10a4ee830e119945e1179442118934e218943e1418622189939e51a82a2334806f01b82ed141c10a4ee830e117944250f84ea119945e118934e3ce945220b925113ac10a4ee85c2171939e81f94690c3c10a4ee960651a830e042900a4ee430f04293ba25e8976218939e6e0945221d830e5158a524d89cb26a7934e17d944250f86f20a8806e442870e43c430f4e7810a4ee9b8251488760c388f623682620c3931e5148806218824642f430f04293ba01f897a25d8862255a0c651a81ae4e7830e49e959a6e08a5e18585f6514945e343944250f86f221d8cd201ba02e4ac430f04293ba06b939e01fa0c651a89762188956118845e119934e510945e3438cd20a8912e21d82ef1fc945106bc07e218886e1888256082410b042939e69f9259042db86515925a0428302219886e01a8ede51a9bda4dc81ae50d9bce0e3830e3759bb66ff94020bd80b277641af01a9b865158a2a06b94020de8a76501830d06bc10a159925a6f693721419f7a518866651284ea512925a14194623b7946a01a9b865158a2a04283e625e897618f865a50f86f606b85ca0c48dd63448ef20bb85861a589e65108f4e187946e33c87416ffca7682f5bdb0c0810a4968ede51a818e0609bcf120858a1224edf496819204283e601a9b865158a2a17883123798d9e49693720678ede4d35b870c0810a4968b925cf5a7f218886e095807a080573f069819e122525b5cf925a50d573f4c785466e1973e5158b7e4c785466e1973e5159a7e5185b874c780560e2830e3798d86151810a0c09b524dc9bda1229bce2dd9b856f6dbda4c75b87515931e6e194616f6c38a015830e3798d866d4818a4dc5bcf04283e60c0934e1228b7679094615cfc10a0c08b965cf84896e1c0560e2830e3768e1e3759bb604283e66639bda500944a148935569fc0560e2830e3768e1e3759bb604283e666394022a0855212684c26f09371663c4b6807525b496931d5cfc8622019fd6514525b0158baa51583920c38dea3bd8baa5158b9e5178a362e29bd6518430f04283e66ce8a3e28a946a31b9455042c30e2eb81092e5c8626e1461b218886e186a13525cc61a69f430f0c3810a4968bd223688f251b8c826668b962af945e3318b824168971496c30e2f4810a25d88f225588da33f8b96320430f0428b9e0c3458b187973d0c3d46a17a998e510810a51784324d3861e69f897a23d88da061819a09882d5042d436712810a51a861e5cf945e10685e9042d43617a8416106934e517830e0e383720e29456500931e0bd8a824319f820429bfe199853d0c3c58a0c34de321d939d162c5ba1789a7e4e7430f218945a5149bce28f9c4a0c38dd63788d123da9cf6330925a17c861a50f858a4e75cf7218945a5149cf617c861a50f939e2ed88762fa5cf7218945a514925b69f939e21d9259162c58a739c6921d15c4b510841217a5bff21a88662919d9d6f3c86201c8062514945a4d35b872019d6a5145b5302780dd69fc086838573f33e973d042c076219886e0429fe9663c42e0fe945d237c8da23757730fb96e959cd6725dc969610296b55dcc43610399a959cd6c666e840668f565b596841610983f261b565b59696720fa96a9596c3f610696595d4db9281f88995cfca5682756cb6689b320e196215a4c91673954f73108c3a1ec46d71b594f558fd63e5af51530a19d993b7c05e45447bb01687b935ac44a3b74a3b3588d6901bca3a01b40e726780e535fc75a35f5647246a18d58ccc52853562b105a0c1160c3f61605627149a1cd162c5d216253b7195a1a94ccc91a80a460301f9669146c602821433714683354c3c99a4c3506f01fa0c511ec47a4ed41230489fcd2bdc1222bd506b1439bc227f9b893adc0463ad50470639fdd22fc9c222f503f1de9dfd40dc92e765502f2679cf5315cd5281147b73159c490dbc7b60db80c66f3500f0899ef27474c4b32d8c49141c0b2141500b02486220c9500314a9f25160c4a60418581182c60a1b181be6e14fcf17285d26404edf1858edd3eec2fa005803e0469b613b7c32a0c989f200583dd0b0e0e60f482820b04edb28d9f1d263c8a626e493f24f998e130973d24fc4b612c977122dc42622d84b612c963122dd6921309625227d6825b284e658a47c764b9a7e13997510b5c2d64cc47c324491f518dc49a0d8a1c1134c89a18d889d0a5c9b61f140eb7588eae3a789ae20689c21f39d4203a829620d404741584d201187c28439069011c0461f042132429bfd011cd16134903640f821222d828634587be00880462d1900a87f87863f2a16e3f79f066d4904608085ea7ad81d204c8d1a59148b7) (ReplayFast.packedGroup 6 0x140c2d2458436f25d89ce24c8c3a089890e40686864078cb232a85aa32689862579c766678f526f891a2484869e7118cae32c89762738d360db85e617285026019956095837657b45e7630983a13984ce5ca9f0e617450317283920de97a609595910dbda96140989909ec30a1ee893230e8c9a32c874218d86e62e5871232a8cae3218976273863e15d85aa09e950208989e61d38d361e79cca6a6836e397993e38e86ee401999e3d4918e2f49a960de85e509ec6361b98b961c48cb232a863e16a8c9a1d0830a15d94a652887ba09d89b232189de0b487566a49cca34d8e626a68dce3ba827a21192e9277ccb232a85aa24c8c3a32b8c9a25d895e2738fe63fb999e3d4913a6a58da62d59ebe140989a1a7e07e277461718595910c2c7ba24c8c9a32c874218d86e62e5871232a8cae2618976273a08e089830a711a10670a82ba16a924234d879e0f891927eb920a0cf990a657819612a869d3a2c1de07390ad34cc0167484c2b089a1064234b971b9863632c92461c78c9a1d08cae2618d5e4a982da0b4909e4599c4624c868688c822634d91aa877927648682ba0cf9f0e657990a06584aa647463743f86e632c91061c18b9641e8fde3f58c9a1d08caa32b897625789ce30e89324368d323a28f52667868644085766a586363518da627b8c2a140989a798a0c5140c37a0e3993e68685026fe4da728597fe299993e0de989918dd1024368cb24418d362d58b5e18d90f534ccb9641e90fe1b98cb24418c9a1d0898634c8e8a1a18da53a2ccb232a868616a4da74409a9271190c9366e0f285d4b9709087bb26182d60c2868d076c1da44646e71b98c9a44846e73698ef208989861ee8d9a3268cb24aa87021d08ef23a28caa32b8c865db85aa4a485766a68f461d3879e1b98b9648d4f473bc89e63694ef332693023268edf0b49181369cda632690b53a2cda634d8c9a26190b63a29c464604e8b3268de30b49301369c2da326930122fc8be36e4d9b3269261363c6860b5436f6f7836d344d20e17a43470298a7612c8345343d1a615d91b12e5c6ee86f461718599552c4dcee09847db1f69965279c98671149df3ce8a665344867024a0e9132c4ca136995d1f8d91e1399a411eecd320af46ef13984ce5d69f0e6714697570838668e46170e49839171d94e68c83720e0837e62c9ace83b95e5161c86e85945071e19d5d13ac51683944bf32382767f886ad119c4c2154445711585e9118c45217a430f2b1882e2c442ef0bb838e0e293350bbd3120e593e10a8c3826ff420312585e907aca8e144a0ca76d41e30c69e8106bc66614886a504fcad201b8a72382810b39c8b4903ecd8e04f406f12a9f3d017c10a4ee805e03e806e185a0ed01bc10a4ee80fa01f805e0c3943621a886221b945606b945201b934e41b946a18686164e79f7221d945e20b91d649a8382174940250f865a16b40fb017830e50d810a4ee931e18581e209081ea51580fa0e5806e11d934e51782023ce9451080c82e1ee41eb04293ba01786164c7830e50d88622948c6e83a946a6f19cb23ce9f9e004934e11d94524e7945e20b8876475926a0df85d2500943e1969389078c10a4ee805e18588620788a5231ba0ea51a9bc672c8f3a7e7804e4d383e611d94524e7945e20b887607a87e249a8e8a0738da205041e304293ba017931e0c39436515839601b934e03e83e611d945e28781ae5148806820882e3a18f463cc89de2ab41af04293ba21887f103ed45601b810a4ee805e185931e56b945220181ae1629f9651a80fa4e741af514934e0c39436517842612f40fb4c7810a4ee805e18595ae51488060c394360e5886221d91d101bc10a4ee8e32017c10a4ee81ae188810a4ee81ae510862651a85f650f939e0a79442017810a4ee847a5178cd2218806d017c30e50d94424d3841e06b810a4ee805e02ac31617a405f218886e0178202510934e4e782a206b810a4ee8862189946a0bb8876446405f0c39436510934e10781ae16e810a4ee88f62368242118939e01782a217d943e0788da63669be64dc8262017810a4ee82f2219886e02a804a03e9f55118c1ae04286224ee41af25e897621a886e06b86ee1bc865616b41af510886a21b85b250f8462512869611981ae4c7810a4ee808a0c3943683a94560e58b9646b446721b810a4ee8862808934e510886a21b85b250f846251286964e782a217090f9118c86a21b85b250f94420c3943604293ba11884664d3866650084ea01f80924c7939e0df82a217090cd13ac30e042a0f24ee446750f81ae4c7810a4ee9dde517808a18f830e50da0ea199945650083962878b960288a7641f9c89118c86a21b85b250f944213a886a21b85b250f84624d381ae4c7810a4ee808a0c3943683a94560e5846506bd44204293ba77784ea517944204293ba25d8862255906e06b8f3a51a8d0e4e79452334887649b44630c3810a4ee812a118931e01fa0f1118c12a21a886e16c943e510830e04293ba1189402)))) (q (q (q (ReplayFast.packedGroup 6 0x790d25e42c930678ad2a67879e271a1928d77fddfe45fa1fe42c49c327090a9780c9b270b5dff77f868642c5dff4c092324a3930632292da4ba9cd24b15dfb83b95fd77dc372632514708e879a31491451f6db061f69769066c19a09851eb68b85ca62545070a18505325def247a43a332583a21ab49a720b9b0123dc9a626b92d5202cc9220245971cc8595084c8f608458b332c98b1369c05636950bf32d90bd2e5cc362e55647269964558aca2a58a5df32d58b4e773c0462855c337558b4e2d580e30119c3101ac06a038599f357999d153c4b2153480b1d6880976dc2f68714ecb0bea171246c91a3b25807601829a5b95da31369515767cbd60ba45671599fd9766db7a2c45d977959e621224b130899c2a2c45d5b30c8c923918e5671586521ab9d5a34b5cdf1e78b5e05c82c9721cb2a72146ef1bb9cdd75dcc0a22889b63588ca68615d5f3579c666675d173029f063589d15756c33a0e69e59719cd5e30e9cca3068bf2719949174ec68a24c85aa8379c0a27d8fed748c27a81c5cf7302892a30e9d56355a0a22db8c81732c92a3048abe3204f9f2be895a3e79c7d722cf3a2295c870c6848971dc5122da417b05e87a571cc2861e1a16a141417b07b81f605e5c4b2a2890d6ffcc4224a88626ff5c272d1a2123495bff6fe86796f6c9b62289f060258c0a7649d596f3dee61ee54fb53e85e96f1cca68625b8709e9c1a1a35b6f0bd82fa14c59eb24599e96d5c04679349c32709d756a7cc3e30d9edd6a6c7fa77e5a973588b2e85e99e215b89563168c6e6a4c90e6eb8bb1000cab2788800169fc82a0a94f2323a890a3204b3f2cf8b423c85a2b3ff82d5686c90e6f7a12d67bc79284459e31cd9e01671c7fa6db597b0f6994f005832d47cd1f216b51971e79e2e011919564ed40a69259175d29c8666a47e31f89749350c95a2be42cb3518d4224282c962cc78e0a186f5626c68601189323578c3a2738c6e3d4999e21a985e169586f1218e8a123585f00a822276357731219fb2123576f0119c715d6dc96754575325e82b9423d08e3e84c4730ca21518dc63631156fb82c9d51179cafe17956c700583e15aec2d245e56af1c29f11524c27a52456ab4cd94124f8569f2d1a0d15a5dc9a24355bb6d395b95a4d0ae0b691195a0cd5e1a090cd462dfee3eb44d3134918959ed67a5a098ba10d966d5a0c42e10c96e559ed70e63b842a6ba46d704886d559cdd3a03d44d36e484d1335cc8a30c821e1dc9c4e3e88fa63e19ca23359e2a337518b79897527d288a9120d20e12091893a2c08a83a41db3a281da41e566749192621c490fd597d5fe63283926bd565b5bd9b0210399e554cdc32340552b42ea05642c550380692f5529d1ce35491c5528c68603d546f4969e711bcc9621bc546b51a946e10484165bc546f7b39a4551ad8c6624841e59e54635109a460fa99e1517d77e1779891435db42846425f097a141407c5e268a4d0f34390d615d901d515c6a67de81a9514c012009814d512c0a229d9e25288ca220d154430fe841217597bd50fd9de130974150dcca61bc5427016a1ad3cbda365af840666c455b3cb8559502d40a679841e5ac540b0fc83ee5bd5403126934a12b99c264e84c669744af12b997a128991512bc49e12b99f14fdd31e14d53e37d093e27ef9a494f8ddce0fb98952eecbba4f893f60fb842261b53f7622840a61653e32ee9df610b9df14eecc6e34051d704491d5241c8e22414bbf189a1b5165cca61658bfe2ef8bcd4e7d42206a537326796914d3c2fa4c79b494cdd3367b48412107967d4cdd6f66328416692531f011942500ec03a4fd53132709fb9457d15e4c496f20fc99e14c4c41e0fb96ad4acd2b20e0837e54e52b354a83965a3526f54c96820e196c149ad67249a926e0fc977149bd26a676841e5aa526b10884260fd9699496c036006814d475c07605351d312c990946cc86284c51a701f81a933accfa33a91a546bc01e010820d469cbce73e519f00a8012083519b313a0a5465c17a6d843ff59683fd454c3d2839811e0ae43ff0ff915210ca155454d65e100969543cd0f25ae51370059e7d44ccaba70c512f2999da1442c5aa1698a0e00d83dd43ec95225a8cfd43cd6fa1069665151c5467a2841a1059719439db5640082c5434cc3a34f50cf30e827a34f50bf1658bcd37cca2e37c507f41f9139423dcea1aa507f44d90d9407d1324344fef1fb88a50ffd65a62299ba0ff96c5343cd0e467428f0f68af60f5828e2624f473d18fee618840e5994fef10c84025a74f475be98d60ff99ed3bcdb5e70d4e3b1e3915137bc0da37b9f29369ca2a0e49b3932bcad213383ad31adff245b4b972fb8bcd279c05270943370be833650249df24a890d211cc6a7e647bb1218bba17a475714381a91bbccaa32b9c7279446e757e95fe33195f118dccaa32b9c6679445e704aa12501cc0726ea436f0049d390c2c25606a427b357830a1ee8c9a32c874218d86e62e5871209e86864a3836e) (ReplayFast.packedGroup 6 0x1e59f59759c8e22398a9a7695be776f92c5180c60201182f2002a12a4ee9b216efd2de4b88d524b64da3368995e12c97656e9d112443911603991196e8d96265488765e95b7754d926b57c882e57a448f123926a17a5af36dd943e0e59af16e2d5aa0fd95f16ddd43e33183966ba5b531a092156c8d11e4488d5244954db0e5837e65554c32388c814ead4da53088764ea5a3355283965d7543f57c8cc657e53577e29235485ca8231f9e29160d5aa57c858255250ef50f84aa1299765365d9d612a9aed180ce8618095c218087ba61e90da0dd991e0e49a3a365947e2a082124c9974a43b9a31180ce861804de71069ae9180c6021ee90da3818e82379838a36593e62a082120f9906a7aa972a43bc2c643b515738b8555180c6023a1c19e08046034368602630838a57d4e833a095720e598b93a0c38e0e295ed180c00a3a082022ec8a4e3a198be62d972a2b18a3213085563878efa1808b0d3a1c00a2ec8e824368e061ee82fa0e2954a36595e63468e860119b6243bc2b24324e872a080124e283663e691253a0c18a0804e07887838a0dc9591379d57210695f1368c4b61309739365c50a4d54d8b2018d89360cef638b855d080deea0804d6f0be8cba8354a5b66384b66e844676ef8465180ccc631b98c513fc43e13f8aee65e43131a18601091ca664c740df0959ec1014d15628c8a2e6b99b0a0269f4a3069d65002c0522e78052002824601f8a5e0cb8052002824606796f611499e604083e66e49ae60199a4a2dd9b0601b8e0636780dd091d8ca002805206796f60189336692a1a26b983123798d9e6f981430649769036c68279d400b0028b9e014400b57f9a4a03696f6014800a6e49ae635b9af62dd8e866c140df0f9845204d810267940db002847a014400b57f9a4a632838a015805205096f64cd8d6e6bd962a3798d9e361813600280da037a0fa0918a5a3e2981135bcb92014414357f9a4a632838a79f818a6b9976a0278b926bda0fa36083e6485405301481a60504aa720b9e250a8c3e60cb41433a096f60148aa66c040533a096f66c09a4a109805257f81925da81426e49ae60198a3220b9be643b8d96368848e35b8d7a0c39b062df9af60a8996618086866d1414301495fe064976a3a096f66c09a4a10998ca125806243b9be620b8d966b98dde7b8962a6bd40533a09a4a0148e825bd9b020509e25014d6f60149b0269284266328a360e29ba93a0c1a20679b026928e8257299e678e818a597d76a16084a637f4e8357f9a4a6c098ca0e2841a6e98ed9362c05a2899b527889f39360d8ca28a95fe0279a4a0e280566b9a0fa6d492163608d8a4f89bb63bd82a27ce99666dd9b0519cc67224343136328a4201982e258a83120dc9af665990c61968c6e7294143014842628c882e0508d963688e8235e9b220c39af6501cb7e6c14e870e592066798ae201488062899f3a5128f2a3cc99663768d8658aa06a632976a1149b892a9cbaa2e28aa66c1413b287882e04e4aa76bd8a7228795fe2a99ae66e498ca59784325018ed92a9ca7228788068208e863cc8aa579fca5a7525e4306896f578acc625ff5e276e49ae5785d28e48c833e47148d724588d577fd2da79092f577ed3061dc928d56bd0f656b910577ad112443911680c91190b2c79e2d782c9724d106449875a4405c0744190f61d491016fbe0fa6bd49a76b989a65bd4af32bc9f0d56bc39e17a53170e083720df9af677e98c91f6c49e12984aa1f6508f70183e1384d0f64418762449464f4c5917110ece5a1d6908d073d25e1938d2a38481ce10e4e13358891b497864e10e8d2a24681cf07398120f991c60c1900a632491b497843a073864e34a82420f993024c18c8a24692f656b92da72481322c28e1156bd5ae77a978556bc92a0f995ae22992da44b9e155bac1325ba4f935e1980a10c9641383c37e6154d2b10e824219383e61cf8d2a370dc1e0b54d2b6fb843920ac76e348443b4c1864e42c925e4b68d2a45f826a10e92f60779e6e3709c4270d92c510ed2da10e882a4c04d2b49791c61a1928e30c9e1e4a98eba87f8d2a84e443b04c89ae3228b0a74a8f823e49c56383843a45f8cd6789443b471830610e854a48ca09a3bb874e348928d384cb9a5ba4d2b1d3923205492ea152833e2d18e1234a5deb0c191c54bec1b679c4dcf07792f9193ddfe0b3864d272c3ba14f907614c464f77f85ea42c925e4c19e2a1939dea1939306497882b75d9e29193d30649793027898c8a26c826a272821e1dc8c327388cd63e88fa63eb8dbe3e18e967288dce78082b6054864e0a9812a15b92c64b6882a20b81aa3b880d222b9e5b80292e9193c5d21935dff77f824245f93061a392da70792a64ba8eee48c87623249c264b14f573e99ca23d55e573ff92321db8d22794cfa6728a1e64715e4f1d89c2577fddfe42c85ea78993064979e1e4a99d7677ad25e4bd81de1cd8b2e3588d0260492da3019dea6b99e431f392c577fddfe79051f732391f5)) (q (ReplayFast.packedGroup 6 0xe0837e57b40b723697d500cc00a04e803264782e602d9f1e06796860a68bbe5e940b70b9800a00c991e6568e8601f933e0f980b65a181922df9b665ce8da265480fe155806620b8d910b9c00a00c991e5648e065368a527e797a6002813a65684fe02dca527e7808a4d88e8a113a0c60f985ba17d990a658993e2b28cc628b8bb62c38f423d98bea21c87f66e84033002813a0b98ac60e08cb200c819e2ef980500cc2e632c906e340807e0029bce294933e83b9f9e11a85f631f8c621a280f600c80ae02d999e277890e7c093aa5404d7b7729ced32cc00a3a182e52b1c13a2b19a3a7ae819e5ad829a5f58bbf18880de095836d2b1ce862949f9e5f5819e04e88db0a696b50b9c00a10f9bce04e88da0e0837e57c95ee31b8d0250f82e6026808a6dd92dd0b9d3020e0837e57b905e4188c6e83a82e61a282da54a48db04e9a3e570838668e8a5231f8c6e7e79a4634097d633192ca03590b61a28f3a49888a637342e757e8a2e294a0ea0cb85f60f995da6d08bb657d84b62b182e645544ff0a6968510fce0635e9879002c4fe10f800a06896f615b85ea04c91b9166c0a239f44ff068843e5bd800a166856e40284fd166d96665798c913fc29a60444cb0ca832627c9dd510fc4ca1668bbe3d4843e15a941632c804627382fa30e91d28529d362bb88da13f4f532ef84ca0689b4a15a856e17a91d27a193d6843957a81491392efc59a13281a24728bbe10f9b823d44bbf1669b4a47246036039785166c4ca340859a10f8bbd166db4a34084ca06890da3038c0a46491c2077856a15b918e17a86023e491ba44d813257481961665b4b2ea81a618544cb068856e17a856a6d296ea2e2819613256eb43d92364898b0a5ba4f5315b85ea6c89bbe04c96862ea81a63d45b4b15b81a26bbc4926b6cbbe34059d71a282d5657c37a2ea9af5630ca8e6d1836600987826d257677af91c95a5cabe24c9695529daea675840e5b951cb52991c95a6d6ee5a684da58b575f0d8835e27b80120cb57435bb9686133969952fc07e7e080b27c894bd5cadade5b8840e6744f533d49b760e19aea20b96e55bec9321a349e35be89e157acf360d783620f1a09627b9eb1278c59a27895ea423ca7628a8aaa78f9f19185d08e18556fb278837a57adaee139975d2bcd0262bc9d5155ed76258b84325ca54fb5b8843262d533b0d7836200993394eecd3a825a0b1474d0265be46031809959423d08e0de838655c508f62e95ee0dd9955277c8622774f536b695ea0e19951351e1da2739f5a35188e67df49e363084e65ca46035a1843260e459b5bb84e658b449312494f9132c4ca657990a1369739132c59a13284ce5d9459b67784e65d0413b0029bce180813a2d68b5e2d4804654c9b2104ec59a68f9bce180813a2d38b5601195322788f52423848e1808b562d39bce0119532078508f0029ece6918cc64484f53166813a18089e268e8d3681684e26479eba43649e31808b4e6f380462af9daa278908e3d4848d423cb560118abe2d39ece4238e89278dbce2d580462af9c9630e8b4e1ee82020448c6e0cd413b1669a3e180800a3f79b223408c0e4ee9a3a27890da7ec9f4a3ce91d25ad807e68d813a5d249e34ee9a3a3408c0a33087ba55e8a8e6479eba27853bb3408c0e29f957a5a0526b50995c104ed5c203f813935ec37657049e368f87ba080987a76c9f6628d83e668d82e237a8d7a3bd8b0e2788b7e68e8aae201819e57051d340081926478386570459b4ee859a3409bce1808c0e3029c325a09fa271d9cbe7ec9f4a01f90da53691d249a911172fd3ba72f56835a08d015b1df4a5b197714eed3ba1665bcf0bc82fa1ee56831ee977286d557b0be8aee54c4d371ee8aee6f3459b180859a2d79b2200246d3009801603d459b180800a6c890f61b4859a078848e06284a613896265a041e30bc804630e8b4e27381e234d88da7a29579423c5f66d048db2999cca32088da423557b01181e234d82f22d389ce77c833221a80164238bf27ad41e30bc90ce74d81e218d459b0bc80462d38abe18d859a3d4df1265e459b0bc80462d58abe7258f522d3848e7b38e8a4d89b4274b957a16684e21e89dda05a84a5423c9ba42346d30029b2201186022d387ba0809bce0449d36816a1d21b49cbf7c790d91b4c12274d86d232c82fa2d58b4e2738abe3d49eb672f8bf226e508f04886d64235f1f7c783720e098b97c7d83a0e39955091c2f209143d70f983d57c4c0460bc8abe18d8b567258c6e7ad9b4200d83c217da1017c3dbe61f395017b8d2ea7b4d2f235492ed7b3c2f23059fb13acc9d23ac54bf8319999487d21e52f4a872a18b697b0e16e4155eb70118b562d39cd60cd86357a2c5f61899b4178ac0260f646770118b562d389ce77c9cd6725886a19d51d35b983825a144a712997421279739129c4a64745e2755284a656a58c760e972a62e8a226315c772bb8a8e71d5e23189869d76fcc82310868d180c6022ec5da75bb84b65a14797) (ReplayFast.packedGroup 6 0x1e0803201c800a2cb85ea07882fa28e88de43688f612091ba47191b647091be03481322478e91120c48246e48df2b882fa2c980467269202504818a32985421b38b9673e8a9a23888ee23e8c8233d86d51fdc4522918ae20be8aba7269eda0cb8a16305801642f8935164d3d251e84164d6428f329828d129c04684a430f01f8b0d078c1e2164807e0028a5e0bc830e30e804684a9d66740430f164830e00c819212945930c38032078800a1e082e616444a7129853a4d5459329782f24729d522578caa3fd975a7599e22666430f00281e20c3807e125455f01f847a83c868a03d44972978b2e0cb42e70b98592647430f00281e21e0847a00c8b2e17a84960c3448304c855d0c3c03200281e211e8b2e17a830e79d918e1a2848214e47bb36387b11e0cb9200246773288b95164c2e65369591153d6425b888765bc44970b989d615399090c3c30e5d083f2125455f5ad855e5a1454f0fc991d125d90a12d99dd120c1720b5446b5308a9910fced24d941e300c81e210f8482463818a129443f00c800a0c6cb9201c430f64799aa1339a41078c03214e81e20628481078c03214d853a01490460608d1101cdf1e6479eba68e405310f8e0664740332e7800b002831a01c803201440e728c84c2109830e6f28555014c0e66c091fa6929b062ec9326078976a17a84c211396f61558e1e3be8aa6014407300c854e0c6800a6329b0228d9a4a106846a17a8072125446b2a385127e095fe0e2846901cdb02692841a28d85922ec8a4e01c9ae5164da4a0e2819e57f458310c96f5153c0326329b0235c843279043d30ac914d0d2c00601b431b00c99e66c0800a0d29a4a78e831a400965d0c6c032002834a78e85ea53a94e62ec9b5261b429343b991504ece8261e95c20e49a39039c5126309c7500cc03200280e62a382f604e8b5e2d380460d983626308c521ee848e51483d20a4831a09e962634f42932a38b5e0d980262d3882200a90020d894aa1e08292314801201182f60cc8a16725867616488de30089b90f4c7f6340413b00280e600c813a71d848d04ec00a0399c7600280e600c8a8e1ee808a04e83622da89f21a0833104ec03216087ba6e4800a0399002011819e02282f612685266d8813a2998d024729be6292854e0f44a4b158839668c9af26b382b2460456368d880668e413b039849a002900200c819e1ee808a0bd935e0cc931e0f9813a0f491ca1589be5211c6860da45832df80e5158c0d60c4c68a54a413b2ff8d01039c03200282f62ec813a12382022948ac60119b92039831215895124d280121a0a0e9158c00a00c82022a0848e0bd85626f985826ef43130c490c5160c00a0bd8a8200c848e08085621428a526dd80d654a893216083b60ef9c9a285886a1a1921e5ff4583294832e72c801219f9389158dada0ef953104ec04600c8bb200282f684f80322ec818a011800a0678a820bd80e604e95124d280ca031945231086861589be64d5952a03595c257d84c255245633409e122118a4904ec13a3bb8d8d04ec582002850a0bd80322ec813a2af8a8203995ca0118a9e6f8938a004802a031945244f85620ef886a30d921e54c96962779be66ef952a86e95012b1c0462a082f672586367f0850a4d2458300280322ec819e2a082f61ee808a4d88a5283a83e6011818a84a8ac60399be61a2952a03595c278983d35708dfe1604033002834a47e803262f84f615b906a2cc8bbe5d88baa6ba81a657c87ee0e494266b7403315b800a0d291fa13d906a17a8b322ef83d2068803255e967a1fb8bb653e4bbf27b89f278a83652edc8064ae882e5988392509403347e81a206980310f4c34a002906a13d933a54480260f49b8e363434b15b8b8a17a81a21249b825ca834a6768baa6ba9afa15a81a606595f25d8880613692210d2cb8a0d24b0f7c89d010d2c00a068849215b856a17a9b8250794a65ca81a6065834a2019aee5ba92ba20b96992b1ca4a3288d4254c4a5b31c8d011a5c4d64d5463f12da1a5050c402050455f7699bd254d998e5bb454f6e295c113fc4e6869434b54d840e56a41433598dd63b6403355c843254d400b00280326599a4a6c081426bd8bb229d8a1e0e083462aa976a3c98ef66ed8e2e0649a4a0e08a7657f834a3c5863e1f699e64f583e615741436929b0213f854e57f8b7e050454f13f81e2296940513fd4ea53983720df931663295fe1a2807e31f8c6203d80af02b8f7111ac0566ea41436c09a4a0789b061538141078c3e6109841a5bd93626324033002846a2ec84fe00c9bce04e8ff61a58b5e2d38b5654c819e12381e208046972ec8b3a1a591c9129c4a687840e72a780e5236c07e7d247f7308968113fc00a00c846a13f87f604e91c64728c3a2d782da0b4908644e89327418226320826281f8d351fdcb3a04e86973408c0a303919247081de46d91ba75091bd13fc46a0028bb111acb7e0028a9e00c9bce039c04684a91b646e91be4728d023028bd203991c10b9c696))) (q (q (ReplayFast.packedGroup 6 0x42d899641e8d4e26f8c3a1be9d3e88c909e4248c8e09d875242990aa03a881a4c484be3ab9da1003c0a60e882d62488d4e30e9d3e88c87460f982da4438fd23f69102436911a43d80d6086911644499ea36c803e056815607581ca00340a702982d50e8cd5e30e8c1a24a9cca74685f21e040a70e8861e427872e30e9c821e380a5187c7660e8c61e30e86fa1a487460f9867642d8fc63ef909a41e90862658c8e09d8d5e88c879a42490a242b833e216883671e8efe270875209d8c8e3bf8f023958f861aa83a27928cde15f8df120dca6e2a8836266246771878c3a1be892219d8996357879a0b6910244690da443821a035911671e87fa3c08f063e18e9636d9e4a479880d1e6cc1a1e5c92a32047678438765187cc7e17c861e1e58fca3f0999d1e5c5f21878c7e0b68fd63f7999d1e0c8a61ef87ee007999d1d9c2da44146ef0929c9e27646770b6912119cc85a2688ee1180de82454890a4ee45632c2813226c89da3c08e9e3e1893a74a455f17c90d5156c1de86c45176e391f1143cece3b58ea6372883625182a513fc1c622881d9120c9aa12044fb0de95a1125c7ce07496466d79e6d120c7ce2458be27168879114cc921ab444710c987d0d4db6e27280490cbd09e39690990c6cc92793430f1d9876245341af0358db104fd09e1d69099036c0da48f9295036d16a7d79161029c0a678c40b7451823a1e690e5029d3d617c98b100fc99e3a44033549953e100952d008d1764618b46453400b0028b9e00c80da00f800a00880a61a981821a1a1763709b71029dbc22a480be544830d00fc02200c80da143803e060a17500fc00a0088032036850e02f855d008c032036900202f8022544803e02d813a47280a6062a17502dc032036900200886a60c6800a00c80da0cb803e02f802254486a640093564729be606b86825538f3a111856100fc0da0628032036800a00fa1762cba22500fc03203680221a9800a1a08b2e79d402300880da05c8d8d008c00a008847a00c80da148850e02f82f6800938a27b8a0604e86ee4728a3a2cb945a17a803e46d402304f8682036813e00c90021e5850e85d83520088c427b085225d980be0bd800a79d9f727b78092196866e02d8c6e31f880288b8bcd008c00a114802212544530028a5e00c82f6196868219d8b2279d413f00280da00c850e85d8a5e148900202f82f6800938a28186ee11497667e780b7143a176148849a40088de6c883e660180b60e5813e57d44530368032143800a05ca1762cb99d679d413f57b953656a95e60408d1a04f44470e58d9510fdf0e6ef432f114a2250c6c66635142e727b85590b2cad23d3425319b8671049c0b21a189320da89ee666868a827825100fc1267b2880600f412711195c1036c0da068800a036847a0b9812650482921e0819e04e918d049c2e6011800a036847a00c82f604982ca84a819e04e907d049c2e600280da11e80320bd87820679e7e04e91ca2cb8a3a17a84fe6b8803e4738d1a1429ac9047c0b27c840db0028b9e0b9804600c82f60028126036843e047831a85d96324ce431b297975e2cd8ada7f0411f04982e600c80da351811e145a175047c03204994be06a40db00280320498b9218085ea036a1764d08ae22ef933a2cc9f4e7088af62cd9d86329802604784fa46c84fe5288139036c03200280da5d741270b9804600c82f6002831a10f8f9a049848218d850a85d832e004836a156c9fe2cd448327b8a5e0daa1760098481049c31a00280320bd82e6011843e2ca8b1e18d9cd61428d3a85d895e25f898632a9c9604983567e79e2209e85f60c5804a07088ea666431b00c800a18087820c691ca237a17604e8ae214280b22cd89ee2118559237ca5e79d832e2cd8682237431b180849a00c88fa85d850a1e085ea7b19342164a1760b980320bd800a28e9fd613e831a15689d71a18251156c6d224d9e320b544ff46e91b61f391c10c6c13a13f855a0c648fb0028b2618091a60cb460300c800a2cb91ca2e488fa04e80b20379b2260180b60e3860123ec00a00c80462e482f66a781aa02c830d237c01227f8369145c66657a425302c893209444ff49a974913ec9d65b8444756a83ea55c403f62d803e68d431b2898ab22aa880629c95f50b9cb7600241e377e917d00cc00a2dd8031046cd52416407324a8bf2320403f0fa99d100cc1e2002803e1148a5e00c994e120403f00281e200c82e60be803e0f9845a029804684a8072046918e36889e2647411b00c81e201182fa0b9a12a01c9cde41f40a72bc85167af403f00281e200c84460b98ae20be85ea120803e044811a0c6a12a0298b35120dc2276b8935111c2fa011843d0b9c00a07880321119ebe13e91d10a3cae20a39f4d029dec62868a5651a88fa0b9991e690974a02984fd0b9c41663140331e0800a07888de00c845229785ea11e832e01f82e612090d9285c01a16949d768d841662d48fb5ad9686288962d237c78200c807223791c9238c07a59c48df) (ReplayFast.packedGroup 5 0x393868a440912630c907a086800e029856a1ce8732443911609281e6446424b2359111074c68a0b6800e02981d239390b9074c2da00380a63bb909a30c87324278c9209d8172266873a17a8c0e15a90aa07481e771a88a1074d0a235890ae21681d20ae821623590a5074c9622618cfe4298afe04c8ee504fd18a0cb40a71a280a61a0800e0b5813e0b691267558b3a0e89de904fc00e1ce85ea1cc90ba424909e4268d561809d560e78c4e4218b8a82940a700387321ce82d61a08d161e982c2011813e0b68fd638490f656b910274780120d780a6436413f00387321ce8d161e982c201185ea04f90923f0909e426839e74780120d79086029c33e643400f00393021a288d2003c0a600381e64c140a71a281e6029911d041ddb664340a70b581e642c86824a38c8a02992a630c8ffe48c876e0419e5234b41072d192e9029c1e642c86824a381061a482761d6874615b80a61a4874609d89b2322800e1be8bd2306863254081d24cc8ec23b59c423958dca3e384520a985e633840a71a4874615b928e1d690b2086800e1be91ca0c581727568e8e36b92c624980d6029824a24a81c622987ca79643174a38c3248ca1e67288fa61b892e9041c61e07985ea15b878209d869242c905641389b232289c600386fa16e82d61a0928e1d68e5a10e8fa23eb857e73a8f861149e02818839a2b28afe28b831674787a612681724b686722f98f623da8dfa38983ae155881e041937a3ba467336f89b232289c60749a7e19c461f0f9874607982d642c8682795928d079c68a0b5868a187868a1e38676441907a1a091023548ffe43d876e3488fa672881e519dc78e3228d5219d82da426909e1cb8ffe17a90921db8d223e88f8674a90a51e3c68a0b5861e1a08d52739878e3238692265800e1be812e24882da7249de244041e787990d904bc56e354869226585ba3f08fca04f907a426832e09d843a3e88fae15f8dbe73a8f863c38452315a0620e68aca2bf8a2e0c59d1e1e9849a429948a2f98f623db8dfa35d83ae001812e07982a50c5c3160528489111c426111478f0f99ce51e0c5ea1cb92a51d9dc2a1aac04673b46770b59c1e7fe461f00391260b690b9003c68a00345f35f99a6221d9a81075e03e3f941cb2449f6d056d1620cf914d02dc2d2459400f0b580b60034157218892a686400f00390b20e891c64b180d64a3821a029d2c64bd911e0748db24b6403f3579e82474400f029800e42683a20b590ae21690a2)) (q (ReplayFast.packedGroup 4 0x3039bda34090ae4298afe04c90a21f3883a3a89c420a79c351e0c13e3ff87811e3c56a7ba47831a082da42490ba4268763429876e30c9f5242a473b48d876e4a444ef15284ed04fc2da1ce90ba00385ea427870a029899a3bb813e428473b0b685ea003909242790ba1c2873a32487620299cea3e88d2642a474b2589ca91d1c7221c292a9138c4e24d28bb1180db4e18047430de908d1cfcf7a73f473b3249d79050c37605047330038d291cbc39636246e32879f3901ccc3601c4213240821118ec00e18e4677003874919cc00e1cf46330038741187cc9e2e545e71d69d59157caba62644bf16e8d0d0cdcaee0cd449727c8f9d0ebc71212f43a321b985d0d1c386512432f26d9d150c5d2b249b424b0e189e5079c3820d141d348389367ba41071a9835e08d9d25002c00a69240a73538009003c00e029911d003c68a041800e1cc80a64a982761ce85ea1be90b24b681d24bd84964b141d30038d5a32680a6413905630989b679a9cb615741071a280a61a082d642c800e029928e08693061cc92a61d682761ce85ea1be92da041856a05c9d5a4b18dba1259e6e71792f5041d3064a9928e1d685ea48c87a678582c20e78105029d9d600381d20298eee) (ReplayFast.packedGroup 2 0x427868204fa23204b413f427909a42487521c4803e003899a26f856e429812e35794e269290aa1f6881a0eb412f1c4803e0f9812e42e403f003813e00f8d4e56e85ea003803e029870a7fd403f00385ea04fa2328438d5e00f82da42796ae424413f0b6800e1e080a6353813e17a952a))))) (ReplayFast.packedGroup 1 0x4fe0aa54a412f0b6812e1a0909a3ff9092843876242e412f04ba0aa00f412f0b690b6))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7225219231753),(2,17617465145392),(3,96949),(8,17478142451230),(12,2179784028320353753096),(14,45172365),(15,6380212478591517),(17,195),(20,3392910798750775337),(23,55399466),(26,3330936772472681533958),(27,10492577332614666),(28,34423558357),(41,49349180),(42,24336730668),(43,8670640303837831),(45,12803054531613),(46,4439367419224727175),(48,16310720088708),(54,17479759379519),(55,39129734),(56,17418972417186),(57,3912964998700557),(58,2201632750865519133),(62,10525355843785732),(65,6697905712352927),(66,14328713020230702),(67,4511425704489982596),(69,25550470806),(70,17339219508833),(71,29169095300),(72,104107),(73,9024546403070601),(75,6379318179578397),(78,4185967232827815977),(79,8949291995431448),(80,3838056739380745),(85,8670639891762838),(86,6415534126288414),(94,314952690281761250435655871119),(97,12184728448141),(102,7612008293279885),(107,1533938091988102164),(112,12252775786643),(114,55624281),(115,8949217221441565),(116,1737350825342747612205),(117,42810465),(118,28494031381),(120,17479216185407),(121,7228979695119),(122,32123213479),(127,12390349482628),(128,16243075664012),(129,28501422229),(132,60378775),(139,41756302),(140,6838365632402564),(143,23123008132),(145,16868815232677),(146,3699313055898121),(148,7825802248416935),(151,8671190864966281),(158,66975412),(162,6838640511356036),(163,2337790363848125536427),(164,4294053624691587119),(165,17414667204255),(168,30644963373),(173,10066995192540174),(174,21381065870),(175,25543128214),(176,6697835918612127),(177,25543126158),(178,6597816280441183275),(181,81048),(184,20075359784997),(185,33885114028),(186,539356967590785183143979),(187,8177296181584425),(194,12115202350220),(195,11978428677691),(196,17488617472536),(197,4185544329946747404),(198,2310316863661569583),(201,24204364420),(202,30648916133),(203,34022730372),(204,30648912516),(205,605626866778426856116672138),(209,3701240690905604),(210,10492577332614661),(212,469962149472635370832727172),(215,24473325190),(216,30917876903),(217,30915776134),(218,30917873286),(219,24199113351),(232,8671190866539155),(233,10488934797694474),(234,10492234943715371),(236,10492234943190538),(244,11978411891727),(245,16105367754285),(246,16103756617354),(247,16105367230090),(248,16105367754378),(255,8315629300946989),(270,2310320022336857117),(271,17488625599045),(273,3428939450929404429),(276,5660993815908733978),(277,31859234348),(280,31854512684),(281,10316655472168975),(282,4620358173518319270),(286,62212749),(288,1182883853226136074293),(291,16243075667084),(292,16243074091148),(293,2310246912579959106218),(297,34288030370),(299,4618382753749033519),(303,6556821373609512),(306,12392904873637),(308,29584632485),(311,8949360850665006),(312,9023441525103783),(314,13150429730447),(315,2787442124183146091022),(318,2364178425472197347848),(319,33996958229),(320,12528176622621),(321,1792709036090150429828),(323,3146829903107986827276),(325,4366182344739864206),(326,13012050987653),(337,4620000819058598445),(339,2254040223951671818252),(342,1172902257420469034525),(343,8988051532498073),(344,2310247733345409565),(345,8316385888651404),(352,2364574882977436162597),(353,28368791731),(354,32945579709),(355,12875151531693),(356,3807664864129742893),(357,8918370117568660),(358,9293627412716041),(361,12806297577106),(362,16655125670067),(363,16654588274322),(364,16655125145234),(365,16655125669522),(369,1755833739226090338345),(377,999405480155292340154283030),(378,88108),(380,2254761083292252940848),(382,32528492181),(383,20409235992),(384,9024746120369823),(385,16861685962389),(386,32932980379),(387,4548261677533844645),(388,32931145365),(389,4185966545633048617),(390,28369562249),(391,66447026),(395,25412323989),(396,66157242),(397,9024753373904034),(398,16791892478100),(399,2003299472156675590),(401,21311373730854),(402,8949633556182063),(403,28495612446),(412,49640620),(413,66157228),(421,4584535657706978859),(422,29979401279),(423,8883330576640165),(424,3810949247288091113011),(425,24473325199),(426,11153128887433),(436,39917193),(437,7826077124490923),(440,12674016471191592),(441,2365587071120497211400),(442,15349725357223),(443,1182342260385738401800),(444,8811305308611754),(457,1100922582257641997),(458,11978420804637),(459,3912690120793609),(460,8949835696732189),(462,8878992098392127),(463,15697625320073),(464,7221460879885),(465,17342288648733),(466,17626207189147),(469,6204498391144584),(471,8948804627494431),(473,5710815249900681),(482,17556546614959),(483,8316454605756461),(485,17625267687637),(486,17625264532149),(493,8140465103265430),(494,34141461662),(496,2310249452542388765),(497,2199420146695682416687),(501,72387552950988692995958288946182),(503,16797136160921),(504,2198555455567214698543),(505,59877573),(506,55675524),(507,59869828),(508,55675557),(509,16317839660709),(512,60395142),(514,2310315555570870810),(516,11547633910583816),(517,3665026206672904),(520,61445770),(522,13449243309403695),(524,3064415438953551267901),(528,12942929381004),(530,1182883607762180018735),(531,22962927864846),(532,6893260624067337742),(533,22967089925134),(535,14821020293719602),(537,31320001173),(543,11969020535539732),(544,3091922545385173437460),(549,64326293),(550,16797136956100),(551,2198338929291841003020),(552,66431636),(553,16796599290004),(554,16797136145044),(557,2198157940740216610349),(558,1580335740120242375135812),(559,5138403640108423706),(565,3174691745354256918),(566,32930613897),(568,24199113353),(573,55622173),(577,34423820487),(582,4584536069885687837),(589,16311525660298),(591,4295741783590068783),(595,7786519121491432474),(601,16249396223658),(604,28369562253),(611,8883259037550740),(617,2365441548558075468348),(624,3811995138621076419608),(629,15283953414793),(630,24206461155416),(631,16934843550870),(634,7011619336587609122),(645,12806297577093),(654,34013018274),(659,61180557),(662,17626205106876),(673,17487961642158),(685,213845),(695,62232202),(697,8425243860378778),(698,62756490),(708,3897947000169375890),(709,1721931883831507511695373),(712,4566173758381447842),(716,11980319313541),(719,3756204266270320526370),(728,8989433844555426),(729,181071),(739,23395327005),(750,8316454741559341),(751,15760159233703),(755,17212950832818),(765,4223477350927264418),(773,8636282440346274),(776,4566279105339288226),(778,3500504126224409732),(785,2310318100881632815),(786,32812922551),(794,41468488),(805,1968078747563433988230),(811,10492576661261834),(814,8847113526539938),(821,1182883854808692582943),(826,2337953021885343425698),(832,17626207213756),(833,114357),(836,6626779710703756),(839,2310319823034555981),(840,13449243309407287),(844,24199113355),(846,17626477227246),(850,17557085609150),(858,25415997093),(859,4529722125584520842),(860,90668),(862,1792546448556166288521),(863,4475982331013661),(864,48465467432),(865,207625),(867,93854),(870,6627055125469316),(871,207629),(873,20080191621641),(874,32805062804),(879,213789),(880,49114776),(881,219933),(884,221983),(886,201509),(887,203557),(888,33855389213),(889,2180901762968771123749),(891,1024624368480483019780),(892,553570310213950513895458),(893,3746602165178009931815),(894,199467),(895,40143969324),(899,2364179410627099641865),(901,221999),(908,49629837),(909,45693998),(910,17548748612767),(912,1071499419315082643476),(913,211767),(914,5606954475387124750),(915,34291932831),(916,174903),(917,211771),(918,26268053304887),(921,222011),(922,8174891275718697),(923,10528663125645355),(924,208751),(925,10492441102145579),(930,31320001165),(933,215881),(935,213837),(938,211791),(940,1163698193149439382459524),(941,2365623383739714841734),(942,25550470809),(945,2254040225876890908720),(946,6837817086647940),(951,17338547094045),(952,7516303143849202714),(954,7732475925962986522),(955,48062111),(956,19596479599124),(957,208745),(962,23380216818196),(963,220001),(964,10488935200871949),(966,7155734524663464994),(967,10492233063878159),(968,34423820439),(971,1811173830293925683245),(973,12806296000167),(974,51734693),(975,30917873289),(977,4258094783294110765),(978,7499696068109),(981,13484349277884950),(982,1792762621681473227908),(983,4566244471132488866),(989,4439367835577029255),(991,61188293),(993,213885),(994,59869845),(1006,25546276491),(1011,4620282292405036565),(1019,8600683877312644),(1022,25144671886),(1023,49110687),(1026,45173397),(1027,7507628377325209),(1030,42807862),(1031,2253715536025596480021),(1033,66968763),(1035,3805763695317524),(1037,9024618900859545),(1039,4294054382359633578),(1051,64309897),(1052,7516303143851037722),(1053,32125832838),(1055,80936),(1058,1803272466927197709),(1071,16937804199605),(1072,4620286977173972626),(1075,34426682548),(1076,34426713278),(1079,8178122433302569),(1082,22967089928774),(1084,2180144740152817244684),(1086,17626207213791),(1090,6556824359491755),(1098,55624285),(1099,16860476164749),(1100,8918513878402210),(1101,28501420683),(1104,14592728181383),(1106,32928516757),(1108,6556273527832214),(1111,4402140015747983405),(1125,17546997218948),(1126,162575564116793014215271353963561),(1127,28501420679),(1131,28501427861),(1138,34157429288),(1141,23130348169),(1142,11688645605759556),(1143,25145982616),(1144,5911824787363367944),(1146,2364396008106186006549),(1147,11056628142729757),(1149,2310247114462751261),(1150,23801450149),(1151,2310120247737564354731),(1152,31858448013),(1153,7634449879053),(1157,16041489558695),(1159,7859196958174268),(1174,45164173),(1182,30646815369),(1214,14592735259277),(1219,66107933),(1222,48788511),(1223,16662251265698),(1228,23380213643801),(1229,4618312797056466989),(1230,12530343827111),(1231,31317904009),(1232,7859057902819373),(1234,31320530087),(1235,8531072650925706),(1237,17488615637550),(1239,30646815373),(1240,31317904013),(1243,34124348957),(1244,23380213668425),(1245,12805221734029),(1247,2199312272102498311302),(1250,31320526470),(1251,8139638313653380),(1254,16937802649816),(1255,6204427919757445),(1259,23398795917),(1260,4619544387520626741),(1261,32530856627),(1263,7859057904404525),(1272,4618312797868064813),(1273,8318861535430701),(1275,17626476148399),(1277,2236170012927875173538),(1280,2365387293848840503343),(1282,4618312381515194925),(1283,17205151221402),(1284,31855302285),(1286,8178122433841193),(1288,23395376773),(1289,7224816573961),(1293,8914590545564826),(1296,3176525659607685669),(1297,17623907622505),(1299,4619545076330201133),(1300,45161095),(1301,12530612784780),(1303,2253679091545940451364),(1304,1153994592288789119654437),(1305,17479216168488),(1307,14592733424269),(1316,66968756),(1319,3428939870648695853),(1325,9021723539210290),(1332,2328711811237892155540),(1335,17626205091995),(1339,2180937797416389270180),(1341,33201937566),(1343,17626205092021),(1344,17488625599060),(1349,22962928652814),(1354,17488609870360),(1356,2365749203880813099170),(1360,3428939867694849544),(1361,3428939870916075016),(1369,25140472974),(1378,32932973188),(1379,4185614698131509797),(1382,24204364425),(1394,44911245),(1409,64313509),(1410,2365369278208000687145),(1415,2365478844541708590153),(1417,62750375),(1418,20080192932365),(1423,2254039801739206746124),(1426,13491068016645),(1430,2365441265846148167725),(1433,17342319852084),(1434,22454276740),(1438,4259573763872444461),(1444,28494053972),(1447,14539958832094734),(1450,2365459280661547384877),(1454,14589760940061),(1457,593490291763445762058967717),(1458,2365586928871181183017),(1459,2254688814729420373045),(1470,56978612),(1485,2198339071678865235494),(1487,16241060825225),(1489,4186037186293948975),(1492,28361698446),(1494,4620674419475448994),(1499,8988677133917858),(1500,4421844090103093930),(1510,8597929985124405),(1517,2253931787644254579248),(1532,8949980403936398),(1535,4439649723683007655),(1548,17416687291012),(1563,4259608950401489578),(1578,10492441101620749),(1614,2364576152505227966509),(1630,8248834508543653),(1638,34423819992),(1639,8988811476952226),(1649,3665026476184084),(1653,92830),(1656,17626207188653),(1659,24607800986),(1671,8989426995250329),(1674,49110680),(1700,620133902700443024341675151),(1701,4565468622053780623),(1702,2996110820124686),(1703,17005571300002),(1704,4618312934497517621),(1707,2364612251259747990581),(1733,2180253249584195723309),(1736,34157429276),(1742,10280714513697284),(1743,16654588274325),(1744,4602273061315110050),(1745,32125834919),(1749,12047690047108),(1750,2310247731867973165),(1753,61180548),(1754,1088250721305268557792410),(1758,23932512403),(1759,66976446),(1760,51730597),(1761,17626458832536),(1763,25146769038),(1764,101029),(1765,10281058111080964),(1766,22962928651278),(1767,7222133280271),(1769,28484620316),(1771,62754447),(1772,15147331823748),(1774,27982946682920),(1775,34157429324),(1777,34426170043),(1781,24753937369128),(1783,8142874722520726),(1784,52260007),(1785,34157429320),(1786,12389946041485),(1787,2365369490963500667452),(1788,32931145362),(1789,153381),(1790,15284770004135),(1791,4006703821669096598),(1792,20493313791503),(1793,12806295944732),(1794,12806297577109),(1795,8949360850971790),(1796,6836922120737924),(1797,23124581002),(1798,17626477194911),(1799,49114783),(1800,16309915047562),(1801,1182883747260702948399),(1802,41757835),(1803,6849983777411741756),(1804,34291968674),(1805,23376050819604),(1806,4439367835576782486),(1807,219989),(1808,215893),(1809,25543128217),(1810,4439967002313991318),(1811,13449243308617247),(1812,4512127327398619295),(1813,211839),(1816,64317079),(1817,17556405847202),(1819,24607800974),(1820,2309344394049402512516),(1821,34154043047),(1822,24206461155401),(1823,16797136956052),(1825,8069683101389964),(1826,8599858832296596),(1827,14591654439565),(1828,17479759330844),(1829,8989294401258658),(1830,17005177570466),(1832,215863),(1833,4620283948412502069),(1835,4510276845343252),(1836,31320004773),(1837,17626207213276),(1838,1182883747259760533006),(1840,4088820294521356),(1841,34274623126),(1842,34424343253),(1843,217935),(1844,2292126543291641391),(1845,8989020060222626),(1846,7444104398663094806),(1848,13449243309403679),(1850,213819),(1852,15212555105970),(1853,66976469),(1854,8918308121838754),(1856,9024135441238660),(1857,34274623129),(1858,1211263556287815114392738),(1859,22962927866382),(1860,34291938975),(1862,25414938773),(1863,13357122403972),(1864,66939055),(1868,13449243309436014),(1869,34426682555),(1870,7507077552222852),(1872,3876132708717076),(1873,33201667738),(1874,59869837),(1875,25144671894),(1876,34426713326),(1879,8986886928950434),(1880,22967089928777),(1881,1211282075089343940742306),(1882,55675533),(1883,33191962760),(1884,33618519730),(1885,66431675),(1887,14863981154439),(1888,8883328695494835),(1889,34019314308),(1890,64334021),(1891,4439649723682991238),(1892,62229124),(1893,2180686582855100617861),(1894,3897948100085232276),(1895,155025909232996704152148531243),(1900,16447354001037),(1901,13081173905055),(1902,2310320026237037085),(1903,9023998002292888),(1904,196407),(1905,2236207379969595496098),(1906,12252776573075),(1907,16661580728482),(1908,12111836139568),(1910,6837678436326022),(1911,31856872077),(1913,24206461147721),(1915,8914589067859108),(1917,2364575727395786740263),(1919,55623749),(1920,6849983777411725341),(1921,9024754457600175),(1922,8914728121099418),(1923,6697975103970989),(1924,17626201684141),(1925,24473288743),(1926,22967089928718),(1927,4512334934207005),(1931,49888915),(1933,1182883607762182372411),(1934,2365441266262491559981),(1937,6556824359488132),(1943,1182883748497923013679),(1944,15147331832453),(1945,24206461153357),(1948,14592727393421),(1949,31856875685),(1950,2254473557982238286980),(1951,62229133),(1952,16448965138603),(1955,2365583970761425308180),(1956,24204364429),(1957,24607800847),(1958,32930617509),(1959,31865277077),(1960,3428939450392531495),(1961,1182883855496568156222),(1962,4258096021861596205),(1963,1755833598076016681005),(1966,3392910653373043239),(1971,8636282440338061),(1972,17488603824718),(1973,13378874284209709),(1975,8530935482505890),(1976,34157429326),(1977,2180937797416389269156),(1979,1182883749943451882046),(1980,28628561029),(1981,6904025800944688714),(1982,24206468498008),(1983,24206468497993),(1985,66431684),(1986,16860746704530),(1987,8954176306715205),(1989,4294124750164023974),(1990,10280714513697293),(1995,1182792796278001277466),(1996,17480428375710),(1997,8949980405257886),(2001,32123735686),(2002,32930613892),(2008,21231849501),(2009,32939018893),(2010,7859265676600493),(2012,31856872068),(2013,2365440418530687476269),(2014,24473325193),(2015,7825802244218023),(2017,4023837646518253609),(2019,605503770734584722433054253),(2020,16655125145237),(2023,59853461),(2024,17626198805180),(2025,34291182829),(2026,16311526184586),(2027,4006810749037784198),(2028,32930613901),(2029,1182882868545022357039),(2033,6944264230884484),(2036,4510755136887141514),(2037,62236869),(2038,4257989643979802764),(2041,7788828077675674),(2047,22984404015689),(2048,30917873295),(2049,25466911),(2050,11546531981461512),(2051,18890269),(2052,16243074877580),(2053,55617567),(2054,8954176306725460),(2057,23098318377),(2059,23101470237),(2061,46489132),(2062,2624001963996864590868),(2064,4295567516517883562),(2066,2254760801820231104557),(2067,2364359765720039447053),(2070,66942647),(2071,28367743155),(2072,6849983777409644604),(2073,8883330581113012),(2077,17350247147173),(2078,10492441507945515),(2079,64309909),(2082,12531150966405),(2083,47266868),(2084,10492579215333419),(2086,25547325081),(2087,17350251357876),(2090,66415277),(2091,1211162135224064717707938),(2093,10915891057019926),(2094,8670640303853206),(2099,7444458927812287023),(2102,34291936927),(2103,16861284100275),(2104,28367202948),(2106,31320001156),(2107,31320001161),(2109,1021971353252540728807465),(2111,4617889892538796553),(2113,21381067399),(2114,13353363518089),(2115,66942623),(2117,9024617015506605),(2119,2365441265849369393197),(2126,25140474510),(2129,21380013195),(2130,17554790245026),(2132,16378903742094),(2134,4439367835569164935),(2135,1755617073029946302505),(2136,21381067406),(2139,17488621142625),(2141,12942928595084),(2143,34426680991),(2144,917894696594267584400516),(2146,34426189013),(2148,8988814435517602),(2149,8988814429734041),(2150,8954172011758132),(2151,17626200897197),(2152,62229129),(2156,2290824721524350484),(2157,9024610562562213),(2162,55675541),(2165,1755436854615883403814),(2167,9024751760137383),(2169,10915890115400217),(2170,32932976805),(2171,8390129952855210),(2172,21327079042598),(2173,7825802248416918),(2174,13449243305475127),(2175,25144671897),(2176,8949636802622617),(2177,32932979365),(2178,34271477401),(2179,16796192172697),(2182,22185841286),(2184,34132786205),(2185,16309646347919),(2188,66936479),(2190,9024618093459611)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25347,get4 s25347 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25347 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d59ce104fc71e246411b7dea0f5010c59e19e403f2448d5276e401f007814200f804204f82860469f062288296744809607b906630a411b00f8142007804204f8226046413f24c82264ab86861a2a20a207927673d876249191aa48692aa18c871e0cf8d5e659404300f801e010813e74492fe84e868a49981de4b381524bc9a9a4b8413f010803e007814240892ae1a28d5615b404300f801e0898142010811b731801e41981c9010c93208992aa4a892ae18c86861a2a20a20792761d8924646a921a2f8871e0cf99623199965007c03e0508d16007811a0108d4e22881f67c19bc64089d8605e404300f8142345801e046813e1a282de13b902a4108042404855a40e42df345903213b413f408813d046c01e345811a072404387f9005007c32e00f8226266804613c8ca60b7801e010903a40a9c7271ea13a4018efe054969d0b7c32e13c9d760b744f30cb8d1600f81ca40e902a41687fa3aea13a87f8c8a1d3815272e90050cbc1424088d16072803e0b78d161a1a20226188a207d832d13bc03e050868a07282de04f80461ce81c63ae874e84e815287f86860a1a1ca13b92d64a292e64b0922e4709cd25458c322d18e4a0cf894a3ab8ebe1918dbe385857280e84f20e6943513bc03e3ae874e1a1a1fe84e86a605489323538226274899a15d86ae1ef8b461f09d421fe91ba13b88551f0c6ae35392ba46d9e1a13bc33e3af88823858bd213b99e217a47bf4af92d246f87ce0cf81966a5a02664946af48a92226a6922515dd28649f921286c928104fcd4e1a2924604f87c90b7c8461ab87be071803e266868687f82de15d9cae48992d27ed92811efc04600f873b24c822684e8eba7668b1209886b21b3801a063818236646af21181424a89246077929a72b929d15dd2224af92ba311927d0b7dc1e15d41cb072884686682de4c2a16e1d8803e266868684e8eba87f86ae4729296054874e7b493568069bbe0cf81de2f8881a3c288823b0884e39188ce23286510b7c1ca3548846866a16e1d8803e1a1a13a87f86ae472873a4a481527b4935680681de2448b4630c833e2668e4a82d88ce2158eae2ad843e21f41cb050803e07282de87f92ad0b7c03e87f814200f899a4aa8c8a1a1a09a49d874e30c9eee4a641cb211803e050899a01181ca4ab930a499923a1a1a13a3ae86ae4739296054874e4bc92fe0cf81de1f08be2250888274392cd072c046211803e05081ca0b781ca00f9c1e1ab857715d922d1abc286841822670a95663ae9ef2325818201282560639b7a1ac86ce36645774a292d631192e50b7c0464a886861e9900d072c14224481ca70782de48d92ee4a48c464b742df707891276e920a49592423119251072d2aa76e924505aca2e767414307282f60bf81421a4803e406868a1d8901215d816a73d8e4e41091ae40181de5e8833e3fc416b00f81ca4068692050868a40485761c087621a1816a0f98d4e09d906632491ee35f8e5e3988e662cb9c4237182de30289b633f898688042df4048fb60b782f60bf899a26f904246b885a24481de3c2887e25397a25fe82a62f688262b38a7a37c41cb1ab81421a488461d89cf607246af00f81ca050816a35386921a287622cb817b26d82262288c0a7c1868633f87be2619c4605e82b9072c1421a488461d88d4e00f81ca15bc93270c8c3a1578c8109fdd4251199c5072c14205a86922118762353803e04fc9322cb8226274856e1a18046880813e258897a261827e0958cfe79c8c6e3169a9206a416b1a4867280b80a5050c03e072868a01182267bc892e70a82761a489d2266868674e880204f9d1e07181ee1d38256012816a841896226187da0cb863220d814275782761a4899a1e9856a06a812a0a98dbe3c089da247927e78792cd050c9be490924e49592524989c7a2068c8e3bf8f023b88e463958f8623188c24e0932a4f386ae3378142194480300b8a0a40690122009e1e2778c3a41941cb21e884620e803e01181ca1a4899a24c88de23e928a4b092d64b989da7878efe4bf8eaa7ff949123ec03e24c80461a491f623e813e702890272b927e4b29e1e68792cd240d2824b79e1e68792e104fc13e2c448fb40a9cae40c48df07181de04f90422c4483b00f884621e8226274899a4059012490924e24c919271e8efe7158e5a4998c3a8829492357a1de482883a0cf942a24348d331d8e6921ec68600f48471a2803d20ec2262a29bae0ae827e2c4919e20048371c487021a29261207c9d21a997527df47db81f8f3a0249e7904fc9d26de85aa2808bca0e8403f00f868e04f803e09e8d5e706413f00f868e0b6813d1f2c5ea19c87831c580a51d8c63202996661c783af1c092a904fc13e3109c1e54a803e42584fe42e8d4e266909e09d8c9242883ae42b885a4299c362708ec10ebc8a27c19cca3e2413f0b69c1e42e909e3248eee42a90922d18d1e429403f0b6803d04bcd524a5411b046906500fc12e00f813e00380a6353a17e427871282a90b5) (ReplayFast.packedGroup 6 0x7df983d3d3cd5e4344f171f398cd3b6c00e3b6925d3bee03607584568108bfd3b7cc8e2d84edb0038ede3b6801e43f4edf0aa8edd3b9c81a40b8afe09f4ee307080493b7c00e8234edb00391593b5caee0f74747694992e13199b91c3c7461c3471344792a61c493013b4c22e1aa4ebf3af91212c4c9322c44ecf2f682b93b2cc022774ec72a69dcd3afc01e4c0470f441870e4484eb302994e50d1ca262018345120c00e1be92da4bd925e4c0930612092c53abd6de59485d25c74ea75fb9a2e1749a8d2f8d2ee2f892e53a8e00645c4e9345ca0064b64e874c0801e3b74e831a19c090f9c3e6581491b0f989191f2c3e67a441d30f981d117ac7ca17a404701185e939fde0e17a42e70f982e5180c3e6180456715985e90d4c35217a41eb0f981e9132c3e61324bbf0f98bbd399c3e6475428f0f9828d398c3e64d74e5f0f9933932cc3e632c4e570f99c8d392e19e17a4e2772185e9387dfda17a4e1776585e9314cc5217a4e130f99c21383c3e665e4e0761b85e937cd77217a410f0f9810d08fc3e608f4de70f9946d378c3e6496403b0f98039373c3e65144dcb0f9912d371c3e64544dbf0f991090b0c3e60b04dbb0f991fd36dc3e64dd44eb0f984e936cd73e17a49370f9893536bc3e64024bff2ff85e918bc3e618b4da30f9a225366c3e687a4d970f9a1b5364c3e649e4d8b0f99cb135fc3e67a64d7b84585e92c8cb2217a4d777c585e9163c58e17a4d6f7f185e92c3cb0e17a4d670f9933d355c3e64d84d477da85e9350de1217a4d3f0f99db134dc3e67a04d2f0f9959934ac3e679d4d270f99149346c3e67054b370f99b812ccc3e62cc44db13685e911dc47617a446f11b85e9117c45e17a447f11f85e911cc47217a47371cd85e9113c44e17a445b11685e9112c44a17a43bf0ef85e90f1c3c617a444311085e90eec3ba17a432b0f983290c9c3e60c94b1f2c785e92cac3e62cd414f0f9814d0f7c3e60f743db0f983d9122c48a17a48472ca85e90c7c31e17a46770f9867519cc3e619c43b70ed85e9051c14617a414b05285e90f0c3c217a444702999e5105d0f211184150fee14601243eb01783fa0fb83ea4f443fb51e83fa4f0483b188862622945f334685f210784225c0971621d964d153d15e20e8ec615383f25f0887667445f317c843658f483b20e884658f4a2341d8a21346cec615384266029ade21d9afd344c0a66c04d0f2ec819e41d8e6921fd78a5e086425dd4047011887d33ac0467664c2b0118c290d4c0460d447f701187f5338c0467424cc70119ecd32ec0467594cb30118d6d32ac0463ac4ca30119759325c0463254b130118b11323c0467194c57011a181314c0466a74c4f0119531309c04644c4c230119b41305c04633a4c030119c990cdc0460cd4507011850518dc04618d4bff0119edd2fdc04673e4beb0118c212f9c0468424bdb0119c112eec0463b24bb7011a1952e5c0468644b63011999d2d7c0468524b2f0118bf52c8c04682b4b0f0119dd908cc04608c428b01182892bdc0462d84af30118c152b9c0463d74acf0119cd52b1c0467254ab70118cb92acc0463d64aa70119b69136c0462c8404b011804912cc4da61384b25cb4aa32a898ba3799a392a8caa2104842e69b4aa363b84226214a4b10299b128dc50a0d94a335179879288d38a2ec4a17011825635e478f124a01217a878e0f6471b1c691211d7cde2460430f0c3875e4614a072719c1e7c249e72959d81278c1026fd83a5272c536500918d271de2e1ac9b79160c582632967e10d98f9160c9c61609b01271c42e10a9719092c806092441763590f21059a51270c89226e49a35de97961039635267cb2e17a41d741381d60078fd5075c1d6413497f77b85e9253c38655a494b2e78491251cfce7a3979d250daa23199799210c2fa0bc884234444871218bba17a493b2b98495249d25e007a08d246de760c9808a12349130299ad5135d9c26a284d669748df2379939240e0aa17a48fb10b9895237d40a81396d1234d87662485d25df48ab22a9e3a670840a6a1464b1929219233db5606a48cb23484f1231c9967a948ab78e83ee1089a11220e11e22098fa1029871220c3fa10b9a11094c0ca094487f0be9dc51bfd6120dd998916cdc1e16c44e71c586fe44144db139982e1369721139c4e6133972521ec38e55d485b0e19655215c01e073482327f8821213d0f6449877643248470fb963a21d96a120ec41e10197be21d99b120dc4366a148273228d1d200c9227be47db24b8f3a7989f4a1f747cb5b194ed1ccc6fa1cc46ef26589221bb47c32859e451efc0a66bd476333396151ced9ae69584da5d346af1709a2d1a9c1ca1a992b61c092711a9c71e1c4924919ed79e5fb838e608455b18888a913cc55a13ca0fe383459f467826115dc3624d29f7e27b8c3e8278c81156c4f2560837256844f3575a0fe62544ef27d85ad0cbcbca17e42df0d8835e280829700a85ad072c0a6073417b879876e7708d21050c21e)) (q (ReplayFast.packedGroup 6 0xd6c10a0b288960188a2a11f846e0468dea3bd811f2aa8a7229d8b7664c411b0b89f1a5af410b003888a0b2858a0188a9e049845611d846e0428e6a5068c72095868e3dd80dd042c38e31c9bfa046896a25b86661bd869a52140630b28126115846e0428a7a018811e162866e263411f3b6835a17394b252b9a266fe838a04795dd0d6d50669d950a0e29bfa583811f01e811d018c10a29e8126115846e3b6835a01885ce6819a762dd9b2a12a918d018c35a0428a7a115847e11b9ab65b69a266728a3e01881026ce8dd637e806e2dd9ab1222c1d6314420b00a80122228932082435b0428a7a0d682c919bc9d2273896a25b9f321bd869a53c435b1628846267812600381d6239835a0d9835e2808a96199866e8198c662778cba2d248e723988fe6fe435b03180ca267812600381d62b48bfe819835a2228c66277a1de2d2d1ca5434ad3267845611f846e2bf8bc22dd8b9a7e991ca7749b2e5c492066824a7b0758a822ff899e049836231b8c4a18c477f18c82d60a1877e1bd49e369985ce68844cf26781d631b8cb5042c45611f846e2e4810a5b089e25a3410b2678126115846e2bf8b4a64a99b62dd9dd20409a721338a7a2b48cae4d58e0a34581092d2c4562d289e30dc89e2049918d2d2c846267812611581d66448b762e68102660998a12a8ad201b93563828ca23458e7229b8b491eecd5e1ee49e312784b62dd9a011eec99e85f86310c3ce6a47242cb0c3800e26787ba8198bc207582ca11586320a186f61df8c7233a868d1eec2ca6de81d62c4812626782ca00387ba1a348274499122444911e209911504bd29204b928d1eec9d208e9bfe1df86310b2cb76049899e18c90261ee8b7611b8476115812626788460c3800e0758c5218c90262e68b921628eda0b29aae0b589321a191ca0468e6a506a15a868825e03c8a020a29fe653442cb2dd846e11d8456049899e18c90262e68eda21387760b28b8e27884ad1ddc126213899e1dd8ddf36991811ddc99e04993561dd936d369d17e354918532ecd5e18d430f0758cba24c847631488460498cea0c387ae2e6999932ec99e3da86311ebc8462ff8ab62f3430f075830e3088d5e18d8b6212987a21998cb90c3ceda1eb830e19248d32348bcb2f297d217397e92f2c5ca407478b1e293a1192cfbe3ed430f0c3864916cd8f660885e26cc45af00393b678b85b216b4a937188bc618293b60af4a7f19682dd278ceda25193b2162898f31c9bf91e2c5ca51c46c7263898909ec27a70645233b6800e14894b519ed8966a385ce68b45234fe85ce547430b52e93fe173952106fc00e1b181be16941272dd846e11581260c2865a195853510cc6b218c43ab1ac87a90c2c1260c28bc62e48bca2e68c8200396f90c2c126211899e115846e00381d62ff93b629f93f63be8a92817868e6cf85ae822893206e9bde2549bb227993990b2d1ea5fb429b2678631049c99e18c8692049830a2e68b922dd849a115847611f846e3b6829a10c804e76496490a6c46e11f81aa07588462c7899e18c878a1a4849a11584763b69b224728e6a14883aa3f3867a3828e720a689e262382ca61649e30e489e10a6d6c20a697e119ec67a278839269ca0923d949e355685ca56f467b623a09261643ab1558e1a37e867a0e383960ea956919ecf660ea8f120e2953910cc9e210c867a1548e223868dde37e8da61729b3a28a9821369c3aa61c467b19e85ca63d839656044335b799ce5789ac26ae839648141270c28b9a2dd899e115847611b8eda10c8fca4ec81251cfcf5e14f44330c28b762118b1e2678f7a115847611b81d618c878a31482d62e68b922dd800e24c868632091ca0498952506873e10c8f3d049c12606485390c2cb762118b1e2678f7a12681d60c286321e28da60958fc9369c99e18c86922e68b92115847611f846e07589e231482d62e68b9247290de39a825a0938686320858a70e49e369e98965b499c257589e23694fcf6979a4e61f95c60e491c90c2cfce0758b762118b1e26786321e286922e68b923de849a115847611f846e3e282d60c281923f48e6a15491ca3888e1a3778dfa0b899fa3c497093f4c30a05b8166267868600381d60da8a022a4825a0938c968198c810c2c47e11b83093f3c1d62dd88462c7899e18c878a3de849a3f388463e2899e18c86922e68b922dd845611d847e3f48dfe0eacf120ea8ad259d4fd355a987261a98662019be532dcc522ae8bfe2f38cb618c4fcf09582d53f2cf7a0b54f93199868d251c94662b8f926b14fc724a89320814a7f29f8a8214d4fc36a985ce6c44fbf3ef98da174989d3efc5e21729aa93edd7f65e285ce6064f9f0648e693e6db1e63785e26074f7b05c899e3de4f9317898013decffa18c4f733db91151e2cace1e24f6f0b491753dac00e47782d53d9d86a5f185ca6724f636149776174983510cca025344403100986a10c96a5100c402103966d3d7c66614e4f5b07b80493d5d9a261585ce6524f534f693de) (ReplayFast.packedGroup 6 0xe19575208c95a87b47df00582a11eed8f6615838656047af19d9d7619c440f6af85d2609440367397ce1749a150b8c1d630082e100cc77e00c8402103894e60b47a375b82510d2c34a471477f61298ee0e1957d00cd66e595838600c459b2018f3236185991c6c11205345bf16f93a617593c916fc5c216f9391164c6261df442b1c68592107842a4f043470d187972bb8ad612147071c1871e441478f2bb8bb11dfc9762558a668278c66342477737086711c6c71a16447673cb83f210799d11d8cf2e0fb96a11cec71618d471b4d484124d1470b0299b091bcc63a5e686351b9d77e0fb9779045c1163ee8bd91afca5e02482a11a6c94a85d46972b88a5e2ca44ef0c9832a00684ed19ec41261840c33848016030466f00288365b446632ea8b92080463724990fd186d31e2ec446b30f8469182c92a3b7460724a8fed167cd5223143477b98485016c05a0d1458b1c587190ffc3fe122432f198832d0bfc2fe2f19dcd15bcc9a35690d270c8b627548c3a3208b6e34086b2003865615b868d157c2261d94553075855d145dfd61fc9d6a08044d71f38e9a3b088324dc44cf7f587f275a87e627c878d12fc95e1bc405f01784be0fb840a52344bf51e83f653344af0de959512ac7221c5926104fc5ba04f447f11f93c24fa84224f4447f11f841210b948d11fd4ce106947911dc6e611d876258844773328cd2586446f444871e4b74457443871e4b24433115846e10c956d11bc41a1089571115d5ce55f841257c443310b95c10d6c936118434b00790d90b7d6b20fd97190a6dd064fb9421082c28619c41bb13992461c290fd058d28e0079101055c68624c806207586322fb8c0a33c8c0631b81560588b220038d7241f8e6a11c939e0cc41b70e18382571416300381620d7822a167416301881d62c841571a1863207581626df80da31b8c0633c8bee01881562c89f79058c7a22bd87a9055c25600388da31b86868378156650989e6a9874206796d5055ceda12f815660f98d235c9ea1055c5ca605837a5ea41272ad80461bd411b04690f64499116213910e7099111046c7322e382d23a88f724588c46461410b018800e075820634c836e18181b62248e160124063018829a003811a7c281ba00d802a04281d621181562678cba2f18bfe2798b922c78126115847611b82de41f941a3b28c662a2817e05893561dd873a0969745058c20a38d410b042899e018829a0038a0618c410b2678b1e018829a2f1800e07588460558cba0428bfe279860a16286127e4889236389d2145898a05888210a6cb92003829a2e681d63da8c520b8c68609442cb24b87de3e29c7d096c38287542535be8c81082c4ae13541572678432018410b1b28cbd018c10a01881261158476055820a27489ce25a896e7cc86f61a693dd055c15604280620b2845611d847e075886a017861a4d18bfe2a38a824fc82ee481420b04282ca049800e3f19bf9055c10a018812611d846e4f093c6055989631e9bf9055c10a0828a8e018847611b93c64f082ca049800e6fe88e67d182120968156450420b11b806211d8456616810a0b28846267812662393c64f0800e0759bfa0968f9232e869661f410b04280620b2899e115847611f846e18c86921339886611966e61a849e3c48dfa386855239a82563da410b042811b1a18dc20a6410b00382ca2a7811a3f18109046c00e11b84760b2811a047ce6a095868d046c58a0b28846267812600381d6319811a27386361ee87a21af86ba2708c8e26291362b7411b0b28c66162899e270899e18c800e01882ca11d868e472907e0958eba4ff866d042c1d63148a9e4e6406304280622a782ca049847611b8eda082811e04683920de825231e82e2186834a6fe993617399190d2d49a17394750b8ce6a43793226fe4253082811e04280622a782ca2118b1e11d846e00381d63b6867a3e289e20948ace18d8d3a2b18bb63e48469094c99e075843e3148795047c10a0188a9e0b28846267847611b81d63b68b72308867a6ef8c521e59e9e7c389e1046c20a042806228a82ca211899e11d847e11b8eda2e6867a3e2811a37a8ef600381d647286362ed8f92047420b018838e26786320428a2a0758c521eb8a6e3608aa9042cc660d6810a0b288960188a2a11f846e0b8811a37a8ef62c7812611b8aaa29b8a7208282522da94950b8c35a04282ca225806228a845611f82e212a8a6e2a38aaa3c98f2a37e8dda7c69b3a5a8834a5c144ab0d6800e0b281260758bfe2fc83660d88686450420b003858a04989ce08242e3042806228a82e237a8ef66f5810a0b88dea3bd835a0b2806228a81d62aa8a6e2ff8b1e26781262fc82522738b6a10f9519094c00e1628126082c3660d8820a094435b0428062267847e319835a27391ca50b87424da435b042835a0a6899e0b28c661628846049845607589c246384aa746825619b84ae32e91c919bc47e11b86ba1af898a41f81aa0588add12ad18e1a1a05a472877e1af84ad))) (q (q (ReplayFast.packedGroup 6 0xba82522428c362fd81b60e887ae443911a44487ce3b6830619c868624ca1fe0a085ae20783f23d8a1ca61043a330b90da1eb911a0e8856a4459112432910208788d644343a33b6830619c800e0d894f621383f260f84ee13286f50baceda05f800e24c90da0c1803e1eb999a1a18d8a3df855e443911a0ba86723b68baa3a487ce5e398e62e485d20e886c262842eb318800e36281d624c856e1eb86724679136379836a2ea82ea0ea86b630583fd0bacabe19c81d610582ea0ff86c20f3861e77342eb0758b6e30582ea14d4417213949e3848415157c03e19c87ae2af8c620038d8a0758932666820a1578de671186b21ad861e3058ae677388220ff455f08986720758262271855d16adc9200781624c1875a4a941b7258a23905fc03e01890fa1cd800e075893215b999a1a18eda35c817e27d886a1878c3632797fe06f87c23a085a633f9036880801a60c80da1ea907e06d987e69685e25f641b706d8372263996a65d88765ea41b763698ce5e28876263417f00381d600f8d721cd893215b86863b685aa227817e03b81b6467903626d84d2261a20203687aa41f97b61928fc2634464b0e5887906dc17e03b803e227868600387a105fc03e35c80622278bb21cd868600385aa075893215b999a3b6836a05f8cfe72d89862daa20212680da1ea81b61d9864906dc00e095907e0478d6a38c8f3a06d87e105fc03e1a18932666836a35c889e1cd800e16a81d615b8eda258a20203687aa05f864a047907d05fc73600381d624c856e00f8686258a2021ea80da26d999a0da8d72018889e35a8e323ce8766095913606a817e12687e241f81b706d96020df9a4d1d9c73600381d624c856e00f868688087aa036999a0da8d72018889e094890a2ec85aa43e8eda07096ce1d982e22da831e6d583511d9c00e27c8b520cc907e01f81b61d98396565489f1cd803e1a1800e16a806243e81d624c856e6668eda3188ae62af8956256895e25889b6773a20203687aa2278eb6093864a2df8d6a2be489f3b6800e004919e83a8649208cb8220841cf07398d11f8d90e65a99723d296891f1c7c622d87e210d889d1f1c93e1f148ef2fe8c1e773485f108840a5ef44732178471234d7ca0fb97e511ce04a11c9a81217e04a10883ee683457b66a8cd266f447310299bd0dec5e25f542eb1b08935085dbba37d416b234816a3d8838225b41cf65b8372693416b2f2838e0dc897500cc30600c411b23b886a3b1403f35886323da8d6200386fa3538a3e18c803e0899cc6215403f28f8d5e24c868605a8eda358800e35386fa07382d2460918619d916230c837a7808bde266a06215e803e45e88623228fe23fa8d7218c86923a48f723118d1e2d08b3e45b811a0ba8e2e2479c7a0ed85563bf990650e94327368c5e085a0b90decf963c38e92779916d05acd4e28f800e1be8d5e07382d231d8d6219d86864589182461857a3b6803e45e8fea24c8d7201886321a4907e0d0833e45383b611c816a0de838629e8a1e573988a41b885d287ca1e0ba4a7b24c95a66168c66217c256722457b30c8c8a3b686fa15e8bd62178f8e780416b0188c763b69a6e66d8c6605a9a7511cc00e15583820dc837e3868dfa11c8e7661a95b63ce906e0958da911cc06267f98ee3c484725c34a6f0a18226075a10670a8eba32586b22854a3f3578d4e3588a3e1a1910e449912232290ca4409c4e3eb8f0e7bf911d28fd1224498c8a447863287f8eba43d874e4459e5e4444a07089817270a8ed206a45ff25285fe42049e30079119263e01645e49775ec994617499851d5cc5e5ff44f713d875525cceda07692f64468eba5ae496f63c979217498a5253c68a748494b41e801e42c493b0d29e1600783f118bc1f63d643a362098e20fd9865083c17208b41ff0759dce20881fe12583a208341ff83881fe24e8205151de2e0b5451b47190da0d29f61103de160fc82d205643f3440833e43d42df15182de109841e0fc9b026848eda3669b3618b8092146840d18bc4261079b0200383250b7c2de5c684225bd8d9a3b6800e0c9862e1468ead162c6567cd44ab12a858a43f47b731b8c667818bb214a87b63198c6e2ec852a1478b3a78181522f4894a0918bf25409be66ef93723b08eaa7869ee1252c3fe01d830d1edd1ca7d28f9d02ec0ba763462b2ee822d186c10a33c8cfa0758bee3018c6e08cc56a186410b19da03618c867681f8062387863219d8c6e316862a31c897202184720428232095824e87f907e04790de70e423318a868d042c1d61a1877a0818d3204281fe2fc8c1208c87b6049452f14b9b5606c86f5249caee0118c0271240cb03280c687d9f7d239e03623348c70bc82fa12148337f4898912bc4ae20c47675209bfa64847631d98761225c6363658589224c68a18d428324c868a36b8d2e09841770a081760ae437722499120dd95b5224c3920de958512bc4ae65b837658044af0e484ad222c3920de959d20cc832634483721d92d520cd83e) (ReplayFast.packedGroup 6 0xc907e19d80f231b803e3b693b26ab873215d872a39a87ba11083761318109031c04603c80c624c9d7d031c03219d806202e800e00f90ce1ad80461ae9dca0758b0e031410b56385ca5ec839255540f302e800e075804600c803623680f203b828a7728a1619d80622c383c2031cd720ff40bb00c8631011c03219d806218c8036042a07e31b868600f800e011907e35c84e204740470188eba84e86b635c818a0ff403300d8c6e1a1893200381d600f8cfa3018bee08c9c3200c80ba031a07e19c804635c9db60478349031c93207580c600cc00e075803670c8cfa2fb8c0600f8c6e08c8c0a1a189321cd8d7e00c8cea1468eda0c1812604c81de26341331ec884e0fc8f51049c7b24e493965e29bfa08281e221f850100cc00e00d873635f81d670c8cfa2fb8c0600f8c6e08c8c0a1a18bd23b686fa0718256093919e0d7851a0c1811e17b8e3e70f81260a18eba06186b600c41271ec84ae08281e20b48f0a45e40c733a804502ec1d61e987aa1868ce9011c03619c815500dc16a41f812605a80c602e813219d806218c803e1a18932075803625a9d726668abe0119dce259840d00dc12605f816a03180ba00d813219d806218c803e1a189320038c6210383b62af8566021999a0758ab675c931e07f412703180ba00d8686049803e3b685220c292163d5412705a80c602e803604c863219d803e1a18932075999a2d88abe6c88ab675c81d677380466f98ab60188d72122812a6ef930e10595020b28496258931e1ec812505fc0ba00d816a031813224c81d62d8803e3b6894619d806218c81d66c8999a2af8d722ad9be675c8046122812a05286066ef930e105898d05ac0ba24c81d633a803e04c86320a1822627480c600d868624c81c629ba10605a85223188eb505ac03e18ca17e19d80626c8950235c801e6f99bbe03ac27e4ba40c702e803604c803e1a1800e0948c3e30e8c2e242803e3b680c62518256146863205fa0020d895663a4867680d806200f8bb22ce852658281e2082899a3dc82d220691824619ef674c40c72428676018863200f91ca6c88d722ec8b3a6ef930e0318f3e8008362149856604a9d6e07182c66c8875e1be8da60b4826a4c192ea0a98c8a22f40c73b6800e047816902ec03604c8676018863200f868624c800e1b086b274d80ba09490c230f832e00a836a3ae80c64728d723438489031c676018803e3b68f9a5198db200f8eda16c87ba5b285e20e4956102ec13219d8d7204c86321b0803619d80621228a4e04c86321b0803624c803e66686b274d800e1a1a05e0318daa2269b3e2548c36485824e095890e03a91ca04b80ba14c9356550833e2df97360e284b103ad40223289ca4639bae14c40c7003813219d86321b08036018848a4be893200f999a1ac9d361a180ea0da8f3e031826103ac03e3b680ea5008f9a19d8062122863200f8eba519848208284f21ca818214c40eb3b691ca6c8950210f81de5f797ae0dc978d00dc13219d863224c803e3b6800e3ce845e03a86b274d81f64729b22666830200da0ee21988a6540843e07797de557837e5eb403704c863200f80ea0038f3a19d80621a1a05e1b281be117893200d430300f868624c800e0daa08a00aa0ea43041f704c863200f80ea1ac9d36003868681786ca06f8676112845e3ce8e321a4806224c8eba0c081f600dc2524308bb223f832e00d8aea1b141f718c86b219d844a117800e00fa0ea500a08a07d43035bf9b1a6c3806667c41f719d863208281e21ca8b7e35d416701999965869b26127824903eda865b49a6a6708067019810262a882e03e40eb04c8676112845e0038e3218c869200f868624c81d63b6999a2d881f603a8a522198ab61008eae3a99d720409dce2b083b237e8e1a33a855612687b250040eb00f813219d845e0188bb21a1800e09481f607589322d8844a38c86321a48eda03a84023ab8ea6040816601f833227c8a8612682eb37f83a5059c13200f81f624c868600381d62d8825275b80eb00f867611780622ec8b3a7e7825627c882619d8062117803e2ec86fa00388561cc80922ce890a19d844a1178e3218c81d606a8a863dc816605b852e3258c860ea84ca03a898d07dc00e07589322d8813219d844a1178f3a38c86321a182ea25789621bd89ba36a81ee07d825630a88ce1ec42eb00387da04c81d624c8b6219d845e0c09be66ef95022458eda6c881de00f86fa3b98be2390428316a80d9082d1264408772432417f00f8eda1ee96ca173958d04cc17e1eb82ea13b803e1a181d624c856e1eb83aa04c999a089820a0d283a215a81860d882810ead2da0078e910a0ceda0c1850e0ea822624e8282595450f48892c649f92ce0cf876e00787b25a243a31eb83a213bc3aa132e00e45b43ab3a488f619c83aa04c96ba105ceda1be81de1f3850e70d43ab3b6917e4bd92da09a81de3bca0390e8c03e3b6801e4bd92ea4b692c60778ee50bac03e05f8672329800e075893215b999a1a190da)) (q (ReplayFast.packedGroup 6 0x121429b00394e90a1c00e604425300394e1093c00e539424b003991d084c00e54d41ff003959107dc00e5ad41f300395c107ac00e67941e300396f5077c00e6bd41bf003996506dc00e57f41b30039769066c00e69241871ab97ed05fc41a00c416f003816e00c97c20fd97d505bc85e234416b00394ca535947e4cb93861cb94c5059c42223e403f003803e59641574b1801e443413300792e9048c00e28c94625108379046d23200790f5043d0fe007925d01ec00e31b8c76340406b003806a4cd93e239984f2480810e5aa406b00393364f892022b882fa044944e01a8a462a081560469dce01e85a2485406b00393e236881ea4cd8e6679f806a5da95fe6b99af66c1872e692406b00393364f881ea3998da2048800e4f88da207a93360448afe69a9dd262597566a28a420678a725758392201809e2ab806a34697ed048c41263a958263d98fe1cb9731046cb2a7738d1a165410f3ff907d01ec00e18d8d2a729807a6a840e3701801e05892321d492a502fc00e0299df600240bb0039eba68e837262e40530038051028c00e02e40570df80a212d8ded00cc00e0159ade00c95f20388d126ba8bae2019a3e0e591b5015c11a068800e015803257c80e26ba9a3e0e5811a023810e0bd818a6e49d4a12189ee41f8a360848ab1015c00e00c95f20389aea68f8396046810e02f97623449b922e198be6be805637384666e5411b0038d126e48bae0804033069800e04380b2067820201fa21a00c832619f808500cc00e04382f602c819e080a21a2f99a3e0649762046945600c86666b4411b003810e0bd80b206782028868be604c9ade0649762123850a0ee9ad20ac864e24b862e41b88a5043c00e656810e57c811a6b7812204cc00e0679b920804123003995a04381a657c411b003995a04395f203881a60039aea04395f268f811a0649761046ca26079410f003810e0df838668f8baa6ba410f00380a20439ade6e498be0389aea28a8d122eb8b8668f863e6be410f003805a6ba80e30038ba2344408701f8f3e27b82a101ec00e349808685d8ae22958b2a00380e201e8d26021a1764d08cf610a828e3398dba0f28cee4cd8ade262828606a84f60b586623e781f204890d9038c00e349808685d8ae24d08cf610a828e2108ce636e80e22d683ca2b786d626281b20a2938e05b8541021c00e0218d26295811a055816604c8b2a4ef8ada270810d059c03a0468b1a23b8bea3794157003886a0fa82fa2b89dcd046c2e633d8ce60218d262958b762e4811a0038d1a0449f8d046c00e28289fe23c886e0fa811a044938e50441332958ae22ca41270039eae0fb8679048c73a0294103003888234f858103ec00e31e8a59019c0fa599406300380663558c7e0688a4e121806222940672ea800e35580661bc84862ae8abe0448cb22318c6204886561b383360f78dbe13a84a6283810208b85b5048c00e31d8d56121811201986f22ae8abe32c847e4f98d023188c7e049818a26e8dce0488eb626282121b6854236d41270038d5612181122ae8abe32c847e4f98ed61b6800e26e8831040c00e121868216280da7aa40670038d5612180630448d1900fc03e68484365ac403f101840a5c640372d99de500cc4ba0f4400f019892a00d800e00c803e1eb834a0188d7204086322288c0a26d9f061a3836e23881b666684d23e299ee0d98abe39a410300d803200391dd019c03600c8eda00381da040801e4bd8066477801e00f867201892da03a92c5040ceda00c806644681da003803e1a387760189116444827e44340fb1c183ae44840f31e3848d03bc2de19b40c72e780bb3568d01019c0323da867235c40370b580331a1806600c803624c803e3b6800e83786127c286c21ac801a0889d367d280ba3028cfa1cd80c60668f4608294660c189a20778971031cde20ff40bb00d800e00c9f0a0069f4a83782221b0861224c86760188db2098406700c8a9200d40471a19bf100cc03631b8c5a1a1893207580320118cea02e806603186760758cea3b6806280d907e387814a05180ee03c82ee1e293c103bc0ee0a28a1503cce6a4379be25ff890e088938d031c49a00d8c6e1a1800e38c8f3a299832a88188da112907e03c8316031812605595a666d824a66c40f356280120038a660ca8062881803e28840c7018803e126869200d8c6e003831603180fa1ed81a9031c1020ba406702e869224c800e075804633a803200d8c6e1a180f20318e323ce8a660caa206562844a004835e04c907e1ec831605a806605983f2785849e1ca4167018803e05f9356059997d05fd546128839665b40671ec806200f80fa4d5812e1d1833e019992505ac7b2018803e049815603e99ae669864204b41570e0837e56d413300d958a8818e32316803e042412756199120e59905042c29a06a40c703c8932075804633a803200d8c6e1a1803e3b6867603187b20499aae042884d049c06200f8d72138830d042c68624c800e075804633a80c61ec8036) (ReplayFast.packedGroup 6 0x4369d760c1804213f82061b997925df841e0e596363999551010c00618d856a000816602984e612080922bf84aa0759d764468b1a2c989323008c822f480420db83ca10a83a233d868601690da0c1911228184ce082910e1b58f15010d11204a9cc24434007010899e016804e6c880060198afe18d846e4479122449899201586864408cd63ff90c9015c05a01380422679b2200180660ed88462c7856a01c8055013c0422678636001871e3a14007010800215a800a15980a60b7838e01381ea0018b760ba404300080920298041024c00215a81d60a98bb22d68b5210584aa0ed806501cc00218d81d62d6931e01c82060f082fe01bc10a040400728a9bd63c98f2a37e8dda01b80066e5404f28a845a078962a1d08dea06f8ef61449bd60ba404307782de28a856a06682a62ec851214781be07981b1000c00215a824e0248bb20758b5a2d484160318402022805a18d8f3a0cc8a1a047804e093856a00080922ec8b5a0758b5210580c61108402022833227d8f3a286811e01981861a48f2212686360978246010850636382161a34043093856a00080922ec8b5a0758b5210580c61108402022833227d8f3a286811e01981863c881ee310877a01041ef126856a09380020248bb20758b5a2d484160318442100808a0cc8a1a3ce811e0198692091825e27d818618d868e07b8786085c21641f42476a199c20919a8d097da0a6c99b32091e07a3348e6d085c3820e599a256885de09597b907bc56a100818a14c4187589848619682960da411f100849a029800a00c8446159830a2b2811e06f819e14a81b606c8396509411f29d838208540c70ed85121478066029800a15981be6e781b1024c092000824e15a81d62ae8f3a3a2844a21983be0ed841601980a631b80c5024c002093856a075892a0248abe2ae844a3ce88660ef88a62fc9dcd024c1d60fc892a000824e15a805a2ec807208c8246732831e29a88a62418f2276f86860cb889a07b82562399b562c395ca03384be589828201984a1000c24e267805a18d8002029804f6c8871e4c0804700782d237740030938002011804d015c3aa1a3404f2679a2a019404709380027dc809201f801a15a8636015804e5fb811e17780466a3405755881861778046588404f24c8242093899e0758c52211846200080667dc807e013801a3ce8b1e18d8b922dd86860b8a09e7c283d212f838a1a78a025ff84565878056662880665f40037dc807e3ce846215a800a09782422e481b615984e20e58001097c56a1a382d61e481722dd853d093cd2a15a83ea12a80a61f280ed018c0620804187578956217081b5047c186002410b17685d660a410364082de177979d016cd5e433949204085ce30e81d60168c822d88b6e195868e15486ce0a984b2112405b3578c6e0428566029824e07585ce15b8c8e09e94922d59d2230e89ce15d868e06f825e06d805a7628309042c1d6173856e019a10e0b581d6173856e0408d5e4338c8e01983e6843863609e8c6e5248b4e2d59d2230e89ce15d907e0428e6a04785be097410b7408cc641b81090f9c6ce81d89e60a9410307585ce15b8d5e30e8b5e320949204084aa35c41032de856a0298d720f9810109ec68609e45cf24c8d5e6e182d5028c99e70c80a1172cb1e03c45c731480f2300417f05f92da1718ea105fc17e08045c708085b205fdb9205f45b3444801e4b6427b09e82d505fc82e10d84260c0416701a85b2059817e0b741670599f7516cc00a0599a8516bc28a3b844d32cd8dae0f984d116ac3e688340c7160830a0a185aa20d400f00380c516ac00e269457b0038579168c00e1f14597003869903bc00e03b4473003847103cc00e03c45930038895162c00e16445830038709159c00e1ef455f00394fd153c00e231452f00386150d1c00e0d1442b0038429149c00e1d8452300386f1145c00e1e5450f0038661017c00e01744770038475133c00e1334503003851510cc00e10c44bf00384bd13bc00e3ac4447003844513ac00e15344e30039bed134c00e17c44cb0039e09131c00e25f44bb003858112dc00e2a844b3003891912bc00e25044a30038911127c00e210449700388a9124c00e22041d300381d1123c00e17a400b0038009122c00e1a944870038e7d120c00e1e041cb00381c911fc00e1d240a700380a504ec00e04e42930038291119c00e487445f00388dd112c00e38144430038df1106c00e59e44170038c4d102c00e4f8440700385c5100c00e12343ff0038e390fdc00e53743f30038a390fac00e36543d3003860d0f0c00e6a8420300382010eec00e50343b30039fa10ebc00e35b43ab003903d0e9c00e6c543a300393410e2c00e351437f0038d410dec00e1ba43770039f850dcc00e729436f003a1750d8c00e714435f0039cf10d2c00e2a9433f00398390cdc00e5b9432b00399550c5c00e5b8430b0039ae50c0c00e68d42f700399510bbc00e34042eb0039b050b7c00e63242cb00384910a9c00e)))) (q (q (ReplayFast.packedGroup 6 0x47e80ba2eb80a600f40bf02c8bae02981b5017c0ba2cd80a602f808e017871a12440bf14680b22cd80ba02984ba2e982ca15a852e2cc8bbe1fb40bb2e780b302c80ba79f80ba02981ee04240bb02980b202e8166572849502ec05e02cc0ba00c80b2044810a02980ee05f8ba202f8315044c0ba6e4820102ecb9a04280a60599b9207b40b307c842608440931898559022c0a615981b60e181bd01cdb9203a405f2eb819e017851a01c8b9a153805604493ae022802a088818a2e180920728e35022c51a01c8112015808a1a28325022c51a01c8b9a0448c7601793ae15380562c3822a0eb818a2e1809205a8d5e24c868a1a19c0e5fc82628389f7e2e3884e101405f017808a01580071a28005022c05e2e68056113808a1a28449022c05e113814614680722e6854e015819e0628b860eb853a1cf816a6f8808a012822a24c868a31782622779e71022c02a21b822224c9fad017c51a01c805e0a889ee0c980560628b8619f8dce572937d017c51a01c8b9a02e40572e6851a2eb854e01c805e0518056572818a2e182920b589d22f682ba317897a31ea0ba14e8119015cba21468bae01c805e0518b9a153813a01582d606080b22f681c901ccb9a01c808a044cba204e405f2e68bae0818dce153814e08f81120a984b20178d560a88d0627b82d607288ea242823a5ff819e2e1810a14e893a07a42072cd81ff02380bb1c682a5015c0ba015832907bcb9207b41f7730810907ac1fe0bd88060ca41df0c08a4a69841cb08b83f9066c36e0e8842a0a341070418f3505dce6a146410f106852e043842e222410f14b841a1df8436216952503cc7223a140eb02984e1039cd72267840208080e635882ee3018bee2408002075837e03e807a1a3858a03c8bb21238d7a249865e19a835d039cd6226782ee301890200081d635c820281f8332236801a2c4939d008c5b207a8109002d9d6432809e0028d620428e860b580da4618c8a45f809e26b8d4e7bf891e0398f021588f867808cde1a2a08e2f5809e2c18b022f48d72353917e7bf8efe3aa82d603691863228fea3f89176347a0ce54580222d08b3e0018f1a27a8e2e3828f3a3d08e7a1559c020c08b1615e95ca07d40e71c78891038cebe04f810d02dc0b64a940c7449801e4c1409f4b685b23a8400b042800a18d809e1c080c64a98ca61c5829e86292f635c899e03a40c718d809e1c087160a7800a00782d2459810a35c899e39289b645e827e45d409f00280a6027801e0b4810a0319f0630288a20259d920bb40c70319179002c6363a1871e002809f01681c9002c6363a1801e0b4800a0169185002c2d2007871e02989ae322800a042871e06d8c8a0078fea3f8825226b891e77985623bf8f0235c8eaa3a78f8645d8cde3369f2e758951622e8b022c18bd609c826e2d0809e1f5400b02980d2042891e7798efe3c08f06064819e0698eaa3e18e9645d81b2078800a3379d62039a009028c17600780a23af899626f805a0558162146819a1a4810a30e80da88c8d5e25280e224e821a03581de08180a6444881a0838e8e13588124468a9e1e6420f391865219188c21a8420705d810a0288ebe0078fd6036894a055816214681de1fe80d688c893a0668692038891e2008efe3c18e463a58646203857218296921f385b105dc51a05580a20668692042871202980da88c8d5e252893a05d41ef2e684e107addfe1f389e1028e0da3938d5a326819a1a481d6046816275480a270c8d360e7800e4668519079c0a60c241df04c9115066e10e4a9a10e061c01e441417703581be7de81b5055c682016411f1a28001042d2c60558c69036c68a01640c71f383b20c240bf2018335024c292062840101cc07601f8201015c0ba092838e0cf40531e79d4635240431ff83562a6400715a80060ed80022e682a5001c002358856a010805201080060008d62019856a0168c661a18256148907e1ea80da11985862758405014c06631d813a41f404300180022e6817215a82a6089817601680023588066353885618d81d608ba16271b82c6099850a01086aa014404343891aa20291a1001c002353856a18d82d605c8eee08b85a62e6820212b820e6fa40030018002010850d013c2861788581010c0062ae800215a8636075804214680561c5871e0138e85015c0a613b80be0a681be31b92161968371010c0062938a9e000856a016863607590da444910e010830605980a66c883f24468de61f3978e1779ba5010d1120108932001910e01691264368aba000856a18d81d6013912201580d205281464479b2277984f23bf8c6e318868671583724409be2348a05e32a8209015c0062e481d600080062ae804e448819e0154043001910e4368aba2af8a9e000856a075907a035804201391222e482a60ed83be0198c02773886a015807659a8c7e03d837602b405731b8475013c56a26784c60ef8415010c05a18d81d60599b220fc84fe2059119001c00215a86360018166029848213984aa) (ReplayFast.packedGroup 6 0x77787165048122146854a43d40670298026011899e30386361c58bd22bf8d4e00e8ca6862803e04a911a07d9111011c026353803a329a18a00f800e02982ee1579f6618d810a0108dca1c5807244687ce444404315782ee0038442003854e157805a0bb83c65728c262ec819e71d817500ec03e00380260298d4e00e82ee15783f61538bd23028c062fb863600080420528146011934e2ec8a9e0629ba63b3870202d40470098d4e00e855e00f800e0bb8002110804336d8dca0a9403b00980a6267803a30381b900ec02626780a606e8022353999a009803e2c9899e1a08e6200f92020098b262c6899e008800e0298d4e00e856e338828201987a6049403f008800e0098d4e12780422c68b26300803e2e48c8100fcd4e009800e00f804303982ee1578d7e080403f009800e12783f235380e60298cf630386360008716066911a44487f2030810a1f38525008c02600f892a2c9899e24c800e0108c0e01180223738de23958e62148868231f819e05d836a2809a2a16d402324c80220b580460098d4e0108c0e11f803e2c98b1a267893223a800e75382be0f780ce14286d231f8175008c02600f892a7f5899e24c800e02982d6008852502ccb262c6899e0f58e0e384868204486d23978175011c0263538042303847e00f892a7f58b1a267893223a800e02982d670a82ba0f680220628525010c02600f899e042893224a80a6353863601680021c581da44990f6446911286c911500fc0fa009c02600f80a20b5403f03680270109b221a080264d5803e4c1812e4c080a63328042011950247283124cc8e528794047341803e41380260298d4e218892a30686826c887126669e164c09f7e333872233299922118b1e2cb404300f80a618d93021c79b2100fc03e377801e6c8403f0b49b21009cd4e047952a02f80a6009871100bd2a64c1875a82d402b073825a85740276ef810a4c08d4e00983b600b843e540904e0298cce332802900bc00215a892a02c9b9220e402b3538002009858e04b83b61a4802a16e856a12680a621c9cc2140812a1658e26172840217191ca02a8b2e1a28b76010952a03d80d608681ae1c995b100ac0a66c8802a011871100acaba2af8026353800215a83b602c82f20438ab62d48b1e2be898217d8349009cd4e00080a600f82fa00b8ae200981121c34027353803e0be800200b8ae204e8af21a280de0048f2200a802624d85060b540df15a80f204e8d4e00086820da830e02980de1c3803e0be8d4e000802e2b88af203c852215a86ce06480e904ec2e600b40f300f802e2b882fa353800203c87f62978b2e3008b5a010813900bc03e353800215a806203c868200b403f15a81420a984020298b363988a6611c8dae36a816e540887600f414315a814e0508b3611e86be36a84ea540414f353856a02c4143353862600040f335380021a2952a03c80a5033c35a1f7846100bcd4e00083ce04383b600b813a00482a22978a662ec8f222419b4614780cd043c2f2294810d04ec3ca0ed83ce0bc8d4e000813a27b8a021a5823104ec2f22bc8b2e18885f63c8832216b402f0f283b60f382f2353800201f8d9235989ee299802e3c88dae0a2804a17d81c1044ca46043caba2cb40eb14c85420ed8b76018402f353800200b8af20ed8b2e2cd8dae2978daa540819e13440670a98b6e2ae8a460008d060198af21298c0277390be21a8682485853a14d81721ea40b30db82a60678b920429e7e03a80b2000868a0b59a2a25280a203cc71202fc2da6c840b30db819e0a99e7e2e4810a03a818a2dd853a14f86661d3a152019840a05281460ce8002314868a1e682d668a8ece08b81621c489864e3912a24789da2ff8af23bf8bce391a1f1019c06614589fe0db82a6062853a2c78dce0da4067145836e01981821cf406714583aa28389fe28482a61a0806600c8bfd019ca0e28489fe06e84da019406308080620678431018c20207f80be034803201c806202c40bf034803201c810a2018c6e12d40bb0b4800902cc10a20184b501cc3a610883a610498e100fc1de0fb842267d400f2eb803e0028d7215a803e01c80ba00387166758635022c2d24a3400f01c856a00f800e1ec90f6440876a00f82d635c808a4448fd615a807202e851a0fc868a446810a0ec863616487ce0c198cd003cfd60229c32003408b00f808a02c40bb14680320299f7a10381bd02cc072146803e15a8d721ec80b200c80a6128818e7de81b20ac815a06f40b301c856a00f8d7203c851a449912243290f64409b22050408b03682d501cc6860b5803f2e78bae0658d7215a8072180808a00f851a6e38e5e35c81a22ea81a6043408b37182c208e87a501cc03e017c1a20b2403f35c803e34b80322eb859100fc1962e786260698d7200c8bae2ea82ee1c38f22559403300c81a202c403300c80b202e8bae02984b900cc0b22e7805e04480b22e28bae00c803e02f80a60228072079856607881be0ba859a1b841132ea80b100fc0b2)) (ReplayFast.packedGroup 6 0xa809e01f802202989be264800609080ae2068002002801a0198c32311805605c8012011800e0058c920998fa241c9e35006c0da001400302b800600a80da0aa809e20680a626489be008807e01980c630c800200f8c8a738859e3ea8fae22b88b27338eea0ab9b99001c2d602980762488022001802a01f809e0629e6602b8efe715806e003c09e3118e5a00340070298022001802a01f809e04280ae779801e3bf8152715806a01680667388e5a20a800a003c0120154007027802a0038006000803e2c28022029802e0428b9a2e180ae6d69de600780623c081523a781aa02d9b9202187ce168807a01585aa006400700180ae02a802a01f81d6027800e00880a604287fa2479de60078efe3c181523aa9c563a581aa75880d22ce91e2000807a00f868a306892a2e580263968065001c5ba00c8005007c0365454007027800e000803e26a82022bf810a0018b9a02b8022029964a206891e7998efe3c08eaa3a79516758883e02d80fe02e87d2367801e38a9896130855500cc09e003800200f820200a807e071810a2e680ae00880a63b9891e799807a3bf81fa3aa8076545821a05481aa03486ed00bc02200e845d00acd8e02780a600a802202880660429de63bf8eaa02b809e0c695167a5805500ac02e363402703580c1006da2a03040171a48281004cffa03040070138006004808e1654013764805e0a94007024804e001801629887ee1f9801a3068bf200486de7c280323634017001804e02485221b786ce3d386da0ed8022146800e00582d602c9c1e0418082232401714685221a28686711863629f80ce0098ba200a401302f86363068639001c0120068016013804202280060b540430f889f21fb40130058022013804a004808e020850e01083e27ea89fe0808bae01c8519010c56a010404b0be8016024804e764804a00382021fb9b6606789f227d8a6205d83e20d385b614840170058051024c09a0248096014dd92013814601440730d98071026c09622387e9024c0961fb89f66d99d92024804e00382020678176026837a19685f9026c04e003817602587ee27e82a60ed87ea22188621b580ca02640930259d9201380920688a4e06787ea1fb854e0a98176218888627b89f20f885121428bb2026834e14690de1d5409b012862e15140930259d9201380530038201013cf3a1a287f229a809a01382f2306803e01d80a624882d603580de1a0816217d8092257896275c80520a0806630c859d014d76e01440df0138056008803e1468682058817a01b40d714682d601d80221a085f605880d60ff805605e8065035c78680d9d4e05c9e2e08d8351007c01e42240c7007820902ec01e04d40af0079115029c01e447407f007910101ec01e44640770079079019c01e449405700790f500cc6ce0d8402f70780c1007c02e17f801e1a2925e00c8022000894e029803d007c01e02e4033019811a01e402f0b682ce45f80d6000803e015803201d8162086824268a871200b40770b3917e3bb80d5015c0020b3917e0358242015807e4a3879270799ee78b897a01d80ad01fc05609080c601dc07e01d80160359a2a06981d1031c00200f80560b3917e035904e090802268a919603080c63968fa23e19ed602740af310823a0358792274904e1a08c5612290ce31e80ad015c2ce45f80d605c800200f824271b8ffa0588712086802f030827605880d605ca03614689b24129052008806602880c60a08d2210e85e63e88fa615f8f8273a9ca270ba062114802e2bf8a2e2b2839a0d08f1a1008e0238880563c785565d540d748c806644740cf213806613740c34a9931a061916500ec00200e40bf00884ad02dc99247640b30be8115029ccc204f408b006862901ec0662e340731ee86fe0e484f9019c0661a182d604c8072055806501cc0a601e899a042802271e8efe7158eaa1fe8b4621490ea057807101ec06636392da4c1810a00880660c69c1e4a9407316c9171019c08a01e801e26680b6008807201980da4618c32212810901ec08a008806645f80b201e408b09a808a00880660b480721da815e08782b63748fb202f80da4c140bf2d1a1f902dc16245840b30368065029c06e888407b000868a03840734ba81323db406700880660b5806f02880c5019c06601ac00200f40670b58162252817a14640331c88031013c09a29a87f260c80923ce40478588949010c4f605d403f3a1912100ec022059869603b4027008810201b804d000c00e00e8d6201e8bb200f80e60098c0e00080427ec834500fc03a3588026303800e008816637280ed00ecd620098c0e0008022267803a0038166030845d00ec99e358802211e800e01a402735882ee2c9899e008800e059847a1178b7600e8026033403b00080c1009cd620bb8b1a2c982f230087f6320893211f8b2e17d80b211a850a132402335380a6009800e008803e00e8ca686280462678b1a2c9806611f999a0ee8de22cb9e7218d8002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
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
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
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
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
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
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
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
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2638:=zu 51 0 [50,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  intro h16 h32 h72 h78 h84 h92 h96 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u103 := (R u120 (R u104 (R u72 (zu 39 1 [38,55,7] (by decide)) 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 (zu 39 1 [37,55,7] (by decide)) 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 (zu 39 1 [35,55,7] (by decide)) 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 (zu 39 1 [47,55,7] (by decide)) 72) 104) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25347 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [22,26] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1102,(zp false [18,20] [40] 1 0 (by decide)),Z1102,Z1102⟩,⟨(R (R Z1833 u100 100) u103 103),(zp false [9,24,63] [] 0 0 (by decide)),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1179,(zp false [30,63] [46] 0 1 (by decide)),Z1179,Z1179⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1338,(zp false [3,30,51] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk113.1.1.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z883,Z883⟩,⟨Z1525,(zp false [5,33,53] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨Z2742,(zp false [29,53,63] [] 0 0 (by decide)),Z2742,Z2742⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1123,(zp false [20,29] [40] 1 0 (by decide)),Z1123,Z1123⟩,⟨(R Z1969 u40 40),(zp false [17,18,33] [] 0 0 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨(R Z273 u8 8),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1199,(zp false [3,6,20] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z565,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z565,Z565⟩,⟨Z1371,(zp false [5,9,29] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 25 5 (by decide))⟩,⟨⟨Z945,(zp false [3,63] [46] 0 1 (by decide)),Z945,Z945⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [6,20,29] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(zu 54 0 [50,62,38] (by decide)),(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1142,(zp false [23,30] [40] 1 0 (by decide)),Z1142,Z1142⟩,⟨Z2178,(zp false [17,23,33] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124)⟩,⟨⟨(R u72 Z380 72),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1275,(zp false [3,17,63] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨bk109.1.2.1.1.2,(zp false [18,51,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 3 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [5,18,23] [] 0 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk113.2.1.2.1.1,(zp false [23,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z996,(zp false [6,29] [40] 0 0 (by decide)),Z996,Z996⟩,⟨Z1611,(zp false [9,17,24] [] 0 0 (by decide)),Z1611,Z1611⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120),(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1158,(zp false [29,33] [40] 1 0 (by decide)),Z1158,Z1158⟩,⟨bk43.1.2.2.1.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z455,(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z455,Z455⟩,⟨Z1313,(zp false [3,23,29] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,23,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1497,(zp false [5,23,51] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨Z2681,(zp false [24,54,63] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1076,(zp false [17,23] [40] 1 0 (by decide)),Z1076,Z1076⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [9,20,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.2.2.2.1.1,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1106,(zp false [18,29] [46] 0 1 (by decide)),Z1106,Z1106⟩,⟨(R Z1862 u40 40),(zp false [9,29,63] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1187,(zp false [53,57] [46] 0 1 (by decide)),Z1187,Z1187⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,(zp false [3,51,63] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨Z908,(zp false [3,17] [40] 1 0 (by decide)),Z908,Z908⟩,⟨Z1529,(zp false [5,51,63] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨(R Z2757 u56 56),(zp false [30,51,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96) u112 112),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1128,(zp false [20,33] [40] 1 0 (by decide)),Z1128,Z1128⟩,⟨(R Z2020 u40 40),(zp false [17,18,57] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z300,(zp true [14,22,41] [] 0 0 (by decide)),Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),(zp false [3,9,17] [] 0 0 (by decide)),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1385 u28 28),(zp false [5,9,63] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 26 5 (by decide))⟩,⟨⟨Z980,(zp false [5,23] [40] 1 0 (by decide)),Z980,Z980⟩,⟨Z1583,(zp false [6,23,53] [] 0 0 (by decide)),Z1583,Z1583⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1146,(zp false [23,53] [46] 0 1 (by decide)),Z1146,Z1146⟩,⟨Z2200,(zp false [17,23,57] [] 0 0 (by decide)),Z2200,Z2200⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1284,(zp false [3,18,29] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk45.2.2.1.1.1,(zp false [18,53,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 5 1 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,(zp false [5,18,54] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.2.1.1.2.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨Z1005,(zp false [9,17] [40] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1615,(zp false [9,17,51] [] 0 0 (by decide)),Z1615,Z1615⟩,(R u120 (R u104 (zu 55 1 [53,51,39] (by decide)) 104) 120),(zb 61 3 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z141,Z141⟩,⟨Z1162,(zp false [29,53] [46] 0 1 (by decide)),Z1162,Z1162⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,30,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z472,(R (R (zp true [19,35,41] [] 0 0 (by decide)) u84 84) u100 100),Z472,Z472⟩,⟨Z1317,(zp false [3,23,54] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [20,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u16 Z781 16),(R (R (R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96) u102 102) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1506,(zp false [5,23,63] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk49.2.2.1.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨Z1089,(zp false [17,29] [40] 1 0 (by decide)),Z1089,Z1089⟩,⟨Z1743,(zp false [9,23,24] [] 0 0 (by decide)),Z1743,Z1743⟩,(m.sepC 57 (by decide)),(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1110,(zp false [18,54] [46] 0 1 (by decide)),Z1110,Z1110⟩,⟨(R (R Z1939 u102 102) u103 103),(zp false [9,51,63] [] 0 0 (by decide)),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1191,(zp false [57,63] [46] 0 1 (by decide)),Z1191,Z1191⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,23,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1347 92),(zp false [3,57,63] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk49.1.2.2.1.1,(zp false [23,24,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z929,(zp false [3,23] [40] 1 0 (by decide)),Z929,Z929⟩,⟨Z1539,(zp false [6,17,18] [] 0 0 (by decide)),Z1539,Z1539⟩,⟨Z2769,(zp false [33,54,63] [] 0 0 (by decide)),Z2769,Z2769⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1133,(zp false [20,54] [40] 1 0 (by decide)),Z1133,Z1133⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,20,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u124 (R u92 (zu 59 1 [58,51,27] (by decide)) 92) 124)⟩,⟨⟨(R u72 Z328 72),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u72 Z1230 72),(zp false [3,9,63] [] 0 0 (by decide)),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨bk109.1.2.2.1.2,(zp false [18,29,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u124 (R u120 (zu 63 1 [61,59,55] (by decide)) 120) 124)⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1390 92),(zp false [5,17,29] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk113.2.1.1.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 28 4 (by decide))⟩,⟨⟨(R Z984 u84 84),(zp false [5,30] [40] 1 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1587,(zp false [6,29,53] [] 0 0 (by decide)),Z1587,Z1587⟩,(zu 54 1 [52,62,22] (by decide)),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1150,(zp false [24,29] [40] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2204,(zp false [17,24,33] [] 0 0 (by decide)),Z2204,Z2204⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1293,(zp false [3,18,63] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk45.2.1.2.2.2.1,(zp false [18,57,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨Z688,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z688,Z688⟩,⟨Z1472,(zp false [5,20,33] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨Z2638,(zp false [24,29,63] [] 0 0 (by decide)),Z2638,Z2638⟩,(zb 37 2 (by decide))⟩,⟨⟨Z1057,(zp false [9,23] [40] 1 0 (by decide)),Z1057,Z1057⟩,⟨(R Z1619 u96 96),(zp false [9,18,24] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u120 (R u104 (zu 55 1 [51,63,39] (by decide)) 104) 120),(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z165,Z165⟩,⟨Z1166,(zp false [29,63] [40] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,33,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z480,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z480,Z480⟩,⟨Z1327,(zp false [3,24,63] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1513,(zp false [5,29,33] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk113.2.2.1.1.1,(zp false [29,33,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 42 2 (by decide))⟩,⟨⟨Z1094,(zp false [17,51] [40] 1 0 (by decide)),Z1094,Z1094⟩,⟨Z1756,(zp false [9,23,51] [] 0 0 (by decide)),Z1756,Z1756⟩,(zu 57 0 [61,41,25] (by decide)),(R (R (zp true [14,31] [16] 0 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96) u102 102),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1114,(zp false [20,23] [40] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R Z1964 u40 40),(zp false [17,18,23] [] 0 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z267,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z267,Z267⟩,⟨Z1195,(zp false [3,5,23] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [18,23,54] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1351,(zp false [5,6,54] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z933 u84 84),(zp false [3,30] [46] 0 1 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1552,(zp false [6,17,63] [] 0 0 (by decide)),Z1552,Z1552⟩,⟨Z2778,(zp false [51,57,63] [] 0 0 (by decide)),Z2778,Z2778⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [35,61] [32] 0 1 (by decide)) u100 100),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1138,(zp false [23,24] [40] 1 0 (by decide)),Z1138,Z1138⟩,⟨Z2155,(zp false [17,20,63] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u124 (R u92 (zu 59 1 [57,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u72 Z334 72),(R (R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1254,(zp false [3,17,29] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u92 Z1395 92),(zp false [5,17,53] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z990,(zp false [6,20] [40] 1 0 (by decide)),Z990,Z990⟩,⟨Z1591,(zp false [6,53,54] [] 0 0 (by decide)),Z1591,Z1591⟩,(R u120 (zu 55 1 [54,53,63] (by decide)) 120),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1154,(zp false [24,51] [46] 0 1 (by decide)),Z1154,Z1154⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk109.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1305,(zp false [3,20,33] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk45.2.2.1.2.1,(zp false [20,23,33] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [28,41,61] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1493,(zp false [5,20,63] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R (R Z2653 u56 56) u60 60),(zp false [24,51,54] [] 0 0 (by decide)),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1067,(zp false [9,63] [46] 0 1 (by decide)),Z1067,Z1067⟩,⟨(R Z1623 u96 96),(zp false [9,18,51] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120),(zb 62 5 (by decide))⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1174,(zp false [30,51] [46] 0 1 (by decide)),Z1174,Z1174⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,51,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z499,(R (R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96) u103 103),Z499,Z499⟩,⟨(R u92 Z1334 92),(zp false [3,29,53] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,30,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96) u103 103),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1517,(zp false [5,29,57] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 44 4 (by decide))⟩,⟨⟨Z1098,(zp false [17,54] [40] 1 0 (by decide)),Z1098,Z1098⟩,⟨(R Z1781 u100 100),(zp false [9,24,29] [] 0 0 (by decide)),(R Z1781 u100 100),(R Z1781 u100 100)⟩,(R u124 (zu 57 1 [56,59,41] (by decide)) 124),(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1103,(zp false [18,20] [46] 0 1 (by decide)),Z1103,Z1103⟩,⟨Z1853,(zp false [9,29,51] [] 0 0 (by decide)),Z1853,Z1853⟩,(R u124 (zu 57 1 [59,61,49] (by decide)) 124)⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1181,(zp false [51,57] [40] 1 0 (by decide)),Z1181,Z1181⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u100 100) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1339,(zp false [3,30,54] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z894,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z894,Z894⟩,⟨Z1526,(zp false [5,33,54] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨Z2751,(zp false [29,54,63] [] 0 0 (by decide)),Z2751,Z2751⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1125,(zp false [20,29] [46] 0 1 (by decide)),Z1125,Z1125⟩,⟨Z2012,(zp false [17,18,51] [] 0 0 (by decide)),Z2012,Z2012⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u72 Z276 72),(zp true [14,22,26] [] 0 0 (by decide)),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1201,(zp false [3,6,23] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk45.1.2.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1381 u28 28),(zp false [5,9,30] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk113.1.2.2.1.1,(zp false [23,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z959,(zp false [5,17] [40] 1 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [6,20,51] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,(zu 54 0 [62,38,22] (by decide)),(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1143,(zp false [23,30] [46] 0 1 (by decide)),Z1143,Z1143⟩,⟨Z2196,(zp false [17,23,51] [] 0 0 (by decide)),Z2196,Z2196⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u72 Z382 72),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1278,(zp false [3,18,20] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk109.2.1.2.1.1,(zp false [18,51,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96) u103 103),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [5,18,29] [] 0 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk113.2.1.1.2.2.1,(zp false [23,53,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z999,(zp false [6,29] [46] 0 1 (by decide)),Z999,Z999⟩,⟨Z1612,(zp false [9,17,29] [] 0 0 (by decide)),Z1612,Z1612⟩,(R u120 (R u104 (zu 55 1 [54,63,39] (by decide)) 104) 120),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1159,(zp false [29,33] [46] 0 1 (by decide)),Z1159,Z1159⟩,⟨bk43.1.2.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z459,(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),Z459,Z459⟩,⟨Z1314,(zp false [3,23,30] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 13 4 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u100 100) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1498,(zp false [5,23,53] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk49.2.2.1.1.2.2,(zp false [24,57,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1077,(zp false [17,23] [46] 0 1 (by decide)),Z1077,Z1077⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [9,20,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.2.2.2.1.2.1,(R (R (zp true [11,31] [32] 0 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1107,(zp false [18,30] [46] 0 1 (by decide)),Z1107,Z1107⟩,⟨(R Z1863 u40 40),(zp false [9,30,51] [] 0 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u124 (zu 57 1 [59,49,25] (by decide)) 124)⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u103 103),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1188,(zp false [53,63] [46] 0 1 (by decide)),Z1188,Z1188⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z512,(zp true [22,26,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u92 Z1344 92),(zp false [3,53,57] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u113 Z2521 113),(zp false [20,57,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 22 5 (by decide))⟩,⟨⟨Z926,(zp false [3,17] [46] 0 1 (by decide)),Z926,Z926⟩,⟨Z1536,(zp false [5,53,57] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨Z2759,(zp false [30,51,63] [] 0 0 (by decide)),Z2759,Z2759⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1130,(zp false [20,51] [40] 1 0 (by decide)),Z1130,Z1130⟩,⟨(R Z2021 u40 40),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z316,(zp true [14,22,62] [] 0 0 (by decide)),Z316,Z316⟩,⟨(R (R (R Z1225 u8 8) u32 32) u56 56),(zp false [3,9,18] [] 0 0 (by decide)),(R (R (R Z1225 u8 8) u32 32) u56 56),(R (R (R Z1225 u8 8) u32 32) u56 56)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u124 (zu 63 1 [62,61,59] (by decide)) 124)⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96) u103 103),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1387 92),(zp false [5,17,18] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,30,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z981,(zp false [5,23] [46] 0 1 (by decide)),Z981,Z981⟩,⟨Z1584,(zp false [6,23,63] [] 0 0 (by decide)),Z1584,Z1584⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120),(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1147,(zp false [23,54] [46] 0 1 (by decide)),Z1147,Z1147⟩,⟨Z2201,(zp false [17,23,63] [] 0 0 (by decide)),Z2201,Z2201⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u100 100),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1287,(zp false [3,18,30] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨bk45.2.2.1.1.2.2,(zp false [18,53,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 5 2 (by decide))⟩,⟨⟨Z676,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z676,Z676⟩,⟨Z1467,(zp false [5,20,23] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk113.2.1.1.1.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1008,(zp false [9,17] [46] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1616,(zp false [9,17,53] [] 0 0 (by decide)),Z1616,Z1616⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120),(zb 61 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z161,Z161⟩,⟨Z1163,(zp false [29,54] [46] 0 1 (by decide)),Z1163,Z1163⟩,⟨(R u43 Z2225 43),(zp false [17,30,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨Z474,(R (R (zp true [19,37,41] [] 0 0 (by decide)) u84 84) u102 102),Z474,Z474⟩,⟨Z1324,(zp false [3,23,63] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u16 Z2454 16),(zp false [20,29,51] [] 0 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1507,(zp false [5,24,30] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.2.2.1.2.1,(zp false [29,30,63] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z1090,(zp false [17,29] [46] 0 1 (by decide)),Z1090,Z1090⟩,⟨Z1744,(zp false [9,23,29] [] 0 0 (by decide)),Z1744,Z1744⟩,(zu 57 0 [56,61,25] (by decide)),(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1111,(zp false [18,57] [46] 0 1 (by decide)),Z1111,Z1111⟩,⟨Z1950,(zp false [9,53,63] [] 0 0 (by decide)),Z1950,Z1950⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z244,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z244,Z244⟩,⟨Z1192,(zp false [3,5,17] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1348 92),(zp false [5,6,18] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,24,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 23 3 (by decide))⟩,⟨⟨(R Z930 u84 84),(zp false [3,23] [46] 0 1 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1540 u32 32),(zp false [6,17,20] [] 0 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u120 Z2771 120),(zp false [51,53,63] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1134,(zp false [20,54] [46] 0 1 (by decide)),Z1134,Z1134⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,20,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u124 (R u92 (zu 59 1 [57,63,27] (by decide)) 92) 124)⟩,⟨⟨(R u72 Z329 72),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u120 Z1231 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk109.2.1.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z618,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z618,Z618⟩,⟨(R u92 Z1391 92),(zp false [5,17,30] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,33,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 28 5 (by decide))⟩,⟨⟨(R Z985 u84 84),(zp false [5,30] [46] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1588,(zp false [6,29,54] [] 0 0 (by decide)),Z1588,Z1588⟩,(zu 54 1 [50,62,22] (by decide)),(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1151,(zp false [24,29] [46] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2205,(zp false [17,24,51] [] 0 0 (by decide)),Z2205,Z2205⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1301,(zp false [3,20,23] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk45.2.1.2.1.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z696,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z696,Z696⟩,⟨Z1473,(zp false [5,20,51] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨(R (R Z2649 u56 56) u60 60),(zp false [24,30,51] [] 0 0 (by decide)),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(zb 37 3 (by decide))⟩,⟨⟨Z1063,(zp false [9,24] [40] 1 0 (by decide)),Z1063,Z1063⟩,⟨(R Z1620 u96 96),(zp false [9,18,29] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u120 (zu 55 1 [51,63,23] (by decide)) 120),(zb 62 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1167,(zp false [29,63] [40] 1 0 (by decide)),Z1167,Z1167⟩,⟨bk107.2.1.1.1.1,(zp false [17,33,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z483,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z483,Z483⟩,⟨(R Z1329 u28 28),(zp false [3,29,30] [] 0 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,29,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96) u103 103),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1514,(zp false [5,29,51] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk113.2.2.2.1.1,(zp false [29,33,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 42 3 (by decide))⟩,⟨⟨Z1095,(zp false [17,51] [46] 0 1 (by decide)),Z1095,Z1095⟩,⟨(R (R Z1778 u100 100) u102 102),(zp false [9,23,53] [] 0 0 (by decide)),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u60 60),(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96) u102 102),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1115,(zp false [20,23] [40] 1 0 (by decide)),Z1115,Z1115⟩,⟨(R Z1965 u40 40),(zp false [17,18,24] [] 0 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨(R Z268 u8 8),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1196,(zp false [3,5,29] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk45.1.2.2.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1353,(zp false [5,9,17] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z934,(zp false [3,51] [40] 1 0 (by decide)),Z934,Z934⟩,⟨Z1554,(zp false [6,18,23] [] 0 0 (by decide)),Z1554,Z1554⟩,⟨(R Z2785 u102 102),(zp false [53,57,63] [] 0 0 (by decide)),(R Z2785 u102 102),(R Z2785 u102 102)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1139,(zp false [23,24] [46] 0 1 (by decide)),Z1139,Z1139⟩,⟨Z2175,(zp false [17,23,24] [] 0 0 (by decide)),Z2175,Z2175⟩,(R u124 (R u92 (zu 59 1 [63,51,27] (by decide)) 92) 124)⟩,⟨⟨Z340,(R (R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96) u103 103),Z340,Z340⟩,⟨Z1255,(zp false [3,17,30] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk109.1.2.2.1.1,(zp false [18,30,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1403,(zp false [5,17,54] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,51,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z992,(zp false [6,20] [46] 0 1 (by decide)),Z992,Z992⟩,⟨Z1592,(zp false [9,17,18] [] 0 0 (by decide)),Z1592,Z1592⟩,(R u120 (R u104 (zu 55 1 [54,53,39] (by decide)) 104) 120),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1155,(zp false [24,63] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨bk43.2.1.1.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u100 100),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1306,(zp false [3,20,51] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk109.2.1.2.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z750,(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),Z750,Z750⟩,⟨Z1494,(zp false [5,23,29] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R (R Z2654 u56 56) u60 60),(zp false [24,51,57] [] 0 0 (by decide)),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1070,(zp false [17,18] [46] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1624,(zp false [9,18,54] [] 0 0 (by decide)),Z1624,Z1624⟩,bk49.2.2.2.1.1,(R (R (zp true [31] [16,32] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1175,(zp false [30,53] [46] 0 1 (by decide)),Z1175,Z1175⟩,⟨bk107.1.2.2.1.1,(zp false [17,51,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z500,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z500,Z500⟩,⟨(R u92 Z1335 92),(zp false [3,29,54] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1518,(zp false [5,29,63] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,51,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 44 5 (by decide))⟩,⟨⟨Z1099,(zp false [17,57] [46] 0 1 (by decide)),Z1099,Z1099⟩,⟨(R Z1782 u102 102),(zp false [9,24,30] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u124 (zu 57 1 [56,59,25] (by decide)) 124),(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1104,(zp false [18,23] [46] 0 1 (by decide)),Z1104,Z1104⟩,⟨(R Z1858 u40 40),(zp false [9,29,53] [] 0 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u124 (zu 57 1 [59,61,41] (by decide)) 124)⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1185,(zp false [51,57] [46] 0 1 (by decide)),Z1185,Z1185⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z509,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z509,Z509⟩,⟨Z1340,(zp false [3,30,63] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk113.1.1.2.1.1,(zp false [20,51,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 20 5 (by decide))⟩,⟨⟨Z906,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),Z906,Z906⟩,⟨Z1527,(zp false [5,33,63] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨Z2754,(zp false [29,57,63] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(zp false [20,30] [40] 1 0 (by decide)),Z1126,Z1126⟩,⟨(R Z2017 u40 40),(zp false [17,18,53] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u72 Z285 72),(zp true [14,22,28] [] 0 0 (by decide)),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1202,(zp false [3,6,29] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,24,63] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z589 u28 28),(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1382 u28 28),(zp false [5,9,33] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,29,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z960,(zp false [5,17] [46] 0 1 (by decide)),Z960,Z960⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [6,23,29] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56),(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1144,(zp false [23,51] [46] 0 1 (by decide)),Z1144,Z1144⟩,⟨Z2197,(zp false [17,23,53] [] 0 0 (by decide)),Z2197,Z2197⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1279,(zp false [3,18,23] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R u109 Z2328 109),(zp false [18,51,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 3 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [5,18,30] [] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk113.2.1.1.2.1,(zp false [23,54,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1001,(zp false [6,30] [46] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1613,(zp false [9,17,30] [] 0 0 (by decide)),Z1613,Z1613⟩,(R u120 (R u104 (zu 55 1 [54,39,23] (by decide)) 104) 120),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1160,(zp false [29,51] [46] 0 1 (by decide)),Z1160,Z1160⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z463,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z463,Z463⟩,⟨Z1315,(zp false [3,23,51] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [20,24,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 13 5 (by decide))⟩,⟨⟨Z776,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96) u100 100),Z776,Z776⟩,⟨Z1499,(zp false [5,23,54] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk49.2.1.2.2.2.2,(zp false [29,30,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨Z1082,(zp false [17,24] [40] 1 0 (by decide)),Z1082,Z1082⟩,⟨Z1731,(zp false [9,20,53] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.2.2.2.2.1.2,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1108,(zp false [18,51] [46] 0 1 (by decide)),Z1108,Z1108⟩,⟨bk45.1.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u124 (zu 57 1 [59,41,25] (by decide)) 124)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1189,(zp false [54,63] [46] 0 1 (by decide)),Z1189,Z1189⟩,⟨bk43.2.1.2.1.1,(zp false [18,23,24] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1345 92),(zp false [3,53,63] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2522,(zp false [23,24,29] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 23 0 (by decide))⟩,⟨⟨Z927,(zp false [3,18] [46] 0 1 (by decide)),Z927,Z927⟩,⟨Z1537,(zp false [5,53,63] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨(R u120 Z2762 120),(zp false [30,53,63] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1131,(zp false [20,51] [46] 0 1 (by decide)),Z1131,Z1131⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,20,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u124 (R u92 (zu 59 1 [58,57,27] (by decide)) 92) 124)⟩,⟨⟨Z319,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z319,Z319⟩,⟨(R (R (R Z1226 u8 8) u32 32) u56 56),(zp false [3,9,23] [] 0 0 (by decide)),(R (R (R Z1226 u8 8) u32 32) u56 56),(R (R (R Z1226 u8 8) u32 32) u56 56)⟩,⟨bk109.1.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1388 92),(zp false [5,17,20] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk113.1.2.2.2.1,(zp false [23,30,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z982,(zp false [5,29] [40] 1 0 (by decide)),Z982,Z982⟩,⟨Z1585,(zp false [6,24,29] [] 0 0 (by decide)),Z1585,Z1585⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1148,(zp false [23,57] [46] 0 1 (by decide)),Z1148,Z1148⟩,⟨Z2202,(zp false [17,24,29] [] 0 0 (by decide)),Z2202,Z2202⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u72 Z391 72),(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1290,(zp false [3,18,51] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨bk45.2.1.2.2.2.2,(zp false [18,54,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 5 3 (by decide))⟩,⟨⟨(R u16 Z682 16),(R (R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1468,(zp false [5,20,29] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2626,(zp false [24,29,54] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1042,(zp false [9,18] [46] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1617,(zp false [9,17,57] [] 0 0 (by decide)),Z1617,Z1617⟩,(R u120 (R u104 (zu 55 1 [53,63,39] (by decide)) 104) 120),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1164,(zp false [29,57] [40] 1 0 (by decide)),Z1164,Z1164⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z475,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z475,Z475⟩,⟨Z1325,(zp false [3,24,29] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R Z2456 u40 40),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2456 u40 40),(R Z2456 u40 40)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u16 Z790 16),(R (R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u102 102) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1509,(zp false [5,24,51] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk113.2.2.1.1.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 42 0 (by decide))⟩,⟨⟨Z1091,(zp false [17,30] [40] 1 0 (by decide)),Z1091,Z1091⟩,⟨Z1754,(zp false [9,23,30] [] 0 0 (by decide)),Z1754,Z1754⟩,(zu 57 0 [56,41,25] (by decide)),(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96) u100 100),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1112,(zp false [18,63] [40] 1 0 (by decide)),Z1112,Z1112⟩,⟨Z1953,(zp false [9,57,63] [] 0 0 (by decide)),Z1953,Z1953⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z247,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z247,Z247⟩,⟨Z1193,(zp false [3,5,18] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [18,23,51] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96) u103 103),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1349 92),(zp false [5,6,23] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk49.1.2.1.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 23 4 (by decide))⟩,⟨⟨(R Z931 u84 84),(zp false [3,29] [40] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1541 u32 32),(zp false [6,17,29] [] 0 0 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u120 Z2773 120),(zp false [51,54,57] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1135,(zp false [20,57] [40] 1 0 (by decide)),Z1135,Z1135⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,20,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u124 (zu 59 1 [57,51,43] (by decide)) 124)⟩,⟨⟨(R u72 Z331 72),(zp true [14,28,62] [] 0 0 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u120 (R u72 Z1237 72) 120),(zp false [3,17,20] [] 0 0 (by decide)),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨bk109.2.1.1.2.2.2,(zp false [18,30,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1392 92),(zp false [5,17,33] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk113.1.2.1.2.1,(zp false [23,33,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 29 0 (by decide))⟩,⟨⟨(R Z986 u84 84),(zp false [5,63] [46] 0 1 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1589,(zp false [6,29,63] [] 0 0 (by decide)),Z1589,Z1589⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u103 103),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96) u103 103),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1152,(zp false [24,30] [46] 0 1 (by decide)),Z1152,Z1152⟩,⟨Z2206,(zp false [17,24,57] [] 0 0 (by decide)),Z2206,Z2206⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1302,(zp false [3,20,29] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk45.2.1.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z724,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨Z1489,(zp false [5,20,53] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R (R Z2650 u56 56) u60 60),(zp false [24,30,57] [] 0 0 (by decide)),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1064,(zp false [9,29] [40] 1 0 (by decide)),Z1064,Z1064⟩,⟨(R Z1621 u96 96),(zp false [9,18,30] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u120 (R u104 (zu 55 1 [51,39,23] (by decide)) 104) 120),(zb 62 3 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1168,(zp false [29,63] [46] 0 1 (by decide)),Z1168,Z1168⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,33,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨Z484,(R (R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),Z484,Z484⟩,⟨(R Z1330 u28 28),(zp false [3,29,33] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u49 Z2505 49),(zp false [20,30,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u103 103) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1515,(zp false [5,29,53] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.2.2.1.2.2.2,(zp false [29,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1096,(zp false [17,53] [40] 1 0 (by decide)),Z1096,Z1096⟩,⟨(R (R Z1779 u100 100) u102 102),(zp false [9,23,57] [] 0 0 (by decide)),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,(zl 57 0 [56,61,49,41,25] (by decide)),(R (R (zp true [14,31] [32] 0 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96) u103 103),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1121,(zp false [20,23] [46] 0 1 (by decide)),Z1121,Z1121⟩,⟨(R Z1966 u40 40),(zp false [17,18,29] [] 0 0 (by decide)),(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨(R Z269 u8 8),(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1197,(zp false [3,5,51] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk45.2.1.1.1.1,(zp false [18,23,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1358,(zp false [5,9,20] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 25 2 (by decide))⟩,⟨⟨Z936,(zp false [3,51] [46] 0 1 (by decide)),Z936,Z936⟩,⟨Z1563,(zp false [6,18,29] [] 0 0 (by decide)),Z1563,Z1563⟩,(m.sepC 54 (by decide)),(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1140,(zp false [23,29] [40] 1 0 (by decide)),Z1140,Z1140⟩,⟨Z2176,(zp false [17,23,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u124 (R u92 (zu 59 1 [63,43,27] (by decide)) 92) 124)⟩,⟨⟨Z343,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z343,Z343⟩,⟨Z1258,(zp false [3,17,51] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1412,(zp false [5,17,57] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,51,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z993,(zp false [6,23] [40] 0 0 (by decide)),Z993,Z993⟩,⟨Z1609,(zp false [9,17,20] [] 0 0 (by decide)),Z1609,Z1609⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1156,(zp false [24,63] [46] 0 1 (by decide)),Z1156,Z1156⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u102 102),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1307,(zp false [3,20,54] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(zp false [20,23,53] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,(zb 13 0 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96) u100 100) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1495,(zp false [5,23,30] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨(R u124 (R u120 Z2659 120) 124),(zp false [24,51,63] [] 0 0 (by decide)),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,(zb 38 4 (by decide))⟩,⟨⟨Z1071,(zp false [17,20] [40] 1 0 (by decide)),Z1071,Z1071⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [9,18,63] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(zl 56 0 [57,58,60,40,24] (by decide)),(zp true [11,22] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z194,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z194,Z194⟩,⟨Z1176,(zp false [30,54] [46] 0 1 (by decide)),Z1176,Z1176⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨Z501,(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z501,Z501⟩,⟨(R u92 Z1336 92),(zp false [3,29,57] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,33,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1519,(zp false [5,30,53] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨Z2731,(zp false [29,53,54] [] 0 0 (by decide)),Z2731,Z2731⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1100,(zp false [17,63] [40] 1 0 (by decide)),Z1100,Z1100⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(zu 57 1 [56,61,41] (by decide)),(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [22,35] [32] 0 1 (by decide)) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(zp false [18,24] [46] 0 1 (by decide)),Z1105,Z1105⟩,⟨(R Z1859 u40 40),(zp false [9,29,57] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u124 (zu 57 1 [59,61,25] (by decide)) 124)⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u100 100),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1186,(zp false [51,63] [46] 0 1 (by decide)),Z1186,Z1186⟩,⟨(R u107 Z2241 107),(zp false [18,20,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [22,26,28] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(zp false [3,51,57] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk113.1.2.1.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 21 3 (by decide))⟩,⟨⟨Z907,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u102 102) u112 112),Z907,Z907⟩,⟨Z1528,(zp false [5,51,53] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨(R Z2756 u56 56),(zp false [30,33,63] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),Z35,Z35⟩,⟨Z1127,(zp false [20,30] [46] 0 1 (by decide)),Z1127,Z1127⟩,⟨(R Z2018 u40 40),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1223 u32 32) u56 56),(zp false [3,6,30] [] 0 0 (by decide)),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u45 Z2312 45),(zp false [18,29,30] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u92 Z594 92),(R (R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1383 u28 28),(zp false [5,9,53] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z979,(zp false [5,20] [40] 1 0 (by decide)),Z979,Z979⟩,⟨Z1572,(zp false [6,23,30] [] 0 0 (by decide)),Z1572,Z1572⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120),(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1145,(zp false [23,53] [40] 1 0 (by decide)),Z1145,Z1145⟩,⟨Z2199,(zp false [17,23,54] [] 0 0 (by decide)),Z2199,Z2199⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u72 Z385 72),(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1281,(zp false [3,18,24] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [5,18,51] [] 0 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,57,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨Z1002,(zp false [6,54] [46] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1614,(zp false [9,17,33] [] 0 0 (by decide)),Z1614,Z1614⟩,(R u120 (zu 55 1 [53,51,63] (by decide)) 120),(zb 61 2 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z139,Z139⟩,⟨Z1161,(zp false [29,53] [40] 1 0 (by decide)),Z1161,Z1161⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,30,33] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z471,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z471,Z471⟩,⟨Z1316,(zp false [3,23,53] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [20,24,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96) u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1503,(zp false [5,23,57] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk49.2.2.1.2.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 41 3 (by decide))⟩,⟨⟨Z1083,(zp false [17,29] [40] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1742,(zp false [9,20,63] [] 0 0 (by decide)),Z1742,Z1742⟩,(zl 56 1 [57,58,60,40,24] (by decide)),(R (zp true [11,35] [32] 0 1 (by decide)) u100 100)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1109,(zp false [18,53] [46] 0 1 (by decide)),Z1109,Z1109⟩,⟨bk45.1.1.2.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1190,(zp false [57,63] [40] 1 0 (by decide)),Z1190,Z1190⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,28,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1346 92),(zp false [3,54,63] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk49.1.2.1.2.2.2,(zp false [23,24,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨Z928,(zp false [3,20] [40] 1 0 (by decide)),Z928,Z928⟩,⟨Z1538,(zp false [5,57,63] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨(R u120 Z2764 120),(zp false [30,57,63] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [31,61] [32] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1132,(zp false [20,53] [40] 1 0 (by decide)),Z1132,Z1132⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,20,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u124 (R u92 (zu 59 1 [58,63,27] (by decide)) 92) 124)⟩,⟨⟨Z320,(zp true [14,26,28] [] 0 0 (by decide)),Z320,Z320⟩,⟨(R (R (R Z1227 u8 8) u32 32) u56 56),(zp false [3,9,33] [] 0 0 (by decide)),(R (R (R Z1227 u8 8) u32 32) u56 56),(R (R (R Z1227 u8 8) u32 32) u56 56)⟩,⟨bk109.2.1.1.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u124 (R u120 (zu 63 1 [62,59,55] (by decide)) 120) 124)⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1389 92),(zp false [5,17,23] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,30,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 28 2 (by decide))⟩,⟨⟨(R Z983 u84 84),(zp false [5,29] [46] 0 1 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1586,(zp false [6,29,51] [] 0 0 (by decide)),Z1586,Z1586⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120),(zb 56 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1149,(zp false [23,63] [46] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z2203,(zp false [17,24,30] [] 0 0 (by decide)),Z2203,Z2203⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1292,(zp false [3,18,53] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk45.2.1.2.2.1,(zp false [18,54,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R u16 Z683 16),(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1471,(zp false [5,20,30] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2628,(zp false [24,29,57] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 37 1 (by decide))⟩,⟨⟨Z1044,(zp false [9,20] [40] 1 0 (by decide)),Z1044,Z1044⟩,⟨Z1618,(zp false [9,17,63] [] 0 0 (by decide)),Z1618,Z1618⟩,(R u120 (R u104 (zu 55 1 [53,39,23] (by decide)) 104) 120),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1165,(zp false [29,57] [46] 0 1 (by decide)),Z1165,Z1165⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,30,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z478,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z478,Z478⟩,⟨Z1326,(zp false [3,24,51] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z830,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z830,Z830⟩,⟨Z1510,(zp false [5,24,63] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.2.2.1.1.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 42 1 (by decide))⟩,⟨⟨Z1093,(zp false [17,30] [46] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1755,(zp false [9,23,33] [] 0 0 (by decide)),Z1755,Z1755⟩,(zu 57 0 [61,49,25] (by decide)),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96) u100 100),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1113,(zp false [18,63] [46] 0 1 (by decide)),Z1113,Z1113⟩,⟨Z1962,(zp false [17,18,20] [] 0 0 (by decide)),Z1962,Z1962⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z256,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z256,Z256⟩,⟨Z1194,(zp false [3,5,20] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk107.2.1.2.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1350,(zp false [5,6,29] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk49.1.2.2.2.1,(zp false [23,24,63] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨(R Z932 u84 84),(zp false [3,29] [46] 0 1 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1550,(zp false [6,17,54] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨(R u120 Z2775 120),(zp false [51,54,63] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [35,41] [32] 0 1 (by decide)) u100 100),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1136,(zp false [20,63] [40] 1 0 (by decide)),Z1136,Z1136⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u124 (R u92 (zu 59 1 [57,51,27] (by decide)) 92) 124)⟩,⟨⟨(R u72 Z332 72),(R (R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u120 (R u72 Z1243 72) 120),(zp false [3,17,23] [] 0 0 (by decide)),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨bk109.2.1.1.1.2,(zp false [18,30,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(zp true [25,41,61] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u92 Z1394 92),(zp false [5,17,51] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2575,(zp false [23,51,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 29 2 (by decide))⟩,⟨⟨Z988,(zp false [6,18] [46] 0 1 (by decide)),Z988,Z988⟩,⟨Z1590,(zp false [6,30,51] [] 0 0 (by decide)),Z1590,Z1590⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120),(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1153,(zp false [24,51] [40] 1 0 (by decide)),Z1153,Z1153⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [19,28,35] [] 0 0 (by decide)) u84 84) u100 100),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1304,(zp false [3,20,30] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk45.2.1.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u16 Z726 16),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1490,(zp false [5,20,57] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R Z2651 u56 56),(zp false [24,30,63] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 38 1 (by decide))⟩,⟨⟨Z1065,(zp false [9,30] [46] 0 1 (by decide)),Z1065,Z1065⟩,⟨(R Z1622 u96 96),(zp false [9,18,33] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,(R u120 (R u104 (zu 55 1 [63,39,23] (by decide)) 104) 120),(zb 62 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1173,(zp false [30,33] [46] 0 1 (by decide)),Z1173,Z1173⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z489,(R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z489,Z489⟩,⟨(R Z1333 u28 28),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk113.1.1.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96) u103 103),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1516,(zp false [5,29,54] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨Z1097,(zp false [17,53] [46] 0 1 (by decide)),Z1097,Z1097⟩,⟨(R (R Z1780 u100 100) u102 102),(zp false [9,23,63] [] 0 0 (by decide)),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,(R u124 (zu 57 1 [56,59,61] (by decide)) 124),(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96) u103 103),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1122,(zp false [20,24] [40] 1 0 (by decide)),Z1122,Z1122⟩,⟨(R Z1967 u40 40),(zp false [17,18,30] [] 0 0 (by decide)),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨(R Z270 u8 8),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1198,(zp false [3,5,53] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk45.1.2.2.1.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(zp false [5,9,23] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z941,(zp false [3,57] [46] 0 1 (by decide)),Z941,Z941⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [6,18,53] [] 0 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(zu 54 0 [52,62,38] (by decide)),(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1141,(zp false [23,29] [46] 0 1 (by decide)),Z1141,Z1141⟩,⟨Z2177,(zp false [17,23,30] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u124 (R u92 (zu 59 1 [51,43,27] (by decide)) 92) 124)⟩,⟨⟨(R Z352 u103 103),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1267,(zp false [3,17,53] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk109.1.2.1.2.1,(zp false [18,33,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96) u100 100),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1442 92),(zp false [5,17,63] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk113.2.1.2.1.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨Z995,(zp false [6,23] [46] 0 1 (by decide)),Z995,Z995⟩,⟨Z1610,(zp false [9,17,23] [] 0 0 (by decide)),Z1610,Z1610⟩,(R u120 (R u104 (zu 55 1 [54,51,39] (by decide)) 104) 120),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1157,(zp false [29,30] [46] 0 1 (by decide)),Z1157,Z1157⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u103 103),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1312,(zp false [3,23,24] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,23,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96) u100 100) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1496,(zp false [5,23,33] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨(R u124 (R u120 Z2665 120) 124),(zp false [24,53,63] [] 0 0 (by decide)),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,(zb 38 5 (by decide))⟩,⟨⟨Z1072,(zp false [17,20] [46] 0 1 (by decide)),Z1072,Z1072⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [9,20,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.2.2.2.1.2.2,(R (R (zp true [11,31] [16] 0 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1178,(zp false [30,57] [46] 0 1 (by decide)),Z1178,Z1178⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,54,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1337 92),(zp false [3,29,63] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1524,(zp false [5,30,63] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨Z2734,(zp false [29,53,57] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 47 0 (by decide))⟩,⟨⟨Z1101,(zp false [17,63] [46] 0 1 (by decide)),Z1101,Z1101⟩,⟨bk107.1.2.1.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(zu 57 1 [56,61,25] (by decide)),(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
