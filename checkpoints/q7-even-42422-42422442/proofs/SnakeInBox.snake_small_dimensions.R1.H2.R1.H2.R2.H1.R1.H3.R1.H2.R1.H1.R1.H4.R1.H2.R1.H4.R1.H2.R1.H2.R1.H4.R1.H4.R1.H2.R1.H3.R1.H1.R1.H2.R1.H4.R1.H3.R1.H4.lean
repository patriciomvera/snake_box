import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s13066 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 130855776862350) (lf 3514795) (lf 109955995090990)) (node (lf 14295408773) (lf 1126020867216195738) (lf 123158389325870) (lf 101165807951928)) (node (lf 57727112241161) (lf 16846266603) (lf 83571205586968) (lf 57727112241161)) (node (lf 1116994424628641944) (lf 1711436585663037532) (lf 918826691282436136) (lf 1116994424628641944))) (node (node (lf 13221601413) (lf 1745107) (lf 3187075) (lf 123153624596526)) (node (lf 10330573028832560988168) (lf 1843297) (lf 131954482479162) (lf 855780696961564720)) (node (lf 7583703081) (lf 62129856913457) (lf 7527172385566955733016) (lf 7583703081)) (node (lf 1441187619047669808) (lf 3547567) (lf 116560447045686) (lf 1441187619047669808))) (node (node (lf 92919001325701) (lf 1777815) (lf 918841536568459288) (lf 8855446061760190873654)) (node (lf 1810593) (lf 7047258181) (lf 1117005970372755534) (lf 1153049060304551992)) (node (lf 2007189) (lf 1117027414004498644) (lf 10603675678) (lf 2007189)) (node (lf 7822338331541218279556) (lf 3359023) (lf 14227767360) (lf 7822338331541218279556))) (node (node (lf 43433863667727) (lf 14564368537) (lf 1080971123556745246) (lf 1008919572671742010)) (node (lf 303139) (lf 66527500509225) (lf 10201022488) (lf 303139)) (node (lf 66524279136281) (lf 13872496542763149099064) (lf 11274813480) (lf 66524279136281)) (node (lf 13893214411) (lf 3547567) (lf 13825441870) (lf 13893214411)))) (node (node (node (lf 1597573) (lf 6510207049) (lf 3260777) (lf 131948912001070)) (node (lf 2080563219) (lf 6241820749) (lf 900827140072210486) (lf 1152999579059339272)) (node (lf 10994736874783047434250) (lf 13429734148749317144652) (lf 8855256894083166552088) (lf 10994736874783047434250)) (node (lf 35738356244535) (lf 140754267586798) (lf 475182) (lf 35738356244535))) (node (node (lf 2617368583) (lf 102762974726248130400632900) (lf 3416479) (lf 1008906378532044854)) (node (lf 7969822190145161576584) (lf 123709823844512) (lf 116561319460928) (lf 1071957877122252856)) (node (lf 1966257) (lf 7852679219) (lf 900803496679899160) (lf 1966257)) (node (lf 175926222979120) (lf 3424537) (lf 12214829110) (lf 175926222979120))) (node (node (lf 900812293645844612) (lf 6510288981) (lf 1116999920173121560) (lf 109955995140154)) (node (lf 10551960982613777399830) (lf 15906676933) (lf 1117009268907638868) (lf 10551960982613777399830)) (node (lf 93696104730989123407757334) (lf 16712130743) (lf 116558836432926) (lf 93696104730989123407757334)) (node (lf 13490512007) (lf 3309875) (lf 1015872) (lf 13490512007))) (node (node (lf 3422724115) (lf 16711885001) (lf 13087719478) (lf 123153624596538)) (node (lf 1351843) (lf 136905372803301) (lf 116558433779736) (lf 1351843)) (node (lf 66524279021593) (lf 9187586568371679461560) (lf 116559507521576) (lf 66524279021593)) (node (lf 1679437) (lf 3391829) (lf 14228095060) (lf 1679437)))) (node (node (node (lf 1597579) (lf 925775) (lf 3277173) (lf 1008916274136809518)) (node (lf 10671546515) (lf 15101305037) (lf 1008913531129298998) (lf 1153018270757289992)) (node (lf 61026184060943) (lf 131957302001868) (lf 927825091356999704) (lf 61026184060943)) (node (lf 35738356211743) (lf 137455464202430) (lf 14227767342) (lf 35738356211743))) (node (node (lf 11208351879) (lf 9003002018649834406036) (lf 3383707) (lf 1080963973643763766)) (node (lf 3959676955) (lf 106994141370981130044981282) (lf 954873085252239432) (lf 7010591500505180471332)) (node (lf 12282388627) (lf 68727597867109) (lf 7822347312344609701912) (lf 12282388627)) (node (lf 1630403) (lf 3408159) (lf 14227767354) (lf 1630403))) (node (node (lf 2885804043) (lf 8120967257) (lf 819744752982736926) (lf 918844280247222330)) (node (lf 720663361889681550) (lf 7047274535) (lf 123158389555296) (lf 720663361889681550)) (node (lf 9076653869361651826838) (lf 2023607) (lf 10604216350) (lf 9076653869361651826838)) (node (lf 7047028745) (lf 3178809) (lf 123158724870216) (lf 7047028745))) (node (node (lf 1220755) (lf 1007709) (lf 15033720928) (lf 1080977167783411776)) (node (lf 10773348921001831055364) (lf 136905372803241) (lf 10201563160) (lf 10773348921001831055364)) (node (lf 16711622839) (lf 8389615675) (lf 11275305000) (lf 16711622839)) (node (lf 990904631520952460) (lf 3539287) (lf 136355548954736) (lf 990904631520952460)))) (node (node (node (lf 4630683653) (lf 794697) (lf 3424633) (lf 1008919572671741998)) (node (lf 12282159239) (lf 1810637) (lf 107214598537270) (lf 855771899660582926)) (node (lf 4362477615) (lf 16175194319) (lf 83571205685272) (lf 4362477615)) (node (lf 34638307647519) (lf 141303956250849) (lf 1015854) (lf 34638307647519))) (node (node (lf 4899151881) (lf 974871) (lf 878301993096364056) (lf 927841587118587958)) (node (lf 1319067) (lf 1925315) (lf 1080976073842098252) (lf 8560145035292481929272)) (node (lf 1466517) (lf 16443662549) (lf 1080947481775046680) (lf 1466517)) (node (lf 97926681079912863791333380) (lf 3326245) (lf 1015866) (lf 97926681079912863791333380))) (node (node (lf 1171471) (lf 8120901657) (lf 918841536971112478) (lf 109959484866618)) (node (lf 10805829785) (lf 15503777959) (lf 92369177608216) (lf 10805829785)) (node (lf 35737953558553) (lf 13872496543863466164280) (lf 9150512888952648220702) (lf 35737953558553)) (node (lf 8560262138234951729288) (lf 3408193) (lf 131955086458956) (lf 8560262138234951729288))) (node (node (lf 10268876933) (lf 1810635) (lf 1597564) (lf 954875279510765644)) (node (lf 127005875314855) (lf 9150666052578913616040) (lf 927825091356901400) (lf 127005875314855)) (node (lf 12416524441) (lf 1711436586065756268) (lf 819747499480105000) (lf 12416524441)) (node (lf 1062970472097415308) (lf 3375457) (lf 100059853537326) (lf 1062970472097415308))))) (node (node (node (node (lf 1106053) (lf 1071970524325265550) (lf 3539297) (lf 112155286781998)) (node (lf 1237015) (lf 6510321749) (lf 13087244334) (lf 17181179987)) (node (lf 8560118005452542083208) (lf 15906726091) (lf 819738698957897752) (lf 8560118005452542083208)) (node (lf 11585104751532957909018) (lf 17249034479) (lf 8265096200508301541416) (lf 11585104751532957909018))) (node (node (lf 13221666949) (lf 1728707) (lf 3219847) (lf 131949717749806)) (node (lf 6789122479188201341064) (lf 1585320401457348696) (lf 109964249595968) (lf 1071953479075741744)) (node (lf 7583834161) (lf 7584194609) (lf 7600959361861928157208) (lf 7583834161)) (node (lf 175926223028280) (lf 3277077) (lf 123157516910646) (lf 175926223028280))) (node (node (lf 110512261243017) (lf 1728711) (lf 927848735823216664) (lf 1008906380411404342)) (node (lf 990879889287708812) (lf 7315693637) (lf 113262784905294) (lf 990879889287708812)) (node (lf 1499191) (lf 2023543) (lf 10603724830) (lf 1499191)) (node (lf 8412634141899923931268) (lf 3162419) (lf 15033172032) (lf 8412634141899923931268))) (node (node (lf 86871016292486) (lf 15101272265) (lf 1116999920575774750) (lf 1117005965339246650)) (node (lf 319523) (lf 108807456308923179341512744) (lf 10201071640) (lf 319523)) (node (lf 35737953443865) (lf 9445854497302812360920) (lf 109962437656616) (lf 35737953443865)) (node (lf 15772262603) (lf 3195205) (lf 123159530176596) (lf 15772262603)))) (node (node (node (lf 1138823) (lf 7583948873) (lf 3178861) (lf 8321974318)) (node (lf 3691241495) (lf 8389369941) (lf 918841538581725238) (lf 882793497022201864)) (node (lf 11476942986) (lf 1080994218402152652) (lf 819738703387082776) (lf 11476942986)) (node (lf 35738356244527) (lf 140754267586750) (lf 13422362670) (lf 35738356244527))) (node (node (lf 4764852231) (lf 102762974726248130400632852) (lf 3441021) (lf 1080963973643714614)) (node (lf 7969822190145161560200) (lf 1153045214430691488) (lf 123158389325888) (lf 140749837697080)) (node (lf 16107577512) (lf 9224480056519836713138) (lf 7822338305145354944536) (lf 16107577512)) (node (lf 565315) (lf 3490073) (lf 13422362682) (lf 565315))) (node (node (lf 900812294652502150) (lf 8120901717) (lf 10940039198) (lf 112155286831162)) (node (lf 10551960982613777399822) (lf 16443547845) (lf 116561319788628) (lf 10551960982613777399822)) (node (lf 105015777091735) (lf 2023667) (lf 123155906297886) (lf 105015777091735)) (node (lf 57729259987013) (lf 3359031) (lf 112163608428616) (lf 57729259987013))) (node (node (lf 7748434236364146507923) (lf 14564270233) (lf 1335354) (lf 1080973869248479296)) (node (lf 1368227) (lf 132506789388457) (lf 123155503644696) (lf 1368227)) (node (lf 11511308765289750265880) (lf 9445854497302006923448) (lf 123156577386536) (lf 11511308765289750265880)) (node (lf 59928551710789) (lf 3424597) (lf 131956428636256) (lf 59928551710789)))) (node (node (node (lf 1597587) (lf 630857) (lf 3252619) (lf 109959484866606)) (node (lf 12282159251) (lf 1843421) (lf 1080963977066709046) (lf 1153022668803866632)) (node (lf 91277957943850287122137102) (lf 62129856700463) (lf 954846689523875864) (lf 91277957943850287122137102)) (node (lf 35738356146207) (lf 17249018097) (lf 15033172014) (lf 35738356146207))) (node (node (lf 13356032135) (lf 974937) (lf 878288798956634136) (lf 100063880151094)) (node (lf 1302683) (lf 1892581) (lf 1008916280780783688) (lf 7010591503803715354666)) (node (lf 16308953267) (lf 68727597867093) (lf 8855364980474223640600) (lf 16308953267)) (node (lf 1663171) (lf 3440927) (lf 15033172026) (lf 1663171))) (node (node (lf 9597722763) (lf 6510288921) (lf 878301993499017246) (lf 927851479636181050)) (node (lf 855771900802187414) (lf 6912794663) (lf 131954482577520) (lf 855771900802187414)) (node (lf 9076653868811560468630) (lf 16577781943) (lf 8855256897381701435422) (lf 9076653868811560468630)) (node (lf 110514274869385) (lf 3359035) (lf 131954818023496) (lf 110514274869385))) (node (node (lf 14295408787) (lf 761883) (lf 15033172035) (lf 116556554731584)) (node (lf 1368103) (lf 132506789159081) (lf 83566776401944) (lf 1368103)) (node (lf 101717107875993) (lf 8255266875) (lf 1008898681950552104) (lf 101717107875993)) (node (lf 1062962225558880396) (lf 3359067) (lf 16107143280) (lf 1062962225558880396)))) (node (node (node (lf 9463472261) (lf 925769) (lf 3449251) (lf 113258019799086)) (node (lf 6715326495144419672198) (lf 794719) (lf 109964249595962) (lf 1153029266276384782)) (node (lf 62126769446959) (lf 16040943823) (lf 900803493190172696) (lf 62126769446959)) (node (lf 12819292319) (lf 141303889133792) (lf 12214288438) (lf 12819292319))) (node (node (lf 40134926082057) (lf 103367511432038938879508502) (lf 89620398686232) (lf 8265096208204882935862)) (node (lf 10805747853) (lf 1990851) (lf 1117004870861127756) (lf 9002866893062316474424)) (node (lf 2007219) (lf 16712114405) (lf 92369580261406) (lf 2007219)) (node (lf 117111747322053) (lf 3211559) (lf 13422362688) (lf 117111747322053))) (node (node (lf 3154370575) (lf 15101272277) (lf 927848736225869854) (lf 954875276826345530)) (node (lf 15100813471) (lf 9076870068535266164902) (lf 756688308603781144) (lf 15100813471)) (node (lf 66524816023607) (lf 13872496543863466033208) (lf 11274666024) (lf 66524816023607)) (node (lf 1663051) (lf 3440961) (lf 136353133035596) (lf 1663051))) (node (node (lf 14295441557) (lf 2056413) (lf 13086752814) (lf 8265096221399022469198)) (node (lf 1035920284480454790) (lf 7315742795) (lf 954846689523777560) (lf 1035920284480454790)) (node (lf 16711622825) (lf 1711436586065756252) (lf 918826688061063208) (lf 16711622825)) (node (lf 130855776895174) (lf 3408225) (lf 1008906378532012078) (lf 130855776895174))))) (node (node (node (node (lf 1138821) (lf 5302231113) (lf 3342691) (lf 113254932627502)) (node (lf 2080579607) (lf 6510321741) (lf 100066497347638) (lf 17181179999)) (node (lf 8560118009301034107016) (lf 1941613) (lf 7527091320773662916632) (lf 8560118009301034107016)) (node (lf 11585104751532957843482) (lf 17248936127) (lf 954855488301465640) (lf 11585104751532957843482))) (node (node (lf 13221798021) (lf 1990867) (lf 3375485) (lf 100059853570102)) (node (lf 7969822190145161576596) (lf 141302345441441) (lf 112163272884288) (lf 140749300826160)) (node (lf 1450152) (lf 7584161841) (lf 7822320290746845429784) (lf 1450152)) (node (lf 175926223028272) (lf 3375385) (lf 131953610063926) (lf 175926223028272))) (node (node (lf 756688309476966532) (lf 1108004269683425430) (lf 1008913529116033048) (lf 9150666024534118629430)) (node (lf 1302559) (lf 7852564517) (lf 1008922877850550356) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 8121147447) (lf 109961766567966) (lf 93696104730989123407855638)) (node (lf 8412670170696942895236) (lf 3195187) (lf 16107044928) (lf 8412670170696942895236))) (node (node (lf 927828394254614662) (lf 16711950553) (lf 107212987924510) (lf 1008922871206674490)) (node (lf 352291) (lf 136905372803303) (lf 109961363914776) (lf 352291)) (node (lf 66524816023593) (lf 9445854497302812360888) (lf 112161460944936) (lf 66524816023593)) (node (lf 13758980235) (lf 3293515) (lf 131955623329876) (lf 13758980235)))) (node (node (node (lf 1335431) (lf 647241) (lf 3285391) (lf 112155286831150)) (node (lf 10671562903) (lf 8389369933) (lf 927848737836482614) (lf 140748226887688)) (node (lf 26941189349391) (lf 131957302051044) (lf 900803493190123544) (lf 26941189349391)) (node (lf 35738356244511) (lf 140754267521214) (lf 13690830894) (lf 35738356244511))) (node (node (lf 9597689991) (lf 9003002018649834406084) (lf 3506557) (lf 100063880101942)) (node (lf 2080595987) (lf 140752589652128) (lf 131954482479168) (lf 140750643003460)) (node (lf 11289920813158002606098) (lf 2007157) (lf 8855355973274968883224) (lf 11289920813158002606098)) (node (lf 614467) (lf 3522841) (lf 13690830906) (lf 614467))) (node (node (lf 900812294652502148) (lf 5973385241) (lf 13087522846) (lf 116553870213178)) (node (lf 10551960982613777367054) (lf 7449944167) (lf 1080987068958376032) (lf 10551960982613777367054)) (node (lf 9076653869361651925142) (lf 16577880247) (lf 131951999451166) (lf 9076653869361651925142)) (node (lf 7047028807) (lf 3424567) (lf 113263120072776) (lf 7047028807))) (node (node (lf 1220629) (lf 16711884953) (lf 1597498) (lf 109959484866624)) (node (lf 1400995) (lf 136904835899561) (lf 131951596797976) (lf 1400995)) (node (lf 12416639145) (lf 9445854496202495295672) (lf 131952670539816) (lf 12416639145)) (node (lf 59928551661581) (lf 3359063) (lf 136354475212896) (lf 59928551661581)))) (node (node (node (lf 7158066364012550996100) (lf 794701) (lf 3375481) (lf 1008918473160097838)) (node (lf 10671546503) (lf 14832804045) (lf 1080971125167358006) (lf 1152999579327774732)) (node (lf 1450033) (lf 16175194347) (lf 1008889885857628184) (lf 1450033)) (node (lf 34638576148511) (lf 17249018081) (lf 16107044910) (lf 34638576148511))) (node (node (lf 1122313) (lf 729111) (lf 10939990040) (lf 900819989354315830)) (node (lf 1269907) (lf 1925349) (lf 1117002671837872200) (lf 7010591507102250238000)) (node (lf 1515699) (lf 13724936101522781798484) (lf 8855392002071987912728) (lf 1515699)) (node (lf 1613893) (lf 3490079) (lf 16107044922) (lf 1613893))) (node (node (lf 11476787339) (lf 8120901705) (lf 107212987432990) (lf 954873077803057210)) (node (lf 855771900802187406) (lf 16040911015) (lf 136352529088632) (lf 855771900802187406)) (node (lf 1515577) (lf 2039929) (lf 927828389891883038) (lf 1515577)) (node (lf 1044953874296258756) (lf 3391803) (lf 136352864600136) (lf 1044953874296258756))) (node (node (lf 1253525) (lf 1007643) (lf 15033983072) (lf 131949717749824)) (node (lf 30239724216359) (lf 136904835670185) (lf 900803493190025240) (lf 30239724216359)) (node (lf 136901614297257) (lf 2056435) (lf 92367298609192) (lf 136901614297257)) (node (lf 1062970472097464460) (lf 3391835) (lf 16644014200) (lf 1062970472097464460)))) (node (node (node (lf 10000343173) (lf 925793) (lf 3506553) (lf 116556554731566)) (node (lf 1253401) (lf 778319) (lf 113262784528442) (lf 7010591491709087449108)) (node (lf 4362477609) (lf 16040911055) (lf 927825091357048856) (lf 4362477609)) (node (lf 12819284126) (lf 3260675) (lf 12214337590) (lf 12819284126))) (node (node (lf 92919001325703) (lf 1777863) (lf 107212584779800) (lf 8855392018564662329398)) (node (lf 1319061) (lf 8929278100447367282850) (lf 954876383787122766) (lf 1153025970560024632)) (node (lf 1515669) (lf 16712114389) (lf 10603577374) (lf 1515669)) (node (lf 117111478853765) (lf 3162411) (lf 13690830912) (lf 117111478853765))) (node (node (lf 5301854223) (lf 14564368585) (lf 954870333990141982) (lf 1008918473160097850)) (node (lf 15100813465) (lf 66528037642313) (lf 10200924184) (lf 15100813465)) (node (lf 31339772715033) (lf 113643491687329514818043960) (lf 100066832859176) (lf 31339772715033)) (node (lf 5302231115) (lf 3506497) (lf 13691224140) (lf 5302231115))) (node (node (lf 14295408773) (lf 2056395) (lf 113262784528430) (lf 954876379022393422)) (node (lf 1384489) (lf 7315742763) (lf 1008889885857529880) (lf 1384489)) (node (lf 16711622809) (lf 1711436586065690716) (lf 1008898681950650408) (lf 16711622809)) (node (lf 113813011087502) (lf 3440993) (lf 1080963973643681838) (lf 113813011087502))))) (node (node (node (node (lf 1335429) (lf 647245) (lf 3211625) (lf 123151745237038)) (node (lf 3691192343) (lf 8389402717) (lf 107214597996598) (lf 140751649767472)) (node (lf 58827831894059) (lf 68727060930637) (lf 8264961083723387158552) (lf 58827831894059)) (node (lf 1564735) (lf 16846282943) (lf 12214255662) (lf 1564735))) (node (node (lf 2617319431) (lf 1728659) (lf 3391869) (lf 918834384642457654)) (node (lf 7969822186296669536392) (lf 140752589652184) (lf 113262784528448) (lf 855785095008075832)) (node (lf 16107577512) (lf 9445818464107210014896) (lf 8855337958876459368472) (lf 16107577512)) (node (lf 1441187619047669808) (lf 3408153) (lf 136351656640566) (lf 1441187619047669808))) (node (node (lf 900803497552822404) (lf 1777753) (lf 1080971123154092056) (lf 1080963974449463350)) (node (lf 10551960965571011592206) (lf 16443613413) (lf 1080980471888609364) (lf 10551960965571011592206)) (node (lf 93696104703966975552176150) (lf 2040055) (lf 112160789856286) (lf 93696104703966975552176150)) (node (lf 13893181639) (lf 3227955) (lf 16643981376) (lf 13893181639))) (node (node (lf 113259295359110) (lf 15101272217) (lf 1008913530189774888) (lf 116556554731578)) (node (lf 417827) (lf 132506789404841) (lf 112160387203096) (lf 417827)) (node (lf 66524816023577) (lf 9445854497302812229816) (lf 113260972589096) (lf 66524816023577)) (node (lf 13893197963) (lf 3375445) (lf 136353669906516) (lf 13893197963)))) (node (node (node (lf 1597575) (lf 794703) (lf 3195253) (lf 131948912050222)) (node (lf 12282175639) (lf 15101305045) (lf 954870335600754742) (lf 8560081958509419560968)) (node (lf 26941189316623) (lf 131957302051020) (lf 918817891968040984) (lf 26941189316623)) (node (lf 35738356211759) (lf 140753999085758) (lf 13825065006) (lf 35738356211759))) (node (node (lf 13355786375) (lf 8117540287063797563540) (lf 3539325) (lf 900819985864589366)) (node (lf 2080595979) (lf 140752589619360) (lf 13087244352) (lf 1099008062188847212)) (node (lf 11289920815357025861650) (lf 68727597867123) (lf 918817895189413912) (lf 11289920815357025861650)) (node (lf 1614019) (lf 3359007) (lf 13825065018) (lf 1614019))) (node (node (lf 2885787659) (lf 6510288969) (lf 107212987285534) (lf 8322023482)) (node (lf 105014166282391) (lf 7047274567) (lf 1117015865977405536) (lf 105014166282391)) (node (lf 9076626847213796245654) (lf 2023655) (lf 136350046027806) (lf 9076626847213796245654)) (node (lf 57729259970569) (lf 3506487) (lf 116561655005256) (lf 57729259970569))) (node (node (lf 1243006692703223812) (lf 761939) (lf 15033172003) (lf 112158508154944)) (node (lf 1466531) (lf 136905372803273) (lf 136349643374616) (lf 1466531)) (node (lf 12416639129) (lf 2056315) (lf 136350717116456) (lf 12416639129)) (node (lf 1062970472097464516) (lf 3424599) (lf 15033401440) (lf 1062970472097464516)))) (node (node (node (lf 2483200005) (lf 925773) (lf 3408249) (lf 112158508154926)) (node (lf 12282224791) (lf 1810645) (lf 1116999922186387510) (lf 828750301896310798)) (node (lf 35737416622121) (lf 16175194343) (lf 1080947480969297944) (lf 35737416622121)) (node (lf 34638576082975) (lf 17248952545) (lf 16643981358) (lf 34638576082975))) (node (node (lf 2751668233) (lf 679959) (lf 13087473688) (lf 918834387863830582)) (node (lf 1269899) (lf 1876163) (lf 109964250021960) (lf 1153025970023153712)) (node (lf 1466533) (lf 16712114419) (lf 954846692208443416) (lf 1466533)) (node (lf 46734412161093) (lf 3522847) (lf 16643981370) (lf 46734412161093))) (node (node (lf 13758472331) (lf 5973286937) (lf 900827138461597726) (lf 1008916274136809530)) (node (lf 855771350710796430) (lf 16577781927) (lf 86871619387416) (lf 855771350710796430)) (node (lf 35737953558569) (lf 13872496543863466164312) (lf 7822347315643144585246) (lf 35737953558569)) (node (lf 972888033719779464) (lf 3375425) (lf 13422788680) (lf 972888033719779464))) (node (node (lf 14295441557) (lf 104576584825608356753915930) (lf 1335420) (lf 954873080487510088)) (node (lf 88859811084653856798556166) (lf 9150666052579047833768) (lf 918817891967942680) (lf 88859811084653856798556166)) (node (lf 136901614297241) (lf 2056427) (lf 8264961092519480180776) (lf 136901614297241)) (node (lf 8707854107422429315212) (lf 3318163) (lf 100059450884142) (lf 8707854107422429315212)))) (node (node (node (lf 13221568645) (lf 696403) (lf 3539321) (lf 1080987063388209198)) (node (lf 10330573028832560988180) (lf 778271) (lf 123158389325882) (lf 828759099197292592)) (node (lf 62126769446953) (lf 1974385) (lf 1080947480969347096) (lf 62126769446953)) (node (lf 1441187619047669808) (lf 3350935) (lf 109963377180726) (lf 1441187619047669808))) (node (node (lf 110512261111943) (lf 2023641) (lf 900827138058944536) (lf 954863184882860086)) (node (lf 1319053) (lf 7852597349) (lf 1008919579315667022) (lf 1153029269094957112)) (node (lf 2007225) (lf 16443547861) (lf 100066161770526) (lf 2007225)) (node (lf 117111747289221) (lf 3244331) (lf 13825065024) (lf 117111747289221))) (node (node (lf 25840603750411) (lf 16711885013) (lf 1008913529518686238) (lf 112158508154938)) (node (lf 123156108132504) (lf 66528037642281) (lf 100065759117336) (lf 123156108132504)) (node (lf 66524279136297) (lf 13872496543862660726840) (lf 11274764328) (lf 66524279136297)) (node (lf 99740291179273090748661770) (lf 3522881) (lf 136353267253326) (lf 99740291179273090748661770))) (node (node (lf 1745045) (lf 2056347) (lf 116561319460910) (lf 1080980467123880020)) (node (lf 57727649128487) (lf 16040960235) (lf 1080947480969199640) (lf 57727649128487)) (node (lf 136901614182553) (lf 14020088513050675347548) (lf 92367298707496) (lf 136901614182553)) (node (lf 130855776895118) (lf 3490145) (lf 100063880069166) (lf 130855776895118))))))
set_option maxRecDepth 524288 in
private def p13066 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd6a039c08100e50306026856f0ad6094414d81810ac2030405e8571050e0a8c1fd83ff0852100421383dd0abe1bcc19683330ad20884118826109b2059c373455b84420a5c2ad472b813e0efc1ad47298852105a393c077011e029613080a48db7087c199822a830301342b785610db614ec0c0872589b2059c042855f031a1c7e20586e083031c7c38281808e47025c0cd86c28e0b099c382471f8ac201342b7856b053609442b8828705460fe421883af0e3e136436d853b010a1b842af471f809a15bc128829b0ae20a1c15183fb0852109c2af87230de6098438f472383021c16047816f0e091b6e0c080970db61b0a37ec0c9080b10140d346e78dfa068a36dc19b03011a061f484168abb0a6c12882870db50ef611083bc87ab10a41ea43cb88620f2a1f6c43107da08ea1f0c34b069e0af20c0c55d009a15bc2b0815b03020f8406d853b0abe15b60c8840b0d6d0f862ae804d0ade15840ad856b053609441f0431184420c422b1c2210ab701dc1308230881f098c15341818aba01342b7856102b6103c0c086ab0e461574026856f0ac2056c207868086430c841af440f809a1c942b5826705260aac2ae85610dce14ec2b883970ada158c2b7815b068a103c1ad824b0ad2088403b8231027e156a207c191009a15bc0ad841908360f6c20747258aba1584373853b0322022c14f804d0ade056c128870b03451c7e19985688dcf1574026856f0ac2056c38f81810d561b9c391c3970ab51b9e2ae804d0ade15840ad871f0d03060434084d904b215ac1f0c571050e0a8c2af83ff03121b9a1efc3e107bd1c7e38f87218526099c154471f809a15bc2b582510536023436181870aba15840ad8571050e1ba4151471d8232069a2b1c04d0ade0cb419985628e3700e4050471980721a4a38bc319038e1c560f081fa8ac715a411085628e0b01d4052469f87ae0f742188401075e0ffc38280c88ab7156c2b0856d024e046c34f471386fe021420180c9076f0f841db43cd88360f32388c41b07511c3e14986fe80e701cc00a470d88160322373c6e703451c2e1eb83dd086210041d783ff019209cc151404d809a1582384c1e10e070c640fd41eb810e06540f546ed8dda0eba0f5c253053602c40f580c88e030ddc1ba82bc8dff0884118422d837608b235bc08b0dc10c8e14383d7084a0694191837c8d230f741da80ca8d0f0884116456788020ffa2b1c077046107ae055809e824b0214370404d8e020132067c0b301ad013609280cf068e1bfc29d870303d61a942b1836305de036402640cf868e1bfc29d870303d615b409586a50d0e158c1b380cf048a159c0be804c819f033c04b86b70aba06242af4567838e08442b3456384da09a4026c4d90ac600e4348804b8096000c02646ff8dfe1364042855f031a1b841d7843107ae1c0c0d2442185d21082383c3af08620f5c0d246ff868e1c242b68707072a1bfa383c26d03d61c1a384c26d068e07ac1c9870782fa0d9a382c23505451c0e08c855a8e030e4c1ca856d0dff08742b546fd8316156a37dc3950df3099414982a68def0cdc19d82bc881f103c0d346f58236069a379c37106f51bc618a831705791bbe13680a48ddb10c41fc46eb8d8a1ba60d183ff0dcf10041ee46e584d20bbc1b546e387f21b120f5c1eb067a15a21bfc253054507ae0f5832d06fe15ac36fc2930acb09941ca82aa881f046c2ad41eb865a07ac29d80db0ad60dfe14186de8207040c1bd41f78852109a0f5c0c503d6136406e856b081e15c20f5c29f018202fc2b0821f065a0934042855f01621b841d783b1086210a41f3842507ea15c4145837104520dfc13b81b5060a076c0f581f70ac91b8614f818d0162032236fc5710abe0dc41bd81030d890fae20d83ea8dbb023405246db86f60a8c081c103084d10861a382e5057a0ddc18a83888827023c052440f850e14ec1968561082615740478349081e10a4213837b06e2157a207c561081e0a7c13683fb0d8a0a8c2b4824f0442158c03b80a707a2074c1224413850e0a7c196833d0ad21b141fc83fb086210a41d7842701e2104613a837a881f0a7c0aa81770aba06440d183d708620ebc07880b10abd0ed620083b48817068c202c3af08620f5a1e8c25d052e08ba1e3c295037608ba1e2c16704b2028216bc2d905ae09121e1c35107150efe20e83bb88020eaa1b4c34706d10eb60c48588874308f411f827c873f09a417a836886db0974122436586ca08fc1b64309881e108c203430387420eb217ec3c708260efa0f6c40d0821013e17e80e5009e07b41814031806203ea181c30902110ac6158839f08090c061808303050109e61e1842107a107e61dd8423078907ce0fc827903e50ef612e8311852e08c2184c309077a1084205430f851e096c15442b5861e0ad418842f988620eba013c02705a203da17bc1a7054b106420d83da84fb0a941c4827d03f50ace17c82b305ed1b6613283990555034605980d08daf09ac05340b7816a02dc00a40a984d602a236ac3fb07d310a41f4410388520fea074c0e901d6040a369c1c70da307840fe4201838e0802367c1c703f91b3614882a68d9707840f746c9814202ae1d784310749028e05582410145076602181d88d8f09640b0835a81e3064407846c58536092414182a28d8702cc06940f181160322070c0e101e1) (q (ReplayFast.packedGroup 6 0x12cc10584be828f0a3c12d82aa81830a5c343409584ba0604060832d00da0252073c0e301ce051a04fc259013d035612c8422812b0d1426c409184ba0302029c3e1071d008614b86c3012202cc120809501aa030c117805300420052218c2530e610d0e2188342812302443614131812a04c2292c24b04aa1492040c3330101170614882ac8b7f0c1c1b8837c8b7b098c15745bb806a075a2cec1b70d59020604082288ae3021c04f422b84960ccc145822a89b3021c26c42258322022c0dec29b034502a60218173011e02a203ec1bd00fa08922b7c33306b5150e1a3838b0b3a0e3a1ddc1f707610e9e002804686bb087c1458161068a00e419980a1074a0e9c1dd83ed07d2107411481cb06b9138e2ee87170bc110c637686c485db0bb41b2442984361742211c03905ba024a0ccc1990843016c066441f8e020e2220dc6c5032a02c41fc82f906850ea60cb80ca86d70eec05042f585ea0daa18ec2f106c90c6e18e831b057900fe20d803f0e420ea220dc3a901ba00fa20cc3950e0510461db841e80af015c061440d8ace1cc2200c17901450fd601081c082ff09b4178817f06d507d60e282c903e90fce136817d07df0d1c1f743f1868e0e221f5c19501620d0a115c081045500fe1f585c5007e0fcc2e18293072e0ab21f5c03f043a086c2e183530b750da6178817b07e90d4e149834d84c60aa2069c09701a50cf613482f506d10a5604b8351033605320f1c0f906a60b6a090c33d02f60d9a085c23906b5031e1a68133021502ee12d8294807f02ec2dd803f042616f201fc0bb0b760ea401f80c7047a083438485be818f0e5c36640bb875205a401f409386fe0efc1ff401d803a011a01fc5c5007e086c2dd403f875200fc2e0825b0b8a024c10b85bc8127078c05d80c0807f138c1d480db0a86021414985c50b920484126828b0436085c10885bb0b7a16fc131827d038e1b4c1ca85c70666031c01f806301260f9a063c3330516093404281d7012706d4063822880d7024c03543e780ae0fc2063c05907ce0fac17c842b0822031a1ffc1610e25054604b819b06a205421fbc3470d250fd61c9836487530ea42e183f3843215bc2dd43f183ca07c21bfc08702c202820f9c09903e50b2e132837e858f0a0c19986c50daa08a2098c091002901ae098806a83870b2c0e140d38336034a00fc01d003e08ba017c099005e091214ac28f054d07ce049801483c70a540dd818103e607c416381e306190fbe1c9872487cb0a1c2b8429b85361c2a097c29b0d3d04061c98420804f040401340cb853e032a096c0e702590426073812e81ef038c07b40e581ca04220dcc1ab037108ae10f822a8453087c11440c7853e031a066c29f01990f8e21183e2873b106c1ce43d3883610621d5c429075509de218827687a310c41e943c188620f020efc3f703bd0e8e20683a284ef0fcc13b43ab87ea09da11dc3f104750e761f7823a83bf0f940ef4001873a00021a1c08b01930a7c064418184ba0a540c0432b8166036404680d285670d1436340f1853e03c2113c0dd0e09089611083d0806303ac01841c5835e0712085c225065501ae113806a81db03b408540fb81d603ea117c221045d07060d781c0838706bc0e142a384c61cca13ec2630d99048615184e3009a1bec2e38121006e05a402583970d1a0e5c0b485bb0526036c2a180850e5e0a9c1a1823d041a09f42df4169852604ae1cb840e82431bec2e3804d0b8a0b7c2718169025600dc09083ab00960acc34743ab84b20a4c13183ff083a10041d582a901b61ce405043ff86c20ffc2e4437f87320a9a151c73705460dfa2cec37706ea0c5c21086f706c90a8e02685c305460ea42ce82190b751676271815d0b3a0d2413482ef0d270e4c1b543a98e76170a151c4e3009a00dc2e1825305361cec39e8693009609a4177836b0692167404380a10752106c2e483fd050e0a8a39ec5c307261cee10e85c48e7302142a1423184be0a5c110807f04611cde2e1837f09c60a6c12985c9050e0a8c0b8859d010e05541fe841b0752028401b804c84630cf4118469183c207d21ffc3330b82088439c437f809a138c2e385c307fe1a442dd85c9050e0dfa348c25d0b82171c2e184e3009a1cdc2e443ff809a138c2e385c30b920a1c39b85c104421ce4026816904a60a6c15183ff07fa100420d841d07521a4239bc2530d8a0ffc1fe8401083610741d487368e730a5c196807f04611cde0b483330d230d6c11c86908e6b071c122473385220aa2392c36706d60cdc210437f85360dfc1ff83fd0802106c20e83a9007709640b4803b05c21c92398c29b054515c6128857082bf057c1a2835a8e5f09640b4803b05c202841df835e8ae315c41bd472782de1c9a396c29f010a03221d7c235075d1cae1d4841b0e530f6c0d147258e1a028238fc18b0a7909f618c827c8e270d141af43c383360f0a37ec29f0df90ebe14f81a707ae0f6c218841b075e1064064870d84720d7a381c34706cd1b9e14f87128d2300dc050456f841e08542df87170b7915860e387028a7705241e583d6878f1c441ed422d846a08cc0a44181844208b2060c221078d01360608181009a15bc2b080db01ba1c9429d4681853e1c322b8c35b084f1ca4213456b831a021438f4569853e046402d86910349157e0fb83d889b3096439540818d02) (ReplayFast.packedGroup 6 0x63437980ed084a07840fe82f90833016406543c7843614321aec5170d5a13fa1a6c5130d5a13ea076c34d066603b21a6c513039214c212ac3c703510726091805d031a0d3a076c3e701da048c279818d077d03b6299851700ba063437983bb0195012e29a81c9072e16f40a3804b04aa03b414f8419010a15ac313865b06ba1942025c04b02ce143c35684f680971aac20c816d0ad6012c2bd425582b6059c28241c9852614d42b681670a5a143c1b8834d0a42095416e830f0a560a2c19981c88adb14d420c856b0b59106628780b1031a0e8c34083db07a6042c1968333083214aa064c707019101860c9806102360d3a1c6c2510af906ee0dd820a80e706ec048838d00e5149e14586f2822304440654525822e0b841d743cf82b615b21dfc3710d3e0dea1dac2910a4a1c520e4c3bf06f501f6091805d069d01ce03e81c900e505161a2808b028a0f3c2b383b50b050a6e0d183db0a4e0a6a20ec2b3082a107417c85670b0703c413987308afb0a1c3984577832606442ff42fd872e1702085c2350215039617e80e48ad3064c30545358542010a293c2350c1110ee0ad81670a150e8e0c681a285bf059408e81a680d309440ad82248087010c034821384ce0a4c06e82a88403048c32341db80b604640ed4043807e010c10986110d5a195a021c03f00d2080416f815b08760b7c0aa8069007e0594100815b0aee010c03a86d7010618a437083b103ee0e8a21dc32d0ab618ec199864285bf00fc10085a30ada16ca100c069007e08040b286190d5a0b7a100c03f00d2080430c805b0232076c16fc43b0af908060348527065a156c01f811d0a6a19940ed83af00b2016c02e82df0cf615a41004535807e047429383330a6a016c0ed86688a6b0ccc310452780d2149c29a807503a605cc2c14535807e04742df8535046a114a2dfc52706a201a4135808f0cca088439a82070cc1149e01f8069049616fc30c81190a4d186603a81730ae516fe01f824b023a14d430385278326149c3494535831a14d22b4c61f0632186229ac4530a4f08e417b452382ca056c2bb451f823204742b941d380ea074c1054077852e098403b801f014d10ee03a817283a7023c1a8816f04ee074c36b4405833a0e2a1d1c6290746190a0b9c08f008605cc36b43a3851a1bca034c09900d1076e058818d038f10140654099854e02640ed82170a7105a6065805b0a0102be1f3850081330e8c15381c7013202bc19981690a6a048c28f8512815f0e8c15381db0876076c0e383a3051a02bc153852285ef0bdc1ad4523842e145a04cc099054e076c291443b887606341038533024616fa291c207042e14ca21dc2070a210ce60c686f30abe068a18dc1230351076e0b481c6813315a40e382630b9201f411083a3051a0a9c1e280af083201fc188833904c610ec28b80990636048c281820102b6064404580590d1d02be058818d0de6109417c823703b602bc06541c7854e084c2918293038e085c29346538232056c04586928a47081c291460987a6042a28fc18d0b7d0f1614981c6877f10ac1e9842505f20d5c11c86e087470a9c1d182170a3d0e8e149812b054e084c28d43a184b61c3a19fc6c70c150a9e01f82a7067d0e0e1ed81a6867f059c04286c70ad6085c30442a782ce15ac149812b038e084c103865283f7059c2b580850d8e18220f9c1f707fd071e1cb8319055a0e84153409986a20a4c39a81c7013207cc15380b703ce0a041c181fa815f0164367406f84b200e416e80a1077e08ca015c0f9029d000601580ad015e00041d1806e85670d140ad835a813f141c0ad856d0a2901a619f84ea804f059c1e98711079a0dfc159809f078a05140a4832900d2009a376c5eb0236164a013c10903f2009a36ec167010a1b1a19fc03f02ce0cfa36ac6c70c0d0cfe2b585b286230cfc18846d3832606442fd46c782321a4a0e4c1f303911abe0b3856a8c1f00e4346404b806e012c34641c9839209da208c2b308220faa210c3070d5d0e3e1a8838e832f0be421040b5832e0b0a035c0b500d506660cc860e8d5b02c41f345bf851a16fc34fc55f03490016001800500c51a4e02d81930d1f101406643af816206341d784528d0f047c02645c787fe157c0d444538162063437e40ab831a021416180ab07891006149825b0b8d0b9e17382eb0e010eae03a840086c306c4111824480ef082c13081c300ed0d6607780eb029d0a2610f8289075508ce1ac823306c11146228845300291006021840080ef01dc1884569865a106614984188a4b08f4154441984b601fc37f43ff851a16fa049c25901250f9e0c985688333022c0cc42c784920b1a1bfc25907fd077e12c837e8243097c09041ad835a077a076c2590a49015602a80ec871b0a641f3436d84ca1062071c0dd01c50d3e38380ca86970d3c1a587010de20e3213bc22106d908de17c829f06e21b84058823704ed178606c86dc8b9306bc14b85c780fe08ba2e2c223036209b41a382448b87094c12684c484170a5c10544d9835e082a0ecc26b035e06c417981d887c3088c0d8837986a20de2105c26104150e06136822303620d241bcc08f0489027e0b3809e84e30de4138838081c70a4c1f0402781c6009a161c0b10e59013e161804e884701d406f42d585aa00c21f0c26705550a3e06e8352841701dc1174181899a))) (q (ReplayFast.packedGroup 6 0x6fc0178049016e00540f28281027600ac38040e78d8a087433f401981ce01a400c821d04a219d42be83f905f2042a0a4c2a1018a037a088c2830451039e00c80e7043a18ac028864681cf0874318403d8246169200cc019068a04441a282510afa00f41fc82f9068a057a00cc0c50542037c03a801901ce01a408840e78292024410c866c8033031415080df01ce006201ec0510b350066128857d07f20be403a831f03d20a7c0b4808b00320fac3268091043200f20b4c2510afa0fe417c815f8c4a043c2fc41498c6619cc20d864e828b0bcc0ea407183c207fa00cc2510afa0ff41e983fb07d20fe4199815f06ae0a1c128821f0db60b1c1f6801905820b3c0e582e303720f8c203406b80e201aa087c0b1021d044610782190c721c5c31a410f80b60ea2085c1990c6104261a5838a81ff0cb415940f182b6059c28340ef825e0692075c22f03861bfa04fc40d07b9026607780eb02a5020608b804c80f30be4370406f85920c32020c2870dcd00f631783eb0c91009e125856e800302640138001010200f4020815b0b5101060bc818d018a0674353403d8132000401e816502b615e201ec0410132009c058803d00020ebc04f857905c20d4c31a4041807a02041338099000201bc0aa816502b615e40208079040101be0408099004e0634058803d000201bc0bc86ab0d4e0e5c1c286a903461a041ed82350472022c1e983210c8d01be01e80810002038c1cb806e81030264013818d000210ec2058080815f07d40f84099807a089c0578167007a000404c8539015e059c000803d0542010c29782a3043614a204cc3970b82026429740af807a089c0138001015e114c04281db0a0102be01e8001015e05b435583970b32046c2f940af80de0e5c2e0811d09b60a9c2c040a3822e1662013c001004e056c057862c80f30e5c39985bd028e18dc31a863f03821672020c04100f2028a057c02702ce00f400082270a31027e0c8808b0df901be34385f2804f00f40378721000218b428c808b0d8e0644013872880df00f400082270a32021419f403d800217bc01e806f013e0004057816502b615e41d582190c6902be0c6825100020a7c057834501160fac0a2841d08a60ecc17c832907a60f341fc835f02921b1439882bf01fe0b4419a832504de07b41ce8409039a0b8a057c0010b5102b610a8636813f0004034862c80df0944000829f087601bc0c6808107660be41db83d3079a0f5c1fc81a70d8a1cc413785a9068a022c0a2841d06be052411d8329057e0c9407f82d3039a0cd418482e28103063405880f10586142a037c001087601bc040809f05f20f5c38e409f84a2000404f80010876100c1ef871c813f1cc4139872d01e2142a040c0010c1501be0008576807b020403a8001007a059404f818d01621c9c037826b01521b141fc82f90196016c10c86128153086433b409f8afe02a410c8658807b05bc047835106b20004355809f031a1a9c1c286a900ea0634058816f0e4e000403780a3047a09ac0568041007a076c30e848300d61b1400a820f07f2186c17c81e7083207f2056c18d016202b405782830d8a04bc1fc81a705f20442057c6770a4a1612056c2510c3a184c2ba86c505c20fe41fe82f907a61c34370409f8e4e199c362840307be02b408c860a8103027c000808102ce146429b80b1031a1b141fc82f902d1020604f80010102063405880af0a6e0a0c07bc12f034502be0c682c305f20fe436285e8810309440008080815b15a40d3409f80fe000404f81670a3202c4057409f84a200040408251000206342b5829b065a0ef410c85288103146404285690379015e145804b86661bca000c057013e0204025800102b6168a000c09d015a03dc145833300020ce431440f78c760f3c33240ad8da616cc05883a30d020f6c2ad83d3065a042a02bc08100ea02040b7808f06a20d6404f804b014602b40b280f7009a010401e804300d61ab424f80570cb903de0b780a3090215cc021806b008200f430a8057802a02dc02b40ad81021c9c04f804b0bc60a2c19983390b65027e04f80e680530144128857d08060f7c1fe83d307f20f2c17c834502b606440458145083a03c40a4835f034e033419780ad00520b4407f810f021207e407b40e781ce01461e7805081cf039c0ad859a821b085431340e784a215f420183df0219027e04f808080af0a6402b409f82860144128857d07f607dc143809f06660dec13a83e70b11027e39385b08103020402581ab01ce027a0d5c1ab00d2014428141ab84a202142be83fd02ce15ac36380270bed043603481a3032617da013c085068a064401340818102039c12c81670afa100c1ef856b034603b60c9858881cf059c2b5808500961b52040c14300960204128857d01ce0146128857d08060f7c1fd81f707f20f4417c82870162063402840e789e6100c1ef819301cb04640d240818a2a1ab427e404b8e42012a028c3710de608dc3708185019606940c1837d065e0bec0448051021a0394096400186660a2c125821f053e0d140ad819101160acc040822b082a06ac00c82f907960fb407880cd01ce0002037c16f0825012e02582fd00960c3c07681670ad607ec1a68167066615ac042806f010a059c15186c70c010d36151821b0ca903b6187834d05160ccc1ae82a305220aa411e83c70162) (q (ReplayFast.packedGroup 6 0xf7c01f81590032028a038c02b09e2024c2f782190bae03542f4809500e1035601584f1012617bc0b086c508060f7c2dc80e7007d024e06d8092814717cc0878598812700ac278812d0bea058412c8345010e05740af80d500720c0c2f98093014604140e6823a820b0e5c34140a3872e1a12015c02b007d00d610e85f2805700ac10985ef0d8a100c1ef80a30b5200d42a885b9031203642cc8119034e04ac0ad85f4814700d40f480350656154201ac5b90056084c2f786c5006a0fe2015c2130bde00ac038c2150bb900ae2f4802b0376175a01ac2f900e100ae10982190bdd006609685ef0056006436282310bd100ae2dc818b0b31006620183df07fa1c441c98347032e04b42f78253034e04540ba85a9010e0284051804d006a0bc40bd831d02420414372833b003200ac2eb417588f211dc051804d02ea064a0cbc47908ee05540ac81630b5201340c9c2f107260fbc18e823d066e0cec0e086f103c504b6149812d059617ca096c6df01b6154406e84f1007e16640c9821b003904ae0ac812d09e1007604281970bae0f5c00e85ef043a085410784e30be500762eb803f025605640b381630bea01341ca801c8257069c0918293025617ca0cbc1970b310576109815c825304a4352415d86a605740e285d482bb0d4c272803f02ce05742e98397028e173c12682fd0b960a8414980430556151412087230d86175c2cf81bf030e0ccc0f241fd823206fa0e2c35302ba07142e9415d86a613940ae8545010a00fc09182170b960a4415085650baa059c34981be82bb0d4c15081fd0b9a057418981be83fb0d4c10b85cb05220ed415682a9070a0904361415d86a600fc091831f054216ac0df81290316057200ec5a9003a175a0fcc19b071d07d60af85d083e3003c009809b06c107b601e815e83830cec19b87010de20fc2011c02303810146043805083d3066c2a8415d82ba1a820f3c24b0666039c15282b283cb0d1408c82f6803b09a41a4817505e9006e00e80470036030a0edc0b1019107560ad80e6833f0344007801100cd04be08b819e80ff036409640218c8e0084315403d8e220e0a010c63103b60084318803d01b603643208509050e094c398840307be01fa01ec03d0aa500de0428163006d00f605880210c6200f428480dd0c820a1c097807e807b02c43188085007a0322010c0210c8a075436f864083ab008432282310c7a0a2c31882490e62100c1ef81d503b7062c2fe41d58c6201fe01e81a480430dc40108509042619042ae832d06660752010c63102ce008431e83330a4e10bc1ef81db0c61008631881670002154c249849500fe00840c3830f0c821ba41c641db81f617f20eac55b0c79074e06c80d0802b005402141cf82f60c720e5c08b08a5070e2f880010a9906fe2c981bf0386037426e41c38b26070c2cb81bf01b600fc29e86af0b11070e1ca81c30df2165a0e1c1c3037e0a4c06d840f0a7a162c153858d0d9a08f410687090b1d070e0df81c30b1a0a9c06d853c838709f42c5821b0b2906fe0df8291038615942cb41c38b3200fc0e1830f0b21070e39084dd02ce06fc151858b0386165416e8333051608cc20b81f70de616220e1c2fd037f06fc1cb81c2838b0a4c36c41c38b1a06fc2de858b055a09ec157823f07120c64102858e837f163410b8594806f00dc12686c9058505ae0b5827901c101de03b842c813f027c0d241bd82b6063c0d140fb8316068a019c03301f506e613281b58526036c15541ab850e094c04f81728333046c0c581a482ff0e54071412d811a01d40be86ee8217005400040eb812e042a00fc01f01d50386194812c802f0b1400b80e082ef09fc06b417382b2039a0b4c1590ae1057e12b871a82bb1a8c1c286a4829309640b3835a822309b41b3410f831e1bd2086c3510721042e06d86c281cf06240d140cb868e0e4c0bf40b78162063406540b5811e0d240bb8358812b058404a40ad8726150a037c06f03e102a6121871480ef159c2be406b84a605641124069874a1c4417c83fd00d1014601b805080d310c4139872c80a30574050402b8d7e073c360402984d60f82012c0b508f5005600a82a1018a108a00ac0150542031406f80250052014403482150cbe043c01582f90dc619e2034c2150c2d014602886530159014603485fe8053009401482510afa100c1ef805100d6064c16f82150af605cc10c865080d7014410a860280530144014810c804b094401283f905f20854306810f0c9500ae0b7808f03a601da012c57d0e620a143374019804a071200ac02b007e00640a4806b002a014407383f905f2043c10e862280e3043c2cc406b8032052400a802b007e01c4073840307be15a4035407186aa00640a4801500560a841cd8351007e09442be840307be16c4199855d06de0e2c0c3806a805f02140b38452805700fc00c82a1018a037c01586c507f20be401780b1031a0144087820f0196016430d831900e100be00c803f018a0a8406f802b0d8a100c1ef802f00d7069408c8588805f006401f80c50542037c0158193005e0ccc305402f803200fc06282a101be00ac12886c507f60fa408881b5032607dc14c802f0d96064c1078604805f0c14138860a805700542d88051041e19f40f0856101510056047835102de0d6403a806b053208842ad8261041606ec18884d9014e) (ReplayFast.packedGroup 6 0x4fc1b1404186ea0ddc3788052802306c40088008806f1a7c1be402f80de0ad2014c1230a99009e0b3803509bd0046008800f00c60c641014025823200fa009c0b1050e03ba004c00900b6004c107849e8027084c106849b008a084425040098136009c06780670116016c0048013018a06340128029006d00960d781b104c6009406e802f088e16ec055402f81620722012c2a3008612e40918213005e1102009c009004e033c03380250026010403982a308b2118415c82bb056e033423283410616117419984208083004c013805b01b6084423040138012026c04a845e8013009c067808b00b6002402e80b705f20f5c10881d50041002604d8027019e019c045800900260044007804b0042114424880db00820a8c21c81230916059c2e384988097026c01380cf00ce022c0d7834502b6029423084cd01b60a8c25c84d308020a3404984c6804f026c03380c1008a022c051806701820114013806904ba13140458445019e059c268828b0346157c025403780ce01a412e84c501161114067816700b60044007845f01be019402e80370d2e05b4233406981161114067816700b60044007835100d20d8422f80df00ca063402e869702961a62060c0270052019a013c0cf00ce022c04d8027051e0764248852308ce047402081cb08bd009e0228491088a03c4013409381aa012a013c25909a20d140d781d507b60f4c1598027065a131412e80c0808b06bc00481b1001e098c049804481ab109c01340cf804a033c02d820f099d033e01280cf04261122067c08b004a019c02d80cf0992135414580d5084a10bc17c83df024a118c06d807302e6125a06ac29309aa0dc40d781b306fa0c140f780d480cf016c10780eb00ce0602075c08b004a03ac109843f096a096406684b709621abc199852708ae10ac06d872307a60acc24440eb841a016a033c05b041a019a06ac2070975019e06a808b004a12d4033845704261abc21f40678022003c06d8397036a090403340d580b6035410784b281ab016c1048474808b01140eb40cf84ba1722066c25b0b91022e04584ad014b084402d4093835e06c4049408b8136022c255409384c60512045c39700b60a4c207820d094501c60cd83c3012e05da020c08d0022003c0384025804a010402d820f095500961098041004a024c22a40258082016c04584af053a02c40ee843d014a0ec401240a586e206bc14484010951022e062804100b60024008800f00ba0194252843d072a09f402384a300721a22020c08b019a0294020805b019e02c40c682070882013c03e8446819f05fc045c0410136111406680a500b6022c266805d04da02c40c682230362032c1bc84670922055c08e81c68117026c0208445019a02941c08491011602c40c681230191033604d80410106024c22240c382ae047c0d040a58136117c02082130865026e107805a810702342e24073812e067a027c26507321b32020c083014a0dc40398085031a0494058856b03b60ec4020815507aa07dc0c2847500b606bc008800f072a0a4c2b2836d00ca0cb4138805d0d5a048c34d804f017e1a52039c34701060294039805b0136117c1ca8265068e08c40b8845d06da0cb4293842f07be030c23086e50d9a115c102845881870664227409b84a615f420183df0136062c227409b834a04642274073813a00240098011001e026c03980c308a206ac22f40c3831a02c42b5804102b21242052c08308ca021437082f907f208c426586c50df61342051c18b0901020e0418469012b066c008800f012e028a041c093010606ac23a408383120564049805b01061bac268409384ca0e540da4083812606e404184cb098a0d1c0d5848f00d209a410484b08127020c1c983950996131c26285c30afa100c1ef819908fd020e12f85c880b7016c04a809309820e541328347093a01cc04184a7035e06d422d81f10dc20ec426181f7080205c425e8703065a149a049c09500b6110c25381af02ce029422d849d01b6130c391848d068a100404940a580b6110c25381670ad61272033c06701a1025625f849d00b6110c2538011001e025422d84c30356123404b819b0147019c067409580b6110c25380b1031a01042614093897a01ee0138333082e07dc293405b80b6084c25f405b8986016c26081af041612f425383330216116c06c84a70216116c391849d091a0dc41a2815b07c9016e0d7820b097a129c11181b104da17141bc8083011a123422d81910d8a0fe417c805b019901ce132836080e3019c0e94069812e0d8202dc05b08f9008e1fa8023018500f603d80a48057021c015403582b2056c277402b8072095c0ac803d014100762f880430bb100662cc8019005600fa00cc0190bde00742d4855103d203aa015c0190bde04b42fa802b0dba13c200cc02b09e200fc0348019006901a62dc85f50b3200fc0c5802b09e2059c00e85a908f211dc08c81a707ba159c1a882190d8a08542eb85e900e6177200ec0710aa200742f780690bea024c11885e9068602c42dc409380e215440ca85b880d300ac278801d0bde01c42a881610b7202c41f58195082207ac1d9806906860cb403683d303be17a41de837f03a2175a00ec0710aa200ac2788087025a17d40b085b907d606541d9801d0e22057a038c02b09e2024c2f780710bea08c42f486c50806)))) (q (q (ReplayFast.packedGroup 6 0x2c00680190b6e0a1c001854f012a004a001c08d065603640c380030bce092404a809e801b00fc00584ef003216dc129857d08060f7c0328596800f0d1c0be83930dca032c136808d0106029c1f9800d000e0122010c2470029007e1438072802b0a1c00a401d812607e416a807080370bbc022401782da0d441c981cf0dca011c1fb833706760044004804f07e1005603b86f280170004005803f002a005c00d835102de023c0df80190a3e01342d98165031606841ec81f700ae178c11082610066156a00dc017002a00fc00580010a4606fc00c85a30a3e013405b8345034203d42d9807b07ae0f6c2f183cb07a6156c11680fe802f005401f800b0002005c0df85b30d5a00140cd832a802f05e400081bf0032168c03a834502b616cc03d86ad0bc6001413085e0802b00fc0058001002a005c1a881bf09d6006402681670b66062c2b580ad000a0f641ed80b30336025c04981f707a61c4406b8057006200ec2f182d904ee174200bc00101e206fc27585a30a3e013404380b7068a068407a853a802b0d5401f800b000203f400a835102da06fc237847309d6006423a81670b66062c2b580050166066c04b8093052a035c01786bd0d3a03cc09d81370266016402a839b0d761ac403180fb004a1acc1978331002e1ae41eb810707720f0415882cd0225005601f8001001613ac00c85a3002a16ca005c019050e00fc085838d07f6100c0fb83df0036150429e86f301f6002c0b384d680370e3420183df07f607dc01f801b0656036404681870336000c0d1815b0b36015c2d0401b871a100c1ef83fb03ee0a1c01f801b0336025c1a8802f003a015c379832d003e0ef401082190b1500861c6840307be019200fc0650b21007601f858909c2059c01281a880370d5401381a30036161c07d859a803706f41d6401584b2059c00083450312021c073807b00ce02ac1ed85e300da0cb438883bd03e9002e19683330ab61522002c0010a95000e14b803c800300d4001803f00320a4c00a80e3000a000400581470b7a15940ae85e70be216dc2778039036e006c010400b802a001401f800101c6036c37c85f109de048c06a400180320a4c07182a106aa002c06d81470b7a00040ae400b80860d5426b801d0a82059c0664003852600540718035078a103c00f81470aca057400c803f00160006000800301a2031c0258548800701a400180270c1e13a4270805109bd007e00a86f9078a0a8400f80430015007e05e80db002a0a4c20780e3000a1514029825b0132007c2a784d7007e059c38c4053802a038c149840f01b600642a2854f0a82135c2a4803f009700e40484035800a005401a8053052615940254053802a001414985bd01c605742a380030d1a00e42734051868a01ea01ac005002a00d437c804b81c6139c01f85db0d5e16b201ac00501b6151a011c3db049a014200dc29301b602cc00180230d15001600a80e30096006c00a8035000a147413e820d0a35013e02980c28097006c00a8035000a09f426b804b041a144435684f88097143435684f4803700fc37d804b0436006a025c04b002a09f4057801504fa1512025c01b002a036c091831f0251006e00a827d0036012c027866b000a0834338404f8df6012c00d80a880970054027801b04fa005401f83c5054201bc05781fd00720214025820d0cc502be2ea86af0b5501be05d85450072006410685590aaa02442ab401b81b6006c00a80cf0d19001600a86cd047a1b4405d8291055a078413e8005017e02ba016c159010e06240f6401b8526036c1518002801f01bc212400b840e177a001c0b30006003c00d40038166006c0058003001a00b4062409184b2059c02b807b085a08e41b5407d82c61ad200ac015007d00be09e8139029900862a780c10bb5005600c8397072a008406980150172036c05f82130526135c27080c9005e02c4356818d00fa13e200ac0bd0172036c05f8123043603540b3831b07b207dc00a808507fe015c2a285470122152200ac0db0526150400a85ad005e08442d740d58b6e02142a740d38042086c0ae40d18a8200042db40cf80720572010c397042613b41cb83950042036c054c54d03f617c2010c019072e0e5405480b301a600840ac830f0be216d40f385e481530e5c1ca81c2805f0784348802f05fe02a418040cd863607cc1ec40c989de005427340c789de000426b401d803a1532042c0850149012e12c8167010a012a005c00b074d031609880d080a70ddc380805301f20672061c23d047e0b6c20f40a581620292060c3ff07760492049c09703360d4404940b78312063c30340b586e6041c0c240ad82ca04ba049c09302a102ae0d182a50291004e0c6801280130c5c18a831900120af201ec563027e00f204cc13d027e0e82031c351012e066c04c8062814b06340644033827600ca051c163022e06a2050c18f0dd500ce0a7824505ae00ca04dc1890185025608c8596812704d40a9408b816a0e041f940118366004203cc17107260d9417282e902021c040634073820615f2023c00d000e011c074406f846a01e2034c3c304fe034a033c1590e5605a201bc11b060e00da028c71100a10106020810880cb062c072406385d60b9c378810c80bb05c405640358526036c1564027804e00d42d3405b8162063407b404b84aa0282022c6e504d2) (q (ReplayFast.packedGroup 4 0xe4c1a3817b05e2003c3728046801b0e4c1188347050e003400a817d0222022c372832d080a0dbc00f8249049e195200ac54109c20274035843108060f7c00a804d0146162200ac017090e1214007c3f307260d1c0bd801706d20bc4014400d850e0e4c11883470042009c02d8155001a044419686f3001e0052013c021004d00a6202833b07ee01041c3804e804f112c26b844d07e50086143825303561cc400a83f9065a0be4092844b089a01e429f401380320094001803f00260a1c11885410b6a16c4124802101da027a010c11b0b11004e01f80250006002c0108013050e08c42a48249005d0086013802900421ab42ca4027850e094c39883f905f20494013802f8e3e027a013c28704a61cc41fc82f9024a00a2012c003007e009400c807f046200bc013401d872605c414a801d02760da2013c02708da11ac2cd819b00b900be017800d850e10d427484dd086e09240c5800d0102027a017c39304a606ac2be801508060cb41ef8369003a161c051804c804b006401f800300fe087414384ed0b6a1654129818b004a027a013c4e10b1216c40ac80a080430a1c02d8013016206341b88323023e0be41e886e10d6e060c11a808902d6005200bc2f1002d001e0be83470726001c0a08110801b0e4c0bd81cf07de0cb40104003807e) (ReplayFast.packedGroup 3 0x50c00281bf002e008614585e2803f00042d18189034a0f5c17c83eb0009005e058818d06e202941a783bf034a00dc030808900be0f5c1e88237030602d40d683c901c1004e00580030002004c03f84ea8027000c00085eb002600fc343800b0462000c0938017033605c40df804d031601f200bc0010b46178c02680230135004e005817b068e000c0008013052a04ec1cf85eb000210a200ac17b06760bb2009c003007e000400685a3007e05640d183d903ee000c00086ed001605ec1188003007e00042f1802d0a4e1744196833c801b06240c585fa8017000c00580010bd9000e01f8003004a004c0068018801f))) (q (ReplayFast.packedGroup 2 0x1c00484eb003a0e4c1a3801b00020034000851f0b4600ac2e84009800200fc001800b000a0074003823107260d1c0bd836905e20054372832d066e011c00484eb07260bc4000800d002600841df401380020454193830504e210bc1ef81a302b2168a002c00b000600fc00980010bd608c40008123003e) (q (ReplayFast.packedGroup 1 0x1400085b2800b002c001803f00020014003800909d611c423a83f280130024000851f000202142a5400981960044007400780160014001803f0002) (ReplayFast.packedGroup 0 0x190006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13066 : (runProg 5 (evenMask 217) (s13066,get4 s13066 0) p13066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h78 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13066 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2047 u104 104) u111 111),Z3763,(R (R Z5533 u87 87) u93 93)⟩,⟨(R u90 Z505 90),(R (R u109 Z2328 109) u111 111),(R Z4404 u87 87),(R Z6255 u16 16)⟩,⟨Z999,(R u113 Z2712 113),(R (R Z4977 u87 87) u126 126),Z999⟩,⟨(R Z1464 u96 96),(R (R Z3184 u30 30) u64 64),(R Z5395 u126 126),(R Z1464 u96 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u109 (R u107 Z2129 107) 109),Z3866,(R (R Z5579 u87 87) u126 126)⟩,⟨(R Z590 u16 16),Z2435,(R Z4540 u93 93),(R Z7335 u16 16)⟩,⟨(R u8 Z1220 8),Z2847,Z5021,(R u8 Z1220 8)⟩,⟨(R (R Z1647 u30 30) u64 64),Z3339,(R (R Z5448 u22 22) u86 86),(R (R Z1647 u30 30) u64 64)⟩⟩,⟨⟨Z181,(R u107 Z2230 107),Z4092,Z5698⟩,⟨(R u94 (R u78 Z713 78) 94),(R u49 Z2525 49),Z4664,(R Z7762 u64 64)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z2993 u126 126),(R (R (R Z5211 u22 22) u86 86) u93 93),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z1779,Z3536,(R (R (R Z5467 u22 22) u86 86) u96 96),Z1779⟩⟩,⟨⟨Z320,(R u107 Z2272 107),Z4240,(R Z5733 u93 93)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2648,(R (R (R Z4955 u22 22) u86 86) u93 93),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1423,(R Z3078 u64 64),(R (R (R Z5317 u22 22) u86 86) u96 96),Z1423⟩,⟨(R u109 Z1918 109),Z3620,(R (R (R Z5492 u22 22) u86 86) u126 126),(R u109 Z1918 109)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u40 Z2054 40),Z3797,(R (R Z5538 u87 87) u93 93)⟩,⟨(R u43 Z525 43),(R u45 Z2334 45),Z4480,(R Z6747 u64 64)⟩,⟨(R Z1065 u22 22),(R Z2757 u22 22),Z4998,(R Z1065 u22 22)⟩,⟨Z1573,(R u127 (R Z3258 u111 111) 127),(R (R (R (R Z5420 u22 22) u86 86) u87 87) u93 93),Z1573⟩⟩,⟨⟨(R u1 Z100 1),Z2176,Z3875,(R Z5658 u93 93)⟩,⟨Z616,(R (R Z2483 u104 104) u111 111),(R Z4568 u96 96),(R Z7359 u16 16)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R u49 Z2902 49),(R Z5027 u126 126),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z3434,(R (R (R Z5452 u22 22) u86 86) u126 126),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R Z190 u72 72),(R u43 Z2243 43),Z4112,(R (R Z5708 u93 93) u96 96)⟩,⟨(R Z747 u16 16),(R u113 Z2554 113),Z4684,(R Z747 u16 16)⟩,⟨Z1385,(R u107 Z3035 107),(R (R Z5216 u22 22) u86 86),Z1385⟩,⟨(R u107 Z1819 107),Z3560,(R (R (R (R Z5471 u22 22) u86 86) u96 96) u126 126),(R u107 Z1819 107)⟩⟩,⟨⟨(R u1 Z414 1),(R u107 Z2276 107),(R (R Z4324 u22 22) u86 86),(R (R Z5745 u93 93) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2665,(R (R Z4960 u22 22) u86 86),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1433,Z3102,(R (R Z5321 u22 22) u86 86),Z1433⟩,⟨Z1943,Z3708,(R (R (R Z5497 u22 22) u86 86) u126 126),Z1943⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u40 (R u8 Z2059 8) 40),Z3847,(R Z5554 u87 87)⟩,⟨(R u107 Z551 107),(R u109 Z2357 109),Z4496,(R Z6828 u64 64)⟩,⟨Z1158,(R (R Z2786 u86 86) u126 126),(R Z5005 u93 93),Z1158⟩,⟨Z1578,(R u127 (R Z3263 u111 111) 127),(R (R (R Z5425 u22 22) u86 86) u87 87),Z1578⟩⟩,⟨⟨(R u65 Z126 65),Z2204,Z3881,(R Z5668 u96 96)⟩,⟨(R u45 Z634 45),(R u49 Z2505 49),Z4600,Z7445⟩,⟨(R u90 Z1283 90),Z2957,Z5036,(R u90 Z1283 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3462,(R (R (R Z5458 u22 22) u86 86) u93 93),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u1 Z206 1),(R u43 Z2248 43),Z4206,(R Z5717 u93 93)⟩,⟨(R Z772 u111 111),(R u49 Z2579 49),(R Z4704 u126 126),(R Z772 u111 111)⟩,⟨Z1411,(R u127 (R u107 Z3044 107) 127),(R (R (R Z5220 u22 22) u86 86) u126 126),Z1411⟩,⟨(R u40 Z1856 40),Z3581,(R (R Z5476 u22 22) u86 86),(R u40 Z1856 40)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R u45 Z2300 45),(R (R Z4350 u22 22) u86 86),(R Z5770 u96 96)⟩,⟨(R Z906 u22 22),Z2672,(R (R (R Z4964 u22 22) u86 86) u126 126),(R Z906 u22 22)⟩,⟨(R u90 Z1443 90),(R u45 Z3115 45),(R (R (R Z5325 u22 22) u86 86) u126 126),(R u90 Z1443 90)⟩,⟨(R Z1991 u104 104),Z3724,(R (R Z5503 u22 22) u86 86),(R Z1991 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u40 (R u8 Z2067 8) 40),Z3860,(R Z5567 u87 87)⟩,⟨(R u107 Z558 107),(R u109 (R u78 Z2364 78) 109),(R Z4508 u126 126),(R Z7060 u16 16)⟩,⟨(R u8 Z1209 8),(R u127 Z2821 127),(R (R Z5010 u93 93) u126 126),(R u8 Z1209 8)⟩,⟨Z1589,Z3307,(R (R (R (R Z5429 u22 22) u86 86) u87 87) u126 126),Z1589⟩⟩,⟨⟨(R u8 Z159 8),(R u43 Z2224 43),Z4076,(R Z5691 u126 126)⟩,⟨(R u94 (R u78 Z700 78) 94),(R u113 Z2516 113),Z4636,Z7743⟩,⟨(R u94 (R u90 Z1339 90) 94),(R u90 Z2982 90),(R Z5052 u126 126),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z1754,Z3496,(R (R (R (R Z5462 u22 22) u86 86) u93 93) u126 126),Z1754⟩⟩,⟨⟨Z300,(R u43 Z2252 43),Z4224,(R (R Z5723 u93 93) u126 126)⟩,⟨(R u78 Z804 78),(R u113 Z2617 113),(R (R Z4937 u22 22) u86 86),(R u78 Z804 78)⟩,⟨Z1419,(R Z3074 u64 64),Z5295,Z1419⟩,⟨Z1887,Z3615,(R (R Z5484 u22 22) u86 86),Z1887⟩⟩,⟨⟨(R u90 Z499 90),(R u109 Z2315 109),(R (R (R Z4364 u22 22) u86 86) u126 126),(R Z5826 u126 126)⟩,⟨Z971,Z2680,(R Z4972 u87 87),Z971⟩,⟨(R u90 Z1453 90),(R (R Z3180 u30 30) u64 64),(R Z5361 u126 126),(R u90 Z1453 90)⟩,⟨(R Z1995 u104 104),Z3758,(R (R Z5522 u87 87) u96 96),(R Z1995 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2048 u111 111),Z3764,(R (R Z5534 u87 87) u93 93)⟩,⟨Z512,(R u45 Z2330 45),(R (R Z4416 u87 87) u126 126),(R (R Z6289 u16 16) u64 64)⟩,⟨Z1039,(R u113 Z2713 113),(R Z4991 u93 93),Z1039⟩,⟨(R Z1489 u30 30),(R u127 Z3239 127),Z5403,(R Z1489 u30 30)⟩⟩,⟨⟨(R u65 Z70 65),(R u109 (R u107 Z2139 107) 109),Z3868,(R (R Z5582 u87 87) u126 126)⟩,⟨Z612,(R (R Z2458 u16 16) u64 64),(R Z4556 u96 96),(R Z7340 u16 16)⟩,⟨(R u8 Z1221 8),(R u40 Z2856 40),Z5022,(R u8 Z1221 8)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z3417,(R (R Z5449 u22 22) u86 86),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩⟩,⟨⟨Z187,(R u107 Z2232 107),Z4096,(R Z5700 u126 126)⟩,⟨(R u78 Z719 78),(R u49 Z2528 49),(R Z4668 u126 126),(R u78 Z719 78)⟩,⟨Z1360,Z2999,(R (R (R Z5212 u22 22) u86 86) u96 96),Z1360⟩,⟨Z1780,Z3553,(R (R (R Z5468 u22 22) u86 86) u96 96),Z1780⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u107 Z2273 107),Z4244,(R Z5735 u93 93)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2651,(R (R (R Z4956 u22 22) u86 86) u96 96),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1430,Z3099,(R (R Z5318 u22 22) u86 86),Z1430⟩,⟨(R u109 Z1924 109),Z3633,(R (R Z5494 u22 22) u86 86),(R u109 Z1924 109)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u40 Z2055 40),Z3810,(R (R (R Z5540 u87 87) u93 93) u126 126)⟩,⟨(R u43 Z531 43),(R u45 Z2335 45),Z4484,(R Z6772 u16 16)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z2781 u126 126),(R Z5000 u126 126),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1574,(R u127 (R Z3260 u111 111) 127),(R (R (R Z5422 u22 22) u86 86) u87 87),Z1574⟩⟩,⟨⟨(R u1 Z101 1),Z2178,Z3876,(R Z5659 u93 93)⟩,⟨Z617,(R Z2484 u111 111),(R Z4572 u96 96),(R (R Z7361 u16 16) u64 64)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z2942,Z5030,(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3437,(R (R (R Z5455 u22 22) u86 86) u93 93),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R Z192 u72 72),(R u43 Z2245 43),(R (R Z4194 u22 22) u86 86),(R (R Z5709 u93 93) u96 96)⟩,⟨(R Z748 u16 16),(R u113 Z2556 113),(R Z4688 u126 126),(R Z748 u16 16)⟩,⟨Z1392,(R u127 (R u107 Z3037 107) 127),(R (R Z5217 u22 22) u86 86),Z1392⟩,⟨Z1840,Z3572,(R (R Z5473 u22 22) u86 86),Z1840⟩⟩,⟨⟨Z455,(R u107 Z2277 107),(R (R (R Z4326 u22 22) u86 86) u93 93),(R Z5757 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2667,(R (R Z4961 u22 22) u86 86),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1437 u26 26),Z3103,(R (R Z5322 u22 22) u86 86),(R Z1437 u26 26)⟩,⟨Z1949,Z3710,(R (R Z5499 u22 22) u86 86),Z1949⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u40 (R u8 Z2062 8) 40),Z3854,(R (R Z5557 u87 87) u126 126)⟩,⟨(R u107 Z554 107),(R u109 (R u78 Z2359 78) 109),Z4498,(R Z6847 u64 64)⟩,⟨Z1173,Z2797,(R Z5006 u93 93),Z1173⟩,⟨Z1580,(R u127 Z3295 127),(R (R (R Z5426 u22 22) u86 86) u87 87),Z1580⟩⟩,⟨⟨(R u65 Z130 65),(R u43 Z2213 43),Z4056,(R (R Z5670 u96 96) u126 126)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u113 Z2506 113),Z4604,Z7589⟩,⟨(R u90 Z1284 90),Z2958,Z5038,(R u90 Z1284 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3463,(R (R (R Z5459 u22 22) u86 86) u93 93),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u65 Z221 65),(R u43 Z2249 43),Z4208,(R Z5718 u93 93)⟩,⟨(R Z773 u111 111),(R u49 Z2591 49),(R Z4716 u126 126),(R Z773 u111 111)⟩,⟨Z1412,(R u107 Z3045 107),Z5254,Z1412⟩,⟨Z1867,Z3589,(R (R Z5477 u22 22) u86 86),Z1867⟩⟩,⟨⟨(R u78 Z492 78),(R u45 Z2301 45),(R (R Z4351 u22 22) u86 86),(R (R Z5777 u96 96) u126 126)⟩,⟨Z936,Z2673,(R (R Z4968 u87 87) u93 93),Z936⟩,⟨Z1447,(R u45 Z3125 45),(R Z5335 u87 87),Z1447⟩,⟨(R Z1992 u104 104),Z3733,(R (R (R Z5504 u22 22) u86 86) u126 126),(R Z1992 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u40 (R u8 Z2068 8) 40),Z3861,(R (R Z5570 u87 87) u126 126)⟩,⟨Z559,(R u45 (R u43 Z2383 43) 45),(R Z4520 u93 93),(R Z7157 u64 64)⟩,⟨Z1210,(R u127 Z2827 127),(R Z5012 u96 96),Z1210⟩,⟨(R u127 Z1617 127),(R (R Z3316 u96 96) u126 126),(R (R (R Z5443 u22 22) u86 86) u93 93),(R u127 Z1617 127)⟩⟩,⟨⟨Z161,(R u43 Z2225 43),(R Z4078 u93 93),Z5693⟩,⟨(R u78 Z708 78),(R u113 Z2518 113),Z4640,Z7746⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u90 Z2987 90),(R (R Z5193 u22 22) u86 86),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z1768,Z3500,(R (R (R Z5464 u22 22) u86 86) u96 96),Z1768⟩⟩,⟨⟨(R u8 Z308 8),(R u107 Z2269 107),Z4228,(R Z5726 u93 93)⟩,⟨(R u78 Z807 78),Z2626,(R Z4950 u126 126),(R u78 Z807 78)⟩,⟨Z1420,(R Z3075 u64 64),(R (R (R Z5313 u22 22) u86 86) u87 87),Z1420⟩,⟨Z1890,Z3616,(R (R Z5485 u22 22) u86 86),Z1890⟩⟩,⟨⟨(R u90 Z501 90),(R u109 Z2316 109),(R (R Z4384 u87 87) u96 96),Z5838⟩,⟨(R Z985 u87 87),(R u49 Z2687 49),(R Z4973 u87 87),(R Z985 u87 87)⟩,⟨(R u90 Z1454 90),(R (R Z3181 u30 30) u64 64),(R Z5365 u93 93),(R u90 Z1454 90)⟩,⟨(R (R Z2043 u104 104) u111 111),Z3759,(R Z5527 u87 87),(R (R Z2043 u104 104) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u40 Z2050 40),Z3774,(R (R Z5535 u87 87) u93 93)⟩,⟨(R u43 Z519 43),(R u45 Z2331 45),(R Z4470 u93 93),(R (R Z6291 u16 16) u64 64)⟩,⟨Z1041,Z2734,Z4994,Z1041⟩,⟨(R Z1490 u30 30),(R u127 Z3246 127),(R Z5406 u126 126),(R Z1490 u30 30)⟩⟩,⟨⟨(R u65 Z71 65),(R u109 (R u107 Z2140 107) 109),Z3873,(R (R Z5653 u93 93) u96 96)⟩,⟨Z614,Z2480,(R Z4560 u96 96),(R (R Z7342 u16 16) u64 64)⟩,⟨(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R u40 Z2859 40),Z5023,(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z3432,(R (R Z5450 u22 22) u86 86),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R Z188 u72 72),(R (R u107 Z2241 107) u111 111),Z4104,Z5702⟩,⟨Z724,(R u49 Z2531 49),Z4676,Z724⟩,⟨Z1383,(R u43 Z3009 43),(R (R Z5213 u22 22) u86 86),Z1383⟩,⟨Z1781,Z3555,(R (R (R Z5469 u22 22) u86 86) u96 96),Z1781⟩⟩,⟨⟨(R Z348 u72 72),(R u107 Z2274 107),(R Z4248 u126 126),(R Z5738 u93 93)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2659,(R (R Z4957 u22 22) u86 86),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1431,Z3100,(R (R Z5319 u22 22) u86 86),Z1431⟩,⟨(R u109 Z1925 109),Z3668,(R (R Z5495 u22 22) u86 86),(R u109 Z1925 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u40 (R u8 Z2056 8) 40),Z3823,(R (R Z5543 u87 87) u96 96)⟩,⟨(R u107 Z545 107),(R u45 Z2337 45),Z4488,(R (R Z6778 u16 16) u64 64)⟩,⟨Z1151,(R (R Z2782 u86 86) u126 126),(R Z5003 u93 93),Z1151⟩,⟨Z1575,(R u127 (R Z3261 u111 111) 127),(R (R (R Z5423 u22 22) u86 86) u87 87),Z1575⟩⟩,⟨⟨(R u65 Z115 65),Z2202,Z3878,(R (R Z5661 u93 93) u126 126)⟩,⟨(R u45 Z631 45),(R (R Z2485 u104 104) u111 111),(R Z4576 u96 96),(R (R Z7382 u16 16) u64 64)⟩,⟨(R Z1278 u26 26),Z2946,Z5032,(R Z1278 u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3439,(R (R (R Z5456 u22 22) u86 86) u93 93),(R u49 (R u1 Z1697 1) 49)⟩⟩,⟨⟨(R Z193 u72 72),(R u43 Z2246 43),(R (R Z4196 u22 22) u86 86),(R (R Z5711 u93 93) u96 96)⟩,⟨(R Z749 u16 16),(R u49 Z2576 49),Z4696,(R Z749 u16 16)⟩,⟨Z1409,(R u107 Z3041 107),(R (R Z5218 u22 22) u86 86),Z1409⟩,⟨(R u40 Z1843 40),Z3575,(R (R Z5474 u22 22) u86 86),(R u40 Z1843 40)⟩⟩,⟨⟨Z459,(R u107 Z2278 107),(R (R (R Z4328 u22 22) u86 86) u93 93),(R (R Z5759 u96 96) u126 126)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2669,(R (R Z4962 u22 22) u86 86),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 Z1441 90),Z3104,(R (R Z5323 u22 22) u86 86),(R u90 Z1441 90)⟩,⟨Z1962,Z3716,(R (R Z5500 u22 22) u86 86),Z1962⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u40 (R u8 Z2064 8) 40),Z3858,(R Z5561 u87 87)⟩,⟨(R u107 Z556 107),(R u109 Z2360 109),Z4500,(R Z6900 u64 64)⟩,⟨Z1201,(R u127 Z2815 127),(R Z5007 u93 93),Z1201⟩,⟨Z1584,(R u127 Z3296 127),(R (R (R Z5427 u22 22) u86 86) u87 87),Z1584⟩⟩,⟨⟨Z141,(R u43 Z2214 43),(R (R Z4062 u22 22) u86 86),(R Z5678 u126 126)⟩,⟨(R u109 (R u78 Z651 78) 109),(R u113 Z2507 113),Z4612,Z7644⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z2971 u26 26),Z5043,(R u94 (R u90 Z1334 90) 94)⟩,⟨Z1731,Z3465,(R (R (R Z5460 u22 22) u86 86) u93 93),Z1731⟩⟩,⟨⟨(R u65 Z232 65),(R u43 Z2250 43),(R Z4216 u96 96),(R Z5719 u93 93)⟩,⟨(R Z774 u111 111),(R u113 Z2614 113),(R Z4724 u126 126),(R Z774 u111 111)⟩,⟨Z1413,Z3052,(R Z5261 u93 93),Z1413⟩,⟨(R Z1884 u104 104),Z3591,(R (R Z5478 u22 22) u86 86),(R Z1884 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R u45 Z2311 45),(R (R Z4352 u22 22) u86 86),(R (R Z5784 u96 96) u126 126)⟩,⟨Z941,Z2674,(R Z4970 u87 87),Z941⟩,⟨Z1448,(R u127 (R u109 Z3143 109) 127),(R (R Z5338 u87 87) u126 126),Z1448⟩,⟨(R Z1993 u104 104),Z3735,(R (R (R Z5506 u22 22) u86 86) u126 126),(R Z1993 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u40 (R u8 Z2069 8) 40),Z3863,(R (R Z5575 u87 87) u126 126)⟩,⟨Z565,(R u45 (R u43 Z2393 43) 45),(R Z4528 u93 93),Z7249⟩,⟨(R u8 Z1218 8),(R u127 Z2830 127),(R Z5014 u96 96),(R u8 Z1218 8)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z3323,(R (R (R Z5444 u22 22) u86 86) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩⟩,⟨⟨Z175,(R u107 Z2228 107),(R Z4084 u96 96),Z5694⟩,⟨(R u94 (R u78 Z709 78) 94),(R u113 Z2521 113),Z4652,(R Z7747 u64 64)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R u90 Z2988 90),(R (R (R Z5208 u22 22) u86 86) u87 87),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z1772,Z3517,(R (R (R Z5465 u22 22) u86 86) u96 96),Z1772⟩⟩,⟨⟨(R u8 Z309 8),(R u107 Z2270 107),Z4232,(R Z5727 u93 93)⟩,⟨(R u78 Z816 78),Z2645,(R (R (R Z4952 u22 22) u86 86) u87 87),(R u78 Z816 78)⟩,⟨Z1421,Z3076,(R (R Z5315 u22 22) u86 86),Z1421⟩,⟨(R u45 Z1892 45),Z3618,(R (R (R Z5486 u22 22) u86 86) u126 126),(R u45 Z1892 45)⟩⟩,⟨⟨(R u78 Z503 78),(R u109 Z2325 109),(R Z4396 u87 87),(R Z5841 u126 126)⟩,⟨Z989,(R u49 Z2688 49),(R Z4974 u87 87),Z989⟩,⟨(R u90 Z1455 90),(R (R Z3182 u30 30) u64 64),(R Z5368 u93 93),(R u90 Z1455 90)⟩,⟨(R (R Z2044 u104 104) u111 111),Z3760,(R Z5528 u87 87),(R (R Z2044 u104 104) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u40 (R u8 Z2053 8) 40),Z3794,(R (R Z5537 u87 87) u93 93)⟩,⟨(R u43 Z522 43),(R u45 Z2332 45),(R Z4472 u93 93),(R Z6490 u64 64)⟩,⟨Z1057,Z2748,Z4997,Z1057⟩,⟨Z1572,(R u127 Z3252 127),(R (R (R Z5419 u22 22) u86 86) u87 87),Z1572⟩⟩,⟨⟨(R u1 Z91 1),(R u109 (R u107 Z2141 107) 109),Z3874,(R Z5655 u93 93)⟩,⟨Z615,(R (R Z2482 u104 104) u111 111),(R Z4564 u96 96),(R Z7354 u16 16)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),Z2888,Z5025,(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R (R Z1650 u16 16) u64 64),Z3433,(R (R Z5451 u22 22) u86 86),(R (R Z1650 u16 16) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),Z2242,Z4108,(R Z5703 u126 126)⟩,⟨(R Z746 u16 16),(R u113 Z2553 113),Z4680,(R Z746 u16 16)⟩,⟨Z1384,(R u127 (R u107 Z3031 107) 127),(R (R Z5214 u22 22) u86 86),Z1384⟩,⟨(R u107 Z1815 107),Z3557,(R (R (R Z5470 u22 22) u86 86) u96 96),(R u107 Z1815 107)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u107 Z2275 107),Z4296,(R (R Z5741 u93 93) u126 126)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2661,(R (R Z4958 u22 22) u86 86),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1432,Z3101,(R (R Z5320 u22 22) u86 86),Z1432⟩,⟨(R u109 Z1931 109),Z3707,(R (R Z5496 u22 22) u86 86),(R u109 Z1931 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u40 (R u8 Z2058 8) 40),Z3843,(R (R Z5547 u87 87) u96 96)⟩,⟨(R u107 Z548 107),(R u109 Z2356 109),Z4492,Z6824⟩,⟨Z1154,(R (R Z2784 u86 86) u126 126),(R Z5004 u93 93),Z1154⟩,⟨Z1577,(R u127 (R Z3262 u111 111) 127),(R (R (R Z5424 u22 22) u86 86) u87 87),Z1577⟩⟩,⟨⟨(R u65 Z118 65),Z2203,Z3879,(R Z5663 u96 96)⟩,⟨(R u45 Z633 45),(R (R Z2486 u104 104) u111 111),(R (R Z4584 u96 96) u126 126),(R Z7393 u16 16)⟩,⟨(R Z1279 u26 26),Z2947,(R Z5034 u126 126),(R Z1279 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3460,(R (R (R Z5457 u22 22) u86 86) u93 93),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u1 Z200 1),(R u43 Z2247 43),(R Z4200 u87 87),(R (R (R Z5715 u93 93) u96 96) u126 126)⟩,⟨Z756,(R u49 Z2578 49),Z4700,Z756⟩,⟨Z1410,(R u127 (R u107 Z3042 107) 127),(R (R Z5219 u22 22) u86 86),Z1410⟩,⟨Z1853,Z3578,(R (R Z5475 u22 22) u86 86),Z1853⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R u45 Z2298 45),(R (R Z4349 u22 22) u86 86),(R (R Z5766 u96 96) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2671,(R (R Z4963 u22 22) u86 86),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 Z1442 90),Z3105,(R (R Z5324 u22 22) u86 86),(R u90 Z1442 90)⟩,⟨(R Z1990 u104 104),Z3719,(R (R (R Z5501 u22 22) u86 86) u126 126),(R Z1990 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u40 (R u8 Z2065 8) 40),Z3859,(R (R Z5564 u87 87) u126 126)⟩,⟨(R u107 Z557 107),(R u109 (R u78 Z2362 78) 109),Z4504,(R Z7058 u16 16)⟩,⟨Z1206,(R u127 Z2818 127),(R Z5008 u93 93),Z1206⟩,⟨Z1586,(R u127 Z3298 127),(R (R (R Z5428 u22 22) u86 86) u87 87),Z1586⟩⟩,⟨⟨(R u8 Z158 8),(R u43 Z2218 43),(R (R Z4064 u22 22) u86 86),(R Z5685 u126 126)⟩,⟨(R u109 (R u78 Z653 78) 109),(R u113 Z2509 113),(R Z4616 u126 126),(R Z7666 u64 64)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u90 Z2976 90),(R Z5045 u126 126),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z1742,Z3467,(R (R (R Z5461 u22 22) u86 86) u93 93),Z1742⟩⟩,⟨⟨(R u78 Z282 78),(R u43 Z2251 43),Z4220,(R Z5720 u93 93)⟩,⟨(R Z776 u111 111),(R u113 Z2616 113),(R (R Z4922 u22 22) u86 86),(R Z776 u111 111)⟩,⟨Z1418,(R Z3073 u64 64),Z5292,Z1418⟩,⟨(R Z1885 u104 104),Z3614,(R (R (R Z5479 u22 22) u86 86) u126 126),(R Z1885 u104 104)⟩⟩,⟨⟨(R u78 Z498 78),(R u45 Z2312 45),(R (R (R Z4362 u22 22) u86 86) u126 126),(R Z5805 u126 126)⟩,⟨Z959,Z2679,(R Z4971 u87 87),Z959⟩,⟨Z1449,(R u127 (R u109 Z3145 109) 127),Z5358,Z1449⟩,⟨Z1994,Z3756,(R (R Z5521 u87 87) u93 93),Z1994⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 (R u43 Z2103 43) 45),Z3864,(R Z5577 u87 87)⟩,⟨(R Z588 u16 16),(R u45 (R u43 Z2395 43) 45),(R Z4536 u93 93),(R Z7333 u16 16)⟩,⟨Z1219,Z2840,(R Z5017 u96 96),Z1219⟩,⟨(R (R Z1646 u16 16) u30 30),Z3328,(R (R Z5445 u22 22) u86 86),(R (R Z1646 u16 16) u30 30)⟩⟩,⟨⟨Z177,(R u107 Z2229 107),Z4088,(R Z5696 u126 126)⟩,⟨(R u94 (R u78 Z711 78) 94),(R u49 Z2524 49),Z4656,(R Z7753 u64 64)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u90 Z2992 90),(R (R Z5210 u22 22) u86 86),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z1775,Z3521,(R (R (R Z5466 u22 22) u86 86) u96 96),Z1775⟩⟩,⟨⟨Z314,(R u107 Z2271 107),Z4236,(R (R Z5730 u93 93) u126 126)⟩,⟨(R (R Z828 u72 72) u96 96),Z2646,(R (R Z4954 u22 22) u86 86),(R (R Z828 u72 72) u96 96)⟩,⟨Z1422,(R Z3077 u64 64),(R (R (R Z5316 u22 22) u86 86) u93 93),Z1422⟩,⟨Z1913,Z3619,(R (R Z5491 u22 22) u86 86),Z1913⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R u109 Z2327 109),(R Z4400 u87 87),(R Z5858 u126 126)⟩,⟨Z996,(R u113 Z2708 113),(R Z4975 u87 87),Z996⟩,⟨Z1459,(R Z3183 u30 30),(R (R Z5371 u93 93) u126 126),Z1459⟩,⟨(R (R Z2046 u104 104) u111 111),Z3762,(R (R Z5530 u87 87) u126 126),(R (R Z2046 u104 104) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13066 ok13066)
