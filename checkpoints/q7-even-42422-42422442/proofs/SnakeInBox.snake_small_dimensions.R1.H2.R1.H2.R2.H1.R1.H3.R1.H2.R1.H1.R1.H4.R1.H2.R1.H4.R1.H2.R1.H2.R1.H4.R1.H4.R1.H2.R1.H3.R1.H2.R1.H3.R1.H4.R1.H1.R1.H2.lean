import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s40528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108807751488355205487820840) (lf 7231754255613330292744) (lf 57349)) (node (lf 1269899) (lf 3539285) (lf 792726996932493354) (lf 1269899)) (node (lf 132504104607919) (lf 8264898033328603856920) (lf 132504104607919) (lf 132504104607919)) (node (lf 128107132035209) (lf 102262634922036) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 40133852274697) (lf 8855513644349823500462) (lf 666609714691473420) (lf 40133852274697)) (node (lf 30239724216359) (lf 79173293465616) (lf 1071984262045827132) (lf 30239724216359)) (node (lf 93696104730989123407855638) (lf 783713200071098398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192783) (lf 954865383637680186) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 43432789794823) (lf 2048244) (lf 738668408241160206) (lf 43432789794823)) (node (lf 6789194545579406164104) (lf 1080971125435793466) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015911211163) (lf 864783491727261736) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 112158642733132) (lf 1777875) (lf 1777875))) (node (node (lf 10134659219) (lf 3309861) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 34637770743823) (lf 756683910691487760) (lf 34637770743823) (lf 34637770743823)) (node (lf 35738222010417) (lf 8265042159511796252716) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 950373881590972452) (lf 843877) (lf 843877)))) (node (node (node (lf 1335431) (lf 1080992019110232232) (lf 738665109706276872) (lf 1335431)) (node (lf 10551960982613777367054) (lf 3195235) (lf 1098971775351881770) (lf 10551960982613777367054)) (node (lf 8855301943827497287824) (lf 954846689523826712) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15772246155) (lf 112158642372660) (lf 15772246155) (lf 15772246155))) (node (node (lf 110512261243017) (lf 132507191877809) (lf 747674507984289804) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 918841536971112478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912858316945) (lf 7822338327135587500096) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 113811198828687) (lf 3162371) (lf 6789203537927871021070) (lf 113811198828687)) (node (lf 102816082665643) (lf 107215269593152) (lf 102816082665643) (lf 102816082665643)) (node (lf 1423172670715281460) (lf 864783495485456424) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 6510288981) (lf 123153759010912) (lf 6510288981) (lf 6510288981))) (node (node (lf 117108257235091) (lf 3178801) (lf 6789194542823244169252) (lf 117108257235091)) (node (lf 131404458762415) (lf 900799095143563280) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734412161093) (lf 1080958476622889004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 950373881993625642) (lf 1990887) (lf 1990887)))) (node (node (node (lf 2483200005) (lf 1925325) (lf 792708305234821128) (lf 2483200005)) (node (lf 1843345) (lf 3178869) (lf 1071953475719888944) (lf 1843345)) (node (lf 837769598262853778) (lf 8855301930079440338968) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 13758980237) (lf 837769594705231926) (lf 13758980237) (lf 13758980237))) (node (node (lf 10403045515) (lf 66528306159701) (lf 7674638245168773726220) (lf 10403045515)) (node (lf 26940786647049) (lf 94566053601324) (lf 26940786647049) (lf 26940786647049)) (node (lf 66524279136281) (lf 900806794946347038) (lf 66524279136281) (lf 66524279136281)) (node (lf 8855378520966094717072) (lf 1008911878103760960) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 44533509398541) (lf 3391755) (lf 6789140490831622602772) (lf 44533509398541)) (node (lf 24741897609229) (lf 116561319755860) (lf 24741897609229) (lf 24741897609229)) (node (lf 69823216705591) (lf 1080956278002286632) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 1004392886252634124) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 12282224791) (lf 3178813) (lf 855774093315112996) (lf 12282224791)) (node (lf 8781505959783715618958) (lf 864770301345923088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6912811079) (lf 837765196256067630) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 1071972721602969648) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 2617368583) (lf 69826438324303) (lf 7231979435594699227144) (lf 2617368583)) (node (lf 55528357437477) (lf 3506559) (lf 1044936275599523896) (lf 55528357437477)) (node (lf 33538930286613) (lf 1008889887468552216) (lf 33538930286613) (lf 33538930286613)) (node (lf 113813078204559) (lf 100064014827574) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 11610988683) (lf 16577781943) (lf 7674701295563557027852) (lf 11610988683)) (node (lf 101716705222823) (lf 8053489699) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115288604825) (lf 6862963506918730334248) (lf 106115288604825) (lf 106115288604825)) (node (lf 102762974708232082422267924) (lf 1008916276150272072) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 114910844559503) (lf 3375385) (lf 8781442893991406600212) (lf 114910844559503)) (node (lf 11611185293) (lf 8264825971336519286800) (lf 11611185293) (lf 11611185293)) (node (lf 105015911309471) (lf 8855256905078282829868) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 1004407180038225934) (lf 2056347) (lf 2056347))) (node (node (lf 10268876937) (lf 3293511) (lf 6789194543922755797030) (lf 10268876937)) (node (lf 62126769446953) (lf 8265096187314162008080) (lf 62126769446953) (lf 62126769446953)) (node (lf 57729796874249) (lf 954858786567913518) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 116011630624828) (lf 16040927463) (lf 16040927463))))) (node (node (node (node (lf 155655) (lf 108807751488355205353373736) (lf 6493893499862860808200) (lf 155655)) (node (lf 12550660251) (lf 3359067) (lf 8560081977201117233194) (lf 12550660251)) (node (lf 132503030833321) (lf 7600833261072361553944) (lf 132503030833321) (lf 132503030833321)) (node (lf 8560226109437932765320) (lf 927847081589604404) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 79791760605864921497911300) (lf 1974385) (lf 6493992581253686394892) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 878307490654584856) (lf 8560172060188781084734) (lf 88859811120682653817520134)) (node (lf 101717107957927) (lf 8264925058224903012382) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418185) (lf 1008908579568877626) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 96216999387275) (lf 8523735103) (lf 6789149494732342476814) (lf 96216999387275)) (node (lf 8560118009301034123400) (lf 107214866989114) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 855786745484361882) (lf 92367432876072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777815) (lf 1008919574685155406) (lf 1777815) (lf 1777815))) (node (node (lf 12013756563) (lf 3227943) (lf 7674593222366639472676) (lf 12013756563)) (node (lf 61027123585063) (lf 8855211853688846254096) (lf 61027123585063) (lf 61027123585063)) (node (lf 11806208975238779568176) (lf 918828890037256236) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 765703201688469542) (lf 876647) (lf 876647)))) (node (node (node (lf 1597579) (lf 7449960491) (lf 8560027915313891016712) (lf 1597579)) (node (lf 12819095695) (lf 3178857) (lf 8560226092389193351210) (lf 12819095695)) (node (lf 32439284424723) (lf 83571339853848) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535388872717) (lf 1008922871206674484) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 7379454317793297612932) (lf 132506789224625) (lf 765688906493804556) (lf 7379454317793297612932)) (node (lf 1384489) (lf 107212987891742) (lf 1384489) (lf 1384489)) (node (lf 9076626847213796245654) (lf 7084387480700872769566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353743) (lf 918839885556187200) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 7600842271574581174410) (lf 3252619) (lf 9002839848374808018958) (lf 7600842271574581174410)) (node (lf 102816082649227) (lf 109964249989192) (lf 102816082649227) (lf 102816082649227)) (node (lf 1564735) (lf 8265042157312772997160) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 1004393985495842824) (lf 6510288969) (lf 6510288969))) (node (node (lf 117108257235077) (lf 3195187) (lf 7674638258362913259556) (lf 117108257235077)) (node (lf 131403384971431) (lf 79173293342736) (lf 131403384971431) (lf 131403384971431)) (node (lf 117111747322053) (lf 837765192095268910) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 950360688256548912) (lf 1925315) (lf 1925315)))) (node (node (node (lf 10000343173) (lf 16175112365) (lf 801715504489578504) (lf 10000343173)) (node (lf 15101075601) (lf 3309941) (lf 828760191998033970) (lf 15101075601)) (node (lf 8929061901273685835922) (lf 900803496814116888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 936861435992506508) (lf 900819989085880374) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 13624500363) (lf 13724918087124272316468) (lf 801717703512834060) (lf 13624500363)) (node (lf 57727112224777) (lf 107214061076526) (lf 57727112224777) (lf 57727112224777)) (node (lf 31339638497305) (lf 918821193858514974) (lf 31339638497305) (lf 31339638497305)) (node (lf 696403) (lf 7600977402648716738632) (lf 696403) (lf 696403))) (node (node (lf 10035389090457605750796) (lf 3162383) (lf 8781388850795878055956) (lf 10035389090457605750796)) (node (lf 33538393350157) (lf 123158389522528) (lf 33538393350157) (lf 33538393350157)) (node (lf 34638307647519) (lf 7084333445201925619756) (lf 34638307647519) (lf 34638307647519)) (node (lf 680011) (lf 950360685840629772) (lf 680011) (lf 680011))) (node (node (lf 31337759285257) (lf 3244351) (lf 1071946878650122276) (lf 31337759285257)) (node (lf 35737416622125) (lf 8855337954478412857360) (lf 35737416622125) (lf 35737416622125)) (node (lf 15503794375) (lf 8855301942174068244526) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 116010825252920) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 13355786375) (lf 110620845065368920025317422) (lf 7674728314962298044424) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 878304191582781456) (lf 882809985133166652) (lf 88255274414894044227608610)) (node (lf 64325255864341) (lf 83571340410904) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191291231262545068174) (lf 8265006138411358617658) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 13758505101) (lf 66528306077753) (lf 8560226075896518934540) (lf 13758505101)) (node (lf 128105521160359) (lf 10939777076) (lf 128105521160359) (lf 128105521160359)) (node (lf 864792845495894168) (lf 774711503340535848) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 972894631594852500) (lf 8265069198701746569292) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 11879456909) (lf 3490073) (lf 9002812830075578630164) (lf 11879456909)) (node (lf 34637904994347) (lf 6420178585559972954128) (lf 34637904994347) (lf 34637904994347)) (node (lf 864796144299327662) (lf 8264979109117012951084) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241820749) (lf 950349691261059092) (lf 6241820749) (lf 6241820749))) (node (node (lf 119309428007061) (lf 3375437) (lf 801731997163995174) (lf 119309428007061)) (node (lf 91882494649641645491191848) (lf 1008885489422041104) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912455614661) (lf 1080959576134516782) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 127558314950716) (lf 16577847527) (lf 16577847527))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132506789388489) (lf 6051198663690790535176) (lf 77978150488493595035746308)) (node (lf 1269901) (lf 3375457) (lf 7010564482205951082538) (lf 1269901)) (node (lf 106114751733905) (lf 774702706844860440) (lf 106114751733905) (lf 106114751733905)) (node (lf 1663051) (lf 105561169854516) (lf 1663051) (lf 1663051))) (node (node (lf 92919001325703) (lf 7584210993) (lf 7010501415318493364236) (lf 92919001325703)) (node (lf 127005338443943) (lf 107212585238552) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015777091735) (lf 837756396002246686) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843418129) (lf 7527172407557188288576) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 96217938927759) (lf 8523817025) (lf 765690006005432334) (lf 96217938927759)) (node (lf 32438747488267) (lf 927847087293972544) (lf 32438747488267) (lf 32438747488267)) (node (lf 1126002723126591642) (lf 819747499614322728) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827015) (lf 8855446078252865290324) (lf 1827015) (lf 1827015))) (node (node (lf 46730922074131) (lf 3457321) (lf 6567806592340562624548) (lf 46730922074131)) (node (lf 97318524510375) (lf 6715398548333900709904) (lf 97318524510375) (lf 97318524510375)) (node (lf 12953526449) (lf 927836089292013612) (lf 12953526449) (lf 12953526449)) (node (lf 876611) (lf 91265035632678) (lf 876611) (lf 876611)))) (node (node (node (lf 1089541) (lf 1925291) (lf 747672308961034248) (lf 1089541)) (node (lf 1581215) (lf 3342697) (lf 7674647272159237783600) (lf 1581215)) (node (lf 92487031319406406334308386) (lf 819738703521300504) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12248998395249496195084) (lf 123153356161076) (lf 12248998395249496195084) (lf 12248998395249496195084))) (node (node (lf 1006739467) (lf 7852679219) (lf 8560054939110678544396) (lf 1006739467)) (node (lf 57727112241189) (lf 878307491728326696) (lf 57727112241189) (lf 57727112241189)) (node (lf 35737953558581) (lf 837756400565698590) (lf 35737953558581) (lf 35737953558581)) (node (lf 132506252353741) (lf 927847084408291392) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 9346855575561) (lf 3318163) (lf 1044913185855340558) (lf 9346855575561)) (node (lf 8633859947400709554314) (lf 1080976073842098252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823350956091) (lf 918826691014000680) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973286937) (lf 122604673794056) (lf 5973286937) (lf 5973286937))) (node (node (lf 2080579607) (lf 3359031) (lf 6789203550022498926628) (lf 2080579607)) (node (lf 105015105872015) (lf 837748703581650960) (lf 105015105872015) (lf 105015105872015)) (node (lf 125908377182341) (lf 1080959575597154350) (lf 125908377182341) (lf 125908377182341)) (node (lf 1597603) (lf 950363986791481392) (lf 1597603) (lf 1597603)))) (node (node (node (lf 11074117765) (lf 1876173) (lf 7010591485112017682440) (lf 11074117765)) (node (lf 352291) (lf 3424633) (lf 882803388063383602) (lf 352291)) (node (lf 64325255864371) (lf 918817894920978456) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 8265096208204882935862) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 42332338626571) (lf 16443662549) (lf 8781478918390379118604) (lf 42332338626571)) (node (lf 57728185999369) (lf 107214061633582) (lf 57728185999369) (lf 57728185999369)) (node (lf 66524816023593) (lf 954849990877544478) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728707) (lf 918844283602698312) (lf 1728707) (lf 1728707))) (node (node (lf 9731956877) (lf 3440913) (lf 765693304540315668) (lf 9731956877)) (node (lf 97318390292621) (lf 131954482544752) (lf 97318390292621) (lf 97318390292621)) (node (lf 96114251527134608856891438) (lf 819749693805723692) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1827019) (lf 1004392886386851854) (lf 1827019) (lf 1827019))) (node (node (lf 84628054252196339615170568) (lf 3506497) (lf 7674728330355460833316) (lf 84628054252196339615170568)) (node (lf 62125695688721) (lf 8265060158517142978576) (lf 62125695688721) (lf 62125695688721)) (node (lf 15503777927) (lf 8265042160611307880494) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 882806687604965432) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 11208417415) (lf 132507192090831) (lf 9002947931467330224136) (lf 11208417415)) (node (lf 95119098552453) (lf 878307490117713936) (lf 1098982770468175932) (lf 95119098552453)) (node (lf 64324987297813) (lf 7600815249972386922526) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 900822188511789114) (lf 1712209) (lf 1712209))) (node (node (lf 7527046280383705464964) (lf 2056315) (lf 6124985643284297842702) (lf 7527046280383705464964)) (node (lf 128104984289445) (lf 107214598504502) (lf 128104984289445) (lf 128104984289445)) (node (lf 34638710399019) (lf 7379481348182792060968) (lf 34638710399019) (lf 34638710399019)) (node (lf 729159) (lf 8265096220299510841420) (lf 729159) (lf 729159))) (node (node (lf 14026940553) (lf 3440927) (lf 855765297222090772) (lf 14026940553)) (node (lf 26941189316623) (lf 711647914015047696) (lf 26941189316623) (lf 26941189316623)) (node (lf 860289795624386718) (lf 7379562415175108132908) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 778271) (lf 950356289404665892) (lf 778271) (lf 778271))) (node (node (lf 119309428007049) (lf 3359055) (lf 882796790993616934) (lf 119309428007049)) (node (lf 91882494649641645356941328) (lf 79173293899792) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 128106595147913) (lf 864791188308672564) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1071979319612260414) (lf 15503777959) (lf 15503777959))))) (node (node (node (node (lf 1335429) (lf 1080992019110461640) (lf 6125057697579801018376) (lf 1335429)) (node (lf 1302559) (lf 3490145) (lf 882798990016872490) (lf 1302559)) (node (lf 7084346957107568115856) (lf 837753097467363352) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15772262603) (lf 109959216431156) (lf 15772262603) (lf 15772262603))) (node (node (lf 110512261111941) (lf 16175194345) (lf 8781388846397831544844) (lf 110512261111941)) (node (lf 100617059360903) (lf 837759151492251678) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015642841239) (lf 1008893184392462366) (lf 105015642841239) (lf 105015642841239)) (node (lf 62128917192721) (lf 8855337980866691924032) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 113810124955787) (lf 8121098337) (lf 6789194530728616263694) (lf 113810124955787)) (node (lf 90068884532267570048622626) (lf 1008913531800387648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 33539064504365) (lf 7527136365566029725736) (lf 33539064504365) (lf 33539064504365)) (node (lf 1630359) (lf 1080980467258097748) (lf 1630359) (lf 1630359))) (node (node (lf 10182836929063844724740) (lf 3260715) (lf 7674611236765148987428) (lf 10182836929063844724740)) (node (lf 105015240155303) (lf 783705508053106704) (lf 105015240155303) (lf 105015240155303)) (node (lf 1614019) (lf 954857687458938924) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1044957720237375526) (lf 1990885) (lf 1990885)))) (node (node (node (lf 4630585349) (lf 16846250155) (lf 765686707470549000) (lf 4630585349)) (node (lf 1253521) (lf 3260783) (lf 855780690384879664) (lf 1253521)) (node (lf 102816619585683) (lf 7379562404179991855128) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027432139) (lf 8456699956) (lf 14027432139) (lf 14027432139))) (node (node (lf 9597722763) (lf 16577880243) (lf 6789194529629104635916) (lf 9597722763)) (node (lf 31338833174537) (lf 878307491996762156) (lf 31338833174537) (lf 31338833174537)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709085524113) (lf 954868682172563520) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 44531361898505) (lf 3547567) (lf 8781587005880947834894) (lf 44531361898505)) (node (lf 26941055131685) (lf 1008919579315667022) (lf 26941055131685) (lf 26941055131685)) (node (lf 69823350956079) (lf 8855446054063609479208) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564368537) (lf 1004417075240370184) (lf 14564368537) (lf 14564368537))) (node (node (lf 12282175639) (lf 3178809) (lf 828752495416639524) (lf 12282175639)) (node (lf 7010555477762724118670) (lf 7600923328666862616592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8412670170696942895236) (lf 819750797746552878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 950373882396278832) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 13221798021) (lf 1957999) (lf 936823494652952584) (lf 13221798021)) (node (lf 1400995) (lf 3219847) (lf 1098976173398392882) (lf 1400995)) (node (lf 29140480991253) (lf 8265096191712208519192) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967755) (lf 1008906380142968886) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 9887797105876965343236) (lf 8523817079) (lf 936825693676208140) (lf 9887797105876965343236)) (node (lf 97318121824421) (lf 123156241842228) (lf 97318121824421) (lf 97318121824421)) (node (lf 94300641436780481776877608) (lf 1080950780041494558) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 64327135043605) (lf 927851482857455688) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 97316511015049) (lf 3195157) (lf 6789194534027151147028) (lf 97316511015049)) (node (lf 11611234445) (lf 13087260792) (lf 11611234445) (lf 11611234445)) (node (lf 106115691372719) (lf 1080958476085526572) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056403) (lf 1004403881503293454) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 3227973) (lf 9003056033251550101540) (lf 84122774184073)) (node (lf 35737416605713) (lf 8265069165716397735952) (lf 35737416605713) (lf 35737416605713)) (node (lf 57729259986953) (lf 918829989548884014) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1044957721445335096) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 13745036271623) (lf 132507191861423) (lf 639588116927201292) (lf 13745036271623)) (node (lf 8412490009117514285188) (lf 1080971122617221136) (lf 1098986069003108412) (lf 8412490009117514285188)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523155985) (lf 927843785873408058) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 25840603766799) (lf 2056379) (lf 6272631653468280750094) (lf 25840603766799)) (node (lf 101716705222793) (lf 918836589504331834) (lf 101716705222793) (lf 101716705222793)) (node (lf 94905178124558541550600218) (lf 8855220874082240544808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974919) (lf 1008918474770874444) (lf 974919) (lf 974919))) (node (node (lf 1204243) (lf 3178789) (lf 1071938082557100052) (lf 1204243)) (node (lf 61026184060943) (lf 7527028265980833103888) (lf 61026184060943) (lf 61026184060943)) (node (lf 4362592317) (lf 8265006130714777223212) (lf 4362592317) (lf 4362592317)) (node (lf 1843297) (lf 116009483075620) (lf 1843297) (lf 1843297))) (node (node (lf 2080595979) (lf 3375445) (lf 1098969576328626214) (lf 2080595979)) (node (lf 106114751783081) (lf 711652312464211992) (lf 106114751783081) (lf 106114751783081)) (node (lf 119310502109321) (lf 100063611633716) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 6493884492663606050824) (lf 66528037642313) (lf 66528037642313)))))) (node (node (node (node (node (lf 90117) (lf 108807456308923179341512744) (lf 7674476113383164837896) (lf 90117)) (node (lf 1532059) (lf 3359063) (lf 7010555475006696325162) (lf 1532059)) (node (lf 132503030849681) (lf 756688308335345688) (lf 132503030849681) (lf 132503030849681)) (node (lf 128107668906121) (lf 102263037575220) (lf 128107668906121) (lf 128107668906121))) (node (node (lf 40134926016521) (lf 1080995317913600174) (lf 7010429357724455305228) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 107212048416784) (lf 1099005860212703292) (lf 88858040197222780681601030)) (node (lf 93696104703966975552176150) (lf 6715398556030482104350) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750412305) (lf 954865384040333370) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 43433863667727) (lf 8523833455) (lf 7010501416418004992014) (lf 43433863667727)) (node (lf 8560118009301034123428) (lf 102265521111098) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 138001528610987) (lf 918826688061014056) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 954876378753957966) (lf 1827033) (lf 1827033))) (node (node (lf 12013707411) (lf 3326245) (lf 747687702123823140) (lf 12013707411)) (node (lf 61027123585067) (lf 774698304234946576) (lf 61027123585067) (lf 61027123585067)) (node (lf 4362575929) (lf 900814491527741484) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 1004417077119418404) (lf 876645) (lf 876645)))) (node (node (node (lf 1597575) (lf 1080992018976014504) (lf 7010501413119470108680) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 3228003) (lf 7674701312056231444522) (lf 86441664369572064459407374)) (node (lf 8855301943827363070096) (lf 1008889885857579032) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8634004080183119200394) (lf 1008919572671742004) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 6198790635083801870468) (lf 16175145169) (lf 6494019602851450667020) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 1008913529518686238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7010591510958326464662) (lf 8264961087021922041886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573321) (lf 8265060184905422045248) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 801718803024461838) (lf 6420178585566483398790)) (node (lf 96218878664843) (lf 105564056043584) (lf 96218878664843) (lf 96218878664843)) (node (lf 1423172670715281452) (lf 864783495888109608) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 5973385289) (lf 131949852033136) (lf 5973385289) (lf 5973385289))) (node (node (lf 14295408787) (lf 3211569) (lf 792723698397610020) (lf 14295408787)) (node (lf 131403519221903) (lf 918813493921480720) (lf 131403519221903) (lf 131403519221903)) (node (lf 97926681079912863791333380) (lf 1080958477025542188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1004417077522071594) (lf 1892547) (lf 1892547)))) (node (node (node (lf 4630683653) (lf 1925293) (lf 7010555456314998652936) (lf 4630683653)) (node (lf 1843393) (lf 3195253) (lf 1098975073886765104) (lf 1843393)) (node (lf 1089973376620322978) (lf 864774699392434200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027432133) (lf 8855301946572114755638) (lf 14027432133) (lf 14027432133))) (node (node (lf 11476787339) (lf 64329148440629) (lf 8560081960708442816524) (lf 11476787339)) (node (lf 57727649128485) (lf 107213927415852) (lf 57727649128485) (lf 57727649128485)) (node (lf 35737953542185) (lf 900806795349000222) (lf 35737953542185) (lf 35737953542185)) (node (lf 8855446076609906966672) (lf 1080969471739166784) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 44533509398537) (lf 3178765) (lf 738671706776043540) (lf 44533509398537)) (node (lf 33538124898317) (lf 1080987066810892384) (lf 33538124898317) (lf 33538124898317)) (node (lf 34638576082975) (lf 92367433433128) (lf 34638576082975) (lf 34638576082975)) (node (lf 778333) (lf 1004396184787566604) (lf 778333) (lf 778333))) (node (node (lf 12282159239) (lf 3244349) (lf 882795691481989156) (lf 12282159239)) (node (lf 8781505959233624260750) (lf 864770301748576272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 4899528711) (lf 837765196658720814) (lf 4899528711) (lf 4899528711)) (node (lf 1908965) (lf 1071979318672736304) (lf 1908965) (lf 1908965)))) (node (node (node (lf 9597689991) (lf 69826438291535) (lf 7674701293364533772296) (lf 9597689991)) (node (lf 55528894308389) (lf 3539327) (lf 1071957873766400056) (lf 55528894308389)) (node (lf 64325524332597) (lf 1008889887871205400) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532717199) (lf 7379562422871689527354) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 13758472331) (lf 135805928259766) (lf 8560145011103226118156) (lf 13758472331)) (node (lf 97318121824393) (lf 10939727924) (lf 97318121824393) (lf 97318121824393)) (node (lf 105565532897448) (lf 7084324435803647606824) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704738771093) (lf 1080973869785677896) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 9731940489) (lf 3408153) (lf 6789203541226405904404) (lf 9731940489)) (node (lf 792728653582860428) (lf 8855121781696298680336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 105015911243935) (lf 819749698234925100) (lf 105015911243935) (lf 105015911243935)) (node (lf 1126021966727823514) (lf 950373880114577422) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 12416393365) (lf 3424585) (lf 792724797909237798) (lf 12416393365)) (node (lf 62125695639569) (lf 954842293893496848) (lf 62125695639569) (lf 62125695639569)) (node (lf 99135164195684672269221896) (lf 8855446057362144362542) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 116012436029500) (lf 16577798375) (lf 16577798375))))) (node (node (node (node (lf 155659) (lf 132506789404873) (lf 6789041405042750504968) (lf 155659)) (node (lf 12550627475) (lf 3391835) (lf 8781442906086034505770) (lf 12550627475)) (node (lf 106114751766673) (lf 7822194189957278826520) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262138234951729288) (lf 954868679756480564) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 79791760605869319544422404) (lf 7584211049) (lf 6567779557548658819084) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 1008913529116033048) (lf 8560226103384309628990) (lf 88859811120685952352403462)) (node (lf 101717107957911) (lf 783713204634501150) (lf 101717107957911) (lf 101717107957911)) (node (lf 44535388905489) (lf 1080966173204283450) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 113809185431691) (lf 115457101795695841518534718) (lf 747675607495917582) (lf 113809185431691)) (node (lf 8560118009301034107016) (lf 900825489529700416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1126004372998078634) (lf 7084369471799921393704) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728711) (lf 1080977168320561230) (lf 1728711) (lf 1728711))) (node (node (lf 7748434236364146507923) (lf 3260711) (lf 8560036937906308562980) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 774698308798349328) (lf 61026049777679) (lf 61026049777679)) (node (lf 106115691389105) (lf 918828890439909420) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 950356289538883622) (lf 942183) (lf 942183)))) (node (node (node (lf 1335443) (lf 1958123) (lf 8781388844198808289288) (lf 1335443)) (node (lf 8191210140077751713934) (lf 3211625) (lf 6789203556619568693296) (lf 8191210140077751713934)) (node (lf 63225878470707) (lf 7084369463003828371480) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132458639373) (lf 116556286296116) (lf 51132458639373) (lf 51132458639373))) (node (node (lf 7379454317793767399558) (lf 1085498367650955440) (lf 7010528436916257636364) (lf 7379454317793767399558)) (node (lf 26940786663461) (lf 89620801896478) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076653869361651826838) (lf 8264979101420431556638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595473) (lf 7822347334334842257472) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 7600842271574581174406) (lf 3260675) (lf 855761998687207438) (lf 7600842271574581174406)) (node (lf 129205167055019) (lf 109962102554696) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356244535) (lf 900812292504485928) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120967257) (lf 1004399483054063624) (lf 8120967257) (lf 8120967257))) (node (node (lf 14295408773) (lf 3227955) (lf 8560081973902582349860) (lf 14295408773)) (node (lf 105015105904783) (lf 819734305072136208) (lf 105015105904783) (lf 105015105904783)) (node (lf 125908377215173) (lf 864786790262145070) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1004403883784994864) (lf 1925283) (lf 1925283)))) (node (node (node (lf 11074084997) (lf 1974477) (lf 7674647250169005228040) (lf 11074084997)) (node (lf 1008911880251703440) (lf 3252619) (lf 7674674294856513683506) (lf 1008911880251703440)) (node (lf 33538930286643) (lf 7600977376260437671960) (lf 33538930286643) (lf 33538930286643)) (node (lf 1695823) (lf 900819989488533558) (lf 1695823) (lf 1695823))) (node (node (lf 7453250302387237781643) (lf 112434528969722038816768052) (lf 828739301277106188) (lf 7453250302387237781643)) (node (lf 31339370061833) (lf 864786796906020910) (lf 31339370061833) (lf 31339370061833)) (node (lf 66524279119913) (lf 927828392710619166) (lf 66524279119913) (lf 66524279119913)) (node (lf 942163) (lf 8265060189303468556360) (lf 942163) (lf 942163))) (node (node (lf 10035389090457605750792) (lf 3211535) (lf 9002749779680795328532) (lf 10035389090457605750792)) (node (lf 33538124849165) (lf 123156242088032) (lf 33538124849165) (lf 33538124849165)) (node (lf 69823216672815) (lf 8264925065921484406828) (lf 69823216672815) (lf 69823216672815)) (node (lf 679963) (lf 1004403881369075724) (lf 679963) (lf 679963))) (node (node (lf 10330428896601853558792) (lf 3277119) (lf 1098968476816998436) (lf 10330428896601853558792)) (node (lf 26941189365777) (lf 900799098364952592) (lf 26941189365777) (lf 26941189365777)) (node (lf 13490512007) (lf 864786794020339758) (lf 13490512007) (lf 13490512007)) (node (lf 2007269) (lf 122607895019576) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10134610055) (lf 110621361578709332567638062) (lf 8560172030501967134728) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 864770297587589136) (lf 936853181466918972) (lf 88255274378863047984037892)) (node (lf 33538661720085) (lf 6420223629252828135454) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 8855301948771138011194) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 11610988677) (lf 8121032793) (lf 8781587004781436207116) (lf 11610988677)) (node (lf 128104447402121) (lf 13087260724) (lf 128104447402121) (lf 128104447402121)) (node (lf 105565532782744) (lf 783718697629237288) (lf 105565532782744) (lf 105565532782744)) (node (lf 1098997070630109332) (lf 8855365009061525962828) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 14026940557) (lf 3522841) (lf 828743699323617300) (lf 14026940557)) (node (lf 26941189349391) (lf 711647909451644944) (lf 26941189349391) (lf 26941189349391)) (node (lf 864796144299327646) (lf 8855274919476792344620) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794719) (lf 747687703667327012) (lf 794719) (lf 794719))) (node (node (lf 12416393353) (lf 3391821) (lf 828753594928267302) (lf 12416393353)) (node (lf 91882494582086001678942224) (lf 1008885489824694288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 128106595147973) (lf 1080959576537169966) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 130856044576828) (lf 16040911047) (lf 16040911047))))) (node (node (node (node (lf 1106053) (lf 132506789388457) (lf 666607515668217864) (lf 1106053)) (node (lf 10403094669) (lf 3408225) (lf 828755793951522858) (lf 10403094669)) (node (lf 132504104607913) (lf 774702707247513624) (lf 132504104607913) (lf 132504104607913)) (node (lf 5302231115) (lf 105561572507700) (lf 5302231115) (lf 5302231115))) (node (node (lf 110512261111943) (lf 7584161873) (lf 7231862344203410636812) (lf 110512261111943)) (node (lf 100616656707719) (lf 89620399243288) (lf 100616656707719) (lf 100616656707719)) (node (lf 135802505339063) (lf 864777994169122846) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192777) (lf 7600959383852160712768) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 113810124972175) (lf 8523751521) (lf 7010528438015769264142) (lf 113810124972175)) (node (lf 58827831894059) (lf 927848738507571264) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224227823600260169882) (lf 837761897721184296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 1008922872817385556) (lf 2023647) (lf 2023647))) (node (node (lf 29138736029701) (lf 3162411) (lf 6789167521225479897124) (lf 29138736029701)) (node (lf 105015240155307) (lf 7527055287578597376016) (lf 105015240155307) (lf 105015240155307)) (node (lf 106115624272048) (lf 927836089694666796) (lf 106115624272048) (lf 106115624272048)) (node (lf 106994141370981130044981282) (lf 116009617293350) (lf 106994141370981130044981282) (lf 106994141370981130044981282)))) (node (node (node (lf 872488965) (lf 16846282987) (lf 7674593206973476683784) (lf 872488965)) (node (lf 1843359) (lf 3162479) (lf 8781451916583824146480) (lf 1843359)) (node (lf 92487031301390908245950482) (lf 8264979098121896673304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12249052440094493458444) (lf 123153758814260) (lf 12249052440094493458444) (lf 12249052440094493458444))) (node (node (lf 2885787659) (lf 16577896691) (lf 8781415867995595816972) (lf 2885787659)) (node (lf 31339370061863) (lf 107213658980392) (lf 31339370061863) (lf 31339370061863)) (node (lf 31339772813353) (lf 7379562407478526738462) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709085556881) (lf 927847084810944576) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 26939175854093) (lf 3326211) (lf 1071934784022216718) (lf 26939175854093)) (node (lf 8633913990596238000266) (lf 112163273244748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35738356211743) (lf 918826691416653864) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120901657) (lf 936823494854443016) (lf 8120901657) (lf 8120901657))) (node (node (lf 3691192343) (lf 3408183) (lf 801730897652367396) (lf 3691192343)) (node (lf 131404458746023) (lf 837748703984304144) (lf 131404458746023) (lf 131404458746023)) (node (lf 8412670172896167502018) (lf 95665565106222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1004407182319927344) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 13221601413) (lf 1876141) (lf 7674674271766769500168) (lf 13221601413)) (node (lf 417827) (lf 3449251) (lf 936846584397135922) (lf 417827)) (node (lf 33538661834789) (lf 918817895323631640) (lf 33538661834789) (lf 33538661834789)) (node (lf 100948774286038799349235726) (lf 954863184614424630) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 24740152582149) (lf 16443547861) (lf 9002839847275296391180) (lf 24740152582149)) (node (lf 89462576903014139050622984) (lf 102265520603188) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 66524816023577) (lf 8855446048566051340318) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990867) (lf 8265069196502723313736) (lf 1990867) (lf 1990867))) (node (node (lf 97316511015053) (lf 3457297) (lf 7010528441314304147476) (lf 97316511015053)) (node (lf 11879686315) (lf 131952335110256) (lf 11879686315) (lf 11879686315)) (node (lf 106115691405495) (lf 837764092583641132) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 950356287928270862) (lf 2056415) (lf 2056415))) (node (node (lf 10330573028832560988168) (lf 3547567) (lf 8560226089090658467876) (lf 10330573028832560988168)) (node (lf 35737416605737) (lf 8855355968876922372112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1646665) (lf 900815591039369262) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1004410481391730744) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 13356032135) (lf 132507192090799) (lf 6051171644292049518604) (lf 13356032135)) (node (lf 125905692598437) (lf 918841536031588368) (lf 936856480001851452) (lf 125905692598437)) (node (lf 93091568025198314593337364) (lf 756691606870229022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 7600977394952135344186) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 1171471) (lf 8523833403) (lf 6272559595874242691086) (lf 1171471)) (node (lf 101716168319113) (lf 864793393975787578) (lf 101716168319113) (lf 101716168319113)) (node (lf 33539064487979) (lf 7527055300772736909352) (lf 33539064487979) (lf 33539064487979)) (node (lf 974937) (lf 954875279242330188) (lf 974937) (lf 974937))) (node (node (lf 114910844559497) (lf 3473695) (lf 882786895388966932) (lf 114910844559497)) (node (lf 61026184060967) (lf 711647914417700880) (lf 61026184060967) (lf 61026184060967)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1004399484933111844) (lf 1843423) (lf 1843423))) (node (node (lf 7969822186296669536392) (lf 3440975) (lf 936839987327369254) (lf 7969822186296669536392)) (node (lf 97318524526761) (lf 711652307498156056) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035269) (lf 927841584031383604) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 5239505895649074839560) (lf 9076870068535266164902) (lf 9076870068535266164902))))) (node (node (node (node (lf 1597573) (lf 1080992019110461608) (lf 6272631650169745866760) (lf 1597573)) (node (lf 10551960965571011592206) (lf 3514795) (lf 936842186350624810) (lf 10551960965571011592206)) (node (lf 8855301943827497320616) (lf 864774695634239512) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 13758980235) (lf 109959619084340) (lf 13758980235) (lf 13758980235))) (node (node (lf 92919001391241) (lf 16175194321) (lf 9002749775282748817420) (lf 92919001391241)) (node (lf 127005875364007) (lf 878304192522305566) (lf 127005875364007) (lf 127005875364007)) (node (lf 135802505322675) (lf 86869472083998) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912858317001) (lf 900825486644019264) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 113811198697611) (lf 8121098305) (lf 792711603769704462) (lf 113811198697611)) (node (lf 90068884478223274941366282) (lf 1080969474624847936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738221977645) (lf 7600923341861002149928) (lf 35738221977645) (lf 35738221977645)) (node (lf 2023575) (lf 116556689244244) (lf 2023575) (lf 2023575))) (node (node (lf 10182981059645083369476) (lf 3326251) (lf 8560054952304818077732) (lf 10182981059645083369476)) (node (lf 97318524477583) (lf 783705508455759888) (lf 97318524477583) (lf 97318524477583)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1004399485335765034) (lf 1876163) (lf 1876163)))) (node (node (node (lf 1409392645) (lf 15772246187) (lf 7010528434717234380808) (lf 1409392645)) (node (lf 1581209) (lf 3285391) (lf 882802288551755824) (lf 1581209)) (node (lf 133603213631667) (lf 7527136356769936703512) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724082829) (lf 7084387493895012302902) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 10403029131) (lf 16846315699) (lf 792710504258076684) (lf 10403029131)) (node (lf 57728185999399) (lf 1008900885470511148) (lf 57728185999399) (lf 57728185999399)) (node (lf 66524816023607) (lf 8855301933377975222302) (lf 66524816023607) (lf 66524816023607)) (node (lf 132505178546321) (lf 954868682575216704) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 44533509398543) (lf 3178761) (lf 6272631656766815633428) (lf 44533509398543)) (node (lf 33538393350187) (lf 113262784872526) (lf 33538393350187) (lf 33538393350187)) (node (lf 69823350956063) (lf 1008898683561574440) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 1044957718224109576) (lf 15101272265) (lf 15101272265))) (node (node (lf 10671546515) (lf 3211577) (lf 7674674287159932289060) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 7822284257551779889168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8412670172895966150788) (lf 819750798149206062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 1004417077924724784) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1105927) (lf 69826572574799) (lf 1044909887320457224) (lf 1105927)) (node (lf 1466531) (lf 3416479) (lf 855785088431390776) (lf 1466531)) (node (lf 64324987412517) (lf 954846691940007960) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 1008906380545622070) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 81000834017446539126980612) (lf 8121147447) (lf 1044912086343712780) (lf 81000834017446539126980612)) (node (lf 101716168335525) (lf 123151745310772) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115288719529) (lf 1080950780444147742) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632900) (lf 954873080219074632) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 114908697059465) (lf 3227925) (lf 792714902304587796) (lf 114908697059465)) (node (lf 97318390243469) (lf 684626311687372816) (lf 97318390243469) (lf 97318390243469)) (node (lf 106115691372703) (lf 94566053478444) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728667) (lf 116008006680590) (lf 1728667) (lf 1728667))) (node (node (lf 10268893321) (lf 3260741) (lf 6494019617145101828134) (lf 10268893321)) (node (lf 62126769446957) (lf 8855364976076177129488) (lf 62126769446957) (lf 62126769446957)) (node (lf 57729796874309) (lf 918829989951537198) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1071979319209607224) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 13745036271621) (lf 131407143362735) (lf 7674485122781442850828) (lf 13745036271621)) (node (lf 1026913085091496068) (lf 79172890812432) (lf 1044949469739221052) (lf 1026913085091496068)) (node (lf 34638441930791) (lf 8264916051025648255006) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412361) (lf 927843786276061242) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 43432789811215) (lf 16846315707) (lf 6493992582353198022670) (lf 43432789811215)) (node (lf 128105521225897) (lf 1008908582051905594) (lf 128105521225897) (lf 128105521225897)) (node (lf 105015911276715) (lf 783718702192640040) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 1008918475173527628) (lf 581655) (lf 581655))) (node (node (lf 1543675923) (lf 3195173) (lf 1098959680723976212) (lf 1543675923)) (node (lf 34637770743847) (lf 8264898028930557345808) (lf 34637770743847) (lf 34637770743847)) (node (lf 35738356228145) (lf 8855301941074556616748) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 122606552842276) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3959676955) (lf 3391829) (lf 8560226090190170095654) (lf 3959676955)) (node (lf 97318524493969) (lf 756688303771942936) (lf 97318524493969) (lf 97318524493969)) (node (lf 128106595131529) (lf 100064014286900) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 6789032397843495747592) (lf 66528037642281) (lf 66528037642281)))))) (node (node (node (node (node (lf 155653) (lf 108807751456828358694338600) (lf 8781280757807751200776) (lf 155653)) (node (lf 10671579283) (lf 3424599) (lf 7231916403891613597738) (lf 10671579283)) (node (lf 106114751766697) (lf 756688308737998872) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262142083443769540) (lf 900825483422728244) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 40134926082057) (lf 1080995317645164718) (lf 8781316788803793485836) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 878304192119652376) (lf 1099009158747635772) (lf 88859811120685952419553314)) (node (lf 93696104730989123407757334) (lf 6862972508620426952734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843434513) (lf 8855446063959214129210) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 81605370723237347941498886) (lf 8523833407) (lf 8781388847497343172622) (lf 81605370723237347941498886)) (node (lf 8560081976655523119240) (lf 107214866939962) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 102816351084699) (lf 1008898681950601256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 8855446074954330406990) (lf 1777863) (lf 1777863))) (node (node (lf 10403111059) (lf 3162407) (lf 7010510435711887654948) (lf 10403111059)) (node (lf 61026049810447) (lf 7084324422609508073488) (lf 61026049810447) (lf 61026049810447)) (node (lf 4362575921) (lf 900814491930394668) (lf 4362575921) (lf 4362575921)) (node (lf 942181) (lf 1044957720103157796) (lf 942181) (lf 942181)))) (node (node (node (lf 1204363) (lf 1925227) (lf 7231862342004387381256) (lf 1204363)) (node (lf 10671579279) (lf 3309923) (lf 8560145027595900534826) (lf 10671579279)) (node (lf 1466419) (lf 1080947480969248792) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 113257751363636) (lf 1679437) (lf 1679437))) (node (node (lf 7379382255801213173892) (lf 16175145137) (lf 6567806579146423091212) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 1080971123556745246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076653869361651925158) (lf 819742001653530654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595529) (lf 8855355995265201438784) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 7600770206283894702214) (lf 3195139) (lf 828740400788733966) (lf 7600770206283894702214)) (node (lf 102815948431499) (lf 107215269642304) (lf 102815948431499) (lf 102815948431499)) (node (lf 1423171021246464044) (lf 7527172394363048755240) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8120901717) (lf 950349690455752712) (lf 8120901717) (lf 8120901717))) (node (node (lf 10268876933) (lf 3244337) (lf 7010555471708161441828) (lf 10268876933)) (node (lf 105015105904807) (lf 1008885487811067920) (lf 105015105904807) (lf 105015105904807)) (node (lf 97926681115941660810297348) (lf 94566456688684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1098994318964588586) (lf 1892515) (lf 1892515)))) (node (node (node (lf 4630814725) (lf 1974501) (lf 7674638242969750470664) (lf 4630814725)) (node (lf 15100747921) (lf 3228021) (lf 9002866888664269963312) (lf 15100747921)) (node (lf 1089971177395601554) (lf 864774699795087384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14027432077) (lf 864791192066850870) (lf 14027432077) (lf 14027432077))) (node (node (lf 13624270987) (lf 66528305913909) (lf 8781442889593360089100) (lf 13624270987)) (node (lf 31338833158153) (lf 94568939765804) (lf 31338833158153) (lf 31338833158153)) (node (lf 35737953542169) (lf 7600977379558972555294) (lf 35737953542169) (lf 35737953542169)) (node (lf 8855446076609906933904) (lf 1080969472141819968) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 10035244958226898321416) (lf 3195149) (lf 7010501419716539875348) (lf 10035244958226898321416)) (node (lf 33538393350181) (lf 1080987068958376032) (lf 33538393350181) (lf 33538393350181)) (node (lf 69823216705583) (lf 783720896652492844) (lf 69823216705583) (lf 69823216705583)) (node (lf 761931) (lf 950356287794053132) (lf 761931) (lf 761931))) (node (node (lf 6715326495144419672198) (lf 3162431) (lf 936838887815741476) (lf 6715326495144419672198)) (node (lf 1450033) (lf 7527172381168909221904) (lf 1450033) (lf 1450033)) (node (lf 98531217785703672605851654) (lf 7600923345159537033262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 122607492366386) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 10134560903) (lf 69826438094895) (lf 8560145008904202862600) (lf 10134560903)) (node (lf 55528088969221) (lf 89619861766160) (lf 1098979471933276216) (lf 55528088969221)) (node (lf 31339638464533) (lf 1080947481506611224) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405532684431) (lf 7527136375461634375738) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 9731940485) (lf 8121131113) (lf 8781505939988143390732) (lf 9731940485)) (node (lf 128104984289447) (lf 8053612596) (lf 128104984289447) (lf 128104984289447)) (node (lf 105565532897432) (lf 8264916056523206393896) (lf 105565532897432) (lf 105565532897432)) (node (lf 134704470204565) (lf 1080973870188331080) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 97316510998665) (lf 3424537) (lf 801722101559345172) (lf 97316510998665)) (node (lf 1433647) (lf 684626316250775568) (lf 1433647) (lf 1433647)) (node (lf 105015642808479) (lf 819749698637578284) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510321749) (lf 1004417075643023374) (lf 6510321749) (lf 6510321749))) (node (node (lf 14563877013) (lf 3457353) (lf 7010555472807673069606) (lf 14563877013)) (node (lf 62126769446929) (lf 954842294296150032) (lf 62126769446929) (lf 62126769446929)) (node (lf 99135754527527676485877768) (lf 1008901982096457774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 122609505796156) (lf 15638257863) (lf 15638257863))))) (node (node (node (node (lf 548875) (lf 132506789404841) (lf 639585917903945736) (lf 548875)) (node (lf 12550627467) (lf 3539291) (lf 9002803834970951778346) (lf 12550627467)) (node (lf 132504104607917) (lf 8264916047727113371672) (lf 132504104607917) (lf 132504104607917)) (node (lf 8560262142083443769480) (lf 1008911876090232884) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 92918464454791) (lf 62129856913457) (lf 6789140486433576091660) (lf 92918464454791)) (node (lf 100617059377319) (lf 1080971123154092056) (lf 100617059377319) (lf 100617059377319)) (node (lf 135802102669491) (lf 783713205037154334) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192781) (lf 1080966173606936634) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 96216999387271) (lf 8523817073) (lf 6494019603950962294798) (lf 96216999387271)) (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 1126004372998078618) (lf 8264961092519480180776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023635) (lf 1080977168723214414) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 3309863) (lf 8781397866791225835556) (lf 1220629)) (node (lf 61027123585039) (lf 774698309201002512) (lf 61027123585039) (lf 61027123585039)) (node (lf 12953575609) (lf 8265069181109560524844) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 1004399485067329574) (lf 843843) (lf 843843)))) (node (node (node (lf 1597587) (lf 2056427) (lf 9002749773083725561864) (lf 1597587)) (node (lf 1302681) (lf 3228009) (lf 801737494722134064) (lf 1302681)) (node (lf 63225878437907) (lf 8264961083723387158552) (lf 63225878437907) (lf 63225878437907)) (node (lf 12249052440094493458500) (lf 116556688949300) (lf 12249052440094493458500) (lf 12249052440094493458500))) (node (node (lf 7379454317793767399556) (lf 1990771) (lf 7231889365801174908940) (lf 7379454317793767399556)) (node (lf 31338833174565) (lf 107212987940894) (lf 31338833174565) (lf 31338833174565)) (node (lf 9076653868811560468630) (lf 8855274911780210950174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556937) (lf 8265069192104676802624) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 882783596854083598) (lf 7600842271574514024582)) (node (lf 6862972516324592599178) (lf 109964250038344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356244527) (lf 900812292907139112) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288921) (lf 1004403881100640264) (lf 6510288921) (lf 6510288921))) (node (node (lf 954846693886673028) (lf 3277107) (lf 8781442902787499622436) (lf 954846693886673028)) (node (lf 131404458746027) (lf 819734305474789392) (lf 131404458746027) (lf 131404458746027)) (node (lf 117111478853765) (lf 954858784151732270) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 116010288382000) (lf 1990851) (lf 1990851)))) (node (node (node (lf 13221568645) (lf 1974445) (lf 9002812823478508863496) (lf 13221568645)) (node (lf 303139) (lf 3375481) (lf 9002839868166017318962) (lf 303139)) (node (lf 31339638579237) (lf 8265060162915189489688) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 918834387998048310) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 1155085) (lf 13724904574675183108148) (lf 7010591487311040937996) (lf 1155085)) (node (lf 57728186064937) (lf 878307492130979886) (lf 57728186064937) (lf 57728186064937)) (node (lf 66524279119897) (lf 8265096195010743402526) (lf 66524279119897) (lf 66524279119897)) (node (lf 679955) (lf 8855355999663247949896) (lf 679955) (lf 679955))) (node (node (lf 10035389090457605734408) (lf 3375377) (lf 747678906030800916) (lf 10035389090457605734408)) (node (lf 11068262641749675245580) (lf 123158389571680) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 69823216672799) (lf 783720901215895596) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 116007872462860) (lf 614427) (lf 614427))) (node (node (lf 10330573011789929414664) (lf 3350935) (lf 7674701308757696561188) (lf 10330573011789929414664)) (node (lf 26941189333009) (lf 900799098767605776) (lf 26941189333009) (lf 26941189333009)) (node (lf 15503843527) (lf 864786794422992942) (lf 15503843527) (lf 15503843527)) (node (lf 1876165) (lf 950363987328352312) (lf 1876165) (lf 1876165)))) (node (node (node (lf 11208351879) (lf 110621361578709332299202606) (lf 8560226073697495678984) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 864780748316999696) (lf 1044939574134423612) (lf 88255274414891845003001860)) (node (lf 64325524299813) (lf 756691602306826270) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092566125265038) (lf 864793391090106426) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 13758472325) (lf 8121032761) (lf 9003056020057410568204) (lf 13758472325)) (node (lf 101716705222821) (lf 864791194952532022) (lf 101716705222821) (lf 101716705222821)) (node (lf 1531963) (lf 6862972514117985091624) (lf 1531963) (lf 1531963)) (node (lf 1098995421161226388) (lf 927853681478058060) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 114910844559501) (lf 3359007) (lf 7674674278363839266836) (lf 114910844559501)) (node (lf 61026184060971) (lf 6715326490739862650896) (lf 61026184060971) (lf 61026184060971)) (node (lf 864796144299262110) (lf 837764096744439852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 778319) (lf 1004393987374891044) (lf 778319) (lf 778319))) (node (node (lf 14563877001) (lf 3457357) (lf 8560118003799113007142) (lf 14563877001)) (node (lf 91882494649641645491191824) (lf 1080943083460100112) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 128107132035271) (lf 95665968316462) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 130856849883196) (lf 16040911015) (lf 16040911015))))) (node (node (node (node (lf 1138821) (lf 128108474212521) (lf 7010429355525432049672) (lf 1138821)) (node (lf 1220749) (lf 3440993) (lf 7010591503803715354666) (lf 1220749)) (node (lf 132503030800529) (lf 783709906502271000) (lf 132503030800529) (lf 132503030800529)) (node (lf 5167996939) (lf 918844280247222324) (lf 5167996939) (lf 5167996939))) (node (node (lf 92918464454789) (lf 7584161841) (lf 7674584201973245181964) (lf 92918464454789)) (node (lf 127005875314855) (lf 107212585287704) (lf 127005875314855) (lf 127005875314855)) (node (lf 101717107859607) (lf 918821190502875166) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750363153) (lf 7822320312737077985344) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 113811198713999) (lf 8523751489) (lf 8560054940210190172174) (lf 113811198713999)) (node (lf 58827831861259) (lf 954870336271843392) (lf 58827831861259) (lf 58827831861259)) (node (lf 35738222026805) (lf 837761898123837480) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826967) (lf 1008922873220038740) (lf 1826967) (lf 1826967))) (node (node (lf 46730922074117) (lf 3195179) (lf 765702100633337892) (lf 46730922074117)) (node (lf 97318524510351) (lf 7600842263873569800208) (lf 97318524510351) (lf 97318524510351)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 122606687060006) (lf 1892581) (lf 1892581)))) (node (node (node (lf 1409359877) (lf 16040943819) (lf 8560036922513145774088) (lf 1409359877)) (node (lf 12953313433) (lf 3211631) (lf 828759092486406192) (lf 12953313433)) (node (lf 92487031319405306755432466) (lf 837753101628162072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12249052438445024641036) (lf 131949449314356) (lf 12249052438445024641036) (lf 12249052438445024641036))) (node (node (lf 2885804043) (lf 16846332147) (lf 9002776796880513089548) (lf 2885804043)) (node (lf 26940786663433) (lf 94568939159596) (lf 26940786663433) (lf 26940786663433)) (node (lf 31339772813337) (lf 7527136360068471586846) (lf 31339772813337) (lf 31339772813337)) (node (lf 132505178579089) (lf 8265096213702441074752) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 44531361898509) (lf 3350935) (lf 1098956382189092878) (lf 44531361898509)) (node (lf 8633913991695749628042) (lf 112161125810252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 69823350956087) (lf 8265069178910537269288) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 950373879711924232) (lf 15101272277) (lf 15101272277))) (node (node (lf 3691241495) (lf 3424567) (lf 7674647265562168016932) (lf 3691241495)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 7822338331541218279556) (lf 95665967759406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 950367285326413872) (lf 1876069) (lf 1876069)))) (node (node (node (lf 11074183301) (lf 1679533) (lf 855758700152324104) (lf 11074183301)) (node (lf 1351843) (lf 3539321) (lf 1044932977064640562) (lf 1351843)) (node (lf 33538661834773) (lf 927825094175735832) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465358) (lf 954863185017077814) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 42334217707533) (lf 134706416615636) (lf 855760899175579660) (lf 42334217707533)) (node (lf 89464347826477860678582280) (lf 105564055535668) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 66524279021593) (lf 1008893186003435550) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728659) (lf 8855365006862502707272) (lf 1728659) (lf 1728659))) (node (node (lf 114908697059469) (lf 3522833) (lf 8781415872393642328084) (lf 114908697059469)) (node (lf 95119232770189) (lf 131954482593904) (lf 95119232770189) (lf 95119232770189)) (node (lf 106115691405487) (lf 864785690750517292) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826971) (lf 1004399483456716814) (lf 1826971) (lf 1826971))) (node (node (lf 10330573028832560971784) (lf 3178821) (lf 8781587017975575740452) (lf 10330573028832560971784)) (node (lf 26941055115281) (lf 918813496874467344) (lf 26941055115281) (lf 26941055115281)) (node (lf 57729259987013) (lf 7600977388355065577518) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 950373882933149752) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 7305658333200028598407) (lf 132507192058063) (lf 6272532573176966791180) (lf 7305658333200028598407)) (node (lf 774711505958748292) (lf 1008885487811190800) (lf 1044942872669356092) (lf 774711505958748292)) (node (lf 1499191) (lf 756691607272882206) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 8855355991966666555450) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 17043571204107) (lf 2056435) (lf 6493920524759159963662) (lf 17043571204107)) (node (lf 128105521160357) (lf 878307492936286266) (lf 128105521160357) (lf 128105521160357)) (node (lf 34638576115755) (lf 7600842277067709333544) (lf 34638576115755) (lf 34638576115755)) (node (lf 729111) (lf 954875279644983372) (lf 729111) (lf 729111))) (node (node (lf 14027202705) (lf 3490079) (lf 936830091722719252) (lf 14027202705)) (node (lf 34637904994319) (lf 6420223621556246741008) (lf 34637904994319) (lf 34637904994319)) (node (lf 35738356260921) (lf 7600923344060025405484) (lf 35738356260921) (lf 35738356260921)) (node (lf 1827023) (lf 950360687451242532) (lf 1827023) (lf 1827023))) (node (node (lf 1269787) (lf 3457359) (lf 1044926379994873894) (lf 1269787)) (node (lf 106114751783085) (lf 8264852997332330070040) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912455598217) (lf 1008906378532012084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 6051162634893771505672) (lf 1908841) (lf 1908841))))) (node (node (node (node (lf 1138823) (lf 8855486620552901755048) (lf 6493992579054663139336) (lf 1138823)) (node (lf 10551960982613777399830) (lf 3539297) (lf 1044928579018129450) (lf 10551960982613777399830)) (node (lf 8855234388183685070992) (lf 900803493190074392) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15772278987) (lf 1008918473160097844) (lf 15772278987) (lf 15772278987))) (node (node (lf 110511187435657) (lf 16175194289) (lf 6272640659568023879692) (lf 110511187435657)) (node (lf 127005875298439) (lf 864780749256523806) (lf 127005875298439) (lf 127005875298439)) (node (lf 100617327796375) (lf 86869874737182) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085573325) (lf 900825487046672448) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 96217938911367) (lf 8120967233) (lf 7674638246268285353998) (lf 96217938911367)) (node (lf 90068884532266470469812234) (lf 1080971125838446656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 11658630518499585720364) (lf 8265006128515753967656) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9076798002143725928598) (lf 1080987063925211232) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10182981059645284720644) (lf 3506477) (lf 8781415881189735350308) (lf 10182981059645284720644)) (node (lf 131403519221927) (lf 837748699420852240) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663171) (lf 1008900882584829996) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1004403883382341674) (lf 1876131) (lf 1876131)))) (node (node (node (lf 2483134469) (lf 1974507) (lf 7674611221371986198536) (lf 2483134469)) (node (lf 1843353) (lf 3342703) (lf 936845484885508144) (lf 1843353)) (node (lf 133602945163411) (lf 7822284261949826400280) (lf 133602945163411) (lf 133602945163411)) (node (lf 13758980293) (lf 8264979114614571089974) (lf 13758980293) (lf 13758980293))) (node (node (lf 11476770955) (lf 9224480056519836713138) (lf 7010555458514021908492) (lf 11476770955)) (node (lf 57727112241161) (lf 1008913530458210348) (lf 57727112241161) (lf 57727112241161)) (node (lf 31339772715033) (lf 864777997927317534) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506252353681) (lf 8855446067257749012544) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 26939175837705) (lf 3293449) (lf 6493992585651732906004) (lf 26939175837705)) (node (lf 26941055131661) (lf 113262784921678) (lf 26941055131661) (lf 26941055131661)) (node (lf 34638576148527) (lf 1008898683964227624) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272217) (lf 1004380791624548364) (lf 15101272217) (lf 15101272217))) (node (node (lf 12282159251) (lf 3277113) (lf 8560118002699601379364) (lf 12282159251)) (node (lf 8781442908838841073806) (lf 8265006115321614434320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1630279) (lf 7084387489496965791790) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1044951123838697520) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 1006706695) (lf 69826572574767) (lf 1071931485487333384) (lf 1006706695)) (node (lf 1351717) (lf 3383707) (lf 882806686598266936) (lf 1351717)) (node (lf 64324987412501) (lf 954846692342661144) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 1080963974181027894) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 9887797121270128132100) (lf 8523800631) (lf 1071933684510588940) (lf 9887797121270128132100)) (node (lf 92919941079177) (lf 123158389325876) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288719513) (lf 86869875294238) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762089264516544363790356) (lf 8855446071655795523656) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 11879456911) (lf 3277077) (lf 7010555462912068419604) (lf 11879456911)) (node (lf 11879686309) (lf 7084234350616960499728) (lf 11879686309) (lf 11879686309)) (node (lf 106115691307167) (lf 94566456131628) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056395) (lf 122605076447246) (lf 2056395) (lf 2056395))) (node (node (lf 12416393367) (lf 3293509) (lf 765703200144965670) (lf 12416393367)) (node (lf 62125695672337) (lf 927820696129224720) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535120437257) (lf 927837188803641390) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 116011227922492) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 40133852209157) (lf 1080995317913796814) (lf 6272559594774731063308) (lf 40133852209157)) (node (lf 1026915284114751620) (lf 107212048367632) (lf 1071971067906097212) (lf 1026915284114751620)) (node (lf 31339772698647) (lf 774706005379743774) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434569) (lf 8265096210403906191418) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 43433863553039) (lf 16846250171) (lf 6567779558648170446862) (lf 43433863553039)) (node (lf 128104984289417) (lf 1008913531397734458) (lf 128104984289417) (lf 128104984289417)) (node (lf 105015911276699) (lf 783718702595293224) (lf 105015911276699) (lf 105015911276699)) (node (lf 974871) (lf 1080976068808933452) (lf 974871) (lf 974871))) (node (node (lf 1812111379) (lf 3227941) (lf 6272640672762163413028) (lf 1812111379)) (node (lf 25841409253391) (lf 8855193839290336739344) (lf 25841409253391) (lf 25841409253391)) (node (lf 4362592313) (lf 864785694508711980) (lf 4362592313) (lf 4362592313)) (node (lf 15101272273) (lf 950363985986175012) (lf 15101272273) (lf 15101272273))) (node (node (lf 1302683) (lf 3473749) (lf 6567833617236861780010) (lf 1302683)) (node (lf 132503030849705) (lf 6715371531134182948888) (lf 132503030849705) (lf 132503030849705)) (node (lf 128107668971721) (lf 1008908577555300404) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 630578718649188360) (lf 62129453998121) (lf 62129453998121)))))) (node (node (node (node (node (lf 90119) (lf 108807751488355205487591464) (lf 6272532570977943535624) (lf 90119)) (node (lf 10671579275) (lf 3539287) (lf 7674638261661448142890) (lf 10671579275)) (node (lf 97318390276241) (lf 7084324427007554584600) (lf 97318390276241) (lf 97318390276241)) (node (lf 7969930299079227113608) (lf 918839882200645684) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 79790579942186610048679940) (lf 1076488969238724782) (lf 6272631652368769122316) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 864780748853870616) (lf 7674728344649111994430) (lf 88859811084653856798556166)) (node (lf 105015777091763) (lf 7084333437505344225310) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395977) (lf 1008908579166224442) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 81605370723245044522893318) (lf 8523800687) (lf 6272640660667535507470) (lf 81605370723245044522893318)) (node (lf 8560118005452542083208) (lf 102265521160250) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 138001260109995) (lf 92367030222888) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 1008919574282502222) (lf 2023641) (lf 2023641))) (node (node (lf 12013723795) (lf 3211559) (lf 7231871364596804927524) (lf 12013723795)) (node (lf 34637770711055) (lf 8264916043329066860560) (lf 34637770711055) (lf 34637770711055)) (node (lf 4362543153) (lf 8265060173910305767468) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 1071972720797663268) (lf 827427) (lf 827427)))) (node (node (node (lf 1335435) (lf 7449960523) (lf 7674584199774221926408) (lf 1335435)) (node (lf 10671546511) (lf 3342691) (lf 7674728333653995716650) (lf 10671546511)) (node (lf 32439284441139) (lf 83570937200664) (lf 32439284441139) (lf 32439284441139)) (node (lf 42336231399437) (lf 113258154016820) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 7379454313395251101828) (lf 16174948529) (lf 6789167508031340363788) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 89620801847326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076653869361651925142) (lf 819742002056183838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912858284177) (lf 918839885153534016) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7010591488410552565774) (lf 7600842263877932630150)) (node (lf 129205167038635) (lf 1080973874818842696) (lf 129205167038635) (lf 129205167038635)) (node (lf 1423172670715232300) (lf 7600959370658021179432) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 5973385241) (lf 1004392885984198664) (lf 5973385241) (lf 5973385241))) (node (node (lf 14295441557) (lf 3162419) (lf 7231916400593078714404) (lf 14295441557)) (node (lf 96218744414351) (lf 79172890689552) (lf 96218744414351) (lf 96218744414351)) (node (lf 97926681115943859833552900) (lf 819750793317351470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 950357389721616432) (lf 1990891) (lf 1990891)))) (node (node (node (lf 9463472261) (lf 16175112397) (lf 8560081958509419560968) (lf 9463472261)) (node (lf 15101075609) (lf 3277173) (lf 7674728336952530599984) (lf 15101075609)) (node (lf 1089973376418857106) (lf 900803496411463704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 13758931085) (lf 864791192469504054) (lf 13758931085) (lf 13758931085))) (node (node (lf 11476885643) (lf 13724918087124272316500) (lf 9002803818478277361676) (lf 11476885643)) (node (lf 57728185999397) (lf 95668450787374) (lf 57728185999397) (lf 57728185999397)) (node (lf 66524816023605) (lf 918821193455861790) (lf 66524816023605) (lf 66524816023605)) (node (lf 8855446076609772716176) (lf 105561572966464) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 10035389073414974177288) (lf 3244301) (lf 7674584206371291693076) (lf 10035389073414974177288)) (node (lf 26941055082509) (lf 123156242038880) (lf 26941055082509) (lf 26941055082509)) (node (lf 69823216705567) (lf 6862972516317008347180) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 1004399483322499084) (lf 761883) (lf 761883))) (node (node (lf 1253401) (lf 3211583) (lf 1044925280483246116) (lf 1253401)) (node (lf 26941189365801) (lf 8265042144118633463824) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893181639) (lf 8265006131814288850990) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 101160640282680) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 11208302727) (lf 110621361578709332567834670) (lf 9002866866674037407752) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 837759150552727568) (lf 7674701319752812838968) (lf 88253503491431971867082756)) (node (lf 64325255864357) (lf 1080947481909264408) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297862) (lf 7822284280641524072506) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 11611021453) (lf 8121131065) (lf 7674728317161321299980) (lf 11611021453)) (node (lf 101716168335497) (lf 13087211572) (lf 101716168335497) (lf 101716168335497)) (node (lf 101717040758936) (lf 774711502937882664) (lf 101717040758936) (lf 101717040758936)) (node (lf 1098997070630109380) (lf 109959619477576) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 114908697043081) (lf 3473689) (lf 7674647256766074994708) (lf 114908697043081)) (node (lf 26941189349415) (lf 684626316653428752) (lf 26941189349415) (lf 26941189349415)) (node (lf 7084410014100092207262) (lf 7084387488397454164012) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321741) (lf 1071979316391034894) (lf 6510321741) (lf 6510321741))) (node (node (lf 101715094446217) (lf 3539273) (lf 8560081975002093977638) (lf 101715094446217)) (node (lf 91880723694654925561987088) (lf 8855446040869469945872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 99135754527527676485861384) (lf 1008901982499110958) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 127557509644348) (lf 15638257831) (lf 15638257831))))) (node (node (node (node (lf 548883) (lf 128108608430249) (lf 7674485120582419595272) (lf 548883)) (node (lf 1269909) (lf 3318163) (lf 801734196187250730) (lf 1269909)) (node (lf 132503030833297) (lf 8855211858086892765208) (lf 132503030833297) (lf 132503030833297)) (node (lf 8560262142083443753096) (lf 1080969471201902644) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 110510650499207) (lf 7584211025) (lf 738667308729532428) (lf 110510650499207)) (node (lf 96218610196615) (lf 89620399194136) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015777091751) (lf 819741997224329246) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750395921) (lf 102263038083130) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 113809185431687) (lf 8523817057) (lf 6789167509130851991566) (lf 113809185431687)) (node (lf 32438747504683) (lf 918841539252813888) (lf 32438747504683) (lf 32438747504683)) (node (lf 1126004372998013082) (lf 819747499211669544) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728663) (lf 113258154360910) (lf 1728663) (lf 1728663))) (node (node (lf 29138736029715) (lf 3326247) (lf 6494019616045590200356) (lf 29138736029715)) (node (lf 91277957943850287122169870) (lf 783705503489703952) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12953575601) (lf 8855364991469339918380) (lf 12953575601) (lf 12953575601)) (node (lf 942187) (lf 1004403883113906214) (lf 942187) (lf 942187)))) (node (node (node (lf 7158066364012550996100) (lf 1925323) (lf 6494001586253917896712) (lf 7158066364012550996100)) (node (lf 1302673) (lf 3309929) (lf 7010564485504485965872) (lf 1302673)) (node (lf 92484965266054652776169490) (lf 819738703118647320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100344237589254090412032012) (lf 1080987063388209204) (lf 100344237589254090412032012) (lf 100344237589254090412032012))) (node (node (lf 1138699) (lf 8255348851) (lf 7674611223571009454092) (lf 1138699)) (node (lf 22542605918217) (lf 92369915904040) (lf 22542605918217) (lf 22542605918217)) (node (lf 1515577) (lf 837756400163045406) (lf 1515577) (lf 1515577)) (node (lf 114912724066449) (lf 8855365002464456196160) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 1187857) (lf 3293443) (lf 936826793187835918) (lf 1187857)) (node (lf 8633913991695816810658) (lf 1008918479804039244) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 35738356244511) (lf 8265060171711282511912) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901705) (lf 116007604027400) (lf 8120901705) (lf 8120901705))) (node (node (lf 1237015) (lf 3391797) (lf 9002803831672416895012) (lf 1237015)) (node (lf 131403384971407) (lf 7084387473004291375120) (lf 131403384971407) (lf 131403384971407)) (node (lf 117111747289221) (lf 1008901980485484590) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 122607358148656) (lf 1990819) (lf 1990819)))) (node (node (node (lf 10000375941) (lf 16174915757) (lf 828737102253850632) (lf 10000375941)) (node (lf 319523) (lf 3408249) (lf 855781789896507442) (lf 319523)) (node (lf 31339638579221) (lf 8855355973274968883224) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028197556295) (lf 927841587252805686) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 24740152582155) (lf 13724918087123332661300) (lf 8560117989505461846028) (lf 24740152582155)) (node (lf 57727649128457) (lf 1008913530592428078) (lf 57727649128457) (lf 57727649128457)) (node (lf 35737953443865) (lf 954849990474891294) (lf 35737953443865) (lf 35737953443865)) (node (lf 1745107) (lf 918844283200045128) (lf 1745107) (lf 1745107))) (node (node (lf 79724190736521) (lf 3408145) (lf 6494019607249497178132) (lf 79724190736521)) (node (lf 11068316686594672459788) (lf 131952335061104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 69823216607263) (lf 783720901618548780) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584825608356753915930) (lf 122604942229516) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10330573028832560988180) (lf 3375425) (lf 8781505953182282924068) (lf 10330573028832560988180)) (node (lf 35737416622097) (lf 7600977371862391160848) (lf 35737416622097) (lf 35737416622097)) (node (lf 13893165191) (lf 7600959373956556062766) (lf 13893165191) (lf 13893165191)) (node (lf 1876133) (lf 1004407182856798264) (lf 1876133) (lf 1876133)))) (node (node (node (lf 13355835527) (lf 110621361574202983892762670) (lf 8781587002582412951560) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 864770297789153296) (lf 1071961172301299772) (lf 88255274414894044026257412)) (node (lf 64325524299797) (lf 6862945487022662680606) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092016033906830) (lf 864793391492759610) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 13758734477) (lf 113643491687329514818043960) (lf 6051198666989325418510) (lf 13758734477)) (node (lf 97318121808009) (lf 1008913531129298998) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638710399027) (lf 7084333443002902364200) (lf 34638710399027) (lf 34638710399027)) (node (lf 778329) (lf 927853681880711244) (lf 778329) (lf 778329))) (node (node (lf 11879456905) (lf 3408159) (lf 9002839851673342902292) (lf 11879456905)) (node (lf 34637904994343) (lf 7084261372214724771856) (lf 34637904994343) (lf 34637904994343)) (node (lf 864796144030826654) (lf 837764097147093036) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1040479) (lf 1004396186398179364) (lf 1040479) (lf 1040479))) (node (node (lf 14564139161) (lf 3539277) (lf 855775192826740774) (lf 14564139161)) (node (lf 91882494649641645491159056) (lf 1080943083862753296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912455614601) (lf 837769590141796404) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1044957721847988286) (lf 16577781927) (lf 16577781927))))) (node (node (node (node (lf 1204357) (lf 132506789159081) (lf 7674512142180183867400) (lf 1204357)) (node (lf 10335977612) (lf 3473761) (lf 855777391849996330) (lf 10335977612)) (node (lf 132504104607889) (lf 819738698689445912) (lf 132504104607889) (lf 132504104607889)) (node (lf 13893214411) (lf 1008916274136809524) (lf 13893214411) (lf 13893214411))) (node (node (lf 110511187370117) (lf 7583965233) (lf 8560027917512914272268) (lf 110511187370117)) (node (lf 127004935774343) (lf 89620801290270) (lf 127004935774343) (lf 127004935774343)) (node (lf 105015642841255) (lf 927828389891833886) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843385361) (lf 8265042170506912530496) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 96217938911371) (lf 8523620417) (lf 6567833601843698991118) (lf 96217938911371)) (node (lf 90067113590792198824411146) (lf 1008911880586788928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738222026797) (lf 7379562412976084877352) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 1080980466855444564) (lf 2023623) (lf 2023623))) (node (node (lf 46732801155093) (lf 3244331) (lf 7010528450110397169700) (lf 46732801155093)) (node (lf 131403519221931) (lf 8264925050528321617936) (lf 131403519221931) (lf 131403519221931)) (node (lf 581699) (lf 954857687056285740) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1004407181648838694) (lf 1925349) (lf 1925349)))) (node (node (node (lf 2483101701) (lf 16040943787) (lf 6494019600652427411464) (lf 2483101701)) (node (lf 15100797081) (lf 3244399) (lf 8560118009296671146032) (lf 15100797081)) (node (lf 92487031319406406267060242) (lf 837753102030815256) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12249052440094493409292) (lf 131949851967540) (lf 12249052440094493409292) (lf 12249052440094493409292))) (node (node (lf 80396297311661228071944203) (lf 16443662515) (lf 6567833600744187363340) (lf 80396297311661228071944203)) (node (lf 57727649128487) (lf 94562496708652) (lf 57727649128487) (lf 57727649128487)) (node (lf 66524279136309) (lf 7822284265248361283614) (lf 66524279136309) (lf 66524279136309)) (node (lf 132506252353737) (lf 8855392024062220468288) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 26939175854089) (lf 3449251) (lf 8781505941087655018510) (lf 26939175854089)) (node (lf 1417261) (lf 112163273293900) (lf 1417261) (lf 1417261)) (node (lf 35738356146207) (lf 927833890671411240) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368585) (lf 936823495659749384) (lf 14564368585) (lf 14564368585))) (node (node (lf 10268893331) (lf 3506487) (lf 9002812838871671652388) (lf 10268893331)) (node (lf 131404458745999) (lf 7527136352371890192400) (lf 131404458745999) (lf 131404458745999)) (node (lf 8412634141899923931268) (lf 6863008546213539004462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1004410480854859824) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 13221666949) (lf 1080992568731861164) (lf 882780298319200264) (lf 13221666949)) (node (lf 1368227) (lf 3187075) (lf 1071954575231516722) (lf 1368227)) (node (lf 64325524299827) (lf 927825094578389016) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929432590) (lf 8855446061760190873654) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 9887652990688889487364) (lf 2023543) (lf 882782497342455820) (lf 9887652990688889487364)) (node (lf 89464347826477860678565896) (lf 123151745187875) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 94298575369917379513745432) (lf 1008893186406088734) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1744981) (lf 927851482454802504) (lf 1744981) (lf 1744981))) (node (node (lf 9731956873) (lf 3178773) (lf 6567833605142233874452) (lf 9731956873)) (node (lf 11611234469) (lf 10939777144) (lf 11611234469) (lf 11611234469)) (node (lf 106115691405471) (lf 1008900880973856812) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728715) (lf 950360685974847502) (lf 1728715) (lf 1728715))) (node (node (lf 10268893333) (lf 3195205) (lf 9002947946860493013028) (lf 10268893333)) (node (lf 62125695672361) (lf 918813497277120528) (lf 62125695672361) (lf 62125695672361)) (node (lf 40136939708425) (lf 8265060175009817395246) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1004417078461595704) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 6493893502061884063756) (lf 1122313)) (node (lf 1026915284316102818) (lf 1008913528579162128) (lf 1071964470836232252) (lf 1026915284316102818)) (node (lf 34638441930803) (lf 774706000816341022) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843434573) (lf 918836587021303866) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 17043571204103) (lf 2056427) (lf 666610814203101198) (lf 17043571204103)) (node (lf 128104447385737) (lf 900827140340645946) (lf 128104447385737) (lf 128104447385737)) (node (lf 94905178124558541550665754) (lf 8264925063722461151272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 680007) (lf 8855446073854818779212) (lf 680007) (lf 680007))) (node (node (lf 7674638247921714299016) (lf 3522847) (lf 1044916484390223892) (lf 7674638247921714299016)) (node (lf 61027123601455) (lf 7084306408210998558736) (lf 61027123601455) (lf 61027123601455)) (node (lf 35738356260913) (lf 7822284272944942678060) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826975) (lf 1004403882979688484) (lf 1826975) (lf 1826975))) (node (node (lf 2080595987) (lf 3539279) (lf 1071947978161750054) (lf 2080595987)) (node (lf 132503030849709) (lf 711652312061558808) (lf 132503030849709) (lf 132503030849709)) (node (lf 128107668906181) (lf 1080963973643681844) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500738633) (lf 6272523563778688778248) (lf 66527500738633) (lf 66527500738633))))) (node (node (node (node (lf 1204359) (lf 1049465172316979368) (lf 6567779555349635563528) (lf 1204359)) (node (lf 10551960982613777399822) (lf 3162467) (lf 1071950177185005610) (lf 10551960982613777399822)) (node (lf 8855301943827497320592) (lf 918817891967991832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893197963) (lf 112158239719476) (lf 13893197963) (lf 13893197963))) (node (node (lf 110512261177481) (lf 132507192074417) (lf 6494001588452941152268) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 878307491057238046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015642742935) (lf 6863008537417445982238) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595533) (lf 7600977398250670227520) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 113811198697607) (lf 7584096321) (lf 8781442890692871716878) (lf 113811198697607)) (node (lf 90068884532267569981440010) (lf 105564055994432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 11658630518499585720364) (lf 8855301938875533361192) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1777753) (lf 1080987064327864416) (lf 1777753) (lf 1777753))) (node (node (lf 10268876947) (lf 3457327) (lf 6567833613938326896676) (lf 10268876947)) (node (lf 105015240155279) (lf 864770297587728400) (lf 105015240155279) (lf 105015240155279)) (node (lf 1613893) (lf 1008900882987483180) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 122606955495466) (lf 1925351) (lf 1925351)))) (node (node (node (lf 4630618117) (lf 16175161517) (lf 6789194527430081380360) (lf 4630618117)) (node (lf 1581201) (lf 3482023) (lf 1044931877553012784) (lf 1581201)) (node (lf 133603213598867) (lf 8265006119719660945432) (lf 133603213598867) (lf 133603213598867)) (node (lf 112713566560397) (lf 837769594302578742) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 13624254603) (lf 2007157) (lf 7231916387398939181068) (lf 13624254603)) (node (lf 31339370061861) (lf 94566053412899) (lf 31339370061861) (lf 31339370061861)) (node (lf 66524279136297) (lf 864777998329970718) (lf 66524279136297) (lf 66524279136297)) (node (lf 8855446076609906966728) (lf 1008911877701107776) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 44531361882121) (lf 3326217) (lf 6567779561946705330196) (lf 44531361882121)) (node (lf 33538124898341) (lf 1080980471888609364) (lf 33538124898341) (lf 33538124898341)) (node (lf 34638576148511) (lf 1080956277599633448) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 950349690724188172) (lf 14564270233) (lf 14564270233))) (node (node (lf 10671546503) (lf 3391803) (lf 9002839860469435924516) (lf 10671546503)) (node (lf 8781505959783715651726) (lf 8855301925681393827856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302198343) (lf 8264979110216524578862) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 1044957720908464176) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 2617319431) (lf 62129856700463) (lf 1098953083654209544) (lf 2617319431)) (node (lf 29140078370853) (lf 3473791) (lf 936849882932019256) (lf 29140078370853)) (node (lf 33538930286629) (lf 8855446045267516456984) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532717255) (lf 1080963974583681078) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 9731940491) (lf 16577880247) (lf 1098955282677465100) (lf 9731940491)) (node (lf 128104447402149) (lf 131954482479156) (lf 128104447402149) (lf 128104447402149)) (node (lf 101717107875993) (lf 774711498374479912) (lf 101717107875993) (lf 101717107875993)) (node (lf 102762974726248130400632852) (lf 1008916275747618888) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 14026940559) (lf 3293461) (lf 7674638249566820237332) (lf 14026940559)) (node (lf 11879686285) (lf 7526956208386795044880) (lf 11879686285) (lf 11879686285)) (node (lf 105015911309487) (lf 8264961094718503436332) (lf 105015911309487) (lf 105015911309487)) (node (lf 1663131) (lf 950363984509779982) (lf 1663131) (lf 1663131))) (node (node (lf 101715094462601) (lf 3342661) (lf 7010528451209908797478) (lf 101715094462601)) (node (lf 35737416572945) (lf 927820696531877904) (lf 35737416572945) (lf 35737416572945)) (node (lf 57729259970569) (lf 8855392014166615818286) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 122608297689148) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 22541666230281) (lf 1080995317913796782) (lf 6493920523659648335884) (lf 22541666230281)) (node (lf 1368103) (lf 89619862372368) (lf 1098992666072973372) (lf 1368103)) (node (lf 34638307680295) (lf 774706005782396958) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523123217) (lf 8855392020763685584954) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 43432789794827) (lf 2056437) (lf 6789140487533087719438) (lf 43432789794827)) (node (lf 128105521160329) (lf 1080966176089964602) (lf 128105521160329) (lf 128105521160329)) (node (lf 138001528610995) (lf 837761893560385576) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038938879508502) (lf 1080976069211586636) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 3422724115) (lf 3260709) (lf 6494001601647080685604) (lf 3422724115)) (node (lf 61026049810471) (lf 756683910288834576) (lf 61026049810471) (lf 61026049810471)) (node (lf 4362592305) (lf 864785694911365164) (lf 4362592305) (lf 4362592305)) (node (lf 123709958062288) (lf 1004407181514620964) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1269907) (lf 3490133) (lf 6789194546121779052586) (lf 1269907)) (node (lf 106114751783057) (lf 7084306412609045069848) (lf 106114751783057) (lf 106114751783057)) (node (lf 119311039013001) (lf 1080966172666970164) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 7010393326728413020168) (lf 66527500509225) (lf 66527500509225)))))))
set_option maxRecDepth 524288 in
private def p40528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x290447288c6a6db09543e988b704fa005c222535f861a0aa4465935f20a60b6c17a882320da0cdc465904506c2416480193611326248c4d0889526d716141f445238b0a148a9b1c30d0552232c822936326be414c9b4c2db05ea40cc411906d0fba0a144c38927132a4d9e9b0936586c2400a9b1d36326be414a9b1c30d0552232c822825505b60bd4819882320da1f741428987124e26549b0900300a24cca9b0c0b3067a0c5a98fc82b20dd232e1ae931f20a64ce480b88cb26bf118482c535d930e4d6e52c89949197232c9abc2d926194d56009801505461e7c198534b87220cba986c35d2639232e4659058a60f05fc217495f86f64c1c81e48cb92be418c46590710fa60d7412a934b09da13bc986904aa69709541ae903312be418c9a5903d260e4c7c829857508f6093c9ab9355072e0e54837900f0fbe01841458989125227249acc9090aa14d5e1ae88cb20e21f4c12a801504f94d5612a935390620cc29a8c2030a194c1e1b28389070e4c1a9a6c331106e41ba9a5c35d263e414c4af90630aea40cc46590710fa6093c12a837b09e24cec9a3c0b306864d0e28e8317267e270299ec25504f9257e82c895f06ba095479a8f39267a40f44188393065e0cc4280850325c54cf646590710fa60d7412a83432677400c028827c92bf0d7498f92f10b1e0d746aa48cba0664ce480b835d263e09544af88cb20da0bc43e4931704f241a401880510db2400c452933c925b0e7c99d48cb86ba4c7c82988e90f6e4ce480b82bb0fba4d0c40285d32696233c523892d13b6291449489c31002232c82588bf268e4d329a7c59900b21f542db534d86ba22243e788571056222c8375347a672405c312934720d2165402185a6a68f0d7498f8255268e22ec480534b8dae1b6483493498b3201643ea85b8a6870d7498f905311d21edc99c901704aa28ac4938a432686233a9a3d05908ea191c80192f10a42149c2768343089240f4012934590620cca4afd339202e0d7412a895f26871b649a1495fa0660d7412a895f268741a402c87d504f9257e4af82f120da1f741ae931f20a623a43db82a9049e4ce480b8043268622244008a291456248c493898512b2183c004819aa687257c178906d0fba0d7498f905311d21edc154824f2686248c4c282850c1e0d94030900f268a26ec4938a43119d4d1682984d90ae64cea9a1c7b71482233a4afd339202e0d7498f9053262e41a43de86d9268641b44749345119d24c6498895ea68b0aec3ee824f1482290c4918927130a26ec515828509b220041b285731112106a9a1c35d268309543e48276a67f295c4c9533da0b21ef42ca905325e2239c4678a45148e24a449689c313b6149c2d383430c4a40f441888569197093c99c901706ba4c7c829817f116211e421989a71246290499e931720d21ef436c88e711954cf61ae931f20a611e412788b12672405c0bf84331352249c4c389a7124628a44dc82a905e241b43db88e90fba183c26c8801050a01842b9888906ca403c99dc15d083d4ce61ae933784aa4cd602a93338f9e09f2998c987265f29644d4532d842a400a995c00908654ca600e8330a64f1c242555325a582085a991c7370dd5250e4c9892312854c8645b8446a63f0bb498ec25526371f3c13b531987260cb213ac25504e94c5e12a80590faa09e298ac58f083d4c4e525897ca62320ec0648332a61f1f4c986c8b7088e005c13e494392860372985c92914461e4a984c37106e64c1e807906f018620dc19853058882110c00b879904f94c0e128806106fa0a1a980c94d25ff29744b6412b840623e428741298252007409552fd99b22fb407d8f0aa5f722dc46a52f9890e139297bd02725eb41642359016a5e74bcc933857924bd4bce2be858324d54bc682c858320a54bbe12d81ff0406111a976cba7184e020470c52eb80be1f7414352e99d36311c2628e18a5cf0c2418087c910314b963e18818a5c703243b152e18f6621d442b52df8e061c0406080c50ec54b7606192db90620cd296cc7ed1056221a4f2ca3f13c9208e819904506ce40f2410c8230f2a208296bc7730d9e1cd438e5029856e0aac81452d58ee61a7430b8668a5a71dd4959517d849e0934128917ca5a317dc2f5871ca59f13ec22487a706694b3641a887ca5971444964c8fd11f61eca103c2050456081c017460f8fba0a22304c60f0e0a1822963c5990dca1f442dd52c58f6e23944024835906a20cc3b152c38e7e07ca960c1ff040200ba404ca5b13f5201e4048781100d4afe10380caa57b187c3374f499e92160c7a652bb8e761dcc351877ea5731dd42e386170d3619a295bc8f9256b0c8428752b38b8e19b2958c5c70ee61a8c33452af8ee61ab43bf4885906e0cd2441c8850f3e220a956c7710e6606c426982212557074c954c96d14ba2582953c97514362982952c8e10f65142e1968331040620e441d87628a13142c3b08508a54710441ff8279002a0cc2950c7d9105221a2102c1bb040a08aa94fc3b5054d4a763e28818a537210442887b2a533210c42987b28e87109c24046ef8d921bbc3a186dea52f4a6494b8e45096a384294ccc43185e12c46135297898a12e46fc5295836a0872949c0bb017e1d8a948c05504f94a3e128838309e20c62946c18308894096126826aa003409401e80372001409684980332049) (ReplayFast.packedGroup 6 0x24864908010a6374e3c2918d44a52304cc1f34d5986ae4a44829817b0552232c8228255275e356416f87c9206609f40288b830756418c2bd8a49130a248c41889c126364ec69c7852309da147c82c4b83a0064e3c29188cb208a403c0bb8133170535669d7835725224e3c0bd8523119641148368309075241bc4468d58a75f0d5c12a9353275b0d5c9c6538b849e11e42184acd86ca29240309063159a0a1a999c92500214a4694884ed04aa0d5c3e79332a63700541995309916e41c2948c35702f60bd483688cb208a4a44837888d271e148c6acc8ab1ab14a460bd82f520da0b6c81987dd049e4e3c154852311964114984900f00c20dc414389851246270494883ad20c641642bb851ea5234a441aa8b8ea61320dc12a80c3075e4e2a5c7d0030a46232c822900f02ee04cc1b88b8ea5234e3c29188cb208a09549848d449e67093c1b28285050e11fc03090630756403a566c7df075a41ba524c365049e11ec14282830fbe018483783af201d29164468800941b4dcc1f749d98b32233632385ba915f1b5c0cd47878b2a1ef436c85a68c57095494846278c7a1d8a0bdc2552636416456690710f0e4eac00b803100a2400c02c906900aa05ec80b417d94ae269a0bdc6d90f7a414c29188cb208a095479b8f3302f6149c292857709da418c0be893102fe412c243844082fb095445688b12096121c222417b8db21ef42ca89c31252256c4ec8a45033606742d285a7119a05ec0be87310c56189c457874f141a074c49cc93912d524c6466819b126229229d5c2550f9e09ea9d3c3b320c529060f184ea8f0f41645669071119641142c0939f20064e9c3c187870f7a41a498b8357207a2904059831b1326248c4e090590a46149a9d3c7cf04aa4e9c13d53a98b3216ea9d3c8cb208a41642c08acd20e2148c02c805520d2405c36c8527138624a452288e7119d4e9647388c8a747276c9d0ca3b148d4e7e028836104e92b36566835726694e6e03682a2a73325149c9ca5913454da6837900f26bf030c44253458fce41b299ac7d304ef095413b4acd8fa6095413b903d0fa6095482c8acd09da13cc8259321002e09ea520d03d11964114411836b148201b48074acd86c2400c82c903d04a21f4c29188cb208a095413d8013148216149a34a41a07a232c822825506ca208c1b682a30fda41ba291c255159a148c2768a41266a1f3c13d8017268a41c499083572732412a9a2ca4104aa1f3c13d805526be405a4a1c94306354cd698e8a41959a148c276825527362904829936920964c3c8388469273d4c3e12a930e94834e6c566852309da095452087d304fa005c02a9321202e4e4c825533384fa00549a24a41a0e24ccc520904aa6674e6c12a845d266a405a520d39b159a148c2768255266629049cfd01700aa060c13e8799088d4cce9cd82f520da095481e933320e2232c8228f3500a2016402a900320d2405c376833d0db223946cb530584aa4c129cdcacd0a4609541ab903d2736412c9cf905320b213b42789063090e110c22088b7030641c42379016a73f4e6c8258acd0a4613b412a905908c2118c80b9071273b060c990539b959a0d5c2919399a07a4e5e2799058a6ef295c4c24acd9196411412a824f04a2094c819903d20964e5c16d905326ee09cc82c846108c6160480b907103064c8445b8325064e0c8427d85070a0a2b329bbc24f20664e5c16d905304a6412c128903d04aa290480b805504fa1f4c9bb539784a240f4463c2550f9e0d5c13b452384aa231c291931b866e4c6a291c8c71196411412a87cf04ee09ec1ab801700aa416481e901708de1154838904b116e11149ba93671326248c2915395a67e0c729bfc25500b21f5413d48c7918e0d5c9bf5389850e0184807537fa712231c81e93671326248c9c7937e8a472704291536b91124daa463c8c72096289c02a90172727115482c539192522622513c255266524d63c98935144d4e3e19b82552666232c822805120060d2482c538d84aa0054999536984aa113c228901726d241c29c4c8c72096232c9c6882305b64e24829538d86ca232c82282552712414c16d903306e60dc4837900f106e030c9c5c35706614e262259058a6d301543e9827c918f0954463901700aa4da49995385890e418a9b4c8c7202e0aa44659045066e0d5c81e938520a60b6c17a9369104641b423a93671326248c4d0889507d215cc9c3c1e309c94e16463901704aa4e1494688b726ef4ddc838538586ae40f419b88cb26ea4d9c4c9892326ff27049bf9058a70720b49c0c82f0ec54dfe465852320894df62d29068a6cf232c9b39044a6f7268c1f48889111a41bc9bcc82b10fd4dd681e937520894dde2319058a6eb208c1b4849720c54da681e82a911964da48225373930a295c4d04acd84aa4a34831818300aa3cd479c8acd26de4dc62ce8762a6df1ecc017829d0f6600bc4709363838612aa566c255251a060c02a88cb208a3cd479c82db09b6122c24684df206606b41b786e3159a1c743d985d1005d231e463903d06ae290652087d320e24d7e23790589483095413e8015002e290422387a70665290612a827d00a206342828216918f4d8c23a935f26da41c4234905305ea41b418688cb05b6208c3e7936d20e21edc465904504aa09f400b805100b211148019069115a4d8436c89931246)) (q (ReplayFast.packedGroup 6 0x35a3c6cd59207a0954414906f0f9e22ba06bc25106320c5c3c7800700160a1c9988434807735644658823206640f4128817b0552414c18487c90f1a00ec8258479050a261c493899513524c6c6ac903d04a24e3c29182550c56405c0bf84330f1e0c6c059933a80771e348298d591196208c819903d04a205ec154803b20c611ec1428987124e265406b9367156f13c482c40d782f60aa482990330076418c23d8523119641142bd8d59207a0944411878d050a2614491938f13420fa44448987124e26544ea83090f92095455b8d4504fa0eec018805100b201543f0900320d2405c97380b326c2174c18d84ed0f064c3c2d286d920e100ee0bd88cb06121f246ac8823271e148c12a803b01ae3514457c27d076e01445c14315915e355206bd06f119641146ac882320a605ec06b938f055240f4819878d10522e3c49189a106292e3e128898513260a1c4dcc007063522be6a285590aaa4c1206bc8cb0b0e411201dc78d20a635644658823206640f4128938f02f60aa4822803b20de20a406b8287000e0c6c4c9892313424ecc6ac906f02f6232c411938f0552411418ac89107d1035e6ac903d20de20a4128938f130e249c4ca88ae807705ec3c688cb0612414c6ac8823206640f412882a90a4641143f0803b08ea0a144c289871246249c4d0899526ce13b406b900f06c241648018b8f02ee16040998559173d035e23a817b1ab2232c411938f0552411412a83b7276e161c00f83e9088e22249d7403b91963564411903d04a24e149b3803b062a36c201dc25502f635644658823207a09449c2936709da11040c1901706121f84829938f055241141b0889920b2400c01d858113720f9c9cc80d6928b29644a249b984e6356446588230a46411412a812f026626e4807538582f6232c18487e10f1a414c1398d59104640cc81e938f0552148c82282551326265449189271342261c981900f20b216041f483e7025e22244dc478d9196414c6ac8823208a1e249c28db11326248c4d0878d2767160482c537d802200ec80b4db19ab240f4128938f115f22bc18d478da0a640cc3c6847b20c611e4825847502f64e143ef906f0fae09cc6ac88cb10464e3c1548523208a09541f483e7111204bc4dc900f02664d924dcc3b71b564ecc00f81230aae21fc3d384428f1b4e146ac903d0f1a22be05993648f1b05ec9c2827120661f7c83787d70f1a1e243c0905304e635644658823207a09449c782a90a46411412a8db10636412c4c989951246249c4d089b913aa261c141800100b6018480793b720c615ec45783e909ae405c44481c7030606b4973802f0dae174c2cc937ca76f09cc6ac88cb10464e3c0bd82a90a4641141db8da70b0e0f9c6d5812f0ab6048a457d0331ab2232c411903d04a205ec154938f0f120c6c4ca8927130e0a0c00480011326248c4dc89571b62412c18487c920a6148c822857b09b2239c83888b7115e23529c2d0330fbe41bc3eb878d0f121e040bd88cb06121f248298d59104640f4128938f0552148c82293850062014402c805520062e0c83490171a8a02cc1db8db10636418c82589930af6248c4d089d507d2222497385d30b4a1b5c36c92fb20e14e160bd88cb06121f2499e536b87d2243426c532ba0de0edc807427384e64e326d8cd591196208c819903d04a24e3c0bd82a90a461e243c587dd063641b44ca899705ea249c4949053130e26ac99542739ab2232c4119033207a09440bd82a90a4636c4825931b132a265c4938929130e26ac139878b0fba41b417a9053265711e4995828284e7356446588231b62412c98d8997125226ac4ca8927146a261c4c98923145226841399033207a09449c7817b0552148c8228285050e4c0c23a847908fe0024807905320c6045c17a83b720da41bc446882910ce0fa42b9856b09da10d43c2891110014c6e6ac903d04a24e5c9b34db19b6241640bd8273015e00946ac88cb104640cc81e82510552095479a8f3906c2400c9488285260611d48078441088a031406088fb0ec54a460bd8d59207a09449c782a91196411412a8985130e248c49389a1132a4d9c18d84ed09e220a4220906320de121c1db9053201e16049484db1a0b209cc0578d591196208c819903d04a24e3c0bd82a9208a1e243eb87df0fba0c6c837906d13260bd44919053134216041f483e711120d8441590030266403c08d887c84e741649db827320a64c6c0128d591196208c81e825104aa36c49b384ed09e24e142204db182f609cc82982f520da356446588230a464e3c15490451326248c4d0936b112a36c29dbcd591196208c81e8523209641642798da9041a4ed647c851084e735644658823206640f4291904504e6412c23c8da720b213cc2c08da91b56154c284427382f64c6c13980af004a35644658823206640f4128938f0552411412a93b720b216049df8441088e11d43d08285130a261c4918927134226549da831b278320a483753bfa0b202bc6ac88cb104640f4128938f0a4613b49a153bd93264eee49193b9938214729dbc17b263609cc0578d591196208c819903d04a24e3c3c487d70fbe0c6c83789931246268482c93b5804a35649c7817b0552148c465904504aa16046d583e911124ed49d78446a76b00a4012820d2592143c2a993b3888a4ebe3d3887ea637356446588232635) (q (ReplayFast.packedGroup 6 0x61c012904504b6093422187990f4222e445b907108e209b44be8a4b13862adc1828ceb19fe249c81e8829125241ba63bc33520792ade01d902708e2209479a8f39156e0cd481e882920de226444086650e3a2064968873720d21b646d64ab78076409c020824d0f0609b44be8a4b13862094493903d10520ce4837831712530edc55b9062924f0eac1999063066e41642bb85268bef00ec813824d08ea122481982ab05090c4e059803b204e418c1268313156e0c5a2f5c01f08810c4e4bc803b204e00f4831824d1e6a3ce44cb892913560c4c819892704de099c3c287b50f761f0415482ab055a41b4834904520a62294410881b20b217ac2fb87a10f4a1f8c278871d145a412c23f8430945b122c0c38444924f265c49489ab062640cc4ca8927130e25e401d9027007a28b48314b838f8e138c275848b091a07a451ad2d10e3a1f9440f4a2d8076409c126884f20e228b48128781050a11d423f904b04b622dc94692f6945b1f2c01d90271e6a3ce415482ab055a0ac4822905320da229482c92f71036208422987a10f4a1f943f1904b251a235424589258e6e1c72427c03b204e11b482c431392f200ec813803d20c6095c189906d0fce213c8258925204a0aa442689378f86206a492c03b204e1efc3e0907120d222dc2cc929892471f9c12b803b204e093413782670f6a1efc3e082a920e241a445b85990f6620fc40d484f862641b43f3825712f200ec813803d049a13d4465826f04ce1e143da87bf0f820aa4218843520e241a423a817f054a405c00992c7109e206a465c03b204e148e2299058862725e401d9027007a09343dd902504de0b1c0bd905284fb01cc152427380ae4b1a0bdc2570076409c82c92f708a611b482590710912035e45b928c8077232c822817b05524e3c6ac903d04a200ec16d82df20a641b413980d720b2160413e906309e24d9c4c989951246249c4d083e907ce223483787ed06c2400c099900f076a4dea13ec27326ca232c822817b00760b6c82990590b02035c16f906d1ab240f49c782a90166249406b82730076356481e8251271e095498d93670636412c2768829092e1104221906f003e1e841d982a681af356481e88cb01ae4dd4825939704fa232c6ac80d726ea412c81e847504a24e3c29183130f1e10c44d3892327724162189c27d1ab209cc81e8251271e148c1b09059200602cc9de831c84fb232c822817b00760b6c2c3905284e705ec01d82db20a6356481e938f0a46232c822825504e620a483787cf0fda09f4009805117060ed494f8d4506260da46a990630aa6161c6aa49259326248c4d0879084e709cc82c400d863600343c948af934a1e365258a2c81af00ec6ac903d1196411412a80d6862b0834105802e84e7232c822817b00760b6c82985811ab240f49c7852304aa3554139904b09e6354c28485530aaa035c6a24273919641140bd803b05b6414c2c08d59207a09449c7852304e6418c1b484f1277a0c62139c03b1ab240f49c785231196411412a8315092e035e1b6836b20de403c3f6806d253d00ee6ac903d04a24e3c0bd82a90a46232c8228f372066208c01d84af05ea41b43ee80d7084a1e3482c89250aee418c24382731a8a354498284ed0ac60c6463b8d5d132a06d446e89270902261c4da9303126e25c4110427386c241644659045124a15dc831817b05524e3c6ac903d2066208c01d82f520da1f743c68b8f124626841398251200602cc18d8995124e261c51a82872606016c8078229115e41bc44683eb10d204bc3258124915f40cc0bd803b05ea41b43ee82a91ab240f4465882304a24e3c3c6900301660c6c4ca8927130e4c0c807904520b224942bb9063076e22ba492d05902f60aa49c78d59207a40cc465882300760bd483687dd0f1a2e3c49189a1208a0f9c1f4888d20de24941b09003115e04cc6d4900f076e418a492c17b00760bd483688cb05524e3c6ac903d2066208c3ee878d171e248c4e080d70a46355426d93b126091e4644a83e88f1b35644658823271e148c82287911a8a1e3483189250afe3552492c5230076035c3c8938f02f60bd483684db1ab64db447290708f23356481e882920de1e4406b903302f600ec17a906d0fba232c411825105520d8482c9003016622bc6d49063076e403c0309303130e4a444938179030624949be4da99ab2232c411903d04a2148c6d49044915f400c82c8d591196208c81e82510a46411445790631b5313c42bb9346915f00ec6ac88cb1046148c822858d0b0a36aa06bd03302f600ec17a906d0fba35644658823207a094415485232096035c4ca8997124e24a44c389ab050e0024457878f15934e5c21a48afa066412c0bd82a91ab240f412888cb104600ec17a906d0fba035c4ca8927130e0a1423f90632606403c143805b146a264c49189a104e64e3c8228db1115e05ec1388d591196208c81e825120660aa401d82f520da1f7482580d7132a249c4c3828700b609cc29182551592416401784f31b52082c9da4db19ab2232c411938f0a463514819817b0552356481e82511196208c01d82f520da1f7406b8995124e261c142847f20c64c0c807828700b628d44c98923134209cc9c79045115f0edc837888d07d621a4097864b0452049206bd03302f600ec17a906d0fba35644658823207a4e3c1548523272e) (ReplayFast.packedGroup 6 0x40f4283937b270b05a4078537b8c821d8a6d4c03b204e3cd479c87c10f7641a48368627114a215a28ec03b204e060c80b8041087a06240bc802d002e13b41268f351e72416497b851d20e21f2c47c85251386292c4be895b04de066c3e086d71b51147601d9027008209343df826f12fa25fc5258a3b138625740cc851d038e15cc272535f8b921832973c97d1496270c2924a35856240ca45cd03305c20a7a427c2fb146910f6006859126f6096c01d9027049a4e1423a84870912418c819843d1172213c83687bb0fba0ac4135897914ae2614144828500c20d941bd8389201e40f49af906e909f4e14246848b001a096c79a8f3905f6213c83888b726421f140c18a3591aa13ac39c8a350dd1213e427843c9173096c01d90270082405c0c1932120b211b4838443da70a1224819848720c61234245847526f6003412d803b204e093479a8f39087a111c99087990f5a22ec83887bf117209bc1348031008a010401e82b120d2405c801906d25a2084c2db863f8c7e1d8a45cc7a70076409c126897914ae261445c906d0fba0ac4307828500c20d941bd900f207a030c19a48b98f421e6417d88b88b772424433443da70a1224819848720c61234245847526f6003401d9027049a005c01681790312060c21e9017008216ec83892e711aa1b5c0cd895d147625fc13782670f760aa48368217114a0d7c0b48422a5cf00ec813824d0f2e1ed43e2826f20da25e43ee82b114ae261497345bb8076409c020825b049a1efc137897912fa25fc52b8a4b147626144a3895d03361b5c36c90690b761e5c3e3906d0fba0ac4973d2e7050a0dec81e45bb8076409c1268f351e7216ec2dc862525a241b43ee82b10c1e0a14003895f01ba03bc8015385a6f6096c01d9027049a110c22088b702f2060c83890170f7e0104238826f12fe28ec4ae8199038e13929bec7dd10094dee01d902704b60034948903d26eb0cfc82c5291a0b200ec813834b2522400a9b3c34b067e400c81e9291817a20c4948536580c20a2a9b0c37b09e20c6418b8789000e0a2a9a3c7e30f654b9e12d803b204e09349738335004a030c224900f08ea018414452e78076409c1268365072a4e22948c351066536c62e5802e945b1e843cc88b9914a206a2fbc5950db21692006d0450076409c00682ab20660aa4244825b058641b43f382a500e201cc00f8f351e7211143cc88b90e3a139c39f881e801b41142fb8489001a13b4948836525ce40f46d89347145a41629a3c03b204e1e843f687e720de41b43dd93609b6313b40368db1201d4b9e82285f7001a4a441b2803b204e0ea41d2906f20c641641a2889125cd4a46276848904b600ec8139291268e0a7c15382e90fda41b483787bb111a4d8481e84fb20b2418c1a2837725cd4d8612d803b204e093419c836d10520c644cb8a4b12fa09ac020928d202d4d1e244931b84b6007c222529189da122412d87a10f4e0a9c150801d00da0ba4807906d1b6240f419884fb066e41648318375112a4b9a6d8c03b204e09341b58339016a0c5c4cb8a4b12fa36c2006c5f70912096c00692910f4217ae2f582a6a523096c2448442943f096c3cf87a7054e007c224400d8bee122412d8a1f0bd6003250fc5f70912096c3d084428f2302d4948400da08a17dc2448c7704b600ec813824d1e720a94174906d0f764c6c81e83390886110445688b70312061c0c19071202e0104238826712f225ec52b8a591326287c4d1800d20de0ecc1da90630456403c05a89290f2214bc2958c8e801b20a43ec800c945b00ec81383390912096c516897914ae264c94880b5201e4a7c1d8933ba0de418c947c829251d4c6e83690450bee122463b803b204e0ea41d2906f20c6223482c834525cf28b42bb897b27260fa2948c03b204e0d14126831b125220a427893a720dd31de12d836518ee3cde00e8025054e1e842244c7786ca096c79b82a7003e01b4224900f0f4e0dac63b4f3786ca1e7c3f6833520de0db481e45f7a08a096c81985f706ca0dc4411837306de403c8379063018620dc27d83348bef41142fb8a5712f236c682c8a2d8076409c1a2892720e2096c45b8a2d0076409c1268f351e721f2c466826704d64bdc3e087bb251a41a4836848d0b32015c37292d10b7123363e5803b204e00c40228041007a41a480b90030b321b944664927849a1efc23682688bef40cc82289271326261401d9027049a11d42fb848705061f5c3c087890fbe418c000800700c241bc8078dad04d60c6c4bd903d14b220dc1d789a320b215dc1f4888910fd36b601d8d59204d249e819904504b600ec81389270882111445b90711ab200ec81387bf09da09346a9903d09f6418c82c857708da35441344d539326261418c83170f12001c14349279326411412d803b204e093400b802d02f206240c190170082249c6a984430f3222ec45b90710f7e11c4136897f1476257401d902708e2010479a8f3903361b5c36c8da9a0d2189c2dd4d538076409c6a98d59868a41626a9c4ed0076409c80b8041049a0c6481e84fb20c6416497b85771aa2099a493c03b204e060c80b8041132626148199045049a1e0c3c48287000e0184807892709da24a481e84fb20c6416497b83450aee09b46a8c97d19ff292c55bc9c30a3924a61268339062d249e3c188250076409c0c190170082)))) (q (q (ReplayFast.packedGroup 6 0x22e44bc8a571326096c151829f0fda125c99d426987361f9c172939a820f0034829825b0076409c15482c7268a0a8a02dc00320660d4c81e900f00b60e041c2906320de1fb496782a920b20cdc00690530076409c22f88b912fa292c4e185830a4d016e1a9903d016a000c8198b83066e0034829825b0076409c126905908be09a41898399092e22e44bc8a571326252418d8317105213b4837889d0fda220496782a70c96101402d81070432159a45cc03b204e093445c4313866e00ec813824d20c613c418b899314ae0c4c9c44269801a414c01d902720b2117c001903306a640f419b824d05520b1c83687e7259e418c2ba84f12685000e1a9903d066e0034829803b204e0ab44938003201e4ecc06ec06106fa09349d382870f021e2413480dd27014e9e1268985130e295c52c8979132a09a43c19380924f00ec81382ad066e0934831847b20b2117c9b08a5712f222e64938267119a41c2001c00d20a600ec81382ad274e0d4c81e800320de0e7c5c18337001a414c01d902720b24bc422f938f20da227c9cc4003801a414c01d9027055a0cdc126882906fe1f7c5c7828514ae261c4bc8a59132a0c6c00188b92767117c82c53b1824601ac38e53a788ea0e7c2c782290add4e663f0887ea71f09343dd88ed04d213644bd8a5913752e0e5c1938986be400a9c0c0b506fa0c6a5c7c37f0fbe2e3a97bd2f10a3d4b3e12d8399092e0a82491c8250076409c126831d063613c41b2892320c52e0e4128353207a0cdc00690530076409c126803d016620ac82c906f08be22e44bc8a5713260c7418d928f09da0d941bf90632066248e24b8a1e91730cdc00690530076409c126826f04ce1eec156906d124640ca427c25b092e112496787a1003a0a9a310c24d055a0e2414245258076409c1c883932066418c1568a488197030c292400d801a1644065443d8f962402065d05901961224819848720c610f421d848d091611d4006825b0076409c1268f351e722e0c80b92f700824e0481e85050a0e213c31083371b52257c80180bd26f620c41988397072a41bc45c900f0fbe215c03087c3051641b44c282b125cf295c4bc826c8c4300ec97b905909da4b9c310484f8076409c79a8f390f7e1eec42746218076409c80b804125ee093479a8f390c414e0601d9027202e010497b9059049a3cd479c833f26c2295c4bc862184de18843df884fa0da213c8384b83a0b2032c2449033090e418c23a800d0076409c1268b83066e0d4c1af903d20060dec9b08a5706252e0e82c843d0076409c79a8f39270241a49c4903d067e3ce479a800d087a4e048349389207a032c2449033090e418c82c84750076409c126936114ae25e49c7862120da0bec5c1538f80764e3c813538980ae14142838627258e24029c0d05901961224819848720c610f421d8475001a00ec813824d0b3e1f040229381207a0cfc9c4897914ae4d864c2899326c14e2682c803b204e0934137826b0c4211b4154906d20e222943e19388a72f00ec813833f049a4a3c18b906f016a0e8c807538184b6032c2449033090e10f423a800d0a0a141c9c08da926594e06418906312be3cd479c93810076409c02287c1049a0e5c1ca906f201e1f7c030828b130a295c4bc826b055229029cac78905154e3e01e932ca713235440d88210dc61f94303484f8f8a213a984c013145b08a409140dda67e25e2065c43d01ba080c065451d84b622dc22240dd8a3a096c45d844481971474006825b0076409c79a8f3901961894313937b20d2400c3e08045145a36a406e49dd941e27726d4c03b204e0d2c82c40dd8076409c12680dd128e292c4be826f26124162516c0af016602c481e900f06a620c4292c3950661032e28e843d09da003401d9027049a032c19b835306be416481e9003007a02cc6d48a2d063a20a4837938920da18844be8a4b13861494984c25b0076409c236930908894e2600682fb0f861f8440d4a2d8076409c01e8997149625f4310906d001a0bec28e825b145a11126d4c353207a0d7c80180b30076409c01e8337049a229444e906d20de1884414939512f1032e12d8f351e72032c4188da927034b8c1984da9887a416441884fb0a3a003412d8391072e40cc45c938e9aa74ddc4bc48b9a0de418c01d9027114a10041fe906d056215e44848d22819700ec813903d26ea032c0188013207a10f4276800d04b600ec813824d0a1e162c45c8da920664e044bc8a5713264e1420d841f0552354c1be815d201d4e1601d9027049a0d941d093c106314e0628e825b0c4241b43e188570f4e11126d4c58b05c20e6420d48b98076409c12688a5113a41b48378621105225e452b899306320d941bf88b88c4300ec81387bb049a4e22065c00d087a40f49c084ed270a400c6d4803b204e4e0482c903d067e003421e850f0b164e14801803d015e1474276825b272e05740658621271f4e3c42b53978076409c1268423083e0aa417d836520da0c5c3dd8997262609aa9c2cf351e724a4a9c0d03d001a4e049c29002a70310f4276800d1e6a3ce46d493972702215a9cbc51d04b64e3e3cc84449b5302cc01d9027007a416419f824d114a2274422883d20da41bc6d48829063a265c525897d271309bc135817b1469147601280170312147482c8337087a003401d90271e6a3ce41a5833f2006) (q (ReplayFast.packedGroup 6 0x93406b9063092e31dc3c88a1f062e160419a900f207a02d4189831b20de1e0c3c787ed054e007c22488b7274a41c23c8c0d720c6016c493857b020e25e452b89930076409c12683a507660ec418e903c8b0301b4133830b053d15ee0018dad2089035e0069053000641142bd805b04b6035c1b28581207a0e9c80785eb0c42400a2f5c05b124e0034829803b204e000c82282bf0bd5188641880bd06b20cca2c0c0d706ca00348298003208a15ec02d89270076409c15f8339020e25e44bd8a5714b2264c4d183e90b020ed4807879120b11606310904481af00348298003208a15ec02d89270076409c15f80d7207a0ce41b4810712f629644d183e90b021886448906e8b031fb4001904501ae40f41b4800d20a615ec01d902706720afc02d8927020e25ec52c89a307d222249bc40d7801a414c00190450af6016c493803b204e0afc06b8575201e160405e90030bd70d1c09981070ace0f9a2c0c05b04b64b6a2bac05b04b64b722b3d39312f5035e02d8003208a096c1bb837526d1016e00690530076409c001904509da016c831857b20b2117c1a28d5101ad149623d87df0c41099e3f392ce820f0034829803b204e000c82282bf1571035e00690530076409c0019045057e117c45c405b89da13ec00690530076409c82c845f0006411481e83390b020afc6a888b880070034829803b204e4ecc01d902700b6400c01e9343001a093400184ed1b52099c4be8a4b13864bdc82c400384b641645c19343117225e452b897b14b228ac4c28525207a159c8378575113e00ec81381072066037480780d70006163c4964575820e096c82c8b832686003497880d7000600ec183858f19c5041e12d905917064d0c45c897914ae25ec52c8a2b130a149481e856720de035c4c98207092e041a2b3c0d71326081c9a1800d20a6096c01d9027049a20a45c783132066403c24b856700da0a9c83687d70f7623b444588008a4b4d0c06b800304b600ec813824d07260cb4197802501861e9c41b8449109e403c837847520660e2c030828289fb1fb443f40af818e1d8a02dc25b015e016c5c1905880b7096c00180d7015e13f481e805b20b113f605e931880b74d0c0578927117225e452b899301ae016c103c3a12782081a02dd343015e249c45c897914ae035c12d84fd02a614948378829171e40cc24b806d00b514960a980d70006227498a44fda68602bc49388b912f2295c4c980d70006096c01d9027049a3ce480780b501ba40cc24b8923062641bc3f6889d054e220400f8073089219a43cc864110ad0c5e12d8f36840f00ec813824d06ca0e7c18d80b5201d041e3f685ea815f035c27d903d0076409c82c833f09da0034829845f268622e44bc8a5713264e1427e84ff0006093479a8f3926f6041c18b80af016a081c80741079e723cd406b84ff09fa4dec27d903d0006096c1b28107003a02e4807838506fa41bc81987ed092e0a9a083c365040e403c1c2931f020d081e0a9930901e1041e1c2906f113a10f442b40d7840e035c6d490030076409c79a8f390406416419f903d0a0e4dec0b480d71b52400c001800d20a6096c01d9027049a02f482c80f108be00c4029906910621f0419883910a4a40cc4c282ad25cd035e00690530076409c9d980d708ea15d42b9906300060034829825b0076409c0838cdf07f235144af903305ca4e3c8364107840e035c23a857509da418c001800d20a6096c01d9027049a0ab4163903320da09a4807810706ca0e441ce903d20de02d46708317139628ec4cc4ce18ae64d62083c00d20a600ec81382ad2066096c0838d45003a0e041c6934d20792ade1b28391272e40f206bc575040e3384154857309da035c55c897d14962adc82c40d7801a414c12d803b01ae409a670c57500063384006905304b600ec81380d719bd3386006905304b600ec81382ad058e40cc83687e705420a94200801f088a1e6440d4ab99172416206bc46508ce405c06b90708aeb418c001800d20a600ec813905908be15d46aa449d8fda20dc99482a6840f418c001800d20a6096c01d8f39124e33841549345060e41642ba8b83117225e452b89851a8e359c55c84f1207a14949a5832d1a92287c00e80150186150c24e820718f1351e49382a904b62e0c45c897914ae264c00690530aea00ec9a2830720da000c81383f926c240f4278928f1a8e41bc1c087ed201e01b494f8475271d4d86418934aa68b0aa4172903320b2096c001895f001a414c23d89270076409c1268b83117225e452b898526c20a1481e87df149241bc41b832e99c333849a1c00d20a600ec81382ad20660b1c99dca2d20d93386831800304b64cec81e9059170613c4670533b84b64a44493800319bd4b3e03682a6970700ec9b39026945b22943e189498fce0b9440d4927801a414c01d902708ca119c80b852720e1159e12d84970fce0b941cc82a08a4f096c9ce440790522e3a18ed06f201e0c4e4148385016a0c6a02dc31d054d000e12d80032066016c134906d00da0e6c0838353207a0cdc00690530076409c82c845f0626101c18e82a708ea125c8318575271d0c760368313020e0034829803b204e117c45c897914ae264c3d082950fda41bc414928f20c60c740128a2c863b096c01d9027049a1124276831d015e28b2189c107001a414c01d902708be) (ReplayFast.packedGroup 6 0x15420bdc0031196412a000c05b208a0034831857f0001002602d90450076409c155800320960034831847f01ae0d941268ab912f2295c4c289a705060024217400181ae016c822800d20c60d94001904b0076409c126817b201e000481983b5074e41bc81e88290632265452c89a311220fb2000c47f05560f9c4d28a4b04c600020bdc05b208a003483183650006412c01d9027049a05ec819847f055601841f39373050505ee132817b20a5099602d904506ca000c825803b204e113415f83e70ace2ae20bdc17b01ae016c822800d20c60d94001904b0076409c126828b20de0ea481e80b51252265c4ca8a4b14b225f44d589a304ca41c43df88b1000b09bc002843485170934448890907da26944d08a4b14ae25f44d58a33051609bc00284350f1e1e2c433428b8f021e0c433426580b641141b2803b204e0f9c1f682a905560b0c4448891206641b483787ed0f8a206a083c7c310ad035e006906300060c74825405b801a418c1b28003209600ec813824d01ae41c422d87bf1162016c27684f5207a09641ca8391072e403c819906f00c211fc3ef828b130a261c52b8a5912f226a42198005252209ba02dc0032096035c83888b10076409c3df845b06ca0934132903d00b640cc1ce839b020e41bc80780b5063e265c52589ab144610d400787930fb24cea02dc265207a000c82580d720e222c401d902708b600348318365049a11fc21889ad1476262c4cc8407201e0e8c83788290fbe016a203c0b500c24e5418f42658006412c06b9071116200ec813845b001a418c1b2824d072a0e441cb900f206641bc23f80610fbe10c4998828a81af003483183650006412c01d9027049a099406b87b50f021f043dd906920da2294203839507220d4c418900f2066215c23f80610c8e0a2c8019059130a0d2c27784530af24eea203c26501ae003483183650006412c01d9027207a13d4291900f073640cc203847f132e292c1314407801a418c001904b09ea0d9420342638f0a1e04126898913560a1413184308a470034291803b204e099406b87bb20da03cc51683c28a47099406b8781001a418c1b28003209600ec813824d072e0e741d1903d2066403c27a847f00c202d4145935d063d0996006906306ca000c825803b204e09343c48107206611fc132906f072e0e8c81e900f09ea0184145898714b22654203d39720b10996001904b001a418c132831d89de4162132c3650076409c126810720661e24001904b001a418c23f8829207a0e5480780610516261c52c89a90f1e148c218410787220e749e0903c81af003483180032096035c3eb810708ea11fc23b903320a60e74170906f0fb241b43e2881b0802138a083c7d7001a418c1b28003209600ec813824d020e41bc1cb839d074640f4819900f09ea1f7403080b520da0c7c3e2889f132e292c4c482830552206a083c78b001a418c1b28003209600ec813824d0fbe1f64819906d07220e6c172903d201e13d405a831f132e26545258a591356271c21b843119c205fc22690171482414a06bc8cd020e41b406b9058840f2424445886681af00348318003209600ec813824d08a6035c19f903d072a0e44807903300c211fc158860f1aa609b2083c8cd001a418c1b28003209600ec813824d114a4164277845301ae0cfc1a5903d20060e541c88397201e40cc837806108fe0a2c4c2898914ae292c4bc89c9066e09b40b48ce10552108a06bc003209600ec8138453001a418c2778365049a09bc4bc8a57130a264c18c8ab7207a40cc1ca847f26ca403a02dc28b000e0c7a006c03b204e003481e937500b50036006803b204e0e4c1d29045055640ca02dc00d0076409c126805b1496265c1039045055640cc1d983b10639016e00682a906ca00ec813824d1312016c1cc839f074240cc807906f055a01843ef90530516162c23a84e280b7016c4d5897d001a00ec8139045057e0aac82990330006412c01d9027049a035c838845b116209bc0028ac881af00ec813824d119a05ec137405b93560034001904b0076409c126878504c6016c80b817f1591016e01d90270f7e41c43e09069001a09943c18365049a015c96386250c8e400c0598942801b000c825803b204e093402d903307320e941d983b1208a40f4837900f06720c4c4cb8a4b12fa0032000c24d12fa262413580010505016e82c805b207a000c825803b204e114c19f805b207a00ec8138ab901ba25e48078a57076e101c837405b8006412c01d902707260eb4822906f0fbe3ccc4c28a5712f23564001904b0076409c006c5231571000e01d9027049a00348298003208a0afc02d89270af6041c4bc8a57130a035c81985750b02418c2f5903d07562b3480745eb8b02418c2ba80d72066016c493857b020e25e452b800d20a600ec8138003208a0afc20380dd265516062ba836501ae40cc02d89270af6041c4bc8a571326261400690530076409c0019045057e093423d8a49050a0a0c81e8789137115d600690530076409c0019045057e035c18085751046016c4938cea8aeb16042ba900e8b03035c819805b124e15ec083897914ae261400690530076409c0019045057e096c126837101ba018481e82870fbe41bc44280bd2006161c2f540d780b6249c2bd810712fe28ec523897914ae264c0019045001a414c12d803b204e))) (q (ReplayFast.packedGroup 6 0x1e4a4f0ca210f251d3e504874e9283282c3a746ff940e1bfa499ca050dfd17164f085c4816f250405b401192660042495c92b00210a261278288a55f06d410ec77104394a56396877b8ed61dea196c4fb065e1e9c1969291804a111a947c8b7030e122c22247918e6e1e42524c6a51491110612d844084df1b3c137478780861e1a133c25704cd0c4e128831281970964065528d84ae4e6a8f2c25925b941c63e992faa0df096c99050538eea4af2442c259110909ee12a827a8b6716642d945b98b3216e245ec6d31179062e36a818a84f3095413c42a584ae0a92153c257054d0cb612c832c8eff1dcc3bf42a384ae0a8a150c25705410a7e12b829e8ddb1b3c37646e98d9e1ba2311c59d0c4516d62cc85b48b6f16642db46698eea19a219ac25906690cbe12c832e86670964199433184b20cc2335c7750cd5199e3ba86668cdb1dd4336466f8eea19ba813c03b204d111e12d84468893096c224444584b61112221c25b0885412e12d928c9433158450c462184b21882134c25704d1410e12c93109aff1cec95742058eee08126bdcd7d1af624346bf503383821594115c7770455405e3b28406a01f080c4c94f398b921c7279bc1971aa93cd610d874d0ca5249e00f81ac84fb1cb43b581d3124e09f245cc1b111713cce02380a294731b3c4698a389b5b065c6724da99af229065208d7c9acf037c0174d598eea171c38e4d519ffa428415e90da9a9311a423891b89a8f26fc4b74d458366101a67fc5290a1925b63b9896c939f273c4774ceb8e321832674c77103620872671c92303a533866708ce31b49278e47b88f50f6525d652989e292d321144b4457592ea15d42c44a4990f2339a523ca49148e3672524c91d149126ae52589aa99cf1ddc09092b28dbb1b2436e46e78dce1e442d5885699cb23142034ce39236368a670c911122a368266fc9f1129924be0088a0f125d31de3e187b2971f06c40e746eb8d9e1baa5c1c20d0c361d8a566c07f03a5286e3b8854d252927fe2f289e512cd274e50d89fe92ab274c4aa4ac9924625424f8ca5d13e12ae64888b8c8deb0f841ef8b8883ab09649a941cb83aa1bd40e5496b92d61db432a89d313ed2ade37a86f309091e46367879084c71b3c1314a5f8ffe1cbc04185bf0cfe1792524c9111b3d291e48b8da49483243c6bf4a398b561b9a511d04323ca0abc8d249bb8d4a4b4a4cfca3f133d266667489bb0486266250cc777038208241154a038ff217924fdc7190e2e129a4fac4010b251c6e30b8762894b068401744a389461c6c25249d18362101a4ddc9bb19c9273e4048a4e93971b3c99149c9890213dc4d989bf94b626fa4e3c6c90b421b6a4e2c04701e126c652e89b09383297450186fe9377339c4878ce89373109424046eb8e721baa4dac7730d6e1cec3bf49ad94be26a651f89f4934f02040e9474391b612dc3a1499999ce24446714993a592264a4cac6d30ec5264e2af850d0a1e10ec29149898fce20724c2d293005d25f647a890092ef1aac336496d8d621dfa4b4c83d0f65259604081cc8e531ca434a877a92bf274c4bb49438ec22402496c971090224a652989b4924f2854491ca5312c9233647c8900919706cc29f88b88aef1dac0fd877b142229740d885430aed15ee2bd896c91731cb43b581fb08e60872427c3852481208e36786ea8f2316a4373478f81d21e0e35086170c911e0636786e68c1f286c50c45eb90562264083444183061102239d2a9039d02b60d88472815702ac00980ac8b7702042f144318eca1b240d8872d0ee210c22c0c427249d15ee52e8a108aef25b410e4567898a159a203c7270d92101a2baca1b13a1159e36487270362065c0e7896112c6297452d896d13f608743a386de8aa3074c23081cc8a470cac3d941a5853612b20cfc1a5033e00ba28fc5c70c1911ce3b8852f03f60872218c6df13f6296c4b789631426086c0e681390ef510be2138472880f1b7c0e783e793f6296c4b1431d81f6052a18cca1b12e90a2e4b68a5d139d09f6396877a84d70114135426f8e6e1ba2131c5a90dd10626269873303a505ee044898514ae24ea06bc7f10fde1c7202dc83710fd003628e88b7005a1eca005c2570fe209f2004c7a70f56062422340058f561e7c03382a2800300ec813805b208a356406b805b208a0d94001904b0076409c126800102f60024819800520da0b0c55c897914ae264c4d3800d086a002c0bf892907ce405a006c17b00b6411401d9027000a41b41618ab912f629644d1897914ae264c004903301ae00348318365049a1e3c18c903d075241bc44683e90aee4162002c17b0076409c126828b000a1ed43e3826f008a41a2002c05b208a00040bd828b001a418c82c8577001240cc06b83650006412c01d9027049a098c80b831d000a147c4e08a5713260c641f3d03d074e403c099932c800b09343c1878f00090c7602d904502f6003483190590aee035c67f89aa84c7016c822800102f60a2c55c83e3001240cc131905305d21f9c06b800d20c60d94001904b0076409c126804102fe09bc3c087830f0a10d44d68a3b103628e444c85bb20dd0a2e0bd800d20c6016c82290590aee035c6a84263801a418c02d904520b215dc0bd80d706ca000c825803b204e11dc15f82631171099650d896884c725e44bd8a5714b227144dd89a326d6) (q (ReplayFast.packedGroup 6 0x352c4328d8d0d3e1da44258d868d3f202436489410c22199c352869f1b02361c04085a103a6239c36d4431a8164f9c9df940728364f1c21893db25fe2844a0744319b4a35746b78197118a07ec21853db921e4f6aa0dc20311f2154ca0cc8cd0a1a1f2c97d54178ab227d2a01c1cd0aa2074c9f2c44f09ed2e261188c0b171230346ca8c7b1abe367c0d8854d1b3a4f946b494031af14f961188c7b27ca2332a0ac27f06112e265c4940b9826243c6084b8997124f9e6cc890f1b2d2e269df93c7281608fc0d88b89281e284450a92ff12464f5c9f38197099a073aa07c84b281d504e26a8acca81708fca0593c7a792243c9e3540b91f2080ca03884b119a503c50892ff28161434a08c8b72809502e29485552815503e9fb868f281b362c4878d88a81706c411080f9281335344878d4ea78302f419853bfa77e243c9e054079b46243c6d04d8f90f235ae34f866a9ac3019c7994b8983621d94364876b1712368c6b08d6b11ba23cc2a68d7903f625bc4b892ff063225044998a1114c218442de93f7121619c434188590cce363aa02d04b088a085c012801701e1500e4b889290e86355aa00c04d27514ffe26d93fd8826164a2eac5d511dd4fee2a793eea7f310042aa8592a7ef1d943bd53e39482090c9f153f587a203e40a553f38b4249ca96ec28d25ba128c21c802ea7e315249f7c0f904414fb629f81fb14224bfc95753eb921a367a9f4c543043d4f9e9e48d631ada07ec29f8ce8a7c74f8c6cf890d1b394f9645f93e11aad4f8e48c89131b494f860d88197096a073c20393df92c21d1c97f8a1aa7bb014499e53db9b4a4f246bc8d6ca7b30a3418140998612024c04c802e902b203c40a87b2851f0a3c18053d79ab6243c6ae53d5851a0c229e9c3f90b254f4603f84d504f94f3e00a80e326494f361da8880a5c303ec9708654828f051c10d80cd279707d410b53c9846231f29e3c23118fd4f16195850ea78703ec10d4d7983f635e29e0c23f17194efe11f8b8a98174efc605872d1b294efe393872118194ef611f8b86a77706c413e4da993be260a520ca41047a36a29dcc7cd0b6d4ede36d93090c6d4ece0098124a6eb4dd410d53a7909621142db53a59aea085a9cec5c70ccd4e6e42289e2a53f03ec10f411d8b7e4a7a087c10f005d045e1158117023a00ba510c06d14411db62df876ca72f24845148800a643176c3fa85df26414e562bd877a917b10ec45e5393917e23329c7c7d527514e26347877aa7034e0436f53858dba4e064048a130ef54dd637d86528c5f167c317533b8a7e07ec95752e18e9a086a951c5c70d8535f641588569af716a452d496b836203ec4b581ce9af3151c6744d7580a616da6b8c1b101f607346aac923267531e605c80f0980f1a949964a5d8b7e03ec52e933a970b4b8436f4a5d92ea1792520cc0726ea35c439892a3170a02046bd8a5d0ce235f45208d790d5208cc6ba8c791aaa16fc07d81b1099a338c99d53798df6074a9bacd7b14ba1adc6d4536b852a23843f95369809a02926b9c20311f235ca9b3c06301494d960d8876d81f61db279bc9a912e535de4f187629ae724043b187cb105e215a52ecda91af64b6c6bb93651ae61da44da8d710b424a8c6038b85010235f4399823318f206c452e8f36a6cb212c6bd43e787ce072a9b1c3290a1d4d8694980f0a6b31ecc9aac61d10e2199a9a9c20904554d3602480a4a6970a543f95345808e19229a1c0e326554cee4b889f30ed94cce37d85e2a663011c078801d014920d641a86630c454cb62e38668a27303f489c532b8c361922994c1b30982074a991c5bf0ca54c8601d830aa63f20044f08a2a94a7070c52953198e0a1dfa98ac7cd275126b64d68650a623168436e862d261327b44fe530784fe0c1297bc1bb005d4bc63e885b6a5d7185c33347938e9a194a2e2c5c50f254b9e39d877ea5c30f9c0e652dd85264d8a96dc7350efd4b3e4a18216a58f24844ab52bd80b21f5499e52b391f21432951c2411b514a7e309865094bb29746bb502980ae16da317c0cd0c5d3cde0e68f3587ce1b726a4c6390ec5297679b8c0694b7171c3024a59809201343744a5780d21c72529c1bd005d2946316865113e227a23b6c76d1e691b9e36786e6949720ac9704a4388164a8a285c2590a1515de39685768acf1dc42b3400d84b60032103c7d9040d28fe2378d488deb0f4c37a49778eea25da394c76b0e5109ae3e0826a947b095c9b0449d84b2127251dc2b5205128ce129930694630af49754a2584b24d5210fc771043d0a0e12782829443095c94f443784a610da219c253086510d61298434850f093c1434285849e0a1218dc25106350c7e128831e8b4716542d145a58b2a16922d3c5950b4d1b8636486e08ca71db432946df8d921b7a36dc6c90db5088e3b8822284371dc410d42218ee20882485c76f1215195e3b686568ca31db432846558eda1952136c24d04d9256e525895a93c329644f04a0f94b24cca505ca591485275e52c89d692b329644ac497b94b225ea4f6ca3f13d9254e51f8952932328fc4c8493394a624ca504ca5314a1250652d8940816f296c05b49eb94b627aa4d7ca5b135d1d3e52e874e939b273451e4a07939a28c24efc9cd13bd171650785c4927b283c49e49bd947626f24aeca3b12b9248652b8920940b295c5194793944a) (ReplayFast.packedGroup 6 0x248c50881d327ee351436d88bf120238e4a1c88450ec2278c46e84131ca1351633880770b3e177470c8609102e38d434686990d02387c5d3878f1c49274637089d1121e38b24e8c6e109b61d0c4e888bf0e5a1b84121842f095e236c48794191ace3514701890128722bac574884526761d844f1841312e2394610b880d136630d26fdc5a313ae252a6b3c231193927464e881b311b61d9439686e1095e243ca0c8231047e380c64e8ba9267625bc4b892ff101228244918a110db623bc0e993f70e52167c3fa80770ce2182470d4d45a832351429f8e029a8b50641188c9d0a82324261ac1b3124624a40e9848500ee4c1a4e8c6e109b61d0e4878dfa8dc312bc3a186e1186a23143b28d67032e35143708743095e136c1218c351ace23140cb89d10462516a6b3d41909c2090c370874309b608c4a2e890f28be26bc61b4cd18f4e23522ebc09f0bad333622a8480986b136c3708743283208c44878e831caa26bc66849b380a250aa370c4e109b61b844d94c339a8e13da4d9cc5b1ca606cc257941904623a046678427267614fc4b889290902237478d46e1a8321b824a3c0e51acd1b863a18243085e138426d84af0dc230bc61a84270462511c5fb853f267625c463489290ddf237424046e1895e065c370823113651b8611881b3032e1d9439084af0b1a101c0e789610dc21bbc4d8917108ae12023a1c24309c2136c25787431cb2318478981970e4e08c466a9419128e3a1a616cda90b452fd62218a4f917622dc48048cba41e0ce491647438486138426d8743185a08c45fa89af283230ca3a1c24309c2136c52794190e8608c46664743832e17542578e51039e25844d88231194632ac46587429ca306cc1188ca2949f138412185d509b612bc10c81b1283239444628197080e073c3a3896125fe293c6744e519ca226bc73e54198b1a080c47c9418a8df244c632546d927a28baa35c65d0d8551a63098654a8cf0f2c85d5465921e24646334c6398c6243462f546197ce24345f55459802e14724d7c9af28a70c6499d542784161112a0fc1b3283d4bde0df92f6939f1c944e786dea8431ccc0409328a80f01dc30349af836a26ba9dbc7a710ad405e0ff86230ec50c6618c89b699cb1da42d093b6935f14fc3a1494783f614fc239c1b508e64aba45cd313128d175e40b86bb0c1110bea1384e1031a136c25785730b22090c1188a4f19ca175c45c85d70baa293ca1f9433280e2314217890d287a317c9f08cd28baf293c2eb9447135e3184789872728a5339610a944128ca21342188c59a31e2fe64188332949f232c37089b31cb11b8637085410a9a32ba465ca4f1196243c2a0854d1955232e5278c5911961d946728c9d28422fe2672c53f036a30dc70188c5202d293e5278e551862329c6fd8e5b0eca06c46724c5998b23a22527ca4f28b1463e8c7946728c248041a590a2a8cf0ce41a383452151519602a9463909a211499e5461867e0d0485d518fa8c2468c8448343231d5186a30908706924652a30c33d0676423a906c181038938fe3d088d49b83490c86383432419249e00989269b6f01543e9c7d32679320e6e08c830a9e151464f4c839906151c6db4dc1a8c215042a68c849b73370471f8e610a8a36e26e0d4611b8214fc64554618a9214f42a58cb0a883005401281aca87f3a14652c90d1d1126be4d99439135e50fa4d9ce3f1cc232942a39440935f26cc2a089ae93a31d944e848cb9caa3a0c66888cb18b910be72d8e33085e316629f8cd6949f151ca2d45d58e5631620e8c6c90baa27e45008809138224e452781d10bb223ba80bd0171d11517e5fc890f17e951764878c30a8b7328c4878ca6a8b338f44878e40a8af06c42398ce8a8ab020413e54539d0e3c846308cd508e635e2377c5d711ba1b8679089b31d1d175ea208e588bab1b2437786e10bae07444b08939138229542ea45d78bae177c4e09451949a23ba4d7d447084e26cc46e89af0901511e0da81b317ed26ce66e88cb18d126be4db831912264cec66c442f98b2335c78a8e89036a1d0c4d989af101210bca278d9f10aa511a62cc7250e663162a27c7690dbd17b62fe85ed0e3951363f287e30e395126a248668885f1464217544b98b61cb47895449876e199aa23cefb121a3bdaa22c9eb0c65510ea1e8e589173243c48c8e8d18ce22e466d54419c7e329445c8c2ea87f3a2c4898e8ea87b396c4868e56a87750cca1cd42d1c7250de4898e34a86b246466d54339c6638bc4868e30a8633804701890d1bfd50be425884d01e150ae3e783612679501e62c87331ca239f4a1581b3280d50b6a168919121e38daa16ce2f121a38caa15cc591ca206cc3a146dd8b421b72a14c8d911b6396aa13c4db0b1a080c466942591f21434a11c8b7209550864628d44a83b23e4a0e541f83623292a0ec51128370d640ea540f8aaa4ad2a03c9b704ca073a4d1d35b134550062e386a50c194f9e2d681ab04dd4f8ea008604a7b715ec9fb53d58fce0a9a9e3c6b502ed4ef600a80a4a62315642c94d958e464c42605c3f927a92e262a9859294c320dc1d483308863290412184308d3f1aa443c88aa88634f8c5208c0b04622e242188d9b181a36549de8c7b1b3e3674364877103622364a0d8d691af207ec2a388f312de25c418c892312662984a0985bd1216266442c93ff0ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd4415889910f9349e3ef82869a4b34a469386751a49520e05c8124a90301843ee8286910f1dd441b87ed110d22160618884a8ff14a428753f78e424fdaa3ec7750eee31ac07d8cf4a8f70a1c4019479940e263aa3bc063024951d63f6928ca8e71dd43bb80c300da04b2a2fd45f1fb23eac1618f76a8e3118423291caa8bf517c7df82c71ee5517e15f82cd1f0907660ec920ca8bb030c1d38330a8b720c41a980ca87d702cc1f553cd90561fb444d865d2799409601e90248b6f4d3c2db804d0615511e2fa934e87d720a41b683eb13460c6aa19c061286551161d78330a8671f741b883eb26e60a1aa15c9df127d500605983670635458ea00916308d646c2a00c45508a64502925c5bf0cf6194a8ddc85f0d0219528b6d38b22da46ec22c924aa7034e04766867b1dd54f6e232844f233d4e2e9c5916708ca46d29c5c44d089e451a764c68d1d9119f633b867d1d953b2634086931d914e0633a86871da94c1e43a85cd0ccd33963918ce481df03bc10b52ed91624e2a963c04d0f8e17ec2db520390621f3c1ab8856897b12f425984b5180512f661384bd1a0d2ff626584b7099a2ff2857c4b51cb140be1cb8330a033069c37449d193a20b0c15b82cf203127464e882c9056240ba4e8c9d12039422e8d7834b218d3a0e741921d238e0ce491f4e839d060cec1a2919a9d0746ac19f92089d0339f48e390db068e48fa73ece7d21860d1484b4e7d86960d248d54e559caa39f4907834b214939f619f8341219139568c891b30686422a729ce53238a0d0486c4e5386860cfc84a4e51a43642bc1a591989c57054c0b686689c530ac415b91a29c03226449b40c1844a03040914df9a42a496c1a190cc9af719143614d6783c2028a640c20f0ec5313e90191a5067e48e25b1c72127012d7e209842b0b252bae47690ca95cb2b9427a84ef24392b9693684f3244928764aa8a1c95c31c849ed4adb8d3a1dfa56bc42b09cd2b4e6ad84271ad914f629f853d190128861d48837065d274615e917e92b30bbc13a492b9c623a1c2138e588ed71fb451047438fc6238a2e2c5c50d1e1a6462745c596c61a345af40b78c0a0bfc303407980f2090c05b82311936243c64e45978caa094e3a2877a83ef063461241bf8e8637e20ddc8172801046638c81bb037e19a408c802e839f015402c86e880f3073c12180b700f2243c710884b2871073e12180b700f213842e28243016e1d9c21580790e5624640e7877b121e50e434786750d0e2ea47138e1b0e6e205c04f9400839f090c05b842b04a606d403c88db0e561dac36b84af1422285497f89b11412248c99d81cf0852074c0c681f700ee15342a48e3715d6380c5748db50826233445f88d111a623bc41e87f50f660a44131c305136607e6101821683ef00d467482210e9607e40fb805d1266066c2cb92c684a7136c03c82430e8602da0e7c24f04a6120a03dd445142501e611f8243016e1384613872d09b60864a0f8ae115ca37e421586d7095e2e9c56989d104c625643a381f903ee1dec13e8a1500f601e4491892b039e25740cd42638e6e1cb44b892ff124628440e79295031a1d9c1318e1e93a3309c10c92ed04fa1d1c4e84ad38ce21a3c34c86950d06387c71a8e191c4a205c39b8d7a93a3326c6138e1925da1cc40e9896125fe256650d8e388e93096c12c850915a518564b989a912e21dc407d85bf12661d2432944298e66073a05bc959025e185426d8e31085602dc6fe88f9119a2344a16884b109a0c4610194050a1902de2158959016e138461184db1bea06cc71888db0e661b5c25782a91c6623cc2a0823119324cec0fd847312e2257c491892914c6074c2428481121601ec03c84290fbe0c424acc23f1749248614887f28c2b02dc6d784e11846136c6fa81b31c62236c399842b0dae12bc15485290aba155464c8e331bfa23cc99d81fb12e2257c23989231252298c0e984850902242c01a805f0fbe05fc188c287130e25640cd40b78b1a274411f8ba509c2308c26d8df5036638c446d873315b62b5c21586d7095e08c464c80f927e225bc4b889231252073c0e98481031a05fc040807b00f2109470b819b0e6e098c4ab8e1d124203440fc8615016e0c3418885091bf9351630f802e986b19b433587190ebe08aa612c73704c5274626d89d11be9307e417862297e71cdc3064b5b8b5a1ba256ec04f00a61ba24d6c8650b7e184c4d6890a95b31f0c18249d18a9638ca084c109021a00ba413c20103fe1f6e04a808d005d1b8605c81268c9f1a54a2a45c5921e30a2217c817115510ae27082430dc210ac61385d509b6305c6108c23283208c460c8bf3085e08fc5ad933b25fe284442593f70d1e307a217cc2712323092215c6e104862744a1984db0dc2090c4e88df504623264a0c8dfd1c5210bc215876910963872217c96f267510ae257842f0dc2090c4e88ad915ba136c6fa84e11c62175446d94191bfa08c464c8413186a22fc71488090db61dc429f81fb036638c446d86c915b62b5c257823f26762e944b8895f1c66282449189291266298c47988ef03a6120448589410f721f6c2ef80790856193c41385c4986b14fc48088450ec2278c10b880d136630d44b8933a93a310bc37089d109b637e4715876503662b8c573872d048612bca0c82311c02326c29f81fb255e25bc4b892ff1012) (ReplayFast.packedGroup 6 0x307626384d31839329e299852f1c81327e64f8ca71961554600980150245553e39d86a30a3d553637a83d91331552e30980fb04363cdc32943e187c20f6c4cc54a3840623e4a514dad8ed236b2aa4c8e10b9a4b5aaa3c1a3035600baaa2c2030abe4adaaa1c52f036253349548188aa8331fc6c980fb171954fe46d88d91c8d4ad610192b4aa7b0ccc3cb933ca02f009436a9016aa7724dc3e194caaa73285c39c92f12a4d043608682992a69431e86386d920fd06de0db818aaa6f48ec92186d922b554d62e58074994f14bc65353a98c1a181c3e393a8aa67018c02380a69eb33d647ab871caa631a44346867717b154be3648769128154b643c939ca0a7046c8295527834e208a668c79719a14cb6353932caa1723e495b850f065203c236ec7690db9329e2958531194d50ce15b9432a8271ccca0954bd8e66549aa4fc8312a15527629a949ea8e352f4a4e5401867a50029c0cec9270119f6340867c9acf01246b352ed88a24bb25b1c76516c5512e2349470a7e31754a255329836a4fc27c7c73326511f463e88f8ea9c30b8ca7054bd86ca52f2700c7e11c01076603281d8a05f20dc8175445818651124acc04b12b109ae126826a947b0d4c51e449d875212729c2c7210eca4e12a95c7350dd128e639b8a389a8b19b433585cf1a8924963678924aa531d8c41ac0c5106929463098a50aa4f236c26088ee93db1a3c31b89ed27ed54963d487ad0f621e8c3cd9501121e2d52a91c7350f01411e3ba9514a06b21fc3374a3b85de09e24e8c9d1208e28ec8c582c1206939467298e50aa430fd4988551f80fe09f2a8ec33f1fed14062808762aa371a2c672551991da466aa8bcb89054d54562ce86d12a11544e47c8762a53f151c94f5019a47644b41b59218942f1ce480c49ed93da285aa88d50f123a245c5ac550f9642243c59253f38ce64fca823c9d1208e46ac15791e6a9ab0bc4a6a5501aa021ecca6b87b312262d62570cae1043954369c98566aa170d4c42b550991f2541e1018762aa0b1434a0d8510aa074cf4202827aaa031ecc5a494d7923224345a64fdb961e168458a4f9d8216187c3344a5b8d4a296a7c7c6e50b7120ce3f088330f65221e4438fdb06e60db41bc8f8f1f3a51cc7ac4887a9ae3d641b583711f3a221c7c754d78ed63e3c1b38f9d1f3f030c41b94449f373e6ca6b8f9f068a3dbaa6bc33b29ad3e6e7d78f73067e3e6aa0dc0bd2836155431054c5a98a3ebaa7fc013003a03c24ecc0530f9a2762a7ec68b1d2d53ee7bf8fdf068a3ecaa7cc7750ee63b0475986751d51536ea6d8f8290e721dc43987b2a9ef2c9458c890f164153d62b6828d095153ce75d8eb5121e3ae2a74c01b29d153c6a758f82a9df1d4430094ed8bf61922a75cfa3067e3f926bdc7750ee635ea734ce6f1cd2243c73654b9a9723d446f2890d1bc53d4648789131bd13cf67a8834b1e7953a63f987b2948709643e788311485539e05e941aa9cb0ecc18454e384b609642884a31849e28c2a70c1651ac1537e03380a2a9bb1e7c19854db9f760d147f254d984b20ccc3d4802ea9af0ce47bd54d58f92014413c54d3923a3a227a3c15d073e04a27a0d4d11e8e3d3c1a28f40a9a353447b983491ef553461a3834b1f5d533e48b8d3aa99b07ec67454bf8f920bdca46c04b04f13f6617594be9e771c4c38a877729193cb679d8f2d1eed3f2e7e58fdf0b063f3a7e5c5790afa3f2a796cf2d05923f62a65c79f10ad0fae19e83eaa993229421154c78eaa1d4c95a54c59e620b047bd4f2b8fda0a92793d4c51e4e3dcc1628f2a9e4f0b2c15f8f26a98b3eac7bb82c11e59530e1d28592a9831f9c1524fd780ce018c1de4cb7996e16846594f4b9e9618a47eb54a58eee5294a60949f292b525465f54c1a94a1ddc6508e471c77151c71d54bf8fce019c15254bd8eee3e34a5e854f0a8a32a2a5ec777197e150c73754bb9b8e37344878dcaa97337b46f589191bcd52de4878f0aa91701b414f4f8da91652da7b6c54f1cdd3ca67948f8d1e560abc7b94f299e520aac15a8f269e533ca41608f6ca96f1ddca5b8dc30a763212a5bc7770a5e14c46464f859ef63ebc1558f949e773cec16882c51f093cee79d82c71e4d517ea2f94bb29723eac15682c5296d52eea2f82a91ee63ddc15982cb1eda52c479354b985520aac15f82c11f1e52c479654b78552517c7c694b11e5552d603382a2a967019c14f54b180ce52b63f382a29f3352b4a588f6d05863e62a58c2b705563e12a56cf731f7e0ac47c6547da95a51f2a57c171115533ee67b8cfd121e33eaa56c7750eee31c607e80f918e152ae0948f60a9530fd42c95493a6ee33b27f8c88d07d13e5e6a98cec86ef3fc47cb837729253e5e7cb8fb29fe33d9c7f883751f85529e3df88b1119152963bb94a5193f14ec29a8531193d52963bb94a51c8214bc65354a58eee14ac2998cb0a9470c8428854a1853a12a2a4fc54d0a8232a2a4ec7771b7a321c2a38dcca9372ddca4ccb7b122e2e02a39c3a728e5525e02f8d26a92b14fc737549386ca0e341c48f5528e63e327cbc36506f20dcc7b094731f2d52463f682a2a91f1dd43bb8159025152362b6856b073212a2a45c7770a7214dc2968cb08513017c14454878eea1ddc05c9486a91320a418d5487829e51da676c0610716349a635cced19fa151c63554858fc2)) (q (ReplayFast.packedGroup 6 0x243c48e89191d8a08fc131890f123a17664258ea88b6f240442288d484c71d9c3128263047e08e4487891d12321cac3b88c452a7e3b147239511164606c42608dad1c2613944d78e6f119a211445f88d1107a1ecc7ce8e9d0d0e1dec13e8a15010a282469194bd082a20342ef85d90b6e3f444994dad8472247411f890f254a3112317c5cd12ed098e11f8263121e247448c8ea910963b12131c23f0472243c48e89190e5618943b38c451d8a544459181b10c5e23343e5883d1b5a234470987b3099a3e7474e86870ef609f450a8077010a248c6918b8f082a203414a818d04c53e7635d873710161724302860d04e6058c0fc4dad921e247475d8dad099a384a6d6c90f123a06c46d6462f8362243c48e89191d8a1d9c3958e6f03f63e746e68403270a18bc74e86870ef6284497f89f1043a086c29480f31c26133413e80851a460a341e0885910f20474759462f921e247448c8ec5080606c43b3872b0d7653e47598e130c2619d4266877b04fa28445098a1500ee4bfc4f5892304362e3c079818d02ee18bc1375385921e2474952cebb254a3a7434385a1270a065c70952a5923a243c75d81b112323b143bc92a4a9f3171cb044f9d923a243c73781b11646544448c8ec50ece18943bc85770ce21a1ca7c86751d3a3acc2e393551f3a3aec952d2a52c3236b2952cebb0c4a56b42578dad9b5a384a7cec5c71f3a1b3c39b8a3927ce294caad92a512494f2e066818d27955886042827cab5b027c20a88172b5a175ab0fc4cd1b5947ee83691d3055e47eab0ec5cd0e394a9e9538222a6c70c549b1802e834b157c0d2561b8406538a680cd0117fe132c60d4d01899a1354680561989aa585e68e890f1a4524b6146892cac2b01dc184561389be15aa3e8c0570fa1159e4628566ac230c24180881326794bc64e6898e97f71ba4978882284eb015413a44d1898e13442698bfaac1f15eca664b5b8e7e06a45ad4ca78a76329a45ec8d11179583615a9496aa6b0a4ca9a410d81e64ae2047c08f03860432b05c25b04b21422b04c11510f225dab03c06d0549581619483c2ac0727dc4af821aac03150c6e655ff8d761832afec543061e4852afdc1b12556086a6a3cd4709f15536031802ea9eb0e1418f5301806e09b25bed30102951bd6a7a84a687c31bd4aa683e116f957e69498622abef01b4091411d8ce60472493c9272699572e3858762982f167cae544bb8976131c2698c16abeb16fc79b4e3b8a9a38eaaf9c5a12bdd57c63af8666abdf1c943b486da9fab0f646cf4f579faa3ea409d8f56ab3f285ca9c81a72b3d57b62af828d07fa0f0279cc8e11e713cde07d86131e6d57ae1aa9576abd30cdc9b055e794b207caaf2c55f25694b0e0dc80a109be4b0aaf1c6a925b557663a3862cab870a3418249ef8d2203544f795c29e6f088479b95d8abc327bc31955df8a1e577641d8622abb7063410b55d98cf2194aaebc48b0e39575639a88229b63166c6d855d38d52364aae8c68b029927be0a4895513dd37c626684c11be1573e47c850f256e0cac42b55cd89321472984c94d029118d69848634ab970634a9555c98e6a2b74aca55c193c657029f1c6a30b8e1cec9f1954eab8f294cacd8d58ab8b038452955c38d22035431946f78ee2184c07d86792a96086c37b894112dd4b8e971850a82f728c402f817aa55f1d7c10b492d8abe0f02239c1b108e64abc22a892cab8324044689298ab7f08043b155bd8ec2085aaddd26508d646fa8b1d1632372492422c916aab73035c15255b78b3a187c0cf42678602099c18550358f46166c3d4859d206956d63ce87a5103556ce05c95b180c6048aad7c5f50be656b6185938f80b24e3aad5c5b50b664d3c02687c7061556a63e685b295932b240a555a78f96527aad2c6011041568e279922aab4302e4091559f80a6085aacec183088d4e9637689cb2afe4e92acdc8e111be4a62accc6210771565e3ce87ab10ad565639a882325e254aaa82c8f92a09564e06483348b97172c492559184aa09641b1558d89b60c2a31bc30b102a5632318c6310e8a18da71ece3d0a8e14fc72d4e3d9d12153471e558fa46a1154915558d86160c043f3929cab171c1c38484a6ab13018c051556198ba168462448db91b65582ac3cc6709aa35020dec4a3095606f4223558586a255da9e1c1b12785126624d84990e39560e3818762ab030a441e0557f8f961f34376557d90ca03f4a34557b8b961832abcc831065d06ee39b81baaaef02f4078410f8a320f5412f91a28217042c0875575864a143aab9c4af0b2555c6ab885470a9e36faab8ce890a86379aab7d293285d554e4e59552aadb25c44919412aad71dd42e38924aad321e4336556781860f02ab2c11f005d2e86343868f1741556e46f87af2ab5513e0cb88c5289d20fe41f87b2a64f1c1c99353b7986e4edc2a18c14a76f2d9c61b93b71829558e07c83cb0291302e03b8c0aaa5b1a94a9653ef83624fbaab0c8d91cbd4a8e30592a30c11557e14d87f2aabb019c053555b8b8e35647ce8a52aab3142424483baaaaf19ac33785c70d8d55560d89412aaa74d3c3764bc98d0e2f22a93c7392a4d4ede0fd80f9043d3eae1af80f09817136c6054147836206340e481468dcf1cdc373409984b20fe4146832b0652205404c4887910e3eaa3ccc799276d37de26084cd1bed) (q (ReplayFast.packedGroup 6 0x3349fc811f03f2551ca0c442f882610ba59ac7750406538c43c8a4b25c622dc28848d78eea4c1c9f442d383621dd447c884d0e560b4c3b3877b1422284c50a92ff13d6248c3a687570c2227fc31980cd01aa07e46a7818d27f212bc5c7474d8eea545447c883d108a080ca71876327d21c2c3678875260e506433788a70b2603cc294822085a706c43ba864b11f2213442588cd0406362c3a6875711ae27fc6ed85550802143445b94051c424ffc1698d33263a196c1ea825f235127fe101836501f24b8ca3f822091af06c43ba95150c9623e441e8845109a080ca71884b119a1cac4b892ff12462844a09877b27ee34cc3a38ef50826235c46880f301f2292c3d98ddb0aaa56023a6c77511f2080c3b186cf04fb1b4c2db407b909a212c11d890f0e5609f46298c1318ae1d9c347861300f509f608788f9109a212c466820304c6243c39581b104fa3bbc6c987670d1e03543bd93d11422284c69b92ff13d618cc3a68ce90a5214349ff941084fb043c466884b107a2cd4131890f13fe09f259ac20311f21d4431190170192144428785530a3927fe07d86830362043c47c884d119a080c11d891d0e561d9c309877b27a2284450992ff13d608843198529019a035428681f9133210c40d193ff0a3909f634188f9107a2114426820329c6212c4668b371b1609f46ed855508024fe42869419116e1b3c3d98873280a1d8c14d88e127fe1c443f9931d1146536a13ec0fb0d0606c410c8365079604a413e821b265208843a38e4d0a524f449ff8d3284fb25c497f89231422504c9fb8d331dea104c3678f550ec5043e425823b04c6243c0878b67036209f45ef8bb314fe2a0c3958bd70ece27fc3ae8c0b0ce21a1c9838bcd13c628e459a4c0b83621dec2bb8a1117364bfc200952d267653345e68bad0a524ffc2c98b81095e58824ffc263121e043c5eb876704762d9c0d8827d17be2ecc53f8a830e5624044268845107a2e344ff86710d0e2f346038a4b0f664e7440590431156163c2c8841308022e045cd84d52bf9301e4688b359752587c5f249ff83622ecc0fd877b0aee284450a8b9b25fe248c2008879299a086c29480f31816164a087c27d0476243c0878c371096243c3958e770d1e1d9c3bd8a151246284c4f58a1125fe39ec4268d6f01aa18cc3a6861111ae03cc07c8c071a2239c4a108e40821f09f411d8263121e212c087875d13fe19c43478eef166e2cd4983939a93ff043c3ae8c3101e603e44ff8c57152a2a4c60a88790cde17349cd49ff83f61cac0d8924b267633a429489ff0ece4f446dd93ff1a6e33f460389f5269634b26ddce4f1b76301c4fa8e4b269712bca2a49ff9dde376c7268c0710f24ffc768866f1a6602043ff85bd13fe504a925c72b12e24bfc4918a110ef61d9c7778c071c423b4426689a69863043c3ae81fb0e56235c6298c570ece1dec5088a1525fe25d499d821b043e4edc61886fb0a5254b49ff8c49180a020c3ff85e491af1cac0d8821b12e24bfc4918a1128261dec9fb87671dea3bbc6998e21099a57ec03b808103763b42087c84b109a043c338868f0d2a3bbc6298d8b1da2235c07980f925a621e46ed48d7836207ec10d897112e6248c4cf94131a66104c40b88ab10b221e46ed86158a863f42087c83d109a212c0fd810f01e603e430a933b11ae34449db8c57080221e42ac8775077e410c199866f0402572a688c83d109a212c39581b119d214a49ff82d30ece1dec9e88a151a6e33f4491840110f227d4605c3bf095e0ccc3108b8f0402576a169ceef1b16376c699840110f201fca0983d509aa0f044b3827f1c42264412f82d291af39347278c311b761d9c3ba81b119d2100443c93d10a5234444fa83bf0856410c19986cf2b7d185641e88451202212c395897125fe248c508877b27ee1d9c77a8c53166e2cd46ed88d1036238843d99413099a26bc69981d31c9a2034605410f909a07ec30a933b0436087c0d8852918624edc60993ff08024c74602810f1851185641e88451202212c0fd872b12e24bfc4918a110ef64fdc3b38ef518a62cdc59a88d1036238843d99413099a26bc69995fb1c9a104c26d880d052a585213ec23b04c6243c395861517662d9c0d881fb10962f5c3b386130cea1dec2bb8a11142628545cd92ff13d6248c99d8ce90c5a2eb4294859f27fe27d45c084af04fa2e3c5d48085031a065c5e6826f17c91856487872b0c2a1a0c4258e77109a1d9c3098d6f00f71dec06a807a8c2b08ec48794bd0c2a212c39581fb270a03ec3418c53166e2cd40d8821b12e225cc97f8597124626a4508885928261dec9fb8d330e8a3bd4329924b0b7a3b447108817147226bc4f1934b1c991856487823b297a212c46b872b03f64e1407d868318a62cdc59a81b104364bfc30a8a111da24fdc77a8a391c42278c4d788e11c9952f639581fb270a03ec341884b1202314c59b8b35109a211441e81b1043625c44b992ff124626a450894130ef64fdc69987451dea104c92588d11da238843d993e7099a26bcafd8e4d00ee136c14a9610a70b1a0c3b3877b14224bfc4f89384a7131d9c9c453e98f664b244ca4319863208829c2c61326eb03ec9ba52a58b52309410a86489fa30f2c187838e9f3b086c970874713e2284494a459792e64bfc4d48a110b2d36b607c93e883ef07dc5c74263847e) (ReplayFast.packedGroup 6 0x3c5c9f08e5c8c9f244c03d93ff109608fc0878855119a1cb40d886cf184a1a6c4688bed031a4edc3a68961171e12bc25a84c928dd043e46688bf021e2d8c10188f929c6193c2a9850d0876143c42a86cf17e22d64773929b273635c647084af0992350c241829528a9043e10188f90c9e154c286843b119a214446a891311f2080c3678bed1dc6043c6b8464f919a22fc32793df16c553e634c867a96c72fc47738b631e354f7e32788f904061b3c5f88ee71cc212d49cdd4f91ae31c6c9db464f9226193a5b1c6950cf7065c5b1464f8e5a06c45f68e5d1dc612d4040864f27be074a0a3c72d0362153c43281032735043e2df867b0e5a06c404080fb0e9a53e46b8810f129a051aa7cc72d0362020432780fb0e8e57eaa5ec51d0a1951fe9d58362832b14340ca858f1e810656101850d0a2215540ca546f91f2080ca718b511a7e397494d84830aa6238414a850f28ab12ac38a92e2a88b4b8c287511da0f604f488e543796fe020469554218daa1b4c22254119d8e244c76153ff80f6212c71c807b286d1d3634192ff13e21e4c484874ca7fb51bc63453d3a5720e8c12953d18a1e1d8c1ca83970e1619ba9dbcf0f12263c2a9cdc5970441065697186cf2882075203ec07d032a07329b8cfb50ec54d9601180290b36048c334479393e24bfc07d8221043e1bec3c94df183620882615cdf1183612dc615534b8abe27fc4c952e1898e134c6144fa18e3212aa408c8111f41492e02895ea9fa31a9c0bb4fa190161eca7c7c6d126e139fe1ec81489cf707841844e4fa5821d8a725c203042e06ac0d186cf11f22334a7188d10dca1b8c32493430ea216740178a5325362384720c5d10e3936b66d68bb50d323a626efc13121b536ee7f1833f1f411bd60dc84df0de936b634a8693177d06de21c81b69b1f185c33549db92ba276a6b5c6172b9619ba69bc6831d65344640b860498af185c6b5471b8eea1c6a2d7c5af0dd130c630b8d8e982b01e49fe469b8c2e1a6c952438f87a203e42a7885d071d302e055882113a1301e51c93e726dd2d4ea2081f8966b191432086668237046cab24ae1a57220624ffc29b078127b64eb8a2a8e9b1a0c97045d981f64b8437d865685a70204000426383f636b2129c6170d364e7203dc919123a243c03d8ec500f6098c48789190476094c3ba8b5516a62fbc16988f9040623343e585d90ce21a3c34a8eff1dca185c42a88412572171c952939d0ec6368c9f494450fc21c04288850f0c0a41c42c789d9231d176646687cb0406319c0d8872b0bb23bfc3b3877b27a228446a092ff0e9a37ac2aa95ce8e9b23e407c93290442397c29484db1712527c28745d98f96080c47c87750c2e15de3b1842f8d9e1b4c46a42d380f6243c11d891918ce06c41318bef04a63a340fd82d30ce21a3c34a8eff1dca185c42a92b90b8e4a949ce8da301e6216410d897112e6248c4cf94131a8210ac30a8deb28920e8c2c942d3923201ec4878e8d0476319c0d8826317de10bc72f82d31dfe1d9c9e885771a82120c6f542d380f6243c48c823b18ce098c5f78e8d085e397c0fd81b104a6247439588551b460b4c2418d412b0e01fca0983d52bf6259c079899112a64ae40a68ee5015620843ff905b06960b5a241c55909b64f4a169ce8d03f6319c0d88deb01f2150c10d8ae112e6254c4cf8deb18ce368c16983cb1dca02040a5442f8ef226bca1642d38c2e1a6c952939d1cfe377c21888591fa1094e11d807b04c6243c48c872b16aa2d4c6338bef1e1a06c434180fb04a607d43a381fb0ef64f447468a11142a350447c88cd25fe26c44f8892304424d943b692e10f9614a42de86f91dca2164286850f116e20c440a87b326d6397c1698549281e37aa169c4250362397c9b6854909823e3c2418deb00ee09fc1fc830484a703ec34181b10e564e1410d8eff12e24bfc0878923142216fc9fb8ee51e32309471b818d099a2e3a03dc263121e24743958779043201ec125951116462f0c129820310963aa44268845107a1d9c3478a410ef6035450989eb0c6618c430886130b3e3acc50b88d7085e3aea129c91d121e098c03d8bc310963aa4347891d121e01ec1298eb31cde098c5e1951104321de4125872b1d521d9c3bd8a1125fe4cec72382d30eba1d9c59188ff109a2114a938a4113c63aec06a930713da10be2d086a51d390b4e39587670ef6284c4f587671202213445f8a4101aa18cc31886110b3e285c75d8b6319ca063474e873f0d4a4b0c2e3939d1c021812129c91d00f6243c73781fb04c62f0c39593850bb1043e4b992ff13522844129865280f7098c487823b021e23e410188cd1096538c4268845107a01ec5418b6717ae06c460387b3085e2f7c52585cd05a619c4343866d179a202c455858f28b6143a169c84b16ce10bc5ef8bd70ece06c4395877b1422284c50a92ff13d6248c3a6861105a510be5eb87670e56184c33a877b142628544f5892305a718cc06681f9031a2e3c2668ba880f7043c47c883d108a213410194e3109608ec131890f0e5601ec3ba951505a6314c60987670d1e03543bd8a1313d618cc31886110ec6235c36786a52ac10b4e3ba951511f220f4422884d0406538c42588cd03620b4c338868f0d2a362c76888d70eae187c59a92d301e610bc699807f28260f544b0896725fe254c4ff81451bb6)))) (q (q (ReplayFast.packedGroup 6 0xcca289c25b04b2144ab01c6d3088d0f861ec8a7887af0f8452083d71a3e0f745bb43d787aa0f5c5df55fdabf21d8a980c7bf2601353612b82590779352e6a68d4a9a9f080c28192e29a9b35341218a411222353aaf5c0812a854aae03f872725565332aedc8ed2bb556ee16282b923052b368f982ad238928fe5668a3f2b7546c623691b0a493115c8dd4451a492114423391b2a49346e422d9248a6830bc49a055db91ce4a0aae5c1832096154c2235575805e0c54aba487190e24e72adfc6850bb13d1e1148f46ab0f00d43db85df0db216944f6880483bb07bc0ee871c97cb079c02482f902b256225f1c37310d12f8628694070a212eee5f18be517c2561c1218bba97cb243c5f255ad8d3a363a039c073054556562b1850ca8df1594a37418183ae06040d6559393660c12ac3cbe312222f92ac0ca5917f5559e52c9594aacb0fa44d2939119d9501e19885550665208eabf86ed1046191c39b8d74a80b0e9c3f3928c919f1ef4467481b90421f1494788b71036513439b88d4a7470cdc42b48cf8db217dc9d188ce9d7f3afca0294071232243476055619c72384c48e8e329f2f3e5c1364b95827619345ca54fda9fa2ef2aadc01d002a029a8dbc357297d2e8e5d18d06a2d346dc92c955b08da114c8b451b7aac246dc8e5845d236546de22a846f236d558689f914308ae452aaadd25922ca116c8bd525988e211ac22c9258aa7f007400a80a2aa6748ec8e182ab23e10106a998041008a45caa99d1430086470aa96d58900c608b409255258f7e11c4020826ca9f31eec136417d88f205f2a71c2ad04d9001e14380070635269e39889a6a8ff1d9c3479294a8e3018c370546f83820484115c1fd04554c2607d85d926110f9e1f386dca8ab2294410419982fe0662a22c5c90c1550ae014801b01e15046013801901e13afe75f9411122a247c79054119e3a245c7915407a80a3b144878ebca80b244448d891d1e3d3afea088ebea7ff00549ff4cd599aa334c4868cd6a7ff030ca3f53e5a6fe09ec3e4860aa7c3385469f8d3b1226350a70ace151a7a243469c53df921e31d270ac90f1232350250eca1d029110ce185830300ce0a9a0bed37702fa0a243c584329a1350ac2d14ba39a12243c6824281850234125d0cba117461a3c34a8e14a7a70174019813101114ede3dc8a312737168c4eb8986a6eb0be49a1c1eb01454b76197956706654a7ea048d4a907320e419951bba37646dc92c845f249946ee8dd91cb089a49928ddc44b08a646fa8b7c831105a143a8b5c01d0545450602590258f9209ea7c6c2c32049036e05880da9eb301841b882869ea346848de82b72301392e2aa855f09c912ee2b984bb252d121646e84849bbb20e41974ca793e24bfc9ba4c9f8d1e4e549944c2f8f86207a5c2c5df0b452d3e1ab8a2695af04bc6d68e970d2e3af2566d16b22de11b48a0483b90760cc23a6c8f928890436086823b00f61d322ecc9f125fe17622cbc9730b2e26a43788656943f071c08649ad8042009c091495995ae139241acca7193d082e3af8834836f082c0db46dd8e461b724a0c14f2a651ff67c694708edb20ecac94317892e0e9427d8317143e0cd23b2d2ef28091ca62af92dc83a31cc40e8469b8ce626b230ac67f0ed9087e3938b8484371de4a9241478102500a086c07b028e31a410d82190ef204bc125872d1096051c10f807b1e461a64086897112e64bfc49189a914224fdc94a8f1b0e8a309434d818d276e38e45c780fb237612d42648ded1cc2120c6a1421b80f6051c773808110963c8c10d82190ef204bc125872d0362087c087861512e225cc4918953039a074c42a818d1b4a0f740a680cd042e56f40ff89011c7241bc2308465089e46cc9168959209118567738f23025e098c6178ded10aa120c6d28e39015620846a185190ffa416a0a3c91300f6051c4258c64828f08643bc812f0496087c2a388f3122607ec03d877103621cb46bc896f12e225cc97f895f1246267c5088a631096051c78b86c90eca4fdc4a087290ce21a0c3088ee3276e4ae412985c710aa03cc42c8da11216185446e8f511cba4f4ca2484830b2634fc2578acc828f244c03d8b4f1af225c4491872d0362392c7718c250d3637740c693b71c6a19c45c78147096a13247a88e5d090634fa725cd7912e2248c4b789bf0e5a06c42a388f3122607ec04081d3039a21546d08e350a324f926eec5a927ce309439b9343031a068c6d89407039935c637c890a843f043c03d8e8f1226043c03d884b1d15086e34c86951dc9043610f810d0435087e6ee8f0f1af2315210dc1fb043e086c2a38d70985f4cec6178d791cc1377607d81fb253e086c6b8c1b118d12d8ea10941c8c9f03ec07c8ddc821f043c11d807b10961d3448b864e8e9b212ca08465581f6580c32a47158d061e4a0cac20301dd043e03d810f10964ff2087c07b1096043c0ca864fa822247c79141959096043c03d89172821043e42593ff00f608fc46688bf0c9e043c5f88f2329f23c6a087c64f00f64ffc425823f021e23e442a88410406538c46686cf0e6e309434d88d117e22d646d28215266e4edc94d80fb0b92065482585531c96238428786391ae21d8c38a8f410b22032c7ac4195842a080c0ca464f80f64ffc42588f90406214446689130c9e1d342a9850d087623523a6c8bf0e5a) (q (ReplayFast.packedGroup 6 0x2e242188d691af223cc4b8895f1412298c63a890b1b1a21640dd86ab11561fd434d88bf11de13346ab41bb9a96367c46c8c0d1af2257c5318c751b1a25c4491896f137e23cc0fd854f0e6606c45c38ac51332355c2669403134e01dc0dd8d80948f105c2098ac51331287e5238a1f00f6369250fc90f132e285413b94172812153c50f8d6d1712154c42584170826356ca068b8b1332229c264868f24cd287e50a890f1af24bfc508823f142a2e2c50f947f2819362e4258d88970b00e45c24d87a3da0b0c8f04d65ab7640c26aed1e322360df49004ce183f6515a1f3c19707cd11ce0f382730c1506ce2a688dd036623cc21384728d371f0c480883d109623c43ae88f513c6361c40893071b021a6c6c64c7b91ba06d4a298480971b31ec63e4ac98d4a4e72523cac91abd2856a058c0c8acf090c520427784ee159c50a8a41148e13a250ac2770ace08ec27342778ace26642578a15171a13741188277047e090c63d807b170e36046cf8c0d00fe1cbc3ff88d90362074c4b0893925fe29546bc88ef272635a2562cd9f181a2e1c6a581b12ada4fea13bcb8d046213742b98a150ace26642c684310b2208fc12186cf14721cdc4cb8ac518f609dc03d8d9f181a2af45c381b12826258497f8d7927f635a46a588f9040614344c9848b0912202c7cc8f3898f731fc4878c7a971b159c2758a471481285650a8a41171a3044523c23d148d2e362b38a15038e13aa50ac23f0ace090c26e8c11133212bc5c5807f279215cc6ce8c1117161cb40d881d3021a248c6c48a1528fd25b603f858183f657ea2b3c5670b02136c5208ce112da2e34488950c971b08cc63e496d8b02136c26f8567095e26d46b28da5182635740d8896d0e6a3664b0f884b1b1525b660981b11482361410c896d0efe090433886a9171a366caa0857f0ca535965208779122214ec6088d83036209045c589a712c24bfc4f88d7904424fec30a8d6d01e6352c6c888792bd916062b3823d1ac914ae29585809b372e346c28d8b2bea364a6b2c567048613926b1c91b122a369266fcda11222368a2b3d46d0ace12bc03c84e109b610ac4cb82311ac6367466f93f29ac7265c5698cdf919a2344188c8f9109608fc1884ad39592502c0d9872d1cae36946b68ad318fa2374479854108e707ec2394ac99ac6243c6b245678b1a159a562cabb121e2b124cbc9971b4a36744898da0932f265c48c93ea932f366c4878da28ca7020456489a68acf51b42b3823d09c9159ea368a41132e137c2488493283e246c4888c131482159c96b85bd25b619c46d189b52bc61af43588d851b262e346c583cf010203f4309814b19be194a2b3cd991482357429485672a1b08cc63f541f94820d946ad8c11283e365c5208529046631f4a86856ca83f4b6c96b85bd0ce2369448a8da1136a1aa435e8d831b222e2c040886501fa195c1e78cdf029527263b3877a932f265ca048d4a932f265c4e4941f28db291c520541f80f2136c2ae85551cae4fce6af8c7b135e35a272bc90f1aca31fc4d78d6e939314a42578d9d1ab6291c52084e109b615742aa8c111ac631f46d28ad31ada507c39688dd03f623cc239c4731391265e2c68a4127e6244448a8da1136a360ca368c7d047a356c2578e4b182235b439881b1015a395c4b88d971246265c96d546d8aca08dc27253f38a5215cc11e8e4b09ca15946ae8da5182631fc6b7891b0ace550c6d18d99136a4b6c6c286bd01022e32985c5d32b524fca4cbc6bd0d6e2e2c4d38d82886f01742ef808928da201a007c251063e265c4d5930b001e10dab17c82b113a215ab16cdc91bc6245c6f547c78f8e35d2a3cc7dd057601841be9478a9230e74a48562b839200d40454a298fb2200c514937706fe28c231fc0530c7e4d82b14c7390f0151ee0238165017225041d1952d04a603c2467c043119d17de02185f6a7430cdc95e417d82fe05f20cec78700861b640ce498985621f74030947a8b6b17d42da80a491930b944c447bf8f7e177c164930112fe260c9d08a0711921e2c4024107914a041ab13c7dd28f128ee0258a3aab0f01349dc4eef8c5204fc5e24e77aaa633fe19b933693db2394ac349db866e289a498c9ed100d06764ed819c88bb1b64021817f116211744984c53ac4e58a4b158bd72c5a33244da823d1da2314c04081b12c5e062473b896111f2080c46692ff13e2185477795e31dea38842db950d116e33fab17d62d19922474aa18efb010226d4768562d846658a2b15c91d04823beab14c91d1df5589e48d8efe9caf14bc0fd8e568b6b54e42da5625873657daa67d4cf1a85588e97b871cac43069c39c81f2ac3316fc33f8656a96302e4a175395921e2e9a88ac917122238c272fce0d121e38422c4c8d111f2412c286426384c61a3c9ca428b8b120a2c0564e5d8102269c2c3814a9caf13140cb94569c87397c72b8e431222397272bce5d1cbe243c1218e5698eb151443288f31215197632e888298df31bc2a1854518e931be637854f1a29441e12d825709452e163dc8b84a00f0aa415682c7058a441c88a94b1200d001e3ef882906fe001ab0ac7110e0a1c64385944d05fa17c440e5611ac22462415e91faac23097416491faa8f30a1ca3c8800a44f14ec0d88f36a07b489c2ef903ca3a3177c8e85001807240026b5c7751ad558268218831015e) (ReplayFast.packedGroup 6 0x8d45c38b49047e544211ac2350ee6135211ac23515521ddc26ac4852a2a2c1211ac235162612145828029004608640928a7d15222d242cb8859043213541254597836203ec34185971f39135653e80fb09aa3d9ca8a44d594fa2d6407d886510b62b445a8855508020efc1908ac309aa24b4578854d1ec2545226aca9114fa006c0118ab3014601fc1ea9008846b29f45898599046a2aa411e8b490d06285c5a093f714221c545ac853b04762c8211ac235046e2d2211acb59046a245c5904485890a13544e482431691272624289c916a21ea43d687b10f461e6c3bc95009393121458984d513ce08ec5488ab116922d643968d7925fe28444e4884b1665279e24289e715511ac60d892aa890b13545418aad090a090c545448589aa090c54a81b109aa1ac4541821909da2c4c3d4802900462d3447988d90a8e35e44b8895f1252298c63a890b159e2164200823f024a12144268332890b0ef41df827f0ab22bbc260848495071ac454a872b121e13545898a8310962cda541c1fb270a08fc5414ab184861352556c23b09a92a8e551890f15592a564f384d5155a090c4878aa294e7486c90383452331279e11884d48d63135412187a90f5a1ec43d1879b2a02086e10d8b4489ab2a5426a86b1123a1ac426a89e7156229ca4f3c6b109aa08f44f34ab193ce09045584b2d8e6e1e02558c5990036166c011873b18fe1adc66f46b18d62135453989b5153e2d42550cb51123a2d12539ca73152b135454a8b5112222d5254ac4d5152a2a7e48a8b58952b246c26a4a7389aa2a7c5588241109629cc11e8a95152129ce5898233193e134c5398673165929ce5398abb15412cb659685bf18fa24445564c9f8b7e2ccc53e8aa90ce631f254ac9111529304e426807c965b24445414ab1965213544888b2c953f1ac426a8a5f923a279e4888b4c8d6354445a444d59626166400d87a30f36008c5908c9f1562353c5388a9f18262c34053881f0cfe1ffc0418a5f20da41ac4f389391a2253dc2cc86b11fb654ac11b818d151213540e54cdf8146181a609cd112a2226d458c4a9f953e07ec6a78a7116422c4c3d487ad0f621e8c3cd8cdf163254043958b1d270a304a66fcb21193e2ac46a78a71162603ec66f896d8e6613544b64c9f993e29c46a7d50f04822c626a5d52b1b6e548a64fcc9f1a232c74590890d1649327e5908b1329ee31fc5868c9f0cfe170466fc23d1511327e1198a9e98ff16642cd873b0d6e344263ec1fb0362552a609c84b161d304607d88f30d0a195a0a3c731028d303e0fd93c2981b46ec60691b108a130368dd846308a12e36803910e967b27a431646f783621bda32bc95f14c625cc4d4885b0a8e35c432b49c98cea272259dc77304063e3a59cc8f917192c4e59c8b13167a244459d4c09840615aa5c6c77704123e3a5c3c7732a292ce65c3824316712e1e59e890f16752b1617b9140958313742c94abf8eb21d4c38e4abd9062517250ec41f051a108a436cbef19b603ec786477b943a1dea435cde70a5a3a2242fceb310be37323c4c86b0f1221b255cc3831b8529762978e8c948f20f43c085990f6528560d88a14943f434c47690ec907f212441f496588ce4c023dbc7b70bbe17da437c59302ae08a41d595b08dbb20a443746db9bc637a44878dea8d7b427c85c82ad2111179e6da890f1b65170e81082b5230516ee18093d506150f9e04083e68acf0ab491b44318b4216ea0ddc3a3083d0626104952880fb06ec03e86bd0376062403e8d85136a368c48d85668313179c218807d03762b146b1891119be364caf18d990466170c63f80810362550c0c48d6f12c6212c466880918a622fcaf945e7886201f436d8c130bce244450f46db80fa06ec39e823b0efe29046b189112ba6337a2f3c07d0376304c604890d0d52303a218c07d037608f42f3843118261af648885668bcf19fc2e144318862170e03e81bb0486090455c8a40886301f40dd85c10466090c21845c181021cbc0d88a5d11da2aea218ca41122231fa03ec1bb046601f21f3c4c507cd06462628197171d01f60dd8da518fa01f46cb92db032236844da86bd0d521ac46c18b8b1b2236245238ad30acd06460dd8da5122a159a07ac73112c901f66d286d700fa368448a8a41047610c203ec1bb047a30446c581bb158a26d46c18abd171602040d887231b4a14ec4448abf15821de43b485a10d162b4c6c886a90efe1c145c3896f12e225cc40489751246254c36e86db0bce074c03e8e5d03221edc26780f50bc6170c2e09396970f08849fd80f32ad2352a569c5bf244d2b162b381ba957b09040dd4abb81f619fc2df81b11aaa269a523c23d18211f4e0e787d2943f06ec96d8430942b1cc40408a5c910320ac4404997845204a2443c6010d8d1a6e4668511116e16da0ddd46d047606ea291c559296906ce25a81b284ef148c1df41bba8da09dc2b981bb08ea10c4367869b11f223344cb8a1511a220f442593f915764a7c5c68a1f1aae367425a8a47047e080c18887650a22221c6a74abb8eee155c10487630a1e03241984a1f8d36265c425940d0ece06ec50a827727f250243968b8d193e4efa34dc231037611d450a869b1aae4fcc6ce469b88ea4f5c25a8ad2837706ec1188b8c8377287c6af8d9f1b3a23646068733132e2af455d857304ee505c6a5854f148e))) (q (ReplayFast.packedGroup 6 0x3e747d2915908b248aa7d2c465089a455a7ced1a127b644f27c7c90f19353e364878c269ee70f547b94f67a5220cca6a3c1fb1a8e4cea7b2c70f0e1a129a7b0c07906153d661e28143026e44727a8c32100f93d1e06b94b49ddf1e849d74c6fa4b64704637846708ca49c4293917098df496c8e0844d249d31ae6378c6a99f333e467b891319f93b36333866910b203cc953890a9d970cc441d832f041a1d8a72ed5232052575272bc73112ea248c9bc85e2928b2f3476c80fb198503664a280d89c770d041a18f78991f1e54a6547218eea220a0bdc03302f51b860a986e0830b06140e245d5a7e21754390872718c114fe82a903909ea412229ec53d0a7e323a6d3c5032b3a11425fecbfd097a343a29fc53f0a86369a70ad22d1122495a6c9cd93206136ce14a84aa885313342144da5802e029a6d1c40f00f9368609890309b27364c8fa4d9f82a2366a572cae524a936761be838523ed366e1b18d99a31e01f256cc7cf15b1365e3e787cb0a05365682082bd247d364e16491829b231b54b014d8da08e086208bc563022d362e0f580aa93370dcc4cd4d8986ae01f263bc2590da61b4463b4d879ef20b0c7f34c77906231da6c2c2b71ab5360e181856713313606367870b0e024c54ad4804d0c19266e15984790fbe0a12446c8291ade22343ec899b139a219a6b8c2cd1fe135be1b694889adb012c17993429ad3055cac44d6385ea40926afc75b042d356e3ee8f589aaf013498a48c98f862322401c88b100535561b9960c965f177c5974d4f9a9e22fc3ac89009a9f3e943e5842e989b1b4c3678c4c8f7f23a43df4d4d913a2202688c0470da21b5405c954c9a031c04ac14869a5e221a25bcc5dd0c522de440b8bc499bf06547544c9f899e341a63fc7950f2e21fa63ac6950d323b324e3c6cf2a0d1c8e367876289ff008c014812286b71c8c4e3406b873e08a42c7856d04063d1c27f865b0eea01ac0f2c6cf2a2501be2488493157d01ae27f88a70452163c1cf856f0ada13fc0f2815d2aa2107c2108c7504961df463f81f917b62a541ad962502460c1c0358487092601ba63fc22902ba0e7c24c9551035931d62c7823d1d7d314e74a961f1c09303674b8e9b00f632ca603c68b0d0e2fa25f9cbf30d221a345e34bf3978a1a647654a3f8bb64ba227fc39f02ba08a42c78f470ada13fc12592db0efe0e7c24c9551035a1c0410188f903f24b7c38d8faa8cc3177477744ff8452163c1cf856f0372079451f856d02ba198424b843b09fe2fccb108c07060e41c44664c078b6e10825f9ca9503c207e2330c39f0452163c330419598a63c02037c195040655440fc8bdb2b0a048c288806f157d28fe114858f073e15bc24386618ada080c47c945b0a211876345906883cb22940f24503947e2fcca25914308ce45ea228cc0d08a246ea24cc01f004a048a0f2c58f073e08a42b6858f073e057420f83530452163c1cf8c0702ba55447a387c303ca3afc107823d09321b5436781ac8933163c3ba850283cb08a42c7839f0ade083c0ae95511e8e1dd43ab859d0eba187c30e86612c3614445298b95030612640f2824b25ae06b2606d249181931363e288d4980f163c1cf82290ada05741cf858f083e0d7c0fc4bf3947e512c22f846322952f6e00e8027005202e499245038ec623e42b6431b90520dfca4b935d06351406281850093cf0b8c4f34b9591be4d1a5c3d0c7217d2d86897921b23e603748e24b59913619ba5a0c08120d52cee2ef85a4967338bc12f8d38966f0de45ca4b2f80724eda589c0b927fd11763de845c96131cd4ab34afd88b6529a57bc16f26e92bd61a38f8c953700a454d4965858a2592578c07720012a560a795b290e3187443845f78f7a17da47dc59d152922f647d88bc950b070c5424aefa06a0862105c75704152b461ad94d494830324aee483b819220ea1e7c3cf07962902567c3a7251a1e7ca2e4ac3a20e301a559cd4d2695026626d80989563441c9b749ef87ba27ba556c55f2ab12aa6ad795aa95471da46ca4a9b804e4f3a54ad36504312a2e3968b8e917b237c45e41a591c20692268c4d11a012a160499534950714ec71d4a77860607ac18245238fce0bac2918fd894d30a6c2554a5f921a246c70949e780ce52422b4c569046215c24e4c05313b2191c5f993b8925b0ed4a3a4885a37a23948df4567910a159c7a882b3057646aa442c8851b0e0afc16391e6910b46048bf82cd2315159e15582b10acd1c5633a8bda8b8b17145b08c5f0d223132303ce371c6a243c71744859c2a34fa123c3af110908d61f493730509086638a8c13090a24b438a82470c0e086411a8b130052008c4e4812513ce212c03d8b2e93cf272400d8029066e1894078951503f2233403d8db714ee3d0407d8679114e3d924e4c23f29ed24b612388f91676297c11a4715890a08d410d892d090b2e1c123c607046a1214589824715ea1c5457e891b160226d412089c88e2b12141238af5123a08d2123c235090a091c57e890f1611091e1208715048e181c11a84851626272611e8af714d219fc2e08a84925b535c11a4715890a2c0411a824329ad181e11a84850e2a181c57a89111611181e11886068e2b2ce4303c235154612145c38a9a848f1cec2cc801b0b36008c63f86b70c0e092412380a28b2f3d0403e44d58f724c7a11ac485160a) (q (ReplayFast.packedGroup 6 0x2f4e3478c748e2b1c545e94be39aaa4bc45f152e98f9e0d7451d4bc9816635ba349c6930d1a2f225e2c1730d8d1a4e5e98693178935d63e68d74983b30749744fd59faa2faaa25c727032150d602382169d6b3a8c75a85a11d2d509e19b80f08d130cdc211467d8cfa3b4c3448ee8a83f1a245e84bff96ba30e40418bfe815f20c43b680af066900260048762995b011c9b04a5d995a507c52e8ec4995b32ec66d85311959507e29d85471cd532de65b8cb4a6670204398897512464cca30cc6192086501c50a540da19646e41a09212a817517c0395409a11e432c226918f09f64322534c8e114d1500e70385a11c0935c68e490dd0682487a4d1c9a31ae14d2e42d934a810b500c5bb80851769500e040807f1a2d3716a01885d10b63712a01ceaf10ca3722999d33301e94ffe35287172ad54fde91a8347237136ce4708db2a7e741c49da53f182ae0f029f5d041247a177491d4e89a43a49b41bd91f4813b0274aff4e5b9cb626bc74453dba08204c488d41178412045a9ebc82900be1f7c1bf8867850e4bc44334e7b83c639ea2f6c5ed10314f5629c853119094f464219299102a51129b1d60b25312126424807ca6b328244774ccb999625ca6bbc617276e35da602c08101063012131c76704c52f8e3ef8be29a8b32ac6a253238fd2238a8f0c57323c138fe3ca8e3e86c709541b14c35824230d27f8c5071fe12f6e00a8bda96771ee459d417d889e05f257ac7bb15e92a6e00e8a9a8b5f1ce42d748718d4a21c2105c75104154c2e3ba93d08c6f4dcc31b52f78c4a4c2a514d60b26c51d36101874c8caf23cc32b486f818621ba239c2bd145107a60f4847298fb0dc4ab2486b8cf231f2431c86310d505f615c817c93131eec4c449ff80ee584213bc87313fe09da38bc71711be4d62665c9a92645322e95e8d4a8c9f319448a8c6881fb193c64580fd1995144e97b8512a79f3c2c48a8f0ea7932fb448a8bf0836f06840db53c3898a072a9dfc9171d1d4ede3ba88e12c394c8e3099322a2b3166c2ce9158a75f498c909838522494eae43291328527070c14984a88aeb33a4262857484ef21cc13b53238ce64c8a2d7c1a90b5d4e6628494270a1d4e5e83784a68a2708242b18513022d4e163348218a6f3095c12c83b8864f0c9c19287b3005e2384a5053758b0e496a26ac7d90b2a13526dfc13121951026204807c926b49ec8e282b123e5218e29c85311b7d218643088631269447e432911e99cb22fc6724de7922a247c6f35137910604a44329136a5d71a7497540738e3a035c039537384ae09541804b8b87b60f945c548138f2a204c219536f8f9a18229b2c331002a09e2427d11b109e480231dc63b0ec50fce1f9807c85030a046fa535da9e64d744888ef31e294d7678989171e354d2e33b9468a68f0aac8e253438eba1d7ca0753158d160002980d5570d8528563ae875f0a1927ce3ae890092ab215403e45e58d2e1cc404080fb142a222c34b85bf2c3227cc4fb897512aa179444a814aa5bf1374a0b52d7a5ae24644898f1aa5af3c644878f16a2b319bc10c4ef3a2b2245c77951599d72243c75d4ef58e1e4d4a779cebb123a3c6a778c35f08393a8675091591de1170633f85c09d433bcc1218ea09de73bd477952ab8a3a4ed277ac9111de92ad63b380d50d1e57821b1c259231e0d8c55a462f90ea18ba953c04b275547869538c9e986b158c43c8c34a213442488c837d23c144261b3836b22114a9e26884c50986300a84dd09b299d445688a891d122e37b288acde71222379272fd561222a397a94fc917123a2d5a64fc4d1184e327c70851afac2e348284dc91d122234f2836d06d05560abc948508ba136422c1a2834721bd422e8459242a137472c8d78349213546c694692430672488266bd13d08de46ba539c73903ce56024e7ca73139e0cfc66b49cfa3624712471c8b311c51bf6266961f032e1bf44e74d5b86e228346ad5291a0820cfc81b48cba52211644655291a2b60ce48a8528d867e0d14235914ea4af41048ad81c92469493e90f83792221492683f8ff9039242e221bc039086d48de85a8968a08f16748235209a412430c1a1923ea45748ec85f8343240904b643b88750259489e45783eea3db0cf41a4921ca3cf40e490f91bf9aaa47728decffd21ba355485051bb85be1f9cb0351b194e60cec8d44cd7a4360ce491e4cab8b3616743338218994738f46518cab0a82335a8d5c877101622aa8ccc66723173e7c43c883b0cd1460685a87b2a2e33d0438e50bda1aa42f41a29090a2b33bcc4878ef4a29702f4a03435b8ed20d6a8a0d1412372484c19c9234a28345048ff83452325450619f833b234142d647a88d1120141b683691dd0672478a836c345067e476a823c59b20da0862439c879043221ca644d0472ae232242a28cd69b83370485a90df067a488285ac349067642d2883c80d13c5434e88390d322b1441eac790d3a1a61184227922ca1a7456c2259156a18f1d7498389e2a13f0dc48ee506d8d5619a2834c04b144d411eab88caaa06b1ce43e950258de6242a803c6890b4218c27c6cc231f1a30a20dfc1bf1be91f4e95e87d2a0033a3c1878dec8fa71f4c3c04ffb905622649cc4ff191ea4a4441c4fdba86a33727d5c017014937fe4898dfe9f4b513440f42bf857e42341608ffa857f0afc1658ff49f3b) (ReplayFast.packedGroup 6 0x2bdc00e942e83e30544afb41df80ce077c26e81f12b71213e0b18a208db71f9c49b436d86da213a242c6db090a53cc1e6884eabef01b411495a0859b0b3491f923505a24102a67c0672cba3ccaa65c6db090a53cc1e694cf234535860f58d609443532c8d19041059248fa24ec49d0aa628821c6c38d247110de820911b246a48ec91f88ed086d5726a4495c9208135766ae96409b9b0e346e6516b858a123cafb4a618fda45ac530565f85b228ec3ca94b49b7f0b442c88dbf2249597626e94b2aa270f041b886da972f2e645cb890f17354f6ea8993daaa5b38c42608c229aab1f743dc8800941b54b45068ffd1aaa4372ae4d5c9247907b691681ed234524c62ef893117090deeb2e837b215204fc90d565da4d604fc86a4e8980d63a226aecd5d2bf34364098912e9abb04fc09c907894af01acafc406580ca295a1b5c36b1ab9596e1c488669b2b48b423f9238856f365415b82b520b50aceb2d82b50566413ab2dd041057248d2ae9c5c32ba6468ab2cc66f0d89595e77e8ef7121e3bfa6e6c9091bd5371e6e689131b8d59568509031027e47cab29cea91d46243c753565197822f0c4878bbcac9f16448d7564d9a3e34744898d22ac973cc47979474ac9357dc2c582c4ac8f0594023955c959b2b3492f56458b223592b21c23b014556ee8f9921b06fe49f29d8d4a5276149fe233927e97e71a5c5f94d65ab7635948f555bbac860abcadd91b8ac874084156904eabf340e41bd9054a35f57e48d79261055a471ab20d0591ffa04d480655edabda47caafbd5f7250244c41c6926cac7f0c4c88046e180da1b821c0d63f24ea178482b437d87020df2692cd252c7f176c2ee905aac7b1a2c3478d289bab3754b1e813522620ac4880563da11e0ac486d563ba4f64714164905887030e04885837b22210e061c3838123b958e68b291b3089e450a8b2c44d08ca45921bed12b23de0df490b51afa35e57e2b1bc2c52c6b08eca705633a9fe58c611895a0ac3b0e341c0921ea20f1f0c88342c5858a471c81082d123710b16b0e82c5058e416a67eccef19fa245c67b562389a247842648c42ac3b4984164904eac334a0490e8385226146be15d82b12371426e84d91aeabe757cc8505617a1ba42a41c29078ac234374850837f2151583e6ce960d80d651c26efd05b1bbe44c2afbc19f05924174806838d20a9067e8e49101071a4702024c0630092067a6c9d5f71b2557d6afa82b125020e2c89854dd853e0a8400e94dcabef57dc15882bd2041580e15d82bd209d57fe81c905d070a4032afbd1c720b60abc8fa5471a8e257dc8fb837b243d51c690b926f06fe47ba4a0c9410d4a51c2afcd1f523060b1c8f555f787120e0c8ee55f5a3920e2c88055f3a1ba0e2c83c4dd5a14204d48854d9d9b3a47dc8ee8385221536766ea8d9d1baf0dfc8994dd5a43e0e2c8884b939baa2e4c3418dd6abdb49f41c5912e906723d43e18832a52b544494a55e1a472164c1bd82db23c5574e1579040a53b09bc94e86eca7b74f6c85d5479a46a164c47683b328f2478aae4c139223507b622c915a83b707b40ed871cab6709641d68873216a2d7aa8ad5672a292a86a808aa0ab5f0c242c982292b612d565aa8911163956ae5a894f7168934fe69f89111a8152eea5d82ab056e471aa5dd183058647d288ad1152975563e95d954cab0b039c03e558386d651ac90d836723e5560692991c508b245d2ab4c1e3049550ce93a912d286647c2a52c7772c453f7ea528fdeaa9b57e4a3a436b86d644441b3910aa9cb53942c9509f88fe55321b5c36b213d559e0a1813d21b151b6880912308b243da8b6d16d22c604eca36846522015226a44905902764032ab2c3030fda10caab0c2152b91556628388bb089155363ee8234aa2353cc2b98255246a08ec118954b11da53dc91f8b4518be0bdc40a904101023b72550caa11639537e02594dea52b48d411f859311da2fb411d82310a523bf478e8e8b0d1e319466c87672c1e4a5258cd511169a2c644888b4890cf1f7c43352eba5d61c1456d554b9e3a043466c5541a9ee130462f43e187c22c72a9ac2950ae154b686e8373214152460619490a94301940ed80a286e352848fb837122652dee5bf8b81121e2deaa94d38f0be64b6aa8acffd028200eaa89d5131ffa04cc8065513826e04f483c550f827a41729bac57f26e954360f584e6859f0b3c15a91f4a9ef01ec4878cdaa9e72f9c5f6890f17dd535e114824a8af715eca3f4007a0724174818836707d226944d09391267e001a166c2cd20b60b2c93042cd859e0b34827524f826e072487b436da49e0db41b59132a9ab011c05e894104a654b2a67d23f058e48d2a65d4cb20420b3c8e354cb85860b0482d45c38b860b041559030a8db04eca36419f833e028aa53cced225952861b98379221529163ec87df23e922be3ec88ed0b0e291445783e8a9230e9cafb5489828604dc89748698fbe21a4a4b547584221d8aa36c21521ed51a60e481988ab7156c2c9545f90560d4c1cb945daaf2514e47c8ecaa80b0e8c450865ca7830e5c41b8350a7371f0402282af00be17749cd8d26a5e3017409c810486a30d449e051818f860964a7380671fb246040238621062a2aca8c0c2eb280931d63e782552301221e45188868f6f54946d487b6978b226c6be48a9915218045e246938d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289c3e9801b0e0a1c1c3f98c749337347415493470dea15cc4448d9d014e1f3c17b82f5102e228c8698593109621349a7807d06e62e5c11883bd090615545bc83ef134a4e4499e930500260054092864b17c60cf48ee921f2426266c9074b79a08242ec91e8b7924754c3619e813d20712f8e86e90a121523ff44148be2a1a7545482090bb027e48f268ece3b014d1bd66ce80a71a3a1bd473d8e3a86e733f4b08833d06e5283685d8a0d214139ee4d9884d00fa1f3c3158e5f2b7a07e4480815f261e22ac17a90d31cf60cf49079213089e454273dd0cb2102113c86446f5909a01f46ce86f5222a33f41e483cf2ca11bd60538d9d1a3a496c71d8b1904aa0eec37a82f70096018c9928e7b29ad1bd66ce83bb014e347492d8e3b109a1f3c37a88a3061218ac0fc94d70452584a37ad25b109a20f458c87cf04aa22ac406910712d231d4480862b20e222cc0fc94d704521bd42b5525b80a252c271dc84d2639318e6318c609b3b496c9868ebf1b3a0fe471d4d9da61a496c75f83f91b394d1e4d980a6a4b7496c986d30d014d496e20983fd2c1e4452929c167115533c61b583bd2971029e678823f014d0dce8ee8373243d41b674b86731d5933c60538cf11b36054468e4feba02e251a68ec36b077a4452596c58d060109be023942e814f09bc92d8b2d19e2366c0538feb2971265668e899484df496c67883bb0aba029c2418b2d1b3609bc42a864500fa273c8368e430b1a53cc03e857322823c4611d95412a9509be92d8cf10776163413748e3a82203c4a7f942b191e551c0298047253a0c12137cb2d24b633c41dd855d1b360ef405c80a709060c0418180471fae4b1c443823b042a0494052826f101e180c9ce87570eba24044718d59035e07140c385c51c5341b471445c59c8653ccb2b85c523e6497c23c92528b8b17143478f111c5e587c78e525b965a3afa836c88f112e4902714d23d112249f2596c0a719e22cb47144feb86d651c42c68231152a0c02596cd9b10962134836807d282253fca1580151f36219c9b088ff220e0c0c4558305085613842da8b2d014938a67f58cf11b3638a405c8d1a9fd7029c6788d9b077a02e48368feaa46f08ec052506d90962134a17942b2822011c1828301101a48dc2154feb99e2366c1de80b91c5322246788d9b014e0aa4425884d285e5044a15807d00a6013c0238305101a205c451910712d2273c48088b71cbe07b44659183204246548e491c302864f5c2ee965112222f2a67cd4f301aa595a678ccf119f238a471dd60d297138a66788cf91b3b3674a5c4de79126223c9404d659a9e38ec7a64cf58c8a10f69808cf50eba10f267cc0a707f233c475f4cf590ae20bc9804cf199e2029c1fe84132c1a4452678c0a707fa104c6ce9114844b1cb40d940a7814e08fc11249379f260dcc7f540a7814e24da5fec85704224e0a433cf791f5a0ce46a740a7814e219c5fe8c1319f62dec1e58cfc97fb0894053886707761564426807d0b1a08ec8a08bfd1745219e053822510ce105c1ff960f19f12cde8e390db0682487257bd1c1242e0d0486a486790ce24de05393e090cf0894206807d0802229c053960f19ee2dd44338e510d1e1a543418cf319e2094c67a4867881a100442596331b3a33ea053caf71b36170c0b18af71b36170c02380a7044a52844338c570b863e14ada89372b4a35943f28ce71a223d6c7d68feb0cda2cda6b2c9371042180ca264af795ee08942c8816f1ac9371e8fb91c9055a498a57bc22515ee593a6d0d5a529d92bde0538af72c1e52e257bc0a7044a2bdcb2295a528aa0fd403e953b1ae23944129888f29e634e478f89090b22163c69ed25b23de0ab48e04d398d0652dc7864d35a8ca4ff268ed4f3122624645f84af7814e08941af841d2c8a51ec2c783c2932b51845f440a7814e0892433c047077a08ecac440a7909620f4426823f108a219c6cd8f850b86315ca08942b29fe011c96080a7285e202c40880bf13c62652433c8a52c9d089675f909b044a2bdc4338d1b86d6445267ed1e324020dfc9204af795ee426a673d23d268e47ca62bd4bb23c638a491f45c3aba6170c8f14af7844a0ef4433c84b109a01f48c780b910ce053c4e24867aba641b48c1422590ce089462b960d15ed315e4338225109a30c60ae841897cb1a4477d42259d7e219c112909a97b3355c52d422587ee100c4528d93235e2f94a3d8224946f085c0fe824a844b07ac1258225042d219e6ce8867146e2bdeb168de71b8d28de67e88a51b2621340b78418923f593451b891f122a34f251bcd39122e3502454c7c32c2a22a2433c8671d7d22a645486010c7259624c4cda12141219e45288672216440489882b12135219e20188a7114a22246ce8af717b2526443391f72502472493e89890d2a1a2c4258d2e90cf22246ce8a3723e6471490d927b00c220a43dd96271222219a51bc8890c9a28dc69a8c31137634bc3458d28946f193448b891d0d2a1e2451b878d2722201c67691f497b322246ce8d1d16ee2f648f991c5243649ec03087bb2c4e243c93e882910cd2f6634786831a32315c68d4af78806229c4528d93235e24d4b20864d2bee2bdc6ea81eb049602ac6738bdf122e2f62b20d1f725020ac48e455f7914a229c49a91af1b26100c57b8dd5177226ec6c54af7914a46bc6c98403008e) (ReplayFast.packedGroup 6 0x22e406d4133828204cc8974927a176437485082ab18fa41e2024c5c303ca001c02482ff102e08fc41888a50b26501c00a801d246d01262e1823f0091209e2a98559065d2036418940727e20752024c049114a170c0f28007015308c411d88312a7e02aca0381d504a651dc1e0404980fa22942e181e5000e08fc1b98f4105a608fc4518cab114a20c412c823b2a7e02a4a0381d503f201241e0438b90760e2c82145c383ca1f0c00382591d7e2c6445188a510964b1c2e182ff101a205c8838c77124e058c75f884d00fa3d0404d884b1632001c4188259104e5824765899302ae397c1e09409125e0d1c8e291c3237218a42c39652925f029c91a84bb2ca5249e75f8259163225a485a884d00fa212c1b98f412c1207e40f089268b873afc426807d114a2c640f2800721363e142e1816305a622ba155d0bb21420aac84748af90961f0c0ab82390e0e2904a8480a9909a20c412c83332c12007400a88f5102202a2383c9bb0c5e207a2e1d09b1f0a3afc426807d10962c64003837305a6170c0f095bd03f258222e1c2592a7e092c51b81d517f201241c5c56307810dce05e89c485a73de47d683471e990b2e8bc889122b507963e1800706e60b4c1c585c327c20c0421584db216a1d0c165870703ca2154457858d02be0f04a5c8371071122be85a87c3106209644ca86c30d8e4f6c407956b102a540411395aa83cb170c9f0830108561b3c1658007106201f442b8f410c7207942c6815f25ba0f04a2941e5800e20c44ca85ed25ba080c0f247078dba1bd611f89948597001c418862129ce0d64a0d88f910ae0f043208151059626521c5c2d306e61f0c003883104b20d4ca2d810722b21c1c45786390dea10441fc94b92af2075447c80c71ad61b1440793e91f2a3fb41c58f5c915f35744ca84110de91c1e169800706e6539c1fc86f5ac8a4f82169c3730f86001c41882591146229465582d3101a0c043d990b508550e268f19241071248e236ec6f50dba48f4ab390588dbb04fc0a0904085a722942e188a319560dcc3e18007106208fc425884d16f601f42f6859325ba0b4c7a093db01861b740ea46f5a176559c7fe46dd91f2096411d88cd040607e42739419189a1c8c0d5899314a61b8c9db8a4085a712bc11f8b7b109a212ca739577046208eca0c93e70dba34bc6948c010d160b4a36ec6dd00f64f7a36ecd3118e6300c6958c070ece50dc9dd45ed9062506ca0380c327b50dce3e180071062096475f8b19109a228c452807d0b86426c4068301220e31dc1b985ed1e8208e47659609201e13922f6c0070c42539c0a885c321360c041e082391c950dce75f8259163225a4426807d1062240472f88b706e63d04765960903f2080c4c9938686e73afc426884b0c42539cabb8203009e14340f683ab29125944167891d12223f52167cbf1122e2fa2159c5ed05650b2e32282112c9646fc0a18fe31fca4dea15bc2b7059e478a053d23b0c5248f2019c9f30c91001e00386f51b3a33c40ab80a71b3a001c01986f51d7e33c44d980630ae6012c12a899505960aa4179859304520dcc2f68a27066e2154b2b86dd0d86511c3ba865b27ae22bc1b289370246018c75f823b26ce56ac99292c10bfe1d8ca2088ff0f011b7623e814101a2486c93d925f2b7649f44d18d6e88fb436c86c8aeb0d1e3c721b9c5291d7e478c9208cfd247e48d4a5c888b11da15642aa8e431e463a2c66c847908fa240c0fd8c3304390b2e05392a7000d0ace920888b247d00ce0038ac5014d001e01986f51b3a029c75f8573000e04bc15982cf13660b2c1b985ed912222549404373859e2f2450642cf856e0b3a159cebf23c633f415b94b927c20eec2c68308800f1bd475f80331b3a029c3e78255132a0acc1548309085626cc85a90d3237a17b4448800710aa21043e98a270e0a1c1ca7442cb8596224490f833d21b9061611f8ebe80671bd475f823f13360aa437a8d9d014e265475f89b321a600cc2f68891000e061442a848300fa0dcca5c45edaa1e43720c2c033014e367437a8995133626cc86982a9000e2154420807d261a061218dc33d2071061672182f504aa42848658be308f2192c86482190d8a4db44be8814800f3afc2b989950d86192c5f1813d19f2001a019c0a71b3a1bd44ca899b19e226cc86982f51d7e164c11482a90f9e3ebc7d691e32402490467e9041217648d4127805f01661f7ca4b94b900660c6c4c6898f0906155419b893d139a3c440c2864324761654497817905ea48d415487cf0bda174cb15862b22b517b697286c50f42192c22486dd245a244c486892a830b0cdc75f8c8f0f32215c3618743105e20b408f823b0bda06143b14f11932a3afc2b98e431e2233e28dfcfaf1f5a4dea4cdc6f51b3a0ace9f08ebf132a0acc8de83cd133546f675f8cfd13374d1ca5c42cf859e40c237ac6f5047e266a5e4c3f1000e26949c88bc923ee487c94083671461355684090d70db2437a5e4c3eb237d0b2e1b983ef134a4e448de833d23cd0ace159903123d60b2c8f148af87d226944d0878d267e22bc8fb9263250249dc4768d54915f4ff45e49219115e484a9fed21d23ea20a4a0053d7a1ba584486b90db219622be3dc88ae9337029c4cd8d1d8096518a5bcc133067a44424cdc99b1a3a1bd46ce80a706122de421553478b1a0eea5bcc83d109a)) (q (ReplayFast.packedGroup 6 0x9be8348d9b0172053c13741118fb61f3c003825510e6227444c808d076e226c21f884b216a044417e92bd1366223c053857f110d029e05390ba911f49ac86a862924d1221e3048c0d101a415c93a85e124e5203617e85a11de63ad23edc0070b13227444c82b7060a426a046c84d0119110e9c68330811b0234834808d000e227444d843f136605da21fc1e51366434a046c0071136036c046432183fa302211ac3392431036e2cd859d27090236426807d000e227404682351a35025647f8762811b212c42280071132227406d889b105621e443b832104b20eb452088730da6211412c89e3109a01f4425830507120254046843f1e820964b04831527d110fe12c8621128e080c21f850c87130bf403e81e506e60354197c88f20f10c860038899113a036c18282ab909a22746cd884b0556058ca0842ab9096213403e889d10ce3e6c6cd887710f2211441589e3008e4a4c9b090170fb508d6a738173907655e47a082d32a11036e0038899113a0aaa024d11b026a48f2003c007047e221a003c0070092221c46383571062036c061940703aa2fe424188f9119a4db49a840db800e012406d81731366265419793da8093012406d88b9060a08d40ab8388846b16240b988871172036c0248303085642d415984db1c860c1400383590ae60e240618235046256c211ac33718ae0d9419083ab0886203411a90a121aa11fc864480d9b2a478a1c4c173110e22e406d804906060acc2c683c12a260e24a5c4589910e036c0b98049000e20c403e88b9060a0c0c27084db085642d448b80c300c62034a038bf911f2080c466850d0f9616242228857184a3eaa48bc42b0d9e245c7a08927125f16341e049279062517245cc04901b6315c45c4917a9ce506c1e048b982e64f822f6c621106217b2447d0bb0276436206dc0db000e516c0b98049110e10441ff8a4327c252e48d796412bea162c8fa910b23de222c6e640db800e223c3e7888706a6036c1fc81d5002a540a06dc00713661f3c1a980da911f001c1a98887111e0fe4abc88f903aa031c418835100fa516c0b98049132a52e4af980d5115222e46b588cd122e57b436285ef06a60fe4abc88f903aa031c00a801d10620d44a2d915904b24c942c7850d284622dc9b5929a922f379c69c81351e3e4eac78248b9800e516c1a98173009210f4b2b8de72bd922a62c88306911f05cc44380492c9e4f82443c1731d7d17b642b85c38f9623320b9c00702e614061ab87cf13662d3c315801501510cbe1ab906885fb594c66f8911122e3be20b9c84b02e50b3e00e93bc846b0fa44d29313046a2bd48c191c1213e46ca11ad28123ea49b492a8a4508fe08d20b9c17300920b3c18188ab109a01f4003883105fa10ac19786cf1e8217b428045b586e21c8a280c8310b1a4b7217ec30502e20bf21c5cd5b20f10bf6182884d00fa0dcc7a082d305fa542453b83710716092a17ec84d163220c41998025002a007403e830506e60b4c7a08259264a16d4b048a77269a23fc2ff878103590b3e17e823f009205cc455884d00fa001c418832f1e820b4c28085c3059e17b647c8ecb0aaa0f041b889c68b8721340b9804911560bf411f8007065e140403e82d31e820b3c47c820325c650649fc42cf800e20c416783328a0301f402482d31e82315c5bd8007106217b49ed92dd07db54241b8c65b14810cbe11f884d0c42539c05e941b29fe4fe41e082312832049436787750cb6542217ec04902e60aae62b909a82e70124003945b114e2134418817308260ff420a8351222a0754abc81e52be657b406388f9026a3d747ad92e282e7516c453884d106205cc11f840106a2075415582cf847654fa155cd931aba2dea0b9d45b114e213484d8d93126a05cc6ea816f03c905ce0b283728093001c02491b702e60aac4258ebf118e0bd41ab85930bda1bd2155c173000e01248db83570f86480c45182ab136605dc0618bf90c5607e2155c007009205cc901883106ae492c15588c705ea164c9c69406855746dc45186dd03cb59441678911123a2faa0b9c00700920d5c3e182f115a2036e13c801500aa02a60fc8bf8809302a442a85c302e6079415582ff000e21bc15480a9066e012417e8573258e0cbc09781711c52036c493432f83ca4b1c024800702e6170c15582ff10de02a419b82fd0ae6221c7148927132a595c09980a6855702a442a800703ca170c024817305fa4b1cad28e2927c2595c1558ce70c5254ca054c00703ca170c024817305fa20c4186807d1e820b4c05482ff0b2614a4a038827004a032406385010ec60cbc47888ff2ab21574228942d037e50c46a38c9a815301243e180071062215c0b981e50b860bf4054880d0192368441040a98f860124003883110ae05cc0f280a90b850bf63e1883129ce02f41ac941b101a215c2c983c105fe53520b9c0490b860794003883105fa0d4c083837107da0ffc0b9883b0c9217ec41043ed800e0d4c02481e505fa10741c9945b1062041c4548d8f0b860dc441093e1132a17eca7780330c921d5c30d8619103634f45668dc7111e34e44848f1e86e30d4c41881070c42506c3228641119a23e4101850d116e0bf43e18821254a2352024c84d0091036e01e837107da2694989939101b609ac8c191c919da440206dd1f1294e49da01ed1a3014e446c91d803d04d6) (q (ReplayFast.packedGroup 6 0x1a3c75640b7809218049ed40af88ca497a04fc35906e502369c08edd1dee19cc782404d83fe1d8a01ecd9b10aa01f41698eca800f049c046800710563afc026803d013e1c847fd888310fe31fca5c865d0cca198c3d187a50fd202bc05b812f04f60374179858d02320d5c15b826e82334af43248d7c81bb055c18240b7824e023475f804d007a027c00387211ff6220c332882b10fe1e8c3d287e9015e19741ff94b91dde31fc4ca86dd00c602dc179859310de56bc06080dd10aa595c23e8bdb2b964ed408c81412b05046675f9295247d037675f82f3132a20ac03e8d7d0796544205bc3031b3610ac7cf824701861b3c42a88f9031256c2057c0af029e564a057c0b92b5e138421589b30d9e0c140318047014a1cdc9d8409f807a01340468ebf024e001c41583b7075e164c21590b5013e366c12a87cf05ea0bcc1be887b047e265436e946b0d8a190c39b9444813f023475f8127009a00f400383b70b2610ac85a86cf090626cc0a880af10a62154105946b013e0c14a43821528ea23fc411409f9d7e10ac36784e1105652143f08743013e21f4972837d25a2047c090802b038902be0468ebf009a00f400383b702a2049c4d980b90b2610ac17b88e2813f20ac3f0887d25ca199439b80b6807b01340468119007a012c04f94b9169e0daa04fc08d1d7e01340938119007a0bcc2c9804b01ba15cc154800706ca0eb40578187025e027c0b883ff0716289c19b88552772595c09983ef28662694314939123e644bc6c2927a830f02bc046804d024e046401e804b0f9e0954003882b132a01240c38855070e1b1c3ba887b0cb2024c1be86d30f5a23d47274187823241a401e40af936600f606e8119009a023475f8573024e0aa4003830309b610ac36781870e4252e41b594e7124e0cdc42a803d0d9e1c84493885529ce20ac43f87e90fd6220c4ca80490d8e196439b85f5124a1e0437488ff03b21d8c10480ae830f023475f8127009a0374181842b216a04642b982a9000e20ac0c38d9b04b206bc19b885310aa0df443d8387007b04bc04f81712b0e0ffc01e838a870f2654361804886fb54043d9821b16a106be0468ebf009a001c0c38d9b024e0374181842b09c2046403e8f41047e1b3c4158995009206bc31c837b11fe23e43c882cf06650deea839608835f35f451c86c6830f023475f8127009a037418181af06b2061a0d7c08d1d7e049c02680dd060610ac0d782f78c82191c10a82110dd2208c47f8d00835f17b40c3c58d0771037608c804d011a3afc09382a9000e20ac3e18ffb0fc20bdc17f848310fa4b942c980a10126027c30185f10c0217ec95c83ad0aba265402486691afa1d5c4f98337042a4c8c94e8d59035e07140c385c501ba225c8b68b6081bb478c88d91a3240207b406e4119809a0234093800702320c1475f89b327b61bd208ccad910563fec3f0887d25ca4ae46be811906c24f6c7e8899482333afc1808119132a4cb435393430b1a56640bb4119a7b62cb41ac83b8809b023475f8127000e10141fc841118fe52e44ca837d28b6197402692e927ba595452b858f06f501360038127011a3afc1fc840500fa3fec44194b908222654415887f0fd6323c1be865d28b6185c3f487a50f461c842b9838700c619f43248d651ca2013474488930b1e076c0608af7014a189c2fc88f9157e0464aa594f7191119f675f82311529162671a8e39122638c21c3c007024e023475f83f91ff622a21bec3f90e42163c1be945f1f263d6c1c38fdc881749ec82c85df24e50ffe1ff8897112648fa1ffd23d112a49ea1f8cec90cf90dbe81c834120410da685090db1ffa2cbc86b432fa43a0d048e34127800e380404693e1065e315c3e78126865f4f8475f8e0110560cbc20583ff110621fc2e68c8f0d42185c3348e2b02b21e0c98b8d92865f4f8475f8e01132a0cbc1ae964e865f10741d1832f2c9e4ba46a8859106d2580c4c4910a86d3416c0989130865f4e7cb27408d909a023215bc2b723ba0da48f742b786ce0dbc90b426fa47e48f490090410bc25784137427b82ae0c22099d11b247e480491d87b928f100f601e83f128662694989826b2306471c6ad910080930cbc0998048824f315c15b804b04f50236093906901190e2e85d90a10716436a21fc32f16f20122046c007113a01f421f82d31e82463c093808d108a1624ad989268b1308fc4228259113a08ec493953f075a21cc5fc8593216a50622bfcd010dd110fe0938047000e226444e8c5700fa0234422884b047e50bc1b99411017202fc05d8f9b10ce0dac3b188ff11ea21cc67d8303085608549d24331a43a0cf486d426f856e478c85d923f02f64102093c26f000e227444d8899011a26cc86987cf04aa20ac425823f1c760c24215933d216a004c00a887306622e5c1b5801b1496049a137c0071132227418282b7011a226c11f826f0dba2dea137c08d047e212c0038899113a0c1415b807d113653fca159411022258cca73836b139e33dc679868f16e9044611f884b108a226c44e882b10f221dc118887313c61b4c5bd948329123ebcaa6408d909a0234003889d1f3e09bc088412d81aa519a088c007022202342c491151366227444d90d303ca212c17e8b190f9e01f444c882b045e4cf495e8013002a029c09683c918ea221a088c84d000e02341d7889d0222) (ReplayFast.packedGroup 6 0x4a6445690b513b206bc1f49241247e468c91a923b24021f6412687bb11da1654414931e81cf001c148828d016e026c12b840f108a20f407381e516324f6c4f189b3042a240472f800d041611f6a36813703d9039e41e884d10962114148825701ce50ac3d989b308b342d4215830a81cf20f4426884b0522095c07382db0856366c85a83a922b225a2073d3db00fa222414882a9061653942c9915911560e9463a8aa901cd103e75f8007052202dc04d8257132a57249ed8d7b0c8a1b1c207842b0d9e42d41beca3917fa210c1be440f8c8a0c2ca72836108790e2e7f48faf05863dea165d2af260109e698e8a2082e34f6c9cf8a20816f026c00382570fce1f0c0b882cb114a2264451915904f2207c0f280b72b924e7c8c08fd90c0617c41df849f094221344b4807d0da63e6c38e4279859622648ac88a502e21f0c00387e70136095c425884d107a25a403e86d3103e09e429194bf1fb2180c2f883bf0b262e541b9849522e109e6165889902e21f0c00387e7013622948ac883d04ae25a4369881f1376278c42588a32b922dec13c939f08b109e644c87c30fce22948ac825712d21b4c40f89bb109a01f44f1884b04f2156498e83bf1e8229041bd42798f861f9c452825712d242d442694c10026007413c8d9b074a2fe4a0c8592859705c436d800683131c545f341718136001c17282eb02e206244518235ab9207920c4cebf02e3001c17582e905be0b9414683650136164c1d983a50aaa366c0b888a3102e5724425884d1aea01f411a89cf03120a642ee8bcd121e2f1a14cc2f3208106265e58c0717a905c600382e505be366c8ac82e90ae60bac15487e70136095c4ca92e52b9219c432285f30bfa10f498093d1066e27cc85a88b7035e22fc11d821502e20fa492b83b682e3385416581711256244c69a92d70cf638e20b8d42d089e458a0b3c6450d8d026e0b88169031205c404d94e706da08fc88a409b83120e2c04d8171273e0a644558167081d0a663e1809b0716062438380070fce411c0b8939f04ae0fbc11f884b109a20f44b489e300fa1b4c23e82991cbe097c7bd8fea88fb3f6422cd4c52a99103e51083ef847e426a0c4c38b1132026c0b8939f047e213c84d4127a9ce001c577812703110e2e003809b02e21b6c9cf884f27c109be59b961707d60fbc1a082c9222257fcb0e94b3091e2bda0b8c09b0716061411f8171081e100c98e807d000e09bc22c911521360fac12f8e5e88b328f4a6e81d511f2123c24480c70a190ffe6e886751b9d09be0c2809b047e05c4207931d114a426c0b782c482e705cc6cd4171830a0e2c1ff8459115608fc04d826f213605c4510426f84de026c98e431b86363ff222cc23f030a026c451817703d613aa1ffc23f030a0e2c04d83ff1156426c0b882cc888723fc1bd43ff84de01f40c2838b22b2026c4518177297e366c1698f41115d0fae1f591c887df58649d782d1058e57fcb2f8d7107d744041c29194833f20c41ab87cf26c9061e1598a212966123c0cf818722360b0c89843b79a6a317a1d6c82729b90e2e04d80070fda061444e889b02ee52d41d492a71b350e1e312864712620dd21bccde7111649f21bad277225a0e1490c436fa2220d04880409b813610542088ebe86d7001c15bc82b09f909ee1b78ffc8137061404d800704f60ba4455816b04de01f40c2809b000e09ec17488ab0d561ad416d9047231e2904003807d05b63d04169918f108a095ca8489272c120a444f1427b81360614003827b056e0bac92942b784f60adc17bc9b306150ade13d826f013606148238889055204bc00382570fce0b7c3e18817114608fc42587c7060a20c4a7387b306ca0e9485a82b726ea4fac17b9234856f0adc93b912d24e648ec934864d07de24244d08a050f110c1603e914100fa228c00387e70f8e0c1411a4313a0da1a1c33a8e92860b001c12b8969216a0adc2c393eb05ef08e460e42f3a0720ce48104235a38608d491d427b81360614003827b05d652ba13dc185013609bc11f807d208e2224154812f02ee4f1c45186bb06164d3c21b80e71062110c418934f000e0a441d28c7526ea0adc93b927524ba49a4476826b92123b1a073c43706da0cc4073826b11da161c913827a856f3ad440682ab9d3a243c74d427b8f72201c40085df0fb24172073c0e721ad09be426818484d7498c86583eb242506be4d289a126264cfc0d7826b24ee44b41899218835f4724b1f919481cf49dc1f5921881370614003889b01360b6c1738177035e539c073807d10ce3e6c82387ed1056095c422884b12d2278c85a89d90bae5534a3a82391202197c3a089591166125438e40e7830a226c003809b05ce039c0bb41af830a226c003809b05ce05dc16d87ed1056411c43c83a9035d082e810901308b241220ffc039167506be0038257108a212c426896913c601f43698f9b2a99026e00381ff25b21dd40c287ed208e095c426823f12d21b4c88a892704ae1fb48238969216a213403e8899047e226c0d789d90bae40644d9830b1d0645044e7809b11da28fa0ffc0070752061444c904703fe0aac18541ff830a001c44d83a9109a01f44d981afa31e0b740bb418986da52e20c3c1872482373491c418786f20dd4937413388a2181a093c25710561fb463f8eef0f65047e2b583be8233212c9b040dd8cf2)))) (q (q (ReplayFast.packedGroup 6 0x226c06d896913c60124426807d109607941c4843f008e02ea024c6d300fa164c4138d9b1f3632b201ecebf016e001c173859301ce0bac159812705ba02a404d94b906da20c4a738317009204cc47f817110aa165c01e417185ce0b7417593010d8e1d5c3a8876d0bfe077c2ab843301ae07640fc4127813653ca08cc2030a1d02de054809b000e02dc425884d0232049c452889d0832229c0b894e7273e53fc151829f04621fc433689c90c1209ac13c916b06ea31c4692912e84f32294453860919f658ec1c083ff172509ae5bd916b172d05c605b8127114e026c0548119109a106444e88a51aba2dec5cb931d2c91049e08c80b7109a212c054809b000e049c0b8939f29fe52b411aca21213505c6093809b27b60792093c119016e213442580a90136001c09394e7273e53fca5682a314421fb41b68cfa824f046405b884d00fa20f4054809b000e4f6c0938b7b172e0f1c1b6911b24820eb41c6412794c24c748c74119816e2224054809b000e0aa409394e702e20b9444e82d905c2229c20991152bfe58641f593af0f7600dc47681190fae1fc414a8801139228ac304837512f6177ca7c8e9b0962392208cc84b109a50ac422800704ae25a44f186d31202397c45b844d22ca3f14027811882e3049c05494e702e208d41b69114846b05c404d80b7113608d20b8c0b71096213404d81270152539c03e800704d60db45cb95c9042a228c0b887a1052a0bdc16d807905321d9423e417190962134a7f817084d7212c42694ff0fda22640b8c9b32b1a0a9a093c0b70136049c45384131aba0792093c09b27b607949ed80b7109a01f4054809b000e049c5cb836d2af2075441d88f9003a0054063817104d60b6c2158f410e4509ae5a7830a83bf136c5c441718fce0ba4a8b4127a7b60aa405b884d00fa2224054809b000e095c3f688991136036c4b490b508562d7c185849d257a182421b8331172e40649908bc7179a243c5e540b78152026c00380b70db626540938ef1013602dc00386db132a05c49f04127a7b6108420e859127c20d7416240b78152026c00382a9016e049c17282e106be107c15b8cf529ce52e4aff9619275e23b41bc83871e3a2654a5c965704621a3c66c80f9225d049e0548127016d04461b08459253102de75f8007016e0b8416c82e5055202a404d8257080a01f40739159022235746ef843d0b1e189431c86432972077c51e81d511f223340638d6b1a02143436288b7288a4a6a0efd3af2bfe35c41ba88ed111624c2088c09b1329039e054836a816f026c9ed89948153001c054839d04ae0444171915900ce4ba40738391073202dc04d81e51d7e229c1fb8845109620f403e82fd03be5384b2380470e7e26ec960950b04d618146c08d57216a549c4b488ff2a9a0a6c7ef426b84ae1c2c38887f113c64d820efc0d51d7e436457b8d710cf21a3c3458909040e26ec784411183be02a408883fd273e229c0738007073a02dc04d884b03ca426c17e963b0d1619e4347820713763c2475689111e0d081e76f8ee112223a5a0efc0e7000e02a41ce8391073202dc04d8111114e0ff41fb8d5d00fa526c98e8d5d166e394413d8af71ae20b242f0890922022f3432689bb17bd044675f80e7800e02a41ce9159073202dc04d840107ea0fe40738207000e591ca70873f25d2095c9f081110c8e1914302870b0e221fc400581df2536293c4fd411182221374b1b4207800e02a41ce80e725d20fd403e840107220e6405b8b3715ee35c444589090b2250344768f22835f20a410340e781520fe420080b701ce4e7c08fd3e10b220b12088cc8f29fe0a92073c0a907ea01f41fc8401000e0e741c88399016e026c98e827b166e2bdc6b8888b121235046df8bee815302dc0738111273e001c12b80a92136288404d80671e66011c165838b1d7e50bc422884d023200a405e88f911ea278c11688730536047a088c09b015207940738ebf1096213403e909b05fa0f5406a90ba8153039c05b809b000e06bc088806701524e7c0238f332aba5284135873f115619142f7809f077e156415287ef157e02ee426942f00fa02fc05d8f9b10ce1d8a054c1af000e026c073811100ce2114426948d1b360e942c981eb1ace54fc0544111816e039c13c939f144206bc04d800704ae2114425884d16f601f4a7f942b0222084410a823b076616341df86212aee2334a828ab328b10ece5108593074a4504741829911da300c0e4924f22b509e60d780e7016e026c9ed884d04f22dea0d7c0e7016e026c00393e1132a05c403381af273e011c799838b2aba528439f82cb03be4c44adc42cb9b0e3eb2135c3b315823caa0d7c007016e039c9f0809b132a05c40338049035e4a9c1c58d9b074a164c6b381eb2a7e0b2c42a863900fa2fe416988f906f506be03383a907663cac6cd859309ba537a073c007052202dc04d825701ce0b7417381af108a212c426807d07d2164c0f28b1905fa03544b489e30da609ac02383731f360462135c59300923a0485e90bb11362bac1ec826b21b90fa6426807d108a095c1d983a522b2366c7cd886713c6011c08c41af9d7e001c07382e705ba0a4414682a9016e0d9412b85730b2614a41d983a50aaa15741598e43035e01f4741914111da3c8c66c8e8b11e607ec99d896f137e13dc2138e34835f366c1599159066e) (q (ReplayFast.packedGroup 6 0xb8413483c501e60a9c3d087f113924c1c3048611156a081c224868b014d02a66b890a900d60e0c57b40a7a0b245d492f938b25e6072460d40679d7e012601e8005001a516c003839b04d2012420b88a708261034425807d024e39442c88b37058a50345bd88ed1a761a3c6984049807a0014006800704d2047c01e8005001a516c003839b04d201b412b82e10822101403e8067056e012437095a12c6619143ba8b350382214465587050e1603046bb4049a81a2cdc6b888ed11163c8c484804880cf0034202807d000e0b8401e800528b60e6c134806d0ed60a9c3f88c8f2972019c59a86e080cf503459b8d7111da222c7918e430a9601262c78af6807b001c9ab800d800e0014006804900ce4a9c03694ad125a00f4455884d02b62b3c4a08d9a807b001c006800500ce012475f948b00da055c06092a7007a533c2c684891b364acc8f240678092001c002800d074e029c0548d9b008e02e40a78066815300349538048814f0ec41d3806d0b26055c6b68d611b350126003800d000a02a403694ad0092029c9cf8234814f001c0068005015201b4a568049014e366c5108abd109a247a054c005001a02a49cf804921363afc426807d1cbe097c8d183d502a20792054c005000e0e9c6cd80a7801a38ec75f80498092003400280071096213411f8acf014e58cc05440a78092213403e800d000a001c567823f10962114496806d04ae0ec44fa80a7273e02e4a17942b10ce3e6c14c804f046208ec09284e705362ab424489e328ea196c4e780b701a2050c03f9201247207b491684f51831034606882c104be480491c922d09ea2e72068d1c9232a47048d9890909ea2eca05bcb7b1746050c0f640a7800e00140068049109a2b3c0544049801a001c0538049273e4f8436d8a20814f08fc0038005001a24b4036948b295a0acc9f094b9132a0b341e684dd014e4102024c23f000e0014006892d06ca0e9c1d88d9b0b264f8436d89950566434c054833710aa595c02484dd076e01fc82d904120ba3ff481c90551212034444640a9a63a366a053c07f076d0126363937f09ce07bc951400d800e001400680a705ba0b9c01e80a9016e012408940a985ba0b9c01e8ebe814f00340038005014e02a408880e7016e044e0368d9b2b421ddc426807d10ce07c488a81e50e9a0f3c9009239061e39a44318539123a4002073c1110152029c0068007000a01b408995a101ce0ba426d876b11561914093c84d2c65044e08880a7000e00146cd82312921044605480a7000a001c6cf80b7909a2af2054cebf000e0034002806d015202dcb1840e78ab6099a05bc00502a202a675f8005001a029c6cd91e5000e0614a48820911f22af442a947300da077c4ca85bb0dba16d421540a7936602a40068007000a212c426807d016e029c88a81e5025a0bf2053c007000a02a416f80a702be22aa053c005000e4f343f6800d015202dc426807d107a212c16f8b19222a4b6417e8c7502264af405383c9110d02de42682db0b2608fc1149551144d02a675f8185000e001405b82db05be1f3c006806d04ae164c4cb80c104520adc3ba9551024613fc24c82b3018a52e4a7990d30152190c55486cf216a1c8c9c187b311f254d2054d4f30552039c312885500fa02a41e5923f246a48ec476893081cf53cc86986c725461cdc39f81ad17b5036e9c187b281770e0420540b786ae2af2054c31b208100f62c9886f03e2366a006c005000e0e9c1d8803d001a0b741738d9b0b26011c05c8067a85e3afa006c03d000e0a44146800507620e9c03380a905b600146cd80b91d7e001c12b8845109a20f4a178b1903ca01f402789e31202397c00681ed119614248d983d9232a470427a8e688153001400383b500ce3afc01e8291074e095c054830b1b36228c05c8cab03ca2134a178969220e01f402789011cbe0a644e788b702863e72054c2a9000e0b7c3e78ebf1112001400382571096213441e925b1632079417e807d0f6631d406a88ad271e42a486d90d721ba2bac128882909a9026e7cd938280cf00f40038291000a0ec41da83a704ae164c17482db0856019c0028007074e366c05c8257285e42d400d896880cf1b3c6cd90b500ce32ac088929b00fa08547cd957f17f9019e36781671af619141be403d800e00141da83a7007a019c17482db1b3605544558ebe80cf001c00283a7009200f41da8ebf00ce39ec1854067800e001401e83a70092045410c8ebf109a212c14691bb102e0c146cd4049829e0b746cd403d87620e9c2c982db1b3d001600380b700ce02a404d800505c6279c97494ad007a213420c963500922894b2140498832164403e8b371ae21064a0688ed0b1e2bdc4848ded04de350a01ec007016e001417180a913ce019ca5692e90136108420e835327c252e41f59619058e16449d74005800e02dc03380a9013600f4a5a94ad0fda0124425884d00fa036ca5a8795291a52cc00280670176366c1d68a250b26137405140bb80ce08ec799404985664f8424294b9033e061ca65403d8152026c01e884b109a01f402480bb01b7079417e911506da539c09640bb800e02dc01e804904ae4564426884505ce0b74054809b0b26036c02394e7017623e44f182950ad1036e03e82dd02e5012601e883d109a212c42280b7000e0b9c16e82eb0152026c12b87ed2aca) (ReplayFast.packedGroup 6 0x11640d8822112e224a44918005108623e4b0d8d8d134e10dc85a849d15162e3c0e58e591dbe2adc03b8815282912764218d8d031a11ac0fc80e106c218dcad890fe886f11642ea8b8f032e4b5c78943cd9e4251fc78042d5932a09fca5c80f928764f841e684c900fe0b521f1c3530b1e143a16ad119086e40fa0a5c243132a049c118827f077252e407c823b08b206c40028855099a01ec0a584050b262e242949429288608844b8892312523334214414b81f206c416a93e100fe504c4b0896725fe254c9fd849d02950b5e16b83e2870f2f4c1c344cf96fa37c224ecbe51e3d12162a98118870f0e1c76e868b1ded114607595c48883020430e442181f64d2a1fac4510882140a1f5c0932af50fa60d0818a85af0b5c5b4854b08410f8e5d68b730a922e6a1dcc12707d50dde264912720a255446b440739f663ec403942d78a9a1082093c23f0462049a16ac3cd27c1049e426823b06ee12bc09384db00f22154121821d04ff0fa466a421d843a26541128485288638f4790892b18f5089618d827f122631941128e4284ff31a4780849d1cc1087610e8485135e510a10ec9191c86243c4d78e8c824f090c0938cd507d2049e12193e1047612841bb8855093e133c25781271e423c745a38c611df22d244798547036235e403f86910d6225c44b9895f18223c4c491895314c63c1c36781d3134e4fd438f86f31dbe379448585c727ce139c42c90532b8d049e11d84a106ee215424f84cf03f612bc22c81b107fe25b403f821d28263c7c5a58b4d1df603cc07d85291c7a55c44b1896707c61fec78483f51012264416a942d05ae09fc093825d07723c5460583230d9e1cdc9f395c6899f215425793e1097712ec267891318ca109c77e44cf98d2109c78044bb923234d421396568943090c4ca449f863612162428e84893b4fb4a3f4495836219e43c98f3712c21bc40e9421d8362504c954821c890b3294743447d91b223ba1ffcd79036255b21bbc23f0b1a164446688f9109a080c1ff961b1b1a1044287850d116e4a3c118936310a60d6412181f92096566c46a86cf2a8e1b8c2e893b70e3a04a444183772971116669a8c62887f17242e686c0887b1c9c36f4437962656c214fc2a1053e1e8498d442783621d9c347951e88432e442a78b6c882300a400e8015004a102a207c4ff15dd10366ed85491c99102eb05957487e3539c32441f38a4e41bc1f881f287ff23e4a0743e987d23f6a1f8c01f1b490fae2aa94a887d3243c4898cd887a723548b4400d8d3200321e7c6831d5d0f263ff8bcc878f390c48989191cc10cc66ff8e0286370c6c4898330876f387c4878e20876b4e545d443b38ef250e21d6c6a50c110ea6367871a874f310c4878c44871b1de400242cd8d1e0b32165c67705950ace33c82b28093018c02441df866e077a0acc88902b10e2e15496228713186c30c436b8ed20daa145c51705150a8e33982a282e312ec0b8408d87e202321c3c12f17e5013636a804c8703117c8b2437daa524d3a04ec73f01390c5e469831686f30ea453043758c8e35d2193c259064d09de9bc827686db4564559436b918a1bf215ec6d725ed05ee15e817a86af1454295433192323a3a18ec8fd27890c6e746890f1d150c5e2d886ec860b1a1c5da42f79d66243c75842eb8c223b32171ccbf00f63b1a16ec7ed1155056e298815a851714bc1e984cf05150b363b380d50ef50b2e1ee80d501f6184c0a489ef129a1d1c65342c18a5e0a2a151c5a10ed20a8a15bc6130b7e19cc4e08b3c806b00d4a3442b381f61e4c4a680d51cfd06463988190854f22fc1ad42a58c9e310a151c5bf14a106463b481970b423cd40c842999c6e1aa4713428d8df6269a13cd33312a209be04095d084d74c6433642679d3a243474d425787fa13aa0a0c835028108d674c822392223b8a0f8c5d912121e4a0f7d369268901a603492d483db0e7c20f41df97160f645f641d990f624820e8c53b27a9067e616826c830f1a1418e41858e5e280a0afc15f188105ce6fb8c4082e330ac94b415f9d861334707415b8a8e151464341599b8a217a0abc16d083d05060a094951c8d044e0898bc282ab2f045dd88c5173d053e0fd86570445044e0898b6e82832a0ca4e8ca082671a5c0408001083e4112096d2f5204d049e399944e823f16ac9ff41138a8e2eba088c19703a1039e09d81411fe5034609f907681832f0474d868b1d4d029ea1b8c02807b3014696400d8d1a2eda003c7c32c5e1f845708d4c800b001c002800d073600f40ac82e3014e02de20c80a9909a1082053c007001a00f41718005073652d43f889e702b2029c45380a8814f001c002800d007a05641cd82e3296a1fc44f380a7015308c41cd81292c4a031433340a7800e0014006803d02b20e6c171841d10aa01b4a598049296a1fbc3f887a10f2a523c36385ff124a2afc033c8d5120101260e081b92aa2028a01ec049000a0034003839b00ce21346188067109a01f4006889d114e32ac4258845000e095c024803d000a516c1cd806d05c2105488a82fd03ca035405486e10172568407890c7002e07f403582270a1e029c4808db30e2e4e5a053c007000a01b4033800d082a0e6ca2d803d113a229c426807d04ae012488a81e510960bf406a80a92b4207f465588450dc2431c05c806b0a1e03c4027822d002e))) (q (ReplayFast.packedGroup 6 0x1dfa0f1ce671cc6168473241b7836e32146e1853b1b7906de0db85371ed906de658853919510686297852d191904269f38c2518f103be407936a816f157c534899281534f9c6d8892481431554514409189261234284408f8d0a19fc74c4073835206e439c86cf00e6024479c87530eaa02a411d80a109be023c1a9809d8a1e121c9da408f836e17243d287a30f421e7c04e829b0abe02dc3f0880b0846023c0849605005d02de3cf87a10f461e942e4809d0abe0a6c367873903723ce43aa875311c21fcc1cb850e814308ec05481b70d9e1ce40dc80911e721d4c2e480730f4a1e8c3d0879f035202dc2af8245206a027414a80a1101e0c1a04ec41b1022027205bc5c911c21e8c0dc8db3095629a414e87e70816027620c809d083502a611d80910b921b3c39c81b91e7201cc47087a50f461e843cf80a91022212ca9380b72b3a07a479d84a6816f02a404885c90f421e8c3cf87a51022027403992c311c2213444e955f083102a63678739037202441128f3881231e840d480b703420244223801f01dd02460d0823b012208e403981a903721ce436781b703c6157c05441e391f223843d1840b0ba21c74a6380a88343078c11681a083c71e943d0879500e608ec048823908461064439829b11c21e8c0d488f9036e157c51485d129921fca0d0c7a50f421e54039823b012208e4211841910e60a6c05b87390d9e06e49db879f2b3a111c375801f004a07cc0928333090e0f0a05bc091047201cc11d81b911c20684256829b016d068611d8091047201cc0d481a108464e9c50b41a18342123c048807311c206a40f183f70742208418b87f283c701cc11d8091047202a20d0c23b012208e403988e10f461e843ca81a903721ce436784a901ae0a6c3aa8f3b08320fa419393b4812301cc0dc84df1b66163c0d481a103c6024407741e389be06e4b1041a1847a01cc0d083fd1d7d06860398239083e1ce40d481a7274e1ba2039c8e10f421e7c0d481b90e721b3c122903500e6078c25584a903ce3ce4a26871d1b0617440d084fb1ecd06863d287a30e721b3c8c783752c521ba447f81a11309079e47081b90d9e1ce40f184a9095601f47a08f9b09f618820f1c8e101ae0a6c14a940b13323d04a738f9a80e7091481a88e103721ce436784dd09be078c06b829b0fce123c24487530eaa14343fe8f7f00e653ec7f782c31331078e26f84dd048a40d439c81e3064a0d547948f9903ce17ec374435589ba137c0f1877321350c963b9903521363ca47cc8a73109620820f1c1a90d9e1ce40dc8f3911c21c742e895270f4a1e8c47f81e306ea4a4c25286e883c706a436787390372238438e85d10f4a1e8c0f19324862f1744077c7a50f46069ca9c92c101dd091642a884d035206e439c86cf048a3ce4a9c4245809208963b98ebe835306e439c822509ba137c18b81a90efe426a0d4c35503521bac468801b00324a64367873903720d545ad85af276e213435f82450d810c5e36787390372006400d8225039e06a418b84df0dd623441928355070e2d6c7d28a590b5e0ddc4e8838102ea4a649db884d0d810e1e06b9298870327fc8fd8a35204d0dde1aa81a916b61b3c0dc87390dd623442d7801b003219c494c877f276e2134046435580fa06a439c8add03f206e4112823d09ba0d5400283678a36397a1aac0051cbe14647344335996a01ec75343258eaa2d6c2d7959e85ab1e7c9db862285270cec83e86d9215909c61a48343229e1b649024263a10e429c16390b0844b1ce40d495e6809308fc0244221841a0c949da421daa5a37d20c0c3870d262f1ca0f8be68297458c1c08461089644fa093d4b904fe32242a1831a80932134121814b10aa049c4ca943b00925484118827f047611640c0821d044a42ba0c0c07b0e6650fc72d81b328790126a1d8995000a052c09394b9052608ec22c823104fe06c407c8377009210142c98529044225cc97f899f1422060413882d5089621541e682631e3a3be442e83d10d2248c488b946b24650b56a5c8459000a21541e682631e3a3a1c1e895a3071d098e18d872d1226098cb2b4271932a52e413f80f9081e50ec002825b092e149c837801f002e1264992827108c2117c87a90ef21e20d541b390f284e322dc12d8995297209fc07c840f066a1e7c94c4181932a52e4118827f01f208ec22c81b1024e012420285930a5208844af8a6325fe28444b88923029650ec1498377081e0014480885310aa210c47888f5079a369c12a836104e2566c4f192cf052a572c25487090e3206043c09029102a0c249b5807710b240942a84049829650ec149823b04620ddc4ca94b904fe03e422c81270ae64f8416a807f0992163c1dc83e320de3d94ac584a3086e3224828912700923f3c7a34437821a12ea1f1c01f002e1264051900a877324041ae88f51b4d0dde4ca94b904fe03e422c81270ae236e42c9840527c201fc1bb4293846250ec11d8459099a1ccca5c8995000a052c093840f04fe03e403d943f191226bc0fd858112da515ca1e807727c206342378455080a164c9b988432b360ee419a912105262f6c0914335a0de125c0128499066a442488743b9920244a492688f50932111a0a5c12711f20ee44668231040608ec12184592876052c1f18593171214a416a8437096a12761e38e58886f265413f94b901f2) (q (ReplayFast.packedGroup 6 0x212c11f84df234e19846c5901c89bf0d54024807d019a212c122834b06923dc410d94d12b5242d421b87430fca07760ee84e68493012403e824506960d541a480cd0f86463c418823b04920a4c055901d09be212c45192db235216cc33091a689bf012425d4293936a0a4a26acd051a0e01ec63644d1980234342608d3a899f133c85b833b2149133e1a4834323f9132e26584b389660d2419d8ff68997133c1a483430995133e924833b214e072483e44cba3fe07248a744b389663fe225dc8211afe54ea259c343206d12b61ee924887df23e40248be084e3370413895371aaa0cf48a886d924310a4e6bf885684e309c41498b86816f0fbc5bd401b803602da050c01b0141114600d84508953006c28944a78036570208dc01b0235047e00d811e894b006c419449980364f4213bc01b04ed124e00d90c6822f006c08b446f803620fa21bc01b12d1042e00d810a8863006c408442380364fa2207c01b11ad102e00d8ac2880b006c31b4099803602621f4c01b2a8d0f8e00d8a52862b006c18a43e1803620521e9c01b0e510f4600d89e2879b006c55843b980364c921d9c01b25810e3e00d92c8871b006c965438780364a621bbc01b0f6500be00d802e86c7222c82d435580924c721a9c33b20350c9e024914a861f335c8d142c18966132c722429d853a49fc8e2429d88be118c8eb415b82b6580465f40db80361b3c10188bd01b508161028a190a39089e00d871d294a089c95f421989a2478469041899b5a2b5c5de417b8e1a1c4c9bd40099b2200220a3d19d069642ca015c5df02f5009e7c08f830ec500860138021005619e43418ef680570624013d531004e1a043428bd0804f54c45e786991dd1008678287150d1e3baa00cc021004e2c7c01380190042243c5914027a53e0066010829d0032009c0158ad504662a7411e8a87064a2bcc0a3824114d9051e0fd88f3036235e44b78971137e248c0a38b0b136a4aec58d8c11162100ae14e8027046600ac4888aa6805700ac14e802704320f1419282c1122208dc58142c1847a24445474237898a1454160402b804e2444571402780422ba400c829d0432096412d82331556009c58382032769009e59183c50a2a07ec2ba823d1525006614e802104b2096c294850900322c8c583852f04662aaa00cc01b04b2096c14e85290a12086401087af0f5600ac00c80270f3a0c3c57985410a8a151c5768acb153a2ac458f890d046e095c58d430f84b2096c29485090a7614c41198a988433086414ecb4b00422c5c4888b468433086c10a821b0ee61eac12082190d9e5754a9588ff0c8e563c1ba421984aa006410d8027285e1ebc3ce825b07a60862146c14b2c71086e12c82552b223662010c021009201f4146821b0b1e0a74024807d04b209548c795970c8a273c12180e9061e0c9647c961a861f299c57d869915fd0a7611f804900fa096412a884b2822163c8c7421b8042096412d8509053a0c3c10d824315f5086e14e823f04b2096c284804900fa0954013884b2822316410d8e54861f012403e8779005a0e3412c825b0a1208fc533804900fa095400c8027061e212ca178af91caa03542299086861f096412d8509047e299c024807d04aa0064013884b285e2be462c868f114e394a14ec25904b6142414e8b0715fe090c4898afa853b0084024807d051b1464122c2430009086e10d8021009201f428c825904b6142412a84f50b2231ba10dc021009201f428c825904aa096c9079195089a16449094021804208660788ae9121a2b8a010c049047e00843a4884b2822163c1b14021809201f412c82550032009c11f8021158e1004a17918e804308fc532804900fa096412a802700420d9418783cb04622a5c09180f90a86444c88690f90826162c5c68aae81e3086470780f11c6d08661d982431c5d07ce0d88df1099e25c42c38ce283d34ad403e40f1922238d2014c8f91bb9008e1a5919a8037008c00d8d8d160a2b9c014804900fa00b628c800480532c64011c01b0046090c5a88a9f1641006e00d802304860c945aa401b8f521eb43d887a30f36540410d8b19043208fc00d8879113608c447d401b84321dd42ce86d12a1232ac4258049047e50ac03e801b0f3600a2011c0232bc60862011c1e90432008c3548241046632ac43c88fa8047008c58c4029a67a0912011cd8d03d2212c00d802d00521e6c0118049047e03c4a6c823103e6100499e8d9a83e708642ce859b053907a60f481f31662363442a8b0100fa0a34002851915bd0a366c68b010b3208643c78a7916a235fc11e824304662c9c5468b1d2bd62a920f9c7a30f621eb43cd87a92a02086495d801b0046090411e80a504860a3442a869d00fa07cc1928b2914fa04cc5484325921a246c592428d9666246c58741e984321ea43d687b10f461e6c31281e92a024aec40c8241047a0c9c192828c864f246c54f428d8036008c052859916422c545868a8914e21fe42d08b4083d318940f48219168a2cfc95d8b270b421e6c3d1881916a21c942cc801b0046090411e8a79014a2a34345808120d6239447695ef13fa28044f28939051a10c20f4c7a90f361de40f483258092215a18bc5db20c90b0e0cb93c2853b23ec27f8b58848b00a44538c58844b161400241f387c20f741ed8a7083d31ea43d687b10f461e6c55041e78c8a) (ReplayFast.packedGroup 6 0x1e19b800682670cdc0994379866e0de22f9c33729fd0dee19b837a8be30cdc49345ed866e209a1b9c33706e517ae19b94dc87130cdc1c445d9866e17aa2ebc3371789175619b8c8a8933126403e45d1866e462a2e2c337233116d619b8c8e8b630cdc7f845af866e352a2d5c3370fa5167619b960887af0cdc1eb459b866e2fe2237c46f00f9166619b8a1c84eb0cdc13a4107866e041a2cbc3371af9161e19b962e8aeb0cdc51d4569866e51ea2aec3370c7d06ee19b81ba86230cdc188455b866e4d022acc3372669155e19b93dc8a970cdca034545866e20e22a1c33725b9150619b883a8a730cdc3a64535866e5042298c3372af114be19b87988a5b0cdcacb452b866e55da291d4a300f9144e19b953c8a17551403e44ff866e52fa27ec3371f3d075619b81d489ef0cdc6db44e1866e1d9226fc3372661137619b8d7289570cdc37344a5866e18aa24ec337262d122e19b904288ff0cdc9874443866e4db221cd2b700f9107e421807c86c30d8403e435d86ba01f220ec33726790d7e1af807c86b30d6403e40eb81d601f2191c32300f90386070807c88330cdc20c441b866e106a205c33708390fde19b841e878f0fdc03e4333866e0cca1d4c85300f90e1e19b850a865b0e1c03e432b8f9a234ca914327857200b4193824117dd0c9e1208bbf12222fb2085c10b1a890ae6121802c813333944a1402d8572012403e8005005a3a1428c80f0805b2d0c15c8049013200b418c8f1f11f2233408c87cb0aaa215c6be882f047e58ccaab83c6863318844668c8f0f3220c43e58376805b0c6415c8099009220c442b87cb119a3a1401682b886330ae404c81f71d0a00b6024807d005a03c20fbc04911f2080c0fc93b502321e64ae540a1a5ba0eea04cc0f10572012403e80990141032e19e833921aa26cc8e040a1805a3a1204cc2b90142163c15c823f17ce08c466980a10aaa378c07c804900fa0f2c04c8f1f11f2080c06593b528421c6c78288830252447a065c8310aaa012441d832d11f2080c03e83ef064e2a6c061933722363cf47a9837a81430ae478f823119a60264721854d036a237411f8be711f2080c2868119084a508438d8f0508fe03ec19584a5014255cc24040a18a9a06d418c4099857208fc5f38f1f0462334c47c8203009201f42a9811908860ca419581f701320fe4065902f06aa2ce46b58f0501f624248824099857223e42a9811908860cac19482030a1a10ec21c823f17ce08c466980f1009201f45a18ac1093a317c78e83a9099a3c1455d8edd0dce4f9c2058099266a02841f193e1091a2ce47b985ca83ef0ae447c85530232110c195823f17ce08c466980f109163c1407d84a51582317c78e849d0e6637c426685c112e23b7449181f6893b0ae4a0c849c894b0ae4024807d07f2032c1aa8b39220512765c482b88917110c15c855311f2080c38d83a90c2e4c2c5608c5f1e3a50642668fcc88870ae447c8553023208fc5f38f1f0462334c101804900fa378c41d83cb0a9e03e4221847f0e361c3c3868f5f1f62524420e842b095511fe5f38cd31bc603e478f854f226e3c12221c723075252aa1e4c6d30f4e23d4aa643c79bc63c14441886517ce3c14361802122710ed629a86ee85733af478e89111e3d08d611a8ee48543353c150833b06723de2150cfad067e3dc208bc2ed085601e426d8337260a0cdc6458005022e33fc513801517f20144124c4cf08aa453c1a1907e822f0cdc645800506760d2419b8a27002a014402a8bf9099e115483e40db866e4c72038d0bd0c42313a009c04900fa004c12180b727c20354425801f9a6634bc4878d308027012403e8355019a463c4188013104e164c26e801f009201f4122834b06920d54066918f18b2030c87d8f7129a208fc12196092a7e23fc7f8901d2116467c098845700670ed45d2401f8026012403e8355019a463c41888270b2609141a583491ee2086ca68874d119a54240fc941906521f2c50a83e90dc6036c246848b1c81004e1aa8013003e159ca8689d0803f08fc1aa804900fa09141a4834b019a463c1bc91ad29ba0e948d289090b262af487d80131d02007c6c5901d02620f245f8401f809201f41aa80cd231e53741d28593048a0d241a58379235a469448480131d02222c55e90fb1ee2007c098950d2039007e024807d019a3a048c794d117e22fbc472884b11561a948458a410885004e024807d048a0d2c1aa8349019a463c10d87c300662af41bc87e729820a847ec90fb235a004c00e801f00e20e9480e8c59022e469409889090db6207c11f89b517e22fac03d8b728067012403e824506960d541a4917f019a463c418821b09be00cc11f8431113242d4124858d28324b72124c04900fa09141a5834906aa03348c788310b264684a0382b9003a0054b21901c8067137c124804900fa09141a58355069245fc06687c31ee2463c41894d110ae249c1e385932342155415c9609203a23fc30085fb00650f1e1aa804900fa03348c78831048a0d2c1a4917f1ee253442528c59280e23348d2881b233e11fc24e83c7287912967b8804900fa463c493821b018e030c0648763094a24ba26fc04900fa09141a58355069245fc410804900fa09141a5834906aa03348c78831047e137c2c991a1280e0ae4aad901c89bf012403e824506920d541a588a32352))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec649823d136a306c2e08e048883110414c82a71c1a1aa427c853b192614542b692db0ba2197a29dc299054e08cc706444185320a9c706823305320a9c70686a91096381c27c8033025e554411e8c1b25b626d47058e052b52500c9b384408a2b13e41828299054e3834709854f0d52212c703803325b626d47058e052b52500c345928689f300cc0978299054e38344258233047a381c64989b518363814040868b09f238242e08e1089f326d411e86a910f21dfc000826b0e0a57c4031403389f2397c120803289f308fc019c0330532090c5cf443181860752153c7791cbd0a6614c85731cbd0a662188889109602641198e211752327471c823d136a30a49708e1b0362269c04085c112c6550c14c88091c064b6c46682a71c59113e0b581f8886315cc1208e5e80c7018c32d43898e5a1cac6134305871236ac121830487130c141c480f1122a36d21c7c9b305410e2604c8db4862354747fa43058bce36ba08fc8710d9e1cdcab593b711be047c2188a5a85ab17cc79940cb8676032a161c75705a9027647c809c822f045c02442b78712012201ac44f00690a8e2f6804884f3152c02442778abe582c1c7850d063a10ec1bb425b84b622dc1bb41f387661d8a0d9c3110091001e44e8006829f151c0a7411d8abe09da04cc76f109609044da8911013214ec13c81b103e62f2c5ea873105862f7408e80ad19d22ec43a3874b02062eec15185a1120e0ada08ec911013214ec13c81f30586090411989b51796212c5ea8bdd092e03f407985bf0e6206c43b7896f12e6257c4df89a9023a216448389030dfe1b243a58bbb02062e9c5d884c5036608dc28a8fc717560f1427c830d0609125e6658df0858709044258bd5136a2f2caf18bbb03222e9a0f9c09904f214ec48889b503e60b0caf186611db637c44b8892328963862161c911136a07cc4258ecf013214ec2c18ed683e7026413c853b1222212c3988081092e0b0c77680fb0cfe07ca161c84b1222125c13c8081013214ecaf18ea10cc237c44b889230586387a330c099136a198224bc27901021cc404c81b10a7624444da868b15a607cc07980f9092e389426283e7134e3c0c4b0810325fe02b473c45838566304a13cc0990a7624444da823d0482212c5b28c4718a21a2c60983d90566315435495e30efe56a462d87050b42491c943806b113a19b204cc911046608f45fb8911048208cc5b88c130cca020448889b50466212c13c80992ac2040c6638caf01aa145c7fe4099813224441198cce84f302644888233199e08f44da82411096137c16792db0206175445385fc81331b5c3328911136a0904119823d109656a46098b7101020f6433986750d16168406a826f013209e44a8818d1cae085c2c184df20ad19d64258c948ce7090411989110cca2dc442583e7198d199648889b504663302331c77f0e024b6c42587732a12290432f466181e603e424b465f91f2080c34d4103936a212cab092db2bc61b3c3b98c132a1207e44538a4100e903f607e8bdd16e2040c5cc44978d52212c12092db0efe09ac38288790cd2304c4f988bf092e24446ec44979222374c5cc8de101aa546a16ed291203901a630b806880eb33fc8c7402f80ea00ba09dc7e705b902160428bfe81a3034401d8497027517163b986a90c7e17440618c130a820e1c38585c4827704ec80445d18d521dfc13587050ba2304a32ec0832629039e06880010276039c804463f8d5221e431f826a8c9f570c272830a8bef36a42fb40d18c9e034232dd34d286a02920e3c1c7193d18fe1ca863f0d3d195e68b868b1a3118fe60983ab01861aa412c88310b361f0c10192db081e1d7450a92fb120118568fb83452319156641480b529e9125e0738f5900750e2e72184b50c390bd67db937084333ef47df876281cf3d6407341df89ee13fc0ef924883df22243e593a30b2e42ec41890c5231e222c27b90c309fe132c0efc2f50ab1071e1c58218830f39441c990e082670f74099406980d207bc052406980c601a20a6c081036204bc0ef8187122a3c3c099c6970ba61dcc09781c70c2e1a749758adb02661c0438282cf2a124b5431f81bb26ce012c4e740f5825e06c40e38ec307ba125c74d85e51d6203d4753861725d62b6c34e8705026619a49b384fd037603b40258d9a81eb1a5c04083dd01aa05344a7895113d6248c803863101ea305c75c4497a57635fc75882cb1d4d061e0c3894d25fe27c430a4129ab6204a430f8ac9059d0a7e24b829e827704ec09a8ff88c9f04e432740d1a23a050c06843bd82b606da182c3bd077d094e3f087e707750626a7e868f06090036129800d0311094e1298bbd0d2200b2129c68f0d1a2efa006c657079e094c0068ea4879f123c1e78bbe8caf00b47518253091f123c75686851779123e34c868117710ef624783bc8c9f3d6488e8131218118fe41b83328ac34ed428785610a3918de1048563256518ae3f983768c4f080c207461d98ce0ae4620891118c9186e2a984e0857334d415c45ff847a17fa30cc51b0c0f146473545ff84763afa19bc519093d0c6619b831881430cdc0504293866e0a4a25dc337097500a619b802880fb579403e4157866e055a084c33702110886110807c8bfb0cdc62c445188a201f2253c4a700f91046208807c8093012403e45f9866e31e20f6c33703d9) (q (ReplayFast.packedGroup 6 0xd148464143a47a0d2c8d4412d868a424a08ec2590006012485a8723086e1c4c3888f41113a1004452858b0a621fcc95984890bd5042600b8d70807b42cc44590b0802f051c1a1833f2131000e00b8591042a000a00fc2dd068a0d42001c01713660334024835304b20c34a73941b0c4202f41018231256623e411f8243047617cca138373000a0c6446680530502211445b800b09b6122408e88730b6e0424a4186cf15ba1dd41bd871f06e2000c12f801f025a4074811902b07aa24245f58bcd0d0e2f5a00fc01f007a288c1a691ad234e267448485dd0c1e3b847689389179900f61ea82b50c2a46148c389090bba2f3200fd1a9056a4622001c0b7003e58f4001803d068a11ac8af403da35200f40a191cd121247521c7d16900150d4e1c788ff0f96005c4d98231009208fc0a2824304221634273800502320d4a1c7c9b3009208fc0a28243119a240447a844722d2002ca1d4353801641bc946814b08aa467c19d919086a30d4c80e414ba27a0cec89d4017802e01240a585b5003224041e88243042a365ca1d414b802e233448088f51366369c005401780921f2c47f8351047e090c11882110b26506c273883d042a0e3c27c95e9002e0144002850904b64ed40a5450986a2164ca0d80490462084411f87cb11fe090c273838f09f257a40288005002e08543d0814b0c36144227cc9b31f35139e2f9859727460ffc27394830bf21dd402882a10ec5139e1ff93010146001427393831f760cec7d144e79a9e0cec7dc435191fe1f2c02485870486163c0b4823b0422085429a835127460c648b789b307fe139c3b180051a9e0cfc7b48f871eea13e47be8909008e13c461b81c91e490d460248169042a163c121883d082610041a88355025600142849427004a052a284c58f08020d44095841306aa085400b814b801641bc0a5450391c23e843f944f98bf2028c9808f8089cf1dd43aa87510ee600846bd8fe5004e0cfc7d1410f821e1a645b542d18a06002a162c023058a0b1e16882c7067e12fa168c4e7068601ec1688ff489cf12fc168901a80f701ec86544d598fe165a219d1ef0686477a051c67100424b4c0c0406580ca028a017c70f0e161b54017436f86de120a011cb3700460d0c21944bfa326429c1a59212897b498c1a190d0890741d4839833f20f110ce19f9096884f01241a583432a310ffe41789f30f964e8a1f7c3ef21da239c86743ef91ca287a1dfd08b11ca3a021c2c8a71b350c1686e9099068a4312166d0a721720cec865421d9a021dfa0e2c33b218501ee853833f211901c6aed926111ca4992011c023216100ce418827880170a9c1218071054e01240e2821d05423e6c6cd800b006604bc03d88f92add01ee153800b00f60a0600b8015107a080c466851d07dd087600582a703bb01240dfc9b319fe07e20a2c025002e509a038c00b038a01c42848145117604620a2c07b0016071403888f9273101c62c782a68017001403881c5054e051403d800b0ae210046cd8049071e3e6c019812f0032212c2c6823b228206fc0ee8817114608745d089ce83bb211420083031ec20a4402383d12add06fe0e282a7080201248a0823b028a01ec0df84d5097e12f2065c053142d01c60e282a70092036c2098cff136601e44ed804b099608ec7c6400b854e01240058c1501b5002e00580710009002e0e2814500f60a9c02482cd0802366c7cd80cb001601e42c9400b828a071403d82cd054e10041df83bb00920e3c00596070fde07744fa40cb854e01ec0a282cd080207140248033113621e44e78ca30d06325c6f9854d1c4d01c60e282a70092032c6278413054e071402480cb189e1004182889d00f601c41a583848197032c1a2919680e3071403d82a7009200cc18283cb00e2229c44e88a5070a0cfc911922507fe477c14082b10d1e212c68143ffa966522c81d813922250e168cb91cf070a0dfc881948b23090b36182853d192215246f741c5854e08ec1538033025e071420082cd00f20ffc4188593060310041d2827906020c0c40b82ce87ff0a9c1668079038a01241ff80bd00a24fe428943ff854e01241dbcb4f19fe00541d6c1f90b350e261ea830b21120b247fc430b869643ec098901c859b0a9c0e2807b059a188427393f8859b0a9c1aa81c5080200cc097814500f60124166859b018654fc07388a309ce1354a618566859b080c2aa8299919a50940fc41c5828a01ec1538049006604bc2a094e70a620754101801d002a00944ed81c5053254fc01488cd03f21474a20850d0e4616342c78f2709a90a661538049002a276c00e807b006604bc209807910263d042dd82cf102e10cc18187a10fde172449288d51199051611882a6821b036c6cd407b854e08c41d684f9054e00cc14c82cd060a120ca0b92df095e13540a2810d00f6309c2138e1e828b00cc1538049059a0c14241840109aa0f5496f8013282e13e46118e331c620ffc03f95551bfa259ca0c88cd12a62344469814501e60472166c2a709f208ec01980f9054e01241e5884b06160e2416683b6861700cc07c82a700920f2c70e8c231c6638c406a81b127f625c44b9892312a6504cab1826f028a341433c8e1700ee104c03c830b1c4513e664e83ad1f1e32621d6c243054d0c2e40b83ad27420c2a220c57b1af10a9e01982991c220a9c70684411c12) (ReplayFast.packedGroup 6 0x184c24b81fb1af2040407f945712e225cc0c78193141224cc4d4801108fa1b2c32887f710c102de25080a79096000a051ca810146243c53d40a394f6028c53789111501028e1218a7480f71b4c385870d113a1fcc21b40798b1e0e841fb406da67201b2038c89d0375015603880550d9e25549c74071a7420152036c9b31abd01564d9875b042e0954369870b0e020154036860b27ca1f2420e849880db1b54367805503c206b202dc243009200ce00283372875005e03d8343097d004e19f8f3e8013005c8cb834b0631000e0248003001220c4009945b020e00cc2da92032b4e527c1ff8243047e23343e6805b04761644298859b147a028c980807107f254fc30480010702029a019c013082e10040048033048601240ea8413047654fc002945b06aa20c4083800300da1b3c2f88f3d1e5a51f405b406d8026100402480090a6208ec0ea800316a500ce2c88013801201b40098593275a00ca009c0090092000c418806d0486004c29793a30f861f2c14088cd1b4e162203ac2b505a5004e004806d0b2600cc064804900063d04021820f002623e4a84872304f9004e004806d0b2600cc061883105460124001823b047e090c1188531074a0c04a9f801300ea228c07380b7057e1af203ac1471d02159c4768b7f1806350c6988d1309a21104639406d80da10ac85a86cf09b601e400480030092090c11f858d09c201d490181b3022d01d641882591e82010c2f88005041e1464959849f108a10dc43982910a8501b6004883100920d54036820f0b1a01d446688f925661f2c0c1851d04b64a3c9d19419023a1b8c06482c280eb00244188003048601241aa8005047608fc2cd80c32a7e01d49d187c31d024f841c4899480eb0024001823f009208ec2cd953f0186090c1aa80050b1a004c85e80751146226c7408305121203f41c480931a2903f60248bb30127146400540758b36030c2988f4101ce02dc03a85d906f2274203ac845106209642a188ab027631dc1e8859c80db000c02483551e820024021d5bd03f2085c3ad859c8013000c0048d9b00ea012427b95bd021a0914267804300da41f422a800b0012012403680031b3601d427b95bd021a0914267804320fa115485187cf0b2e0d3444880f080db091402180090006366c03a804909ee56f4086823f048608c43e7821b0692092407e93a30b2e004c4178217055201e42c9820101264c04036812307720ec402582888127481c0c0939d004101b615486c72602024c036828881fb012400480031b3601d427b95bd021a09141a482490015010e024824300860cec002404381fa00240018d9b00ea012427b95bd021a15cc85d907f049242dc0bf84f306aa4e8429082a900f248ac4e182cd008626ac3c6895b146610d40cc84c10f0a1e2c0ef81ef10020712086c04908fe121422140fd8092090c1a1800480eb0124004800300ea00240018d9b009239dc9c78dc104e208fc7508bbb01aa03f409380790219049e0018009009237046cd8e77271e09c4750823f1776035407e823b0f9e002c20e8c2101e2012c25640fd8092043421582cd08c611a4840403d89060d2c87c401795ee0d0c18c4009825203f40018243000a163c2c8823104760124095817d104a20bc416882b107a049c48082a900124ba427b847f05b20bc42518017007a43948668fff2106438c0e4888b057100f664184f103ee30dc8029085039212f200bd0ab21663fdc84e803d1906017cb2d40098256012403d8319002e242400481f789e22ae20bec58f025604a407e8003048600142c882310092041c163802300f60c644768c8902fa13c418d889d002e0e0c4848dc282fb0124083800304c631ac20984d5002e00f44848f22825303f40018243000a163c2c8823b009210041fc835503ee0c6409381070251049e024800306aa0c6403d81f707fe20b441580171212049a094c49f27c213c41314127801213c461b8d150992380a004cf43210e002422f8e5509de380a07ec003048600142c7859100920d2c1a18d4f01fa10041fc83ff06aa07dc7b784bf232e049c416882b270624040268017041e24241bd84611c0641bc2779190824f163c02483430696465c00181f7047e08c41218107084e127c4ca827f0a8e035478040fd8006090c002804906860d2c2c7823f046208ec094817d120223dc08382c7232e049c44e841301f90b1e02487cf06aa104c9d1417d8b1e04aa094c58f025601243e585870006090c002823f046208ec0be840b114a0d5407ec04908160d0c1a5858f0b2212fc8cb8023084e31ac16380ab025226ec07e90f882fb01242c78003048600142c8823f0462104c297817d0a4e4bbc10b417d86860d2c0be84bf232e464464484ef08960cc20bed2e909ee0b64251817d05ae320c06a840d199105f62199153242a40ec908817d12ae00d21bdc37b06820d0c8a1437ba2a20d2c89d4353a4560cf41a492188513366c024834906860d4c267920b23b61f7c144435386920d0c8ff4289809212cc2b9844b08f20a244c589bd09ae136426588e709ee37021a8d22b067642b21a6c34d2165071685881c521b50d36862833b21b90c6657b90ab067e4242186cf771eea1d8a15acf45068a3cfa02dc39700b501c603883ef0696221447388ed23b10a061df8048828f051c9fb834b069246820a3d0b92196))) (q (ReplayFast.packedGroup 6 0x337c48d807f1d76222475f823d188a0dac0c3407f921a246c4448ebf047a311439981330ee62c8c3678735216a090419592db04660cb40c38955178619c465f879f099a337c0d881851d3a4aec759815900ee01fc69183e1288a167c0cc818d2baa069445f954d11f239bc4358c0f0df24d644b841998362066421441a58c261ccc0fc92cf042e39bc45f81f510d6329c37c94508333184c4b08963194e27acaec41599d6603ec0d8849503a657ec2c0852912c207d4737843902b256fa0c2c7330ba602044d38e5d12ce24e445f89e514aa061437c88ee8267222475f891b121a04cc66f823d0466311465f87330362064c5e183dd01aa0b2c75992bb04ce020413789511246061c26681d2832722240c7c2411d7d04ce48d88891d7e35fc133890d047a08cc1208c45197e2f0c09985e51d65061e52f8186831348841a090de830f38e448a8e1082ab33449d14143a472115c917400980122bda094c129204240b422b901e825304a4826846d209104a6229845b20bd049e1ee83db02210476aef87628237050c860408f811e3abc34b8e92822f01dca224103a846148a07fc35306a103b6a37824a80030ff41e380db0001025e08d8d44810b01442fc4001801602140008097078e100400285190a3639a4065c55f025501ee07f800a805f121c24483c2800301ec0008397078e02140dc88a502060e441ca8403005e14ac0658001017a0214310884504060f1c13b87a1016e16da017c621040602f412c884701da09dc01788e1034a1fcc283871126f5040e000839107260e5c03d8403078e0ff408188a50c42211c101808504ee07ac28140dd80e6235205bc8f90a8901ee20080970806092c04281fd0eee07042b2840104560064000821507fa0e8c1cd84eb114a0b4428184a30f9601ec9c1825a81570bf409381e4812f229c11e840107fa13ac3b98001109608443bf87012706227410a808505a223fcaa6826b07360e7c9934001812e08f404b80b70c7e100c11983c708020ff400080c9022202645c08b7305162ecc45386628003025c05b863f072a0e4c201823310960f1c1fe80010132065406a80ab0d1619e44da8ed88157045c4da8945015630147fe85791ffd000604b840308020ff406e89b5114e000208bc8a720f5037604b80b70c7e100c425840107fa26d406e410d9d3e03ec65a40dd8ce202ac08b80c10cba19fc74f40c19d2219e474940b7812e100c42583c708020ff445288a7047a26d472880ab016e037408b40b7878e0ff42008097114e08f405b8403136a02ac72888a51096026406080dd89d60b12060cd330d1634b205bc097078e08f420183fd136a02ac4538e51114a008c4258401019202dc0608017058a134c5bf40c1847a043205bc11701821ffc5da40978806100404b811108020f1c2018097023a05544538e510496229c452840308020214425817d0252037434781a9162e02da0bec3351d4505562008403072e0e5408e88a702fa025c1e3818710960bf408080dd01aa05520c3c4030802044208ec3c703fa061c1cf8395000a002409080970806100444e88a702123944484811c830f40cc0424097812e0f1a0bec0190cd619b43af85cf042e56dc1254155878e229c8758909030d04ee15d962682070dcc081408588020ff427180848253079417e81230e7e049c5ec851e824f19e434780dd1e0e2444784412383ca1a3c34581891dbe2444770411fa5660e4c9da411d9d8234dc5e141178cae2dda042c019022e212c453883d010a23e408e81230406049c3bb8563186a143caa683951de904761e383fd023a0e4c1018298823b005c13a81f8810b021408b83fd023e229c1e3840107fa04a413a80170726122c2cd8fcb018e047410e8763061a00141a58f48802f005ca064129842e1d5419081fd008620d46fc411fa73e08540058bf501fd025e002851b001502164258097022e0214119877708060f1c20083fd114a229c422883d027604a42ba80ab2a7e047c52483330c460e4c1ca93530e1e5422094c1290c12127408f8393072a08ac3848cea8277211445388a50eee100c1e3840107fa0b540fe81290c1236044e489d90aba1c142e490b511fe291a094c00103120bf2042c097022e100c20083fd024e05042b58085136a092a042c0ab010a4142093c40308022274453824b0cc618fc135839f0255025e08b8403078e100411e822d1096025c091c203078e045c11e88cd024607e467f9423023e0e4c9594123919a100c47c8203078e051409183932555048e10194bc812f05042b58fcd1f9e2294453884524ce079417e80d503120374866873f0b8e183404b84932bd1047e00b8004823b23fc1fa800a822f10041fe81138016044c26184c70962343a089c2c11a4212dc685400181560214000411180222f0a086c40104ad040e2b483c282030b8c76040ff851a458a07ec45508a63da203ac07505a60d241a58f70819300445b340b78372047ca9c4011816e07943bc80b701920c9c04c8011047a2d72064c0b7122a24345e04011816e004415340a38ed2124c98389010c221d7c45f821706b6033431a4011813202dc1198b6f03622f0446c89b5176a1dbc2668011177605540884011899a02dc1198b6f03621ccc46c89b5176a212c5db8a6b0ede028c96d832b2bc6040c72e867117722ebc08988bf0b7e) (q (ReplayFast.packedGroup 6 0x225c2ff8221024e139410a848722d1088600282250c0d087e47f8d9b042a061210ec2a11f361d8c6cd85ff03fa019c1254185861e46c49468184840b1ddc3b9824a83df19146cd40139a9e35941a1801283b317340ec411991f2542408c870b2891077e07880e38022016e02d88f903bd016e0718d9b109607bc02d40e39096090c4aa80e31f3600cc0f7c58f0231038e071864103be046410195090aaa154c5b141df9096090c019895481bb1e543d080dc815f11ac057419191f208242b041118f760ac49be40c98486028e4da823d019208cc425883d108a044404c8bcd17ae2dcc53f81b103221aa4af1849317762fc448087690b42134c45f8407031a028c0ef4191846602645b989b5179a212c5eb81ef038a2eec0c8800a838b229c4228c13136a212c39a95611cba16ac0e28d9a83df02644258bd717be4b6c5dd89b501322f346098663057a145c5d941df83322eec0cb800a83af08f430e418f8392021a0c0c23d0009014e02985f8810f0dfca4b898d127a20a402f808b010e19fc34b886882e31934978416b8bba18a468493d28243187408fc4c501e1046e12080048217080c4808851023e18e445b92db11a903d629385050a0e3522054c0f5109613dc10a8d9b1e8201d42f888ff0b3a0ca4418821b0f965424085823f04f2090c11d82b70b26508c12d88b70306123494784db053623549f080a91815042e27b821500ea23fc07a8f411b361674101871b1a9220c442587cb031e042c3bc8233052608f400883270c3a046c7618e991d5e170465d411b87b2046c11a867f1e16044e4888f0c82170014085814f0a36077a085c11b068a0d2484a40f589ee08546cd8f4100ea17c447f859d065220c43e580032746080ca848c1f10f203d408586ab022a08e40bb836d03de05c40a3410b9b3618fc7a080752a12080c10d824b2ad256dc0f081d7028e0a3c00d811281eb18dc2b181210409026e9d1808d804220f4416816b042235ec9c18797085e2402010c82f105a0084033c21104390086420882f083e20ac41e879700ce4e742ab8020804f03d4ac0402190620844013802102d20a8404d4027905e20c441680271b7653ac9c1406793662104002882d105e1e5c41e8831083e087c0338d4f28e9019e3cb87ab0f4e20b441e882b083e20bc418821f009a0884046956100cd023604680e503010236046810b0301088619f8211004d087e3b987750d7e02342ab94f0833b11a40ce4079914201e2105c84b1d7d080626a871b1105062e38c818a83ef097c264830c83df07ac27241e78a6200220efc573002203c20e7c0bd042251d431d95dc838b1aa44258a410ee6229c02188ff00ea32020e0d14922aa0cfc8bc41bd8a820fc20ddc391065206f20dcc8a725b506ce8e89026834b4054811847120cd049e322884b0c82038c07487790ee6090c11981e71afe08443808d012a121514093832714ba0f2c1ec81a5011e37240d4c87b25d506969118339136647320d1c1a3034a418a01dc1a30076069694385df2515068e0d190610bc24a220d1c5dd062d066646888d306ed06560e291ed2411064e3b087550eb614142ce4187817a4caa0c2c47122b5012e02589da801f22c400741598e161b4c315414f879e123c016414d85f20332099c04919de10246e44103874e30fa078c00b01e103d607a916708d646d207ac45508a6451a066c41900021a2203fc52306be508c0fc407d8ade508c9a8401191123afc03f8011047a0a92008c8891d7e01fc03e80cd1d8e3a9c1208011046632f407a8954819b01f44448ebf00fe24540ca80cd04663372066c07f11123afc12093c9122a35fc773814d12a901f64448ebf00fe1894066891504824f241f2807d1dce4aec11993cf19ba0b2c0818f1b0ed2061c0d88197098a08dc20393931d1d040e48a807f11123afc39d823319ba4aec5ab87730d9e0cac25381870f3e172411b8e8f119a23e4a8490170c461044ae6822080fb01fc4448ebf04824f241f28691122a18943b985d302663c6c367832b2ac23974119818719ba13140d882370ca63a3c07c84dd11f207e46f6807d020504ce03f88891d7e09049e483e7030d03364448ebf00fe3b1c0c98011019a08cc65e40cd91123afc03f8ec70c4a03d434881331d624aec133808102b21d1430883a9030a3ae42d0814f117e24044668e6d1af225bc4b889eb2666401c0c680cd2b79053e04081b1029e0d6c10f89f9031a4bfc0fc8d791cd906164448ebf0ee639740cc820f11fe1c8a0acc07f11123afc76380f50d2204cc75892bb04ce0564040876f0c4a06140cc8eb90d9216843b4862d13d24bfc3a7890519d1066613387310362222475f807f1d8e1cd485a956117f62c240c3821703f2073c9778e6d041635e49548550830b0ea439892bb03622c7c3128773031a2a8c0e68eb912c2129c0d58e5d25fe083c47f8a1b0e46391430f83e32a9105660408731036207d40fd8e6d119a22fc0a78217031a2a8c0e68eb912c2068c97f93fb1b96148c21c855f0a39053e31280cd2ac2546c75c41338d2206c4312888910b6108430980fb13ee19540a7895f03ea39b46f893fb0a52372c1d495ce80ff2224486891b1d7e01fc44a888b112623b43fc88eb1d3a4aec6bf82411d66337c5e18613047a08cc6228cbf03624c244b593cb0ca901fe0998955121a) (ReplayFast.packedGroup 6 0x6ee0dd949e848f0ebc1d18d9a8453091c0408228839f188ca844133826600041f9823480e30bfc0e74003800601c2102c003040907be00181ee8517000c30c41278006049a081c003020502ae00180aa8247000c091408f8006023a086c003021901f6001807c82fb000c0be40ed800603b2080c00302010a26001935c838f000c0e342818006193a0a7c003029d0036001800c84ff000c1eb41578006055a0adc00302b506de00181b683c7000c0f1427d80060bda0f6c00303d9057e001815e82e7000c0b9427980060c4a0f2c00303c909de00182fc84eb000c52e4271800632da137c0031cd109ae001859884cf000c97c40cd80060332131c0030835097e00183f68497000c125425780061392129c0031d3d09260018ea4848f000c5db424580063aaa121c0031d5d08fe0018eac8477000c61e42358006347a114c0031875088e00184ea842f000c2b6420b80063722103c003197908060018cb883bb000c65d41cf800613a20a6c0030add0456001856a8183000c761409980063ada042c0031d8901ee0018ec080c7000c735403b80061aa401d889904d601ec08a80c90c7e4aec05188a51096304c3bf87050e7a199c3af89f300c602a410b8085139e1a2c66f80991876020400fc2dd003e0bca03dc0030d5200ec44c826b00f608a496d856d182623e43bf84310e0a199c3af80c10b6d01ee01d88990d521dfc38286670e0209ac4528773048208cc03d95510ebe1d7460989f3015255bc10b407b8d5200ec3bf870526aa226495d87c3114a18fc1dd8253185e0ba416f8d9b042a0b4412d807a807700ec000869e8077212c354814d2a9e028c96d95a90466068c01d875f0eba1dfc38081cf040e03020e7c03b0eba1aa496d85b68347000c05d856d03ba068a060c0030a22143c21d856e80771aa43bf870526aa1c04120823310960534aa792db2b52028c98386670cd2227443c89ad039e03043e78627000602ec2b6803b03bb15e41de40c18ee6366c060821528ea077423741cf89fa091c4248626829b05341008849257609040e7414d982634740a6889d10f2366c03a8206829b000c35492db109621149f180a30482032413588ab28b601ac0a681410212002400b868b121215f475442078ee617c4609420182c61aa496d884b27c6304c0e7c84b047a137a02ac6cf00aa4d220ddc00129cd05061c28e50818306ec30480a38446386c001822301820804103823d1892004477281411ce209040518233198608dc1ec8c12828303040c181410022088c77241418006212c111823d18922cac101823501823b9c26988f91202073c2e286a90456578c9da812b028209ac97c806b2281073e42582231da208d411d8241179a035406083d911f2080c3b9820b0cc60acc45385290af2143c7d681cf217508ee1118233198508d6008822318263b92118c53727dd00460018010844b245430e420184020302111c0c10462089404c82228463060c0604225922a0302110c77309b9030600180c10556081a060c003044a3a44110820b047a30e41198cb304822ed406088f111f2398c0fd86f70ed23a5447f821e8183000c1198cb3044a3a44110820b04822ed4060861301f63a740f889e9129a08c474c89011826035431881490c66167c1e28769015254ac74a422180063a7411e8c39046632cc11a8e6303f623cc6bc854712de08840018e9d044a3a4411e8c39046632cc0d887710d52578c74d877f1d2a236438282eb2a5d08d600182251d2208f461c8233196606c411a823b2bc6314c74d423b919a1f2c1128773085e137211ac00318260882118c00304cd08ae41587cb2746175c207887910ea15040d542258006212c110c0111d3106f635981bd12a9087e19592db0e6a1e043218e5c840f000c103421d9826029a105c0031d26082c7698ed90132245476a420b80063a4c100c779030507de0c8906e83bb22ec45a838e8377273c74185e1003e02ea0d2c0e1034906ae12d838c834b0c8c6cd41838006029c00283671825021e90c808723e1050e0d889a6814f000c75f40498a2e3a2a019c1432489000e11f80a70b22000c1218049006603be101821701522332001c0ef042a090c05380030c82191c05e803304220124a0c80b70afd03be0ee81a4814f090c01981f7000607740248203042e23e405388cd10a2210402d80a90b1e4d440c19423116e096c470842f11aa1c6c0d586e5079a06ec0c38b8308160804362871101dd07de00181dd00b6090c001941b0b260124a7383f90c424fe432081dd0476084422c88f927c207dca1d40658c0601920eec24303ba00ca0efc05113b5069602d80028067012405380328283233410193f281c749ec914833f23a500f6241836f068600f202dc0e300b609041054127828215ac00440e3834a212c02d8ebf01c6042e322864100cd038e4aa805b03be038c0d2884b024e0fdc75f890110a210bc08586190ef20c9c2ff823314ba00240f683a106de56b443692fd122207ba085c773021654220d2c05b0022049c0ef805b034a25520f7cd7f0c3a057c7578e99157608cc65d41a591ea23e442588ff1b4e05340d286190009069647a88f91b4e17fc30e87791afe0c9c272823314ba08d404081292b3a121c0d2412783be016c00c89551b3607bc4e786411096214410e88f911ea23fc1e88da7043e)))) (q (q (ReplayFast.packedGroup 6 0x230421e4083805600fc02b90d702fe436c2ef82c7014500ae00f803f00c205c42ad8057003e02ec01582990106058415b408380ae007c06480cd04be020c04080cf01aa0bb41b281a724ea02cc8989261243a000c0f6829b1052525c4c3935b063e13b45728cff08fe45dc0ce9282834f015c00f825f06ca177c51880d9225a263c90c800303da273414d81af24d100ae3e780a300560334176825f06ca033415480c901aa033c0d391f1221647d48f587b90006516c0f68b8523ee47748f789d513ba1f64414933f145e0c7c40284ed09ea23a48f4847f23f1069e12f8365019a0aa402f81a7226249840019281292e263449e962b19fe45da0d3c05f04be0d9406682a9019203545188b2f131a497449e962b19fe45ca015c12f02c21abc89691312216527c2eb802b1bae44420b8c03f00ae007c09880c902e208120bfc01f0f9e0bc4163813d04e105c600f813585e2041625d800481b3032412f8131072a44b2059c0c904be04c41ca913080c3018400f40798bba37ec0b8406185b2036a01fc03f01b209ec02b801f0ab6081201fcffd01b240e4059827b00ae415c00f80c9019a035415482f105b20bb405d905b2062413c45387dd04be0d9401f900d000607b482e9055105211ec142898726b6275c18f84ed020a14fa01fc01f01b209ec06682f120b60b6481887dd00ae415c3dc82ed209e02ec1548ffd0192035481c80b304a2165401f930300c2261c99789d7141e169c09a905d00f2069c824853f25da05fc82f84f72025069e36b805720ae33fc809878720e2417a09ac9d726b6094402b90570b2a20a42ac89e109da10b4824810599fe11fc809878720bd036602b90571ffa00fc7988f2f003e516c418900d034e041c108945f0722417481880d90192033409a82a905e20bec82c9021209e1f047cb846708ca113482f901301ea412206cc01f28b640340d3883104220e4481880611e5e3cc4a2f905d06ca041c3128ffd0162015c82b803f025e07f482c864d020a03644a541fd82ea007a0d3c01f00ae02ec0fe801f00ae02ec0ba81a684233cc479785f0834f0aa402b905b003e02ec453945b201a097c1b2839107260e5c818905520ba069c4c789cd000a0d8c48482330f12192c436420582ea02ea0fec1750199069e1b2839529024032086d5f920b1015e08d8011024a007c06680c9034e015c367810d0f9a17fc00c93a100b6081430e827b27464e0c040820303fa028c09382750b5a00241d981ed1509069e02b8125021a1f3400f945b293e190c31e85a90146046c06482bf0bfe08140218cff01461b3c02195090fa2069c2ce80f10c3a16c4040812880af04343e68211269216e42d9801500ae0eb402d42bf8d2e41640c28697225d0a8e8ee83412141063e8a19195031e460a108c1250f9a0af432181b98a5a16d41e881551201061609c813121b1049615d801e821b276432387cd003e026c0dc8004803f043400f86470f9a026c15f8374803f046c00f405381d20a9200fc01f01761f0c064810d024a00143b9823d0efe0844380873b2706028c97293a30596014c3f092eb07b207ba092c0c92b92043400280b9109600ec11985f30249007e064810d05a20b4c00f82a32476028c166810d05a648fc8d190411442191404693a30f96490c0c29427009e1edc8ad4185821a191404693a30f96490c169923f017a0854472915b030a233a169c6450f86228c04d42d193660432166c6b70009014e06482cb2b92043491e93eb20821a5402980811096187411e802c85970f7434b923c858f1ae400242718b6a2072122c63d032906067978fe10bbe3f9a09ec6b30009043608d80c9021a001436e813d0d5a028c040884b03020826008861c832b54240df8f40827b0324086813d27b61b740ca8d9b1e8220c406183712a120cca0cac0c9021a065409ecfad027a3d320cac7cf019208240ca93a3105a00149d089010b5e0552114c3d907ba03020cac10d0dba228c0ca80050d6e028c9a782a30bbe04f486b420981921f3c9ed88310186480c21880b706660eac11480050076047410493b3083908a63b98004821b4f6c36e90411e5e3cc47fe833d207220c4061833307da18e4a84401f8176043411486451e5e00140468221274618843e7801e821b0f6409780bb0452001482b884b00761adc11985f30146520c8069561021a09c42d080fb048908a61ee8229000a0b1c1658d7f014602040eb42cb825e17cc11e861d04660204a4192bb01450b1e1148005026e0f741ec80bb1eb644b4898877d0bbe028c6bf954f0c16092412185bd047a08cc30e81dd10d608840314229826e0f6409780bb109617cc002803b0d6e08f411980a32ac2520c0408229225a168411d42c586ca229c0ab42a3a0820a8c91f42c3a43a177c90c42c1a062478c09e90a0857f26d400242bda5ce001215dc005136a0ae442581b92b510ae645288a701750ade89885df22590ad615a93bf1d0d0ad648894d285674694235915c83b708548a840658fc61f940ed806485631c2c36789d90c090aae8bb92750db24a0a153d00d22160abc88042a581365612151c5df247500863e686472b0a00849d1429ba0ba49dc2ef9280853340c48f885df23e902ee30480bb01450a2e14580f0851f0d64095428d8bbe028a0f2cd9b1e8201d42f840c983ca1de40648011064d) (q (ReplayFast.packedGroup 6 0x5b432281570fb203340a2852f01360d943e5905f005e0b8413583990736413c82a812b201a112405a90490a7e11dc007402f806a000c00f8057000e00e405d81250c8a026c3e5905f02da0334154852f02ae415c02287c120620c1c029900d1f2e04a401784e080a7000c0a2801f00ae415c0f685f90256013c809845d007f111c8244039824a000c3e1805b013500d609280070006015c00f8035017600fc01c87c3006e033412f82a905f60b941b2809b0c4a01e4029846524e647cc3e0805f1a4e354ca714053806e01e423281c9010e00dc3e085dd033d00fe02b80350176001c0928003003e00fc3e08039019a097c15482fb05ca0d94029805d0bba0af4051405d806e3f947f191f324be44bc8ba805f1a4e02e40278987284e25ec3128641042609b404a808280a7032409c821522e900e602b80bb0f8604940298002806b0494003800300ae007c0b6864502ae0b4c0a2852f01360d943e5803924ea00d401fc21522e500d693c80cd055254944bc897f26ee257451891f105c209ac92e8445006a494201cc0570006001c00f816d0c8a0b4c06682a9024a026c3e5803910521ed40ab852f028a00dc01f818d00ba00ac94187d900c253e44c18a071005018692c84470196138202ec003003e0494322809b2afe1f2c0b680c905a6015c2e980810bbe059c155823d0476089462e403f80060b4c01f80a30bbe08548bb403f80060494322809b0f9608548bd8003003e0b4c092816d042a45dc3ec85950c8a026c3da80cd0552055c1b28037049a00fc87b839b229a28c44c3897b13ae278413688c303fd00fe0018125003e05b410a82d322ee001495d82331116239497e4039a4320b0c91081db005717dca924007a392015c8e190210006007c09280070176471c0b686450fb2033404d82a90f96472c10a89ed2285001e00382d32389001e3e18039000e44040a98269019a0aa417d91b9042a063a003c13900a60322001c003007e001c015805d220204c408d80c880bb049402b801f00c201740ba81050175020e233829d24f247e49cd928480f3497c92e9263273647aa02ec06100ae007c102805d003e01841fd883100ae041c0de800480c301e4030805d1062001c0018125007e015c0158af1003e0324066825f01b204fc098839107260e5c3e0810d22163d6c7ae9125225644cc1838525020e261c31c897b12ca09b489a844d012a064c891407980ba001c0018125007e015c00f811b0192033412f80d90262035417d82e106ca442c597913080c3017441880070006049401f805700562bc400f82a9055e0984066826306ca0e441cb8d93054e47c48fb81070162189409e807923e50176001802b007e007c02e82c9055e0cbc51682a280bb000c01f800700560dbc09880c90682015c90c87c115e2007c0b581751ca1001e001803f00ae00ac578801f28b6001c1b2839b048e0e7c084800900ba058406480cd01aa0aa403083410546486459794970f820cbc4c382fb12f6005c4b2826d03121194226837b01e63952030c2a9019e45f457891c3232a460c2ca882900be1f7ca4b898726b6283c18f817909da13d48d9806113c222b422340618f7a41bc8e5405d8056007ca2d80070006049401f80570176394409f80610191001e00f81250105000e0928057003e001c83c800304d20e6c05d816104bd000e00f800720f2516c854805721ae00ac84787c1007e428402e80bb21b605842ef800321ba222c239405d807e00ac84790a1055e017c00f800720f2516c854805721ae1f040928af100ba43743ef837f050e261c4c6897b127a09b4041839f0112033417d90cb12ca119422690df21024324079c12b0a4d022609781610112177486c408382ba097a02ec7c30b2e091c00187e10f062202003c05721ae00ac84787c1024a00fc578801f01e6001c0978185019a097c154805d0146177c86d87c311920bec85090cb01063e5c86e83970167016c2cb40838f863d347a7846708ca113400c90df2102432429388b72846157c04183c310561f841bb408381ea527a02ec01f024a001c097825f06ca0334154803f00ba015c86b802b211e1f0457885d301061f0c17282fb2142432c04585a30b4a189436b852f0bb243747cb846711aa437a045c9d513ba277c9bb8981127e0a0c13684b50115020e00f8125000e04bc12f8365019a0aa401f805d00ae435c015908f0f822bc486d811104da020c4ea89dd13be4ddc517893f1462022c850839d05c2437486587d9099a2012041c01f007e015c0158af1024a435c8478007025e033412f836521b6020c86f87cb0165044600f803f00ae00ac578812521ae423c003812f019a097c1b290db0106437c3e5898113ba02ce5c281ff0c4a1b5c0aa408385521f04041826d12f24ddc51890a105c21efc86540838552119c86582e1214252044c3898f13ae281c0ff88c50221001e00f80c902ea032401f802b00ae435c0928af1003e02ec86c85dd000e01861fd8104800f1f0c02e80f304c6252415490a10112001c49d949321b900ae02b801f0572015c00f802b010604d405d402b803e0f1412e802b069e26744e9803f00c2428402f824f00ae435c01c85950f9e033412f82a905e20bb41b290db21960da451885df0fba1ee43128987131a263c9d189d7127a281c41281ff011658ac40289e10ed2) (ReplayFast.packedGroup 6 0x29401a40378c3a0324051808103ea07ec32d8e7501aa00d2015c1b119d200ac4b88957126628149508f88805f336448881dc805706c46748971124624cc0e981cd0d921b347b58f9108be066a014ce8d1e46336caa18084804b00440078001000e00b402d81410482004c110802104664aec064827500120e7c01e92fd10da24440ee80fb048500860078007005a00040a0824104bd0006003800f005a0004002803f019a097c17882ef136a212c051934f114e00aa000c00f19fe07e4974800300020102003c0210a820e4c245800107fe18e400292db000d0086007802111ee00a4ade80b7002a009447f8005000208f40d684ab043d0086002800f0ee6240402187cb041e15da007c0210c8a008400780bd016e190403380048043003c0dd85c30c41003e0168053005e003c0b280e9011a041c15280210f9e0142017c005047a00dc029805b005e028c064802d019a0bbc12e90270102212c1044037800a08f40298039006e4b9c26f4037811a041c029802d00a20dd44da803680a3000c0718609014640f419f81b2807302340838773019a01b4177805100721f3caf4823301464d3c04d88f90002068a029c215114e05b4322809b0f961f3c0a2852f119a013e2239169003d0106008828a806b0c44001402b800600d40158343207900d693d90e9068648a2016c03f008200b4425825f0ee600d405180c90d2e19c411e804f0c2e01a4001805302320a2a029c397072a19aa027c035014600fc06486970082212c33f8f0b0226090a016c041006a028c01f80c90d2e1a54425802c808300143388035014600fc064867f0d1608f411980410076198c6258253198a3bb4af58e72808300d4051803f01921a2c34b82491dfa244477f402fa74200ba01fc241000900e656893a10c1100de9d1810726dd00d6002867125cd00be06682ef05e21822015d0e7200643a4304828c804f1de4002401f802203c200bc3490696469a002c0a7003e20f446687cb1826080c19288f9109606fc2178005001e02a40fc8151002e06ac7cd862f2bf9005e002801f040623340538c13001e02a40fc815102c6037c072844f0f9610bc0df8183001620f4192884b04ee23e4a738017004e09e4afe91ab0e061c440cc93a8804f1f2c115862f12ee025c12d818a802f003c01394db09f6096c317811c800b007c46687cb085e060c0538c130406212c13b88f90192035400280ab002e184c015807b005e2904a848d010eee08040f880fb129a27a40a486310c660f142cf876901521ba4144402f814e007c42588cd18261f2c00280ab037e20f4101832511f206ac0a085111c7e051428e81f7005d00ae053884b0306001400b80ab0192029c42582770c26304c06a87670c6627ac509947f020608b44f48101121e07c410340058192007c46687cb085e029c60981bf0306002c41e8203064a23e442580050eea08ac3b1861f005607e4a138145008e00d40008039276a4d44aca83ab007e00dc080403f88d611548cf901f026e43f201cc8b70a3a096c46a807301d900de01b803908a60d148ab916109f624241594039a02244f48a48137121243bc1d59144806f4a340a54035803e029c609884b005607e40a288cd0f9610bc47c82030eea1d8c30f883d064a17c4a0e81ab0322147471f802f80e6092a015c01f014e212c60988cd0f9610bc1018775064a08ac0df8277042a02a400088a70a7217c40358e511376048a00fc21d000a029c00f809304dd007e10e80050a2e0ad200bc27d047d003e6d18415001e036c00f812b000208bc0a6800f108a20f4452889d119a23e419282031b46212c20a801f0a2202740d5829f09361fcc0ac87110b9a57f406e81c7002d007e00788a7119a368c4258241045e000420a854103aa539c0fc823902de09cc00181f911f2080c00594410a361c8c0be8223038e3d2c7e9400f845e00040078da3042e105406d816903cd003e007815b036d006e2ed80a2801f07440d081b6800f080c18e88cd25661f2c71f825a8007000c00f8057000e2b4405d87cf024a191404d40078006015c00f8007001e0e7400d80bb1142055a00dc39d113e0b94131400f803e000c00393c1001e227c3e180b2801f007c00180072782015c05d8d9302da2284a0280c9058a097c1d086450b6a20ac059812b028a14bc3e5887d0cb20014958823d0466028c14c82090102408482d900d20aa417ca408275130e1fe45058afd007d001e00f800300ae003c05d8007017a006c32280b72b4e240200dc01f0006015c05d80bd000200143b986b7070e0604051400f8006001c05e825900ae007c00780cd05520bec172802b20ae408482e904f206201143e082bb04be0e548068f9708ca119c226901320be412402787c52846149c10983e3003500ae00f800f019a0b9417d82a9000e000c02b88a504be0d941ca82d30192085441887c3274618940178139220200ac899402f808249cc8e291f324fa44bc8ba87c1015e3e5a015d12d2736442a007c01f02d2000a003c00300ae007c0038125001e417493b802b02d21f0c3e08037019a097c04d82a905f60b941b286250c8a498c8fb927d00be177404585a28057015c007927720ba0494003800301764a0414d86450592026c10a87cb038200ac942400f824a001c0018057003e00d482b90390f8220a401c80bb20b6))) (q (ReplayFast.packedGroup 6 0x6c011ce8d12223a2a010cf1912223c5a00dc01b01e1007e00692bb0045004e002823d0c3a047c002823d00020904064861d12aa0074009850b003e24440d880051bd23bf49fd897112e6248c4d481430016028c95d93ce803f00042858241019208f430e820311f2240420f83a912aa1dcc6f5853701f208c479192ad12e21ccc0408923171e028c0c692bb03f210bcafe4013803a001411e861d0362000412080c911f2240420f89550ee6390c299801f0a4607a403f8013084a508c0fc80e100423c8c13388db1f5212040e789b725760994011c14301450086000800511f22404a1181f901c210940d882410192107c4aa8773076a26dc132814301464aeca1081ce803f23e4000807d029a0a3c0fc40138002001412080c907be16141e288f9040608f420f83a912021dcc29181e91ea2508c12d81f901d60d8469f88b704ce0a442028fc90606004c3f08fd70cb500760178cda80372fd41ab40158002304a005c6792af900260008954800f0164004938f001e4d3c12a8257000e1404048809d0eaa083418a83e30b95001e002800380361dcc004938f00b21f549bf82ed1ac64d3c39b805504aa000c003935f07d6002c1e883b9002a0fa2003c773271e4d3c39b80090002003c12b80550bd2001c12080c9003608cc00180590faa358caa789b508ea4dfc17682db055212bc2e98255094e1f5c9b58f390922070c1dc801f110606341398365003a0b04008828504ea263c938926d140e4b1200ec0110c3a09d401985850182018c0ee873319c1006e3b980090002003c12b938f269e1cdc3ea805504aa129c2288f38802b03140f9400980120df400240098012003c9c787d504aa000c00084a7002a24044f983611b121d4c9c79553269e172439b805500b209549bf8309052a1fbc14b80d7044e483200ac7d5271e095400084a700b20024001827326fe0c2414b836107710036090815e801703440bb80c8801300041ae4007891a575a001d5870bea355c96d80048003001401f80030012002c418833300361dcc0638015003a14c400080070efe08f4052953f136a1ab435182930bde480c2da87cb00ea4b34480800d05ce0284037823302290036005883100120ccc00e8015000600fc11e80a5000e00044da801b0efe1ab4901953f0a6200340a393d90022005a00dc73b0e7a0b3a005c0070002002c6cd40179c86187425c84c101810036000800700061f0c27f80751e82366c418800d11464e8c31c9509001a228c0018601000e000427f803f0bfa17fc167400d800e000400184ff1b3620c403a87c3007e00344258005047a0a4c01d82cf148206542fe4013901e0192006c0070002000c27f8d9b10621f0c9d18f41007e010c0f080090bfa061c2fd82ce8013001c00080ee800f000c01f80c90002001c12c809f017a539c31088311096214432286470c8202dc101800909fe003417a8013084654243f387e11a223eb47c58f531ee20f047e0836d008a1f0427d8fa7042a03f47cb82ad1eae07ac03840138c8a1ddc3b98775290e3ebc7dd94851eaa053c7e1851b0c9a03c40878e22801b000c00484ff007e001c05e86210406027c05b817b0c82191442594e704b2011c064800107b209fc17f83d300261dcca42800d29b5004e001803f04fe0bfc06483dd07b20004a848d111eae08a42ff81728013000c01f8007017a1884101809f016e05ec3208d010c8e1914428884b1062539c12c80470192000400483d907ba09fc00984232a1201340ec82b11a2212a4047824303ba03ec7b140138e221dd44ed8605011e536a004c003007e001c05e86210406027c32080b71a02191c322800105ea086400481bf2a121c44a6d86050035002615880090145001e00180070096016a007c23d000900263ad87590011002e025800280133ed47dc85db0431001e0018047007e509c05f8007037e00047cd82a12a11001e01f82150006011ca1381450002001c7cd82a1252623d447f804e800f000c023803f284e005c002823d136a0b3a001c009000601040028007001223e448087cb001d001e00080131b3620c4004800b27461f2c84580030f8639f448088e511f20044003400b8002004c6cd8023000a21444188293014617f406180210012000c01f80c9002208f430e81ef01020f6400540238002004c011863900ea0652011c001002607946cd803f0192039c06180ef0bf90086000801310a207946cd8f4100ea086c30b80050d3a06a432483d1048a167200bc7cf0135004e0ef83b7002600144ed80590b5e1f3c00481b8802700040ef8005000612cc004803f019235fc05180810022075a007c10b0135002e1858ff88013003c422884b0006002c28c851b000a26d40098009038a4b6a004c0012b52002407781e2802700ec4da8773007e0514ab08215079223544668447071d003e00180050016146c28c8845094a4e844d9884b00021dcc4da85d5008603bc0f180fe8013002400b812d217d002686b91c3068e48ea000c0010009001e02480c08003001c016800f0002050402d85b500263944119823d00420d9412080c904420ffc008861d004a028c97286c101021cc4011864b024e09d41358009073e0e8401e81090cde16f42e780290ede241c01781b101ee00dc674897112ea248c01885e303a600ac3dc88ed027500c6064803101a6) (q (ReplayFast.packedGroup 3 0x6340cb80a300ee026461289cb2a5622fc00388ef0fea0a0200bc0850c3a06c400092ff136235e49fd8063041623e4285852303d2390c212852911ba005c2404013803a258497f80131c8606d44d88003000203c42ff838b26524cec1058063010a148c46e854d1371004e00985ff0c39004e001801d0026018c13a94cc802706c400080850a164fec10540038026008c00e8005047a187405689711246006c00980190ef20c9c0978773000203c44aa800d289608dc0a18021078a0f7c05186cf06564b6c39a84a727ce34fc95d843f1e72203c0e1845107c64dac1dc8883031a06940e58003022d006e0098e43022a) (ReplayFast.packedGroup 2 0x2a004400282330002009c1934001801e0074001861d000a02140d880130002082c9fd897313520024124800b003e090a000c003002600741b280010c3a06c40609413026608d404288d90e66005c0028a4d01e20034214814303a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40528 : (runProg 6 (evenMask 217) (s40528,get4 s40528 0) p40528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6349 := (m.poolC false [18, 20] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h90 h94 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2650,Z6724,(R u1 Z3 1)⟩,⟨(R u109 (R u78 Z653 78) 109),Z3715,(R Z7569 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1236,Z4947,Z1236,Z1236⟩,⟨Z1882,(R (R Z5605 u90 90) u124 124),Z1882,Z1882⟩⟩,⟨⟨Z159,Z2836,(R Z6908 u94 94),Z159⟩,⟨Z941,(R Z4047 u127 127),(R Z7788 u94 94),Z941⟩,⟨Z1383,(R Z5222 u90 90),Z1383,Z1383⟩,⟨Z2057,(R Z5740 u124 124),Z2057,Z2057⟩⟩,⟨⟨Z318,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R Z7073 u94 94),Z318⟩,⟨Z1036,Z4540,Z1036,Z1036⟩,⟨Z1506,(R Z5342 u90 90),Z1506,Z1506⟩,⟨(R u107 Z2226 107),(R (R Z5836 u124 124) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z434 65),Z3495,Z7401,(R u65 Z434 65)⟩,⟨Z1162,(R Z4798 u127 127),Z1162,Z1162⟩,⟨Z1636,Z5476,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z6326,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2679 u124 124),(R Z6784 u94 94),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),Z3767,(R Z7603 u94 94),(R Z749 u16 16)⟩,⟨Z1252,(R Z4985 u90 90),Z1252,Z1252⟩,⟨(R u109 Z1936 109),(R (R Z5631 u90 90) u127 127),(R u109 Z1936 109),(R u109 Z1936 109)⟩⟩,⟨⟨Z187,Z2876,(R Z6950 u94 94),Z187⟩,⟨Z984,Z4224,Z984,Z984⟩,⟨Z1404,Z5248,Z1404,Z1404⟩,⟨Z2079,Z5762,Z2079,Z2079⟩⟩,⟨⟨Z346,Z3317,Z7118,Z346⟩,⟨Z1070,(R Z4580 u124 124),Z1070,Z1070⟩,⟨(R (R Z1542 u14 14) u62 62),(R Z5379 u124 124),(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨(R u43 Z2243 43),(R (R Z5867 u124 124) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z489,Z3545,Z7424,Z489⟩,⟨Z1183,(R Z4829 u90 90),Z1183,Z1183⟩,⟨Z1742,(R Z5503 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u118 Z2768 118) 126),(R Z6820 u94 94),(R u1 Z43 1)⟩,⟨(R u80 (R u78 Z818 78) 80),Z3842,(R Z7657 u94 94),(R u80 (R u78 Z818 78) 80)⟩,⟨(R Z1301 u90 90),Z5017,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u118 Z1979 118),(R Z5662 u127 127),(R u118 Z1979 118),(R u118 Z1979 118)⟩⟩,⟨⟨(R u65 Z231 65),Z2949,Z6976,(R u65 Z231 65)⟩,⟨Z1001,(R Z4359 u124 124),Z1001,Z1001⟩,⟨Z1423,(R Z5282 u124 124),Z1423,Z1423⟩,⟨Z2098,(R Z5782 u127 127),Z2098,Z2098⟩⟩,⟨⟨Z369,Z3363,Z7192,Z369⟩,⟨Z1101,(R Z4684 u124 124),Z1101,Z1101⟩,⟨Z1585,(R Z5414 u127 127),Z1585,Z1585⟩,⟨(R Z2294 u124 124),Z6044,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3598,(R Z7453 u94 94),(R u107 Z557 107)⟩,⟨Z1199,(R Z4865 u124 124),Z1199,Z1199⟩,⟨(R u43 Z1792 43),(R Z5539 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),Z6482,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2801,Z6856,(R u1 Z100 1)⟩,⟨Z896,Z3885,(R Z7736 u94 94),Z896⟩,⟨Z1319,(R Z5048 u124 124),Z1319,Z1319⟩,⟨Z2035,(R (R Z5706 u124 124) u127 127),Z2035,Z2035⟩⟩,⟨⟨(R u78 Z281 78),(R u107 Z3045 107),Z7010,(R u78 Z281 78)⟩,⟨Z1020,(R (R Z4457 u90 90) u124 124),Z1020,Z1020⟩,⟨Z1456,Z5316,Z1456,Z1456⟩,⟨Z2179,(R Z5810 u127 127),Z2179,Z2179⟩⟩,⟨⟨Z389,Z3432,Z7235,Z389⟩,⟨(R u118 Z1140 118),Z4746,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1610,Z5450,Z1610,Z1610⟩,⟨(R u109 Z2327 109),Z6140,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u80 Z602 80),Z3649,Z7502,(R u80 Z602 80)⟩,⟨Z1219,Z4889,Z1219,Z1219⟩,⟨Z1856,(R Z5574 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6574 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2654,Z6736,(R u1 Z9 1)⟩,⟨(R u109 Z660 109),Z3733,Z7573,(R u109 Z660 109)⟩,⟨Z1240,Z4959,Z1240,Z1240⟩,⟨Z1886,(R Z5610 u90 90),Z1886,Z1886⟩⟩,⟨⟨Z164,Z2840,Z6934,Z164⟩,⟨Z960,Z4084,Z7798,Z960⟩,⟨Z1388,Z5230,Z1388,Z1388⟩,⟨Z2061,(R Z5746 u127 127),Z2061,Z2061⟩⟩,⟨⟨Z329,(R u64 Z3220 64),Z7085,Z329⟩,⟨Z1040,(R Z4552 u127 127),Z1040,Z1040⟩,⟨(R Z1513 u94 94),(R (R Z5351 u90 90) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2230 107),(R Z5846 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z449 65),Z3501,Z7405,(R u65 Z449 65)⟩,⟨Z1166,Z4809,Z1166,Z1166⟩,⟨(R Z1646 u16 16),(R Z5485 u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2495 49),Z6349,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u49 Z2694 49),Z6788,(R u65 Z30 65)⟩,⟨(R u80 Z758 80),Z3793,Z7618,(R u80 Z758 80)⟩,⟨Z1266,(R (R Z4990 u90 90) u127 127),Z1266,Z1266⟩,⟨Z1956,(R Z5638 u90 90),Z1956,Z1956⟩⟩,⟨⟨Z191,Z2885,(R Z6962 u94 94),Z191⟩,⟨Z989,(R Z4244 u124 124),Z989,Z989⟩,⟨Z1410,Z5258,Z1410,Z1410⟩,⟨Z2083,(R Z5767 u127 127),Z2083,Z2083⟩⟩,⟨⟨Z350,Z3322,Z7135,Z350⟩,⟨Z1082,(R Z4612 u124 124),Z1082,Z1082⟩,⟨Z1572,Z5385,Z1572,Z1572⟩,⟨(R u43 Z2247 43),Z5976,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z500,Z3555,Z7428,Z500⟩,⟨Z1187,(R (R Z4837 u90 90) u127 127),Z1187,Z1187⟩,⟨Z1768,(R Z5510 u90 90),Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z6454,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u118 Z2773 118),(R Z6830 u94 94),(R u65 Z63 65)⟩,⟨(R u80 Z823 80),Z3848,(R Z7688 u94 94),(R u80 Z823 80)⟩,⟨Z1306,(R Z5028 u127 127),Z1306,Z1306⟩,⟨(R Z1991 u110 110),(R Z5677 u124 124),(R Z1991 u110 110),(R Z1991 u110 110)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2968 u62 62),(R Z6983 u94 94),(R u65 Z239 65)⟩,⟨Z1005,(R Z4372 u90 90),Z1005,Z1005⟩,⟨Z1427,(R Z5291 u127 127),Z1427,Z1427⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5789,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3382,Z7199,(R Z377 u16 16)⟩,⟨Z1109,(R Z4700 u124 124),Z1109,Z1109⟩,⟨Z1589,Z5421,Z1589,Z1589⟩,⟨(R u45 Z2306 45),Z6062,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z579,Z3609,(R Z7458 u94 94),Z579⟩,⟨Z1203,Z4872,Z1203,Z1203⟩,⟨(R u107 Z1818 107),Z5547,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z6534 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2810,Z6863,(R u65 Z118 65)⟩,⟨Z905,Z4008,(R Z7769 u94 94),Z905⟩,⟨Z1323,(R (R Z5055 u124 124) u127 127),Z1323,Z1323⟩,⟨Z2044,Z5712,Z2044,Z2044⟩⟩,⟨⟨(R u78 Z288 78),Z3067,Z7022,(R u78 Z288 78)⟩,⟨Z1024,(R (R Z4466 u90 90) u127 127),Z1024,Z1024⟩,⟨(R Z1464 u124 124),(R Z5326 u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2203 u110 110),Z5818,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R u80 Z393 80),Z3437,Z7246,(R u80 Z393 80)⟩,⟨Z1150,Z4770,Z1150,Z1150⟩,⟨(R Z1620 u127 127),Z5459,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 Z2334 45),Z6174,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z607,Z3671,(R Z7513 u94 94),Z607⟩,⟨Z1223,(R Z4895 u124 124),Z1223,Z1223⟩,⟨Z1864,(R Z5581 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R Z6584 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2666,Z6749,(R u1 Z18 1)⟩,⟨(R u80 (R u78 Z699 78) 80),Z3758,Z7580,(R u80 (R u78 Z699 78) 80)⟩,⟨Z1244,(R Z4963 u124 124),Z1244,Z1244⟩,⟨Z1890,(R (R Z5614 u90 90) u124 124),Z1890,Z1890⟩⟩,⟨⟨Z175,(R u64 Z2849 64),Z6938,Z175⟩,⟨Z969,(R Z4112 u124 124),Z969,Z969⟩,⟨Z1392,(R Z5236 u90 90),Z1392,Z1392⟩,⟨Z2065,Z5753,Z2065,Z2065⟩⟩,⟨⟨Z334,(R u64 Z3271 64),(R Z7098 u94 94),Z334⟩,⟨Z1056,Z4562,Z1056,Z1056⟩,⟨(R Z1517 u94 94),(R Z5362 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2235 107),Z5853,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z463,Z3512,Z7412,Z463⟩,⟨Z1175,Z4814,Z1175,Z1175⟩,⟨(R u80 Z1668 80),(R Z5491 u124 124),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2500 49),(R Z6365 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩⟩,⟨⟨⟨Z35,(R u118 (R u113 Z2714 113) 118),(R Z6797 u94 94),Z35⟩,⟨(R u80 (R u78 Z806 78) 80),Z3800,Z7637,(R u80 (R u78 Z806 78) 80)⟩,⟨Z1276,(R Z5001 u127 127),Z1276,Z1276⟩,⟨(R Z1966 u54 54),(R (R Z5644 u90 90) u124 124),(R Z1966 u54 54),(R Z1966 u54 54)⟩⟩,⟨⟨(R u1 Z195 1),(R u49 Z2902 49),Z6966,(R u1 Z195 1)⟩,⟨Z993,Z4276,Z993,Z993⟩,⟨Z1414,(R Z5267 u127 127),Z1414,Z1414⟩,⟨Z2089,(R Z5771 u124 124),Z2089,Z2089⟩⟩,⟨⟨Z354,Z3326,(R Z7140 u94 94),Z354⟩,⟨Z1091,Z4636,Z1091,Z1091⟩,⟨Z1576,(R Z5394 u124 124),Z1576,Z1576⟩,⟨(R u43 Z2251 43),(R Z5996 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u43 Z519 43),Z3572,Z7434,(R u43 Z519 43)⟩,⟨Z1191,(R Z4856 u124 124),Z1191,Z1191⟩,⟨Z1777,(R Z5517 u90 90),Z1777,Z1777⟩,⟨(R u113 Z2520 113),Z6462,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 (R u118 Z2777 118) 126),Z6840,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3860,(R Z7698 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1311,(R Z5033 u124 124),Z1311,Z1311⟩,⟨Z2017,Z5693,Z2017,Z2017⟩⟩,⟨⟨Z251,(R u126 Z2978 126),Z6998,Z251⟩,⟨Z1009,(R Z4412 u124 124),Z1009,Z1009⟩,⟨Z1431,(R Z5302 u127 127),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5795 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u80 Z381 80),Z3394,(R Z7218 u94 94),(R u80 Z381 80)⟩,⟨Z1124,(R Z4712 u124 124),Z1124,Z1124⟩,⟨Z1594,(R Z5431 u90 90),Z1594,Z1594⟩,⟨(R u109 Z2319 109),Z6112,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z589,Z3618,Z7468,Z589⟩,⟨Z1211,Z4878,Z1211,Z1211⟩,⟨(R u107 Z1830 107),Z5554,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z6541,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2816,Z6872,(R u65 Z128 65)⟩,⟨Z921,Z4012,(R Z7774 u94 94),Z921⟩,⟨Z1327,Z5201,Z1327,Z1327⟩,⟨Z2049,(R Z5724 u127 127),Z2049,Z2049⟩⟩,⟨⟨Z296,Z3105,Z7039,Z296⟩,⟨Z1028,(R Z4504 u124 124),Z1028,Z1028⟩,⟨Z1468,Z5331,Z1468,Z1468⟩,⟨(R u43 Z2212 43),Z5823,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u80 Z397 80),Z3463,(R Z7257 u94 94),(R u80 Z397 80)⟩,⟨Z1154,(R Z4781 u124 124),Z1154,Z1154⟩,⟨(R Z1624 u127 127),Z5464,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6302,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z611,Z3680,(R Z7532 u94 94),Z611⟩,⟨Z1227,(R (R Z4902 u124 124) u127 127),Z1227,Z1227⟩,⟨Z1873,(R Z5588 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6620,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2675 u124 124),Z6779,(R u65 Z22 65)⟩,⟨Z724,Z3762,(R Z7598 u94 94),Z724⟩,⟨Z1248,(R Z4980 u90 90),Z1248,Z1248⟩,⟨(R u109 Z1924 109),(R (R Z5622 u90 90) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩,⟨⟨Z183,(R u118 Z2867 118),Z6943,Z183⟩,⟨Z979,Z4210,Z979,Z979⟩,⟨Z1398,(R Z5242 u90 90),Z1398,Z1398⟩,⟨Z2069,Z5757,Z2069,Z2069⟩⟩,⟨⟨Z341,(R u64 Z3281 64),Z7108,Z341⟩,⟨Z1064,Z4572,Z1064,Z1064⟩,⟨Z1524,Z5374,Z1524,Z1524⟩,⟨(R u107 Z2239 107),(R Z5859 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z480 u14 14),Z3522,Z7417,(R Z480 u14 14)⟩,⟨Z1179,(R Z4823 u124 124),Z1179,Z1179⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5498 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2725 113),(R Z6809 u94 94),(R u1 Z39 1)⟩,⟨(R u80 (R u78 Z814 78) 80),Z3822,(R Z7652 u94 94),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1292,Z5012,Z1292,Z1292⟩,⟨(R u118 Z1972 118),(R (R (R Z5651 u90 90) u124 124) u127 127),(R u118 Z1972 118),(R u118 Z1972 118)⟩⟩,⟨⟨(R u65 Z221 65),(R u113 Z2934 113),Z6972,(R u65 Z221 65)⟩,⟨Z997,Z4332,Z997,Z997⟩,⟨Z1419,Z5272,Z1419,Z1419⟩,⟨Z2093,(R Z5776 u124 124),Z2093,Z2093⟩⟩,⟨⟨Z360,Z3339,Z7160,Z360⟩,⟨Z1096,Z4656,Z1096,Z1096⟩,⟨Z1581,Z5408,Z1581,Z1581⟩,⟨(R u107 Z2272 107),Z6008,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u107 Z548 107),Z3581,(R Z7444 u94 94),(R u107 Z548 107)⟩,⟨Z1195,Z4861,Z1195,Z1195⟩,⟨Z1781,(R Z5529 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6470,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2787,(R Z6850 u94 94),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3868,(R Z7703 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1315,Z5042,Z1315,Z1315⟩,⟨Z2025,(R Z5699 u124 124),Z2025,Z2025⟩⟩,⟨⟨(R Z269 u14 14),(R u43 Z3005 43),(R Z7003 u94 94),(R Z269 u14 14)⟩,⟨Z1016,(R Z4450 u90 90),Z1016,Z1016⟩,⟨Z1435,(R Z5307 u124 124),Z1435,Z1435⟩,⟨Z2175,(R Z5801 u127 127),Z2175,Z2175⟩⟩,⟨⟨Z385,Z3413,Z7228,Z385⟩,⟨(R u118 Z1131 118),(R (R Z4728 u124 124) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1603,(R Z5439 u90 90),Z1603,Z1603⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z593,Z3635,Z7481,Z593⟩,⟨Z1215,Z4884,Z1215,Z1215⟩,⟨Z1847,(R Z5563 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨Z146,Z2823,(R Z6892 u94 94),Z146⟩,⟨Z932,Z4036,(R Z7780 u94 94),Z932⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨Z2053,(R Z5735 u124 124),Z2053,Z2053⟩⟩,⟨⟨Z308,(R u126 (R u109 Z3141 109) 126),Z7069,Z308⟩,⟨Z1032,Z4522,Z1032,Z1032⟩,⟨Z1490,Z5336,Z1490,Z1490⟩,⟨(R u43 Z2222 43),(R Z5829 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z406,Z3488,(R Z7262 u94 94),Z406⟩,⟨Z1158,Z4791,Z1158,Z1158⟩,⟨(R u64 Z1629 64),Z5468,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2435,(R Z6314 u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u45 Z633 45),Z3707,(R Z7537 u94 94),(R u45 Z633 45)⟩,⟨Z1232,(R Z4936 u127 127),Z1232,Z1232⟩,⟨Z1878,(R (R Z5595 u90 90) u124 124),Z1878,Z1878⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2651,Z6725,(R u1 Z4 1)⟩,⟨(R u109 (R u78 Z654 78) 109),Z3716,Z7570,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1237,(R Z4949 u124 124),Z1237,Z1237⟩,⟨Z1883,(R (R Z5607 u90 90) u127 127),Z1883,Z1883⟩⟩,⟨⟨Z160,(R Z2837 u127 127),Z6909,Z160⟩,⟨Z957,(R Z4048 u127 127),(R Z7789 u94 94),Z957⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨Z2058,(R Z5742 u127 127),Z2058,Z2058⟩⟩,⟨⟨Z320,(R u64 Z3213 64),Z7074,Z320⟩,⟨Z1037,(R Z4542 u124 124),Z1037,Z1037⟩,⟨Z1507,(R Z5344 u90 90),Z1507,Z1507⟩,⟨(R u107 Z2227 107),(R Z5840 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z440 65),Z3496,(R Z7402 u94 94),(R u65 Z440 65)⟩,⟨Z1163,(R Z4800 u90 90),Z1163,Z1163⟩,⟨(R u64 Z1638 64),(R Z5478 u124 124),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2491 49),Z6328,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2680 u124 124),Z6785,(R u65 Z27 65)⟩,⟨Z750,Z3769,Z7606,Z750⟩,⟨Z1253,(R Z4986 u90 90),Z1253,Z1253⟩,⟨Z1939,(R Z5633 u90 90),Z1939,Z1939⟩⟩,⟨⟨Z188,(R u118 Z2878 118),Z6959,Z188⟩,⟨Z985,Z4236,Z985,Z985⟩,⟨Z1407,Z5253,Z1407,Z1407⟩,⟨Z2080,Z5763,Z2080,Z2080⟩⟩,⟨⟨Z347,Z3318,(R Z7119 u94 94),Z347⟩,⟨Z1071,(R Z4586 u127 127),Z1071,Z1071⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5381 u127 127),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u43 Z2244 43),(R (R Z5870 u124 124) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u78 Z492 78),Z3546,(R Z7425 u94 94),(R u78 Z492 78)⟩,⟨Z1184,(R Z4830 u90 90),Z1184,Z1184⟩,⟨Z1754,(R Z5505 u127 127),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R u118 Z2769 118) 126),Z6821,(R u1 Z44 1)⟩,⟨(R u80 (R u78 Z819 78) 80),Z3843,(R Z7658 u94 94),(R u80 (R u78 Z819 78) 80)⟩,⟨(R Z1302 u90 90),(R Z5018 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u118 Z1981 118),Z5668,(R u118 Z1981 118),(R u118 Z1981 118)⟩⟩,⟨⟨(R u65 Z232 65),Z2956,Z6977,(R u65 Z232 65)⟩,⟨Z1002,(R Z4360 u124 124),Z1002,Z1002⟩,⟨Z1424,(R Z5284 u127 127),Z1424,Z1424⟩,⟨Z2099,(R Z5783 u124 124),Z2099,Z2099⟩⟩,⟨⟨Z372,Z3372,(R Z7193 u94 94),Z372⟩,⟨Z1103,Z4694,Z1103,Z1103⟩,⟨Z1586,(R (R Z5416 u124 124) u127 127),Z1586,Z1586⟩,⟨(R u45 Z2297 45),Z6052,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u107 Z558 107),Z3601,(R Z7454 u94 94),(R u107 Z558 107)⟩,⟨Z1200,(R Z4867 u127 127),Z1200,Z1200⟩,⟨(R u43 Z1793 43),(R Z5541 u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6484,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2804,Z6857,(R u65 Z115 65)⟩,⟨Z898,Z3886,(R Z7738 u94 94),Z898⟩,⟨Z1320,(R Z5050 u127 127),Z1320,Z1320⟩,⟨Z2038,Z5708,Z2038,Z2038⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z3047 u124 124) u127 127),Z7011,(R u78 Z282 78)⟩,⟨Z1021,(R (R Z4458 u90 90) u124 124),Z1021,Z1021⟩,⟨(R (R Z1461 u90 90) u124 124),Z5317,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2197,(R Z5811 u124 124),Z2197,Z2197⟩⟩,⟨⟨(R u80 Z390 80),Z3433,Z7238,(R u80 Z390 80)⟩,⟨(R Z1142 u94 94),Z4747,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1612,(R Z5451 u124 124),Z1612,Z1612⟩,⟨(R (R u109 Z2328 109) u110 110),Z6146,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u80 Z603 80),Z3654,(R Z7503 u94 94),(R u80 Z603 80)⟩,⟨Z1220,(R Z4891 u124 124),Z1220,Z1220⟩,⟨Z1859,Z5577,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z6578 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2660,Z6738,(R u1 Z12 1)⟩,⟨(R u109 Z663 109),Z3735,Z7575,(R u109 Z663 109)⟩,⟨Z1241,Z4960,Z1241,Z1241⟩,⟨Z1887,(R Z5611 u90 90),Z1887,Z1887⟩⟩,⟨⟨Z165,(R u64 Z2845 64),Z6935,Z165⟩,⟨Z962,Z4104,Z7803,Z962⟩,⟨Z1389,(R Z5232 u124 124),Z1389,Z1389⟩,⟨Z2062,(R Z5747 u124 124),Z2062,Z2062⟩⟩,⟨⟨Z330,Z3237,(R Z7086 u94 94),Z330⟩,⟨Z1041,Z4554,Z1041,Z1041⟩,⟨(R Z1514 u94 94),Z5353,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5847 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z455,Z3503,Z7406,Z455⟩,⟨Z1167,(R Z4810 u124 124),Z1167,Z1167⟩,⟨Z1656,(R Z5487 u127 127),Z1656,Z1656⟩,⟨(R u49 Z2496 49),Z6354,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u118 (R u113 Z2708 113) 118),Z6790,(R u65 Z31 65)⟩,⟨Z776,Z3794,Z7633,Z776⟩,⟨Z1267,Z4992,Z1267,Z1267⟩,⟨Z1961,(R (R Z5640 u90 90) u124 124),Z1961,Z1961⟩⟩,⟨⟨Z192,(R Z2891 u128 128),Z6963,Z192⟩,⟨Z990,(R Z4250 u127 127),Z990,Z990⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨Z2085,Z5768,Z2085,Z2085⟩⟩,⟨⟨Z351,Z3323,(R Z7137 u94 94),Z351⟩,⟨Z1083,(R Z4618 u127 127),Z1083,Z1083⟩,⟨Z1573,(R Z5387 u124 124),Z1573,Z1573⟩,⟨(R u43 Z2248 43),Z5984,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u78 Z503 78),Z3557,Z7429,(R u78 Z503 78)⟩,⟨Z1188,(R Z4846 u124 124),Z1188,Z1188⟩,⟨Z1771,(R Z5511 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2517 113),Z6456,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u118 Z2774 118) 126),Z6833,(R u65 Z64 65)⟩,⟨(R u80 Z828 80),Z3854,Z7691,(R u80 Z828 80)⟩,⟨Z1308,Z5029,Z1308,Z1308⟩,⟨Z1996,(R Z5679 u127 127),Z1996,Z1996⟩⟩,⟨⟨Z244,Z2970,(R Z6992 u94 94),Z244⟩,⟨Z1006,Z4382,Z1006,Z1006⟩,⟨Z1428,(R Z5295 u124 124),Z1428,Z1428⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5791,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3384,Z7200,(R Z378 u16 16)⟩,⟨Z1112,(R Z4706 u127 127),Z1112,Z1112⟩,⟨Z1590,Z5426,Z1590,Z1590⟩,⟨(R u45 Z2308 45),Z6064,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z586 u16 16),Z3610,(R Z7459 u94 94),(R Z586 u16 16)⟩,⟨Z1204,(R Z4873 u124 124),Z1204,Z1204⟩,⟨(R u107 Z1819 107),(R Z5548 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6536 u94 94),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2811,Z6864,(R u65 Z125 65)⟩,⟨Z906,Z4009,(R Z7770 u94 94),Z906⟩,⟨Z1324,Z5194,Z1324,Z1324⟩,⟨Z2046,Z5713,Z2046,Z2046⟩⟩,⟨⟨(R u78 Z290 78),(R u64 Z3069 64),Z7024,(R u78 Z290 78)⟩,⟨Z1025,(R (R Z4468 u90 90) u127 127),Z1025,Z1025⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5327 u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2204 u110 110),Z5819,(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u80 Z394 80),Z3439,(R Z7248 u94 94),(R u80 Z394 80)⟩,⟨Z1151,(R Z4771 u90 90),Z1151,Z1151⟩,⟨(R Z1621 u127 127),Z5460,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6293,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u80 Z608 80),Z3672,(R Z7522 u94 94),(R u80 Z608 80)⟩,⟨Z1224,(R Z4897 u127 127),Z1224,Z1224⟩,⟨Z1866,(R Z5583 u127 127),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z6590 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2667,(R Z6755 u94 94),(R u65 Z19 65)⟩,⟨(R u78 Z702 78),Z3759,(R Z7588 u94 94),(R u78 Z702 78)⟩,⟨Z1245,(R Z4965 u127 127),Z1245,Z1245⟩,⟨(R u45 Z1892 45),(R (R Z5616 u90 90) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z177,(R u64 Z2857 64),Z6939,Z177⟩,⟨Z970,(R Z4118 u127 127),Z970,Z970⟩,⟨Z1393,(R Z5237 u90 90),Z1393,Z1393⟩,⟨Z2066,Z5754,Z2066,Z2066⟩⟩,⟨⟨Z335,(R u64 Z3272 64),Z7099,Z335⟩,⟨Z1057,Z4564,Z1057,Z1057⟩,⟨Z1518,(R Z5370 u124 124),Z1518,Z1518⟩,⟨(R u107 Z2236 107),(R Z5854 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z473,Z3517,Z7413,Z473⟩,⟨Z1176,Z4818,Z1176,Z1176⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5493 u127 127),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6366 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2718 113),Z6800,(R u1 Z36 1)⟩,⟨(R u80 (R u78 Z807 78) 80),Z3818,Z7640,(R u80 (R u78 Z807 78) 80)⟩,⟨Z1278,Z5007,Z1278,Z1278⟩,⟨(R Z1967 u54 54),(R (R Z5646 u90 90) u127 127),(R Z1967 u54 54),(R Z1967 u54 54)⟩⟩,⟨⟨(R u1 Z200 1),(R u113 Z2921 113),Z6968,(R u1 Z200 1)⟩,⟨Z994,(R Z4304 u124 124),Z994,Z994⟩,⟨Z1415,Z5268,Z1415,Z1415⟩,⟨Z2090,(R Z5773 u127 127),Z2090,Z2090⟩⟩,⟨⟨Z356,Z3327,(R Z7142 u94 94),Z356⟩,⟨Z1093,(R Z4640 u124 124),Z1093,Z1093⟩,⟨Z1578,(R Z5396 u127 127),Z1578,Z1578⟩,⟨(R u43 Z2252 43),Z6005,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u43 Z522 43),Z3574,(R Z7435 u94 94),(R u43 Z522 43)⟩,⟨Z1192,(R Z4858 u127 127),Z1192,Z1192⟩,⟨Z1778,(R (R Z5518 u90 90) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6464,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 (R u118 Z2778 118) 126),Z6842,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3861,(R Z7699 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1312,(R Z5035 u127 127),Z1312,Z1312⟩,⟨Z2018,(R Z5695 u124 124),Z2018,Z2018⟩⟩,⟨⟨Z259,(R u126 Z2989 126),Z6999,Z259⟩,⟨Z1010,(R Z4426 u90 90),Z1010,Z1010⟩,⟨Z1432,Z5303,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5797,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z382,Z3395,Z7219,Z382⟩,⟨(R u118 Z1125 118),(R Z4718 u127 127),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1599,(R Z5432 u90 90),Z1599,Z1599⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z590 u16 16),Z3620,Z7474,(R Z590 u16 16)⟩,⟨Z1212,Z4879,Z1212,Z1212⟩,⟨Z1837,(R Z5556 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2817,Z6886,(R u65 Z130 65)⟩,⟨Z922,Z4020,(R Z7776 u94 94),Z922⟩,⟨Z1330,(R Z5205 u124 124),Z1330,Z1330⟩,⟨Z2050,Z5725,Z2050,Z2050⟩⟩,⟨⟨Z300,(R u45 Z3121 45),Z7040,Z300⟩,⟨Z1029,Z4514,Z1029,Z1029⟩,⟨Z1471,Z5332,Z1471,Z1471⟩,⟨(R u43 Z2213 43),(R Z5825 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z398,Z3464,(R Z7258 u94 94),Z398⟩,⟨Z1155,(R Z4783 u127 127),Z1155,Z1155⟩,⟨Z1625,Z5465,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6304,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z615,Z3683,(R Z7533 u94 94),Z615⟩,⟨Z1228,(R Z4924 u90 90),Z1228,Z1228⟩,⟨Z1875,(R Z5591 u90 90),Z1875,Z1875⟩,⟨Z2626,Z6713,Z2626,Z2626⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2676 u124 124),Z6780,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z3763,(R Z7599 u94 94),(R Z746 u16 16)⟩,⟨Z1249,(R Z4981 u90 90),Z1249,Z1249⟩,⟨(R u109 Z1925 109),(R (R Z5624 u90 90) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩,⟨⟨Z184,(R u118 Z2869 118),Z6944,Z184⟩,⟨Z980,Z4212,Z980,Z980⟩,⟨Z1399,(R (R Z5244 u90 90) u124 124),Z1399,Z1399⟩,⟨Z2076,(R Z5758 u124 124),Z2076,Z2076⟩⟩,⟨⟨Z342,(R u64 Z3282 64),(R Z7109 u94 94),Z342⟩,⟨Z1065,Z4574,Z1065,Z1065⟩,⟨Z1530,Z5375,Z1530,Z1530⟩,⟨(R u107 Z2240 107),(R (R Z5861 u124 124) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z484 u14 14),Z3525,Z7418,(R Z484 u14 14)⟩,⟨Z1180,(R Z4825 u127 127),Z1180,Z1180⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5499,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z6404,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2726 113),Z6810,(R u1 Z40 1)⟩,⟨(R u80 (R u78 Z815 78) 80),Z3823,(R Z7653 u94 94),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1293,Z5013,Z1293,Z1293⟩,⟨Z1973,Z5653,Z1973,Z1973⟩⟩,⟨⟨(R u65 Z225 65),(R u113 Z2937 113),(R Z6973 u94 94),(R u65 Z225 65)⟩,⟨Z998,Z4350,Z998,Z998⟩,⟨Z1420,Z5273,Z1420,Z1420⟩,⟨Z2094,(R Z5778 u127 127),Z2094,Z2094⟩⟩,⟨⟨Z363,Z3351,Z7189,Z363⟩,⟨Z1097,(R Z4664 u124 124),Z1097,Z1097⟩,⟨Z1582,(R Z5409 u124 124),Z1582,Z1582⟩,⟨(R u107 Z2273 107),Z6012,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u107 Z551 107),Z3582,Z7447,(R u107 Z551 107)⟩,⟨Z1196,Z4862,Z1196,Z1196⟩,⟨Z1782,(R Z5531 u127 127),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6472,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨Z88,Z2795,(R Z6851 u94 94),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z3875,(R Z7733 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1316,(R Z5044 u124 124),Z1316,Z1316⟩,⟨Z2026,(R Z5701 u127 127),Z2026,Z2026⟩⟩,⟨⟨Z270,(R u43 Z3009 43),(R Z7004 u94 94),Z270⟩,⟨Z1017,(R Z4451 u90 90),Z1017,Z1017⟩,⟨Z1444,(R Z5309 u127 127),Z1444,Z1444⟩,⟨Z2176,(R Z5804 u124 124),Z2176,Z2176⟩⟩,⟨⟨Z386,Z3415,(R Z7229 u94 94),Z386⟩,⟨Z1133,(R Z4738 u90 90),Z1133,Z1133⟩,⟨Z1604,(R (R Z5440 u90 90) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2324 109),(R Z6134 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u80 Z596 80),Z3637,Z7489,(R u80 Z596 80)⟩,⟨Z1216,Z4885,Z1216,Z1216⟩,⟨Z1849,(R Z5565 u127 127),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨Z152,Z2832,Z6895,Z152⟩,⟨(R Z933 u90 90),(R Z4039 u124 124),(R Z7782 u94 94),(R Z933 u90 90)⟩,⟨Z1365,Z5217,Z1365,Z1365⟩,⟨Z2054,(R Z5737 u127 127),Z2054,Z2054⟩⟩,⟨⟨Z309,(R u109 Z3150 109),Z7070,Z309⟩,⟨Z1033,Z4534,Z1033,Z1033⟩,⟨Z1503,(R Z5337 u124 124),Z1503,Z1503⟩,⟨(R u43 Z2223 43),(R Z5831 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u1 Z408 1),Z3489,(R Z7263 u94 94),(R u1 Z408 1)⟩,⟨Z1159,Z4794,Z1159,Z1159⟩,⟨Z1630,Z5469,Z1630,Z1630⟩,⟨(R Z2457 u16 16),(R Z6316 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u45 Z634 45),Z3708,Z7552,(R u45 Z634 45)⟩,⟨Z1233,(R Z4939 u90 90),Z1233,Z1233⟩,⟨Z1879,(R (R Z5597 u90 90) u127 127),Z1879,Z1879⟩,⟨Z2646,Z6721,Z2646,Z2646⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2652,Z6728,(R u1 Z5 1)⟩,⟨(R u109 Z657 109),Z3719,Z7571,(R u109 Z657 109)⟩,⟨Z1238,(R Z4951 u127 127),Z1238,Z1238⟩,⟨Z1884,(R Z5608 u90 90),Z1884,Z1884⟩⟩,⟨⟨Z161,(R Z2838 u127 127),Z6914,Z161⟩,⟨Z958,Z4080,(R Z7794 u94 94),Z958⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨Z2059,Z5743,Z2059,Z2059⟩⟩,⟨⟨Z323,(R u64 Z3215 64),Z7079,Z323⟩,⟨Z1038,(R Z4544 u124 124),Z1038,Z1038⟩,⟨Z1509,(R Z5347 u90 90),Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z5843,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z443 65),Z3498,Z7403,(R u65 Z443 65)⟩,⟨Z1164,Z4803,Z1164,Z1164⟩,⟨(R u64 Z1640 64),(R Z5480 u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2492 49),Z6332,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2681,Z6786,(R u65 Z28 65)⟩,⟨(R u80 Z752 80),Z3773,Z7607,(R u80 Z752 80)⟩,⟨Z1254,(R Z4987 u90 90),Z1254,Z1254⟩,⟨Z1943,(R (R Z5635 u90 90) u124 124),Z1943,Z1943⟩⟩,⟨⟨Z189,(R u118 Z2879 118),Z6960,Z189⟩,⟨Z986,Z4240,Z986,Z986⟩,⟨Z1408,(R Z5255 u124 124),Z1408,Z1408⟩,⟨Z2081,Z5764,Z2081,Z2081⟩⟩,⟨⟨Z348,Z3319,(R Z7128 u94 94),Z348⟩,⟨Z1076,(R Z4588 u127 127),Z1076,Z1076⟩,⟨(R (R Z1544 u14 14) u62 62),Z5382,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u43 Z2245 43),Z5970,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u78 Z496 78),Z3547,Z7426,(R u78 Z496 78)⟩,⟨Z1185,(R Z4833 u90 90),Z1185,Z1185⟩,⟨Z1755,(R (R Z5507 u124 124) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R u118 Z2771 118) 126),Z6823,(R u1 Z45 1)⟩,⟨(R u80 Z821 80),Z3845,Z7665,(R u80 Z821 80)⟩,⟨(R Z1304 u90 90),(R Z5020 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u118 Z1985 118),(R Z5669 u124 124),(R u118 Z1985 118),(R u118 Z1985 118)⟩⟩,⟨⟨(R u65 Z233 65),Z2962,Z6979,(R u65 Z233 65)⟩,⟨Z1003,(R Z4366 u127 127),Z1003,Z1003⟩,⟨Z1425,Z5285,Z1425,Z1425⟩,⟨Z2100,(R Z5785 u127 127),Z2100,Z2100⟩⟩,⟨⟨(R Z374 u16 16),Z3373,Z7194,(R Z374 u16 16)⟩,⟨Z1106,Z4696,Z1106,Z1106⟩,⟨Z1587,(R Z5418 u90 90),Z1587,Z1587⟩,⟨(R u45 Z2299 45),Z6054,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z559,Z3606,(R Z7455 u94 94),Z559⟩,⟨Z1201,Z4868,Z1201,Z1201⟩,⟨Z1807,Z5544,Z1807,Z1807⟩,⟨(R u113 Z2550 113),(R Z6500 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2807,Z6858,(R u65 Z116 65)⟩,⟨Z899,(R Z3998 u90 90),(R Z7739 u94 94),Z899⟩,⟨Z1321,(R Z5051 u124 124),Z1321,Z1321⟩,⟨Z2041,Z5709,Z2041,Z2041⟩⟩,⟨⟨(R u78 Z284 78),(R u64 Z3063 64),Z7013,(R u78 Z284 78)⟩,⟨Z1022,(R (R Z4459 u90 90) u124 124),Z1022,Z1022⟩,⟨(R (R Z1462 u90 90) u124 124),Z5322,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2201,(R Z5813 u127 127),Z2201,Z2201⟩⟩,⟨⟨Z391,Z3434,(R Z7239 u94 94),Z391⟩,⟨Z1148,(R Z4748 u124 124),Z1148,Z1148⟩,⟨Z1615,(R Z5453 u127 127),Z1615,Z1615⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u80 Z604 80),Z3656,Z7504,(R u80 Z604 80)⟩,⟨Z1221,(R Z4893 u127 127),Z1221,Z1221⟩,⟨Z1862,(R Z5578 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6580 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2661,(R Z6739 u94 94),(R u1 Z14 1)⟩,⟨(R u109 Z664 109),Z3741,Z7576,(R u109 Z664 109)⟩,⟨Z1242,Z4961,Z1242,Z1242⟩,⟨Z1888,(R Z5612 u90 90),Z1888,Z1888⟩⟩,⟨⟨Z173,Z2847,Z6936,Z173⟩,⟨Z967,Z4108,Z967,Z967⟩,⟨Z1390,(R Z5234 u127 127),Z1390,Z1390⟩,⟨Z2063,(R Z5749 u127 127),Z2063,Z2063⟩⟩,⟨⟨Z332,(R u64 Z3269 64),Z7095,Z332⟩,⟨Z1042,Z4556,Z1042,Z1042⟩,⟨(R Z1515 u94 94),Z5358,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5849 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z459,Z3505,Z7408,Z459⟩,⟨Z1168,(R Z4812 u127 127),Z1168,Z1168⟩,⟨(R u80 Z1657 80),Z5489,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2497 49),Z6356,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u118 (R u113 Z2712 113) 118),Z6791,(R u65 Z32 65)⟩,⟨(R u80 (R u78 Z804 78) 80),Z3795,(R Z7634 u94 94),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1273,Z4997,Z1273,Z1273⟩,⟨(R Z1964 u54 54),(R (R Z5642 u90 90) u127 127),(R Z1964 u54 54),(R Z1964 u54 54)⟩⟩,⟨⟨Z193,Z2893,Z6964,Z193⟩,⟨Z991,(R Z4252 u127 127),Z991,Z991⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨Z2086,Z5769,Z2086,Z2086⟩⟩,⟨⟨Z352,Z3324,(R Z7138 u94 94),Z352⟩,⟨Z1089,(R Z4620 u127 127),Z1089,Z1089⟩,⟨Z1574,(R Z5389 u127 127),Z1574,Z1574⟩,⟨(R u43 Z2249 43),Z5992,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z509 u90 90),Z3559,Z7431,(R Z509 u90 90)⟩,⟨Z1189,(R Z4848 u127 127),Z1189,Z1189⟩,⟨Z1772,(R Z5515 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6458 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u118 Z2775 118) 126),Z6837,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3858,Z7695,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1309,Z5031,Z1309,Z1309⟩,⟨Z2006,(R Z5686 u127 127),Z2006,Z2006⟩⟩,⟨⟨Z247,(R Z2971 u62 62),Z6993,Z247⟩,⟨Z1007,Z4384,Z1007,Z1007⟩,⟨Z1429,Z5298,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5792,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3392,(R Z7206 u94 94),(R Z379 u16 16)⟩,⟨(R Z1118 u54 54),(R Z4708 u127 127),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1591,(R Z5428 u124 124),Z1591,Z1591⟩,⟨(R u45 Z2310 45),(R Z6066 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z587 u16 16),Z3613,Z7462,(R Z587 u16 16)⟩,⟨Z1207,(R Z4875 u127 127),Z1207,Z1207⟩,⟨(R u107 Z1827 107),(R Z5550 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6538,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2812,Z6869,(R u65 Z126 65)⟩,⟨Z907,Z4010,(R Z7771 u94 94),Z907⟩,⟨Z1325,(R Z5195 u90 90),Z1325,Z1325⟩,⟨Z2047,(R Z5714 u124 124),Z2047,Z2047⟩⟩,⟨⟨(R u78 Z291 78),(R u64 Z3070 64),Z7029,(R u78 Z291 78)⟩,⟨Z1026,Z4474,Z1026,Z1026⟩,⟨Z1466,Z5329,Z1466,Z1466⟩,⟨(R Z2206 u110 110),(R Z5820 u124 124),(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z395,Z3460,Z7251,Z395⟩,⟨Z1152,Z4772,Z1152,Z1152⟩,⟨(R Z1622 u127 127),(R Z5461 u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6296,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u80 Z609 80),Z3675,Z7526,(R u80 Z609 80)⟩,⟨Z1225,(R Z4898 u124 124),Z1225,Z1225⟩,⟨Z1869,(R (R Z5585 u124 124) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z6592 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2670,Z6756,(R u65 Z20 65)⟩,⟨(R u80 (R u78 Z708 78) 80),Z3760,Z7589,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1246,(R Z4978 u127 127),Z1246,Z1246⟩,⟨(R u45 Z1899 45),(R Z5617 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩⟩,⟨⟨Z179,(R u64 Z2858 64),Z6940,Z179⟩,⟨Z971,(R Z4120 u127 127),Z971,Z971⟩,⟨Z1394,(R Z5239 u90 90),Z1394,Z1394⟩,⟨Z2067,Z5755,Z2067,Z2067⟩⟩,⟨⟨Z336,(R u64 Z3273 64),Z7102,Z336⟩,⟨Z1062,Z4568,Z1062,Z1062⟩,⟨Z1520,(R Z5372 u127 127),Z1520,Z1520⟩,⟨(R u107 Z2237 107),(R Z5856 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z474,Z3519,(R Z7414 u94 94),Z474⟩,⟨Z1177,Z4819,Z1177,Z1177⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5494,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6368 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2719 113),Z6801,(R u1 Z37 1)⟩,⟨(R u80 Z809 80),Z3820,(R Z7643 u94 94),(R u80 Z809 80)⟩,⟨Z1279,(R Z5009 u124 124),Z1279,Z1279⟩,⟨(R Z1968 u54 54),(R (R Z5647 u90 90) u124 124),(R Z1968 u54 54),(R Z1968 u54 54)⟩⟩,⟨⟨(R u1 Z206 1),(R u113 Z2924 113),Z6969,(R u1 Z206 1)⟩,⟨Z995,(R Z4318 u90 90),Z995,Z995⟩,⟨Z1416,Z5269,Z1416,Z1416⟩,⟨Z2091,Z5774,Z2091,Z2091⟩⟩,⟨⟨Z357,Z3328,(R Z7143 u94 94),Z357⟩,⟨Z1094,(R Z4646 u127 127),Z1094,Z1094⟩,⟨Z1579,Z5398,Z1579,Z1579⟩,⟨(R u107 Z2269 107),Z6006,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u43 Z531 43),Z3575,Z7438,(R u43 Z531 43)⟩,⟨Z1193,Z4859,Z1193,Z1193⟩,⟨Z1779,(R (R Z5520 u90 90) u127 127),Z1779,Z1779⟩,⟨Z2522,Z6466,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 (R u118 Z2780 118) 126),(R Z6848 u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3864,(R Z7700 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1313,(R Z5039 u124 124),Z1313,Z1313⟩,⟨Z2020,(R Z5697 u127 127),Z2020,Z2020⟩⟩,⟨⟨Z263,(R (R Z2996 u90 90) u124 124),(R Z7001 u94 94),Z263⟩,⟨Z1014,(R Z4430 u90 90),Z1014,Z1014⟩,⟨Z1433,(R Z5304 u124 124),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5798,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z383,Z3399,Z7224,Z383⟩,⟨Z1127,(R Z4720 u127 127),Z1127,Z1127⟩,⟨Z1600,(R Z5433 u90 90),Z1600,Z1600⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z591 u16 16),Z3632,Z7476,(R Z591 u16 16)⟩,⟨Z1213,(R Z4880 u124 124),Z1213,Z1213⟩,⟨Z1840,Z5559,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨Z139,Z2819,Z6888,Z139⟩,⟨(R Z930 u90 90),Z4031,(R Z7777 u94 94),(R Z930 u90 90)⟩,⟨Z1360,(R Z5207 u127 127),Z1360,Z1360⟩,⟨Z2051,Z5728,Z2051,Z2051⟩⟩,⟨⟨Z302,(R u126 (R u109 Z3137 109) 126),Z7041,Z302⟩,⟨Z1030,Z4516,Z1030,Z1030⟩,⟨Z1477,Z5333,Z1477,Z1477⟩,⟨(R u43 Z2214 43),(R Z5827 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u80 Z399 80),Z3465,(R Z7259 u94 94),(R u80 Z399 80)⟩,⟨Z1156,Z4785,Z1156,Z1156⟩,⟨Z1626,Z5466,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6310,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z618,Z3684,(R Z7534 u94 94),Z618⟩,⟨Z1229,Z4932,Z1229,Z1229⟩,⟨Z1876,(R Z5593 u90 90),Z1876,Z1876⟩,⟨Z2628,Z6716,Z2628,Z2628⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2677,Z6781,(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z3764,(R Z7600 u94 94),(R Z747 u16 16)⟩,⟨Z1250,(R Z4982 u90 90),Z1250,Z1250⟩,⟨(R u109 Z1930 109),(R Z5627 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩⟩,⟨⟨Z185,(R u118 Z2870 118),Z6946,Z185⟩,⟨Z982,Z4214,Z982,Z982⟩,⟨Z1400,(R (R Z5246 u90 90) u127 127),Z1400,Z1400⟩,⟨Z2077,(R Z5760 u127 127),Z2077,Z2077⟩⟩,⟨⟨Z343,(R u64 Z3283 64),Z7112,Z343⟩,⟨Z1067,Z4576,Z1067,Z1067⟩,⟨(R Z1540 u14 14),Z5377,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u107 Z2241 107),(R Z5863 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z485 u14 14),Z3533,Z7420,(R Z485 u14 14)⟩,⟨Z1181,(R Z4827 u90 90),Z1181,Z1181⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5500 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 (R u118 Z2762 118) 126),Z6812,(R u1 Z41 1)⟩,⟨(R u80 (R u78 Z816 78) 80),Z3825,(R Z7654 u94 94),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1296,Z5015,Z1296,Z1296⟩,⟨(R u118 Z1975 118),Z5658,(R u118 Z1975 118),(R u118 Z1975 118)⟩⟩,⟨⟨(R u65 Z226 65),Z2942,Z6974,(R u65 Z226 65)⟩,⟨Z999,Z4352,Z999,Z999⟩,⟨Z1421,(R Z5274 u124 124),Z1421,Z1421⟩,⟨Z2095,Z5779,Z2095,Z2095⟩⟩,⟨⟨Z365,Z3357,Z7190,Z365⟩,⟨Z1098,(R Z4672 u127 127),Z1098,Z1098⟩,⟨Z1583,(R Z5411 u127 127),Z1583,Z1583⟩,⟨(R u107 Z2275 107),Z6032,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u107 Z554 107),Z3585,Z7448,(R u107 Z554 107)⟩,⟨Z1197,Z4863,Z1197,Z1197⟩,⟨Z1784,Z5532,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6474,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2796,(R Z6853 u94 94),(R u1 Z89 1)⟩,⟨Z883,Z3881,(R Z7734 u94 94),Z883⟩,⟨Z1317,(R Z5046 u127 127),Z1317,Z1317⟩,⟨Z2032,(R Z5702 u124 124),Z2032,Z2032⟩⟩,⟨⟨(R Z272 u14 14),(R u43 Z3018 43),(R Z7006 u94 94),(R Z272 u14 14)⟩,⟨Z1018,(R Z4452 u90 90),Z1018,Z1018⟩,⟨Z1445,(R (R Z5311 u124 124) u127 127),Z1445,Z1445⟩,⟨Z2177,Z5807,Z2177,Z2177⟩⟩,⟨⟨(R u80 Z387 80),Z3417,Z7230,(R u80 Z387 80)⟩,⟨(R u118 Z1134 118),Z4741,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1606,(R (R Z5442 u90 90) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2325 109),(R Z6136 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u80 Z597 80),Z3639,(R Z7492 u94 94),(R u80 Z597 80)⟩,⟨Z1217,(R Z4886 u124 124),Z1217,Z1217⟩,⟨Z1850,(R Z5569 u124 124),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z6570 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨Z156,(R Z2834 u127 127),Z6904,Z156⟩,⟨(R Z934 u90 90),(R Z4040 u124 124),(R Z7784 u94 94),(R Z934 u90 90)⟩,⟨Z1368,(R Z5219 u124 124),Z1368,Z1368⟩,⟨Z2055,Z5738,Z2055,Z2055⟩⟩,⟨⟨Z310,(R u109 Z3151 109),Z7071,Z310⟩,⟨Z1034,Z4536,Z1034,Z1034⟩,⟨Z1504,(R Z5339 u127 127),Z1504,Z1504⟩,⟨(R u43 Z2224 43),(R Z5832 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u1 Z411 1),Z3491,Z7398,(R u1 Z411 1)⟩,⟨Z1160,Z4795,Z1160,Z1160⟩,⟨(R u64 Z1632 64),(R Z5470 u124 124),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u80 Z2479 80),Z6318,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3712,Z7567,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1234,Z4940,Z1234,Z1234⟩,⟨Z1880,(R Z5603 u90 90),Z1880,Z1880⟩,⟨Z2647,(R Z6722 u94 94),Z2647,Z2647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2653,Z6735,(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z3724,Z7572,(R u109 Z659 109)⟩,⟨Z1239,Z4956,Z1239,Z1239⟩,⟨Z1885,(R Z5609 u90 90),Z1885,Z1885⟩⟩,⟨⟨Z162,(R Z2839 u127 127),Z6933,Z162⟩,⟨Z959,Z4082,Z7797,Z959⟩,⟨Z1387,Z5225,Z1387,Z1387⟩,⟨Z2060,(R Z5744 u124 124),Z2060,Z2060⟩⟩,⟨⟨Z326,(R u64 Z3216 64),Z7082,Z326⟩,⟨Z1039,(R Z4550 u127 127),Z1039,Z1039⟩,⟨Z1510,(R (R Z5349 u90 90) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2229 107),(R Z5844 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z446 65),Z3500,Z7404,(R u65 Z446 65)⟩,⟨Z1165,Z4808,Z1165,Z1165⟩,⟨(R u64 Z1643 64),Z5483,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2494 49),Z6338,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u49 Z2693 49),Z6787,(R u65 Z29 65)⟩,⟨(R u80 Z755 80),Z3774,Z7612,(R u80 Z755 80)⟩,⟨Z1255,(R (R Z4988 u90 90) u124 124),Z1255,Z1255⟩,⟨Z1950,(R (R Z5637 u90 90) u127 127),Z1950,Z1950⟩⟩,⟨⟨Z190,(R u118 Z2882 118),Z6961,Z190⟩,⟨Z988,(R Z4242 u124 124),Z988,Z988⟩,⟨Z1409,(R Z5257 u127 127),Z1409,Z1409⟩,⟨Z2082,(R Z5765 u124 124),Z2082,Z2082⟩⟩,⟨⟨Z349,Z3320,Z7129,Z349⟩,⟨Z1077,Z4608,Z1077,Z1077⟩,⟨(R (R Z1545 u14 14) u62 62),Z5383,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u43 Z2246 43),Z5972,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u78 Z498 78),Z3553,Z7427,(R u78 Z498 78)⟩,⟨Z1186,(R (R Z4835 u90 90) u124 124),Z1186,Z1186⟩,⟨Z1756,(R Z5509 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6450,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u118 Z2772 118),Z6824,(R u65 Z62 65)⟩,⟨(R u80 Z822 80),Z3847,Z7667,(R u80 Z822 80)⟩,⟨(R Z1305 u90 90),(R Z5026 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u118 Z1988 118),(R Z5671 u127 127),(R u118 Z1988 118),(R u118 Z1988 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z2967 u62 62),Z6980,(R u65 Z237 65)⟩,⟨Z1004,(R Z4370 u90 90),Z1004,Z1004⟩,⟨Z1426,(R Z5289 u124 124),Z1426,Z1426⟩,⟨Z2101,(R (R Z5787 u124 124) u127 127),Z2101,Z2101⟩⟩,⟨⟨(R Z375 u16 16),Z3375,Z7196,(R Z375 u16 16)⟩,⟨Z1107,(R Z4698 u124 124),Z1107,Z1107⟩,⟨Z1588,Z5420,Z1588,Z1588⟩,⟨(R u45 Z2301 45),Z6056,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z565,Z3608,(R Z7456 u94 94),Z565⟩,⟨Z1202,Z4871,Z1202,Z1202⟩,⟨(R u107 Z1815 107),Z5546,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z6533 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2809,Z6861,(R u65 Z117 65)⟩,⟨Z904,Z4006,Z7742,Z904⟩,⟨Z1322,(R Z5053 u127 127),Z1322,Z1322⟩,⟨Z2043,Z5711,Z2043,Z2043⟩⟩,⟨⟨(R u78 Z287 78),(R u64 Z3065 64),Z7016,(R u78 Z287 78)⟩,⟨Z1023,(R (R Z4460 u90 90) u124 124),Z1023,Z1023⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5324 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R Z2202 u110 110),(R (R Z5815 u124 124) u127 127),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z392,Z3436,Z7242,Z392⟩,⟨Z1149,(R Z4750 u127 127),Z1149,Z1149⟩,⟨Z1619,Z5454,Z1619,Z1619⟩,⟨(R u45 Z2331 45),Z6160,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z605,Z3660,Z7507,Z605⟩,⟨Z1222,Z4894,Z1222,Z1222⟩,⟨Z1863,(R Z5580 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z6582 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2664,Z6742,(R u1 Z16 1)⟩,⟨(R u80 (R u78 Z698 78) 80),Z3756,(R Z7579 u94 94),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1243,Z4962,Z1243,Z1243⟩,⟨Z1889,(R Z5613 u90 90),Z1889,Z1889⟩⟩,⟨⟨Z174,(R u64 Z2848 64),(R Z6937 u94 94),Z174⟩,⟨Z968,(R Z4110 u124 124),Z968,Z968⟩,⟨Z1391,(R Z5235 u90 90),Z1391,Z1391⟩,⟨Z2064,(R (R Z5751 u124 124) u127 127),Z2064,Z2064⟩⟩,⟨⟨Z333,(R u64 Z3270 64),Z7097,Z333⟩,⟨Z1044,Z4560,Z1044,Z1044⟩,⟨(R Z1516 u94 94),(R Z5360 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z5851 u124 124) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z462,Z3506,Z7411,Z462⟩,⟨Z1172,(R Z4813 u90 90),Z1172,Z1172⟩,⟨(R u80 Z1659 80),Z5490,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2499 49),Z6364,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u118 (R u113 Z2713 113) 118),Z6794,(R u65 Z34 65)⟩,⟨(R u80 (R u78 Z805 78) 80),Z3799,Z7635,(R u80 (R u78 Z805 78) 80)⟩,⟨Z1275,(R Z4999 u124 124),Z1275,Z1275⟩,⟨Z1965,(R Z5643 u90 90),Z1965,Z1965⟩⟩,⟨⟨Z194,(R u49 Z2898 49),Z6965,Z194⟩,⟨Z992,(R Z4262 u90 90),Z992,Z992⟩,⟨Z1413,(R Z5265 u124 124),Z1413,Z1413⟩,⟨Z2088,Z5770,Z2088,Z2088⟩⟩,⟨⟨Z353,Z3325,(R Z7139 u94 94),Z353⟩,⟨Z1090,Z4632,Z1090,Z1090⟩,⟨Z1575,Z5392,Z1575,Z1575⟩,⟨(R u43 Z2250 43),(R Z5994 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z512,Z3564,Z7432,Z512⟩,⟨Z1190,Z4849,Z1190,Z1190⟩,⟨Z1775,(R Z5516 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z6460 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u118 Z2776 118),(R Z6839 u94 94),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3859,(R Z7697 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1310,Z5032,Z1310,Z1310⟩,⟨Z2008,(R Z5692 u127 127),Z2008,Z2008⟩⟩,⟨⟨Z250,(R Z2972 u62 62),Z6996,Z250⟩,⟨Z1008,Z4404,Z1008,Z1008⟩,⟨Z1430,(R Z5300 u124 124),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5793 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z380,Z3393,Z7215,Z380⟩,⟨(R Z1121 u54 54),(R Z4710 u124 124),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1592,(R Z5430 u127 127),Z1592,Z1592⟩,⟨(R u45 Z2312 45),(R Z6068 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z588 u16 16),Z3614,Z7465,(R Z588 u16 16)⟩,⟨Z1209,Z4876,Z1209,Z1209⟩,⟨(R u107 Z1828 107),Z5552,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6540,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2813,Z6871,(R u65 Z127 65)⟩,⟨Z908,Z4011,(R Z7773 u94 94),Z908⟩,⟨Z1326,Z5197,Z1326,Z1326⟩,⟨Z2048,(R Z5716 u127 127),Z2048,Z2048⟩⟩,⟨⟨(R u78 Z293 78),Z3076,Z7038,(R u78 Z293 78)⟩,⟨Z1027,Z4496,Z1027,Z1027⟩,⟨Z1467,Z5330,Z1467,Z1467⟩,⟨(R u43 Z2211 43),(R Z5822 u127 127),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u80 Z396 80),Z3462,Z7255,(R u80 Z396 80)⟩,⟨Z1153,Z4774,Z1153,Z1153⟩,⟨(R Z1623 u127 127),(R Z5463 u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6300,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u80 Z610 80),Z3679,(R Z7531 u94 94),(R u80 Z610 80)⟩,⟨Z1226,(R Z4900 u127 127),Z1226,Z1226⟩,⟨Z1870,(R Z5587 u90 90),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2673,Z6758,(R u65 Z21 65)⟩,⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z3761,(R Z7597 u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1247,(R Z4979 u90 90),Z1247,Z1247⟩,⟨(R u109 Z1918 109),(R Z5620 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z182,(R u64 Z2860 64),Z6941,Z182⟩,⟨Z972,(R Z4202 u90 90),Z972,Z972⟩,⟨Z1397,(R Z5240 u90 90),Z1397,Z1397⟩,⟨Z2068,Z5756,Z2068,Z2068⟩⟩,⟨⟨Z340,(R u64 Z3274 64),Z7107,Z340⟩,⟨Z1063,Z4570,Z1063,Z1063⟩,⟨Z1521,Z5373,Z1521,Z1521⟩,⟨(R u107 Z2238 107),(R Z5857 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z475,Z3521,Z7415,Z475⟩,⟨Z1178,Z4821,Z1178,Z1178⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5496 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6372,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2720 113),Z6806,(R u1 Z38 1)⟩,⟨(R u80 Z810 80),Z3821,Z7647,(R u80 Z810 80)⟩,⟨Z1280,(R Z5011 u127 127),Z1280,Z1280⟩,⟨(R Z1969 u54 54),(R (R Z5649 u90 90) u127 127),(R Z1969 u54 54),(R Z1969 u54 54)⟩⟩,⟨⟨Z218,(R u113 Z2928 113),Z6971,Z218⟩,⟨Z996,(R Z4319 u90 90),Z996,Z996⟩,⟨Z1417,Z5271,Z1417,Z1417⟩,⟨Z2092,Z5775,Z2092,Z2092⟩⟩,⟨⟨Z359,Z3333,Z7149,Z359⟩,⟨Z1095,(R Z4648 u127 127),Z1095,Z1095⟩,⟨Z1580,(R Z5402 u127 127),Z1580,Z1580⟩,⟨(R u107 Z2270 107),Z6007,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u107 Z542 107),Z3578,Z7442,(R u107 Z542 107)⟩,⟨Z1194,Z4860,Z1194,Z1194⟩,⟨Z1780,Z5521,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6468,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u118 Z2783 118),(R Z6849 u94 94),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3866,(R Z7702 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1314,(R Z5041 u127 127),Z1314,Z1314⟩,⟨Z2021,Z5698,Z2021,Z2021⟩⟩,⟨⟨(R Z268 u14 14),Z2999,(R Z7002 u94 94),(R Z268 u14 14)⟩,⟨Z1015,(R Z4449 u90 90),Z1015,Z1015⟩,⟨Z1434,(R Z5306 u127 127),Z1434,Z1434⟩,⟨Z2155,(R Z5799 u124 124),Z2155,Z2155⟩⟩,⟨⟨(R u80 Z384 80),Z3412,Z7227,(R u80 Z384 80)⟩,⟨(R u118 Z1128 118),(R (R Z4726 u124 124) u127 127),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1601,(R Z5438 u90 90),Z1601,Z1601⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u80 Z592 80),Z3633,Z7477,(R u80 Z592 80)⟩,⟨Z1214,(R Z4882 u127 127),Z1214,Z1214⟩,⟨Z1841,Z5561,Z1841,Z1841⟩,⟨Z2575,Z6548,Z2575,Z2575⟩⟩⟩,⟨⟨⟨Z141,Z2820,Z6889,Z141⟩,⟨(R Z931 u90 90),Z4032,(R Z7779 u94 94),(R Z931 u90 90)⟩,⟨Z1361,(R Z5209 u90 90),Z1361,Z1361⟩,⟨Z2052,(R Z5731 u127 127),Z2052,Z2052⟩⟩,⟨⟨Z305,(R u126 (R u109 Z3139 109) 126),(R Z7044 u94 94),Z305⟩,⟨Z1031,Z4520,Z1031,Z1031⟩,⟨Z1489,Z5335,Z1489,Z1489⟩,⟨(R u43 Z2216 43),Z5828,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z402,Z3467,(R Z7260 u94 94),Z402⟩,⟨Z1157,Z4789,Z1157,Z1157⟩,⟨Z1627,Z5467,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6312,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u45 Z631 45),Z3688,(R Z7536 u94 94),(R u45 Z631 45)⟩,⟨Z1231,(R Z4934 u124 124),Z1231,Z1231⟩,⟨Z1877,(R Z5594 u90 90),Z1877,Z1877⟩,⟨Z2642,Z6718,Z2642,Z2642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2678 u124 124),Z6782,(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z3765,(R Z7602 u94 94),(R Z748 u16 16)⟩,⟨Z1251,(R Z4983 u90 90),Z1251,Z1251⟩,⟨(R u109 Z1931 109),(R (R Z5629 u90 90) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨Z186,Z2873,Z6947,Z186⟩,⟨Z983,Z4216,Z983,Z983⟩,⟨Z1403,Z5247,Z1403,Z1403⟩,⟨Z2078,Z5761,Z2078,Z2078⟩⟩,⟨⟨Z345,(R u64 Z3284 64),Z7115,Z345⟩,⟨Z1068,(R Z4578 u124 124),Z1068,Z1068⟩,⟨(R Z1541 u62 62),Z5378,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨Z2242,(R Z5865 u127 127),Z2242,Z2242⟩⟩,⟨⟨(R u78 Z486 78),Z3540,Z7423,(R u78 Z486 78)⟩,⟨Z1182,(R Z4828 u90 90),Z1182,Z1182⟩,⟨Z1731,(R Z5502 u127 127),Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z6416 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u118 Z2764 118),Z6819,(R u1 Z42 1)⟩,⟨(R u80 (R u78 Z817 78) 80),Z3830,(R Z7655 u94 94),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1299,Z5016,Z1299,Z1299⟩,⟨Z1976,(R Z5660 u124 124),Z1976,Z1976⟩⟩,⟨⟨(R u65 Z227 65),Z2946,Z6975,(R u65 Z227 65)⟩,⟨Z1000,(R Z4357 u124 124),Z1000,Z1000⟩,⟨Z1422,(R Z5276 u127 127),Z1422,Z1422⟩,⟨Z2096,(R Z5780 u124 124),Z2096,Z2096⟩⟩,⟨⟨Z366,Z3359,Z7191,Z366⟩,⟨Z1100,Z4680,Z1100,Z1100⟩,⟨Z1584,(R Z5412 u124 124),Z1584,Z1584⟩,⟨(R u107 Z2277 107),Z6042,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u107 Z556 107),Z3591,Z7451,(R u107 Z556 107)⟩,⟨Z1198,Z4864,Z1198,Z1198⟩,⟨(R u43 Z1789 43),Z5537,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z6476,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2797,(R Z6854 u94 94),(R u1 Z91 1)⟩,⟨Z894,Z3884,(R Z7735 u94 94),Z894⟩,⟨Z1318,Z5047,Z1318,Z1318⟩,⟨Z2034,(R Z5704 u127 127),Z2034,Z2034⟩⟩,⟨⟨(R u78 Z275 78),(R u107 Z3041 107),(R Z7007 u94 94),(R u78 Z275 78)⟩,⟨Z1019,(R Z4456 u90 90),Z1019,Z1019⟩,⟨Z1447,(R Z5314 u90 90),Z1447,Z1447⟩,⟨Z2178,(R Z5808 u124 124),Z2178,Z2178⟩⟩,⟨⟨(R u80 Z388 80),Z3418,Z7232,(R u80 Z388 80)⟩,⟨(R u118 Z1137 118),Z4743,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1609,Z5449,Z1609,Z1609⟩,⟨(R u109 Z2326 109),Z6138,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z599,Z3641,Z7493,Z599⟩,⟨Z1218,(R Z4888 u127 127),Z1218,Z1218⟩,⟨Z1853,Z5573,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z6572 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨Z158,(R Z2835 u127 127),Z6905,Z158⟩,⟨Z936,(R Z4046 u127 127),(R Z7785 u94 94),Z936⟩,⟨Z1371,(R Z5221 u127 127),Z1371,Z1371⟩,⟨Z2056,Z5739,Z2056,Z2056⟩⟩,⟨⟨Z315,(R u126 (R u118 Z3189 118) 126),Z7072,Z315⟩,⟨Z1035,Z4538,Z1035,Z1035⟩,⟨Z1505,(R Z5341 u90 90),Z1505,Z1505⟩,⟨(R u43 Z2225 43),(R Z5834 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u1 Z414 1),Z3493,Z7399,(R u1 Z414 1)⟩,⟨Z1161,(R Z4796 u124 124),Z1161,Z1161⟩,⟨(R u64 Z1634 64),(R Z5472 u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6320,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3713,Z7568,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1235,Z4942,Z1235,Z1235⟩,⟨Z1881,(R Z5604 u90 90),Z1881,Z1881⟩,⟨Z2648,Z6723,Z2648,Z2648⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40528 ok40528)
