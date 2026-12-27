import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s36779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067201) (lf 8707664936990316838954) (lf 57349)) (node (lf 128104984289445) (lf 1008911880586788928) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 7822338321638029361206) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 8707628889501600137224) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325701) (lf 3359035) (lf 9445615768031868780592) (lf 92919001325701)) (node (lf 16174686377) (lf 1008889885857579032) (lf 16174686377) (lf 16174686377)) (node (lf 15906513101) (lf 9371954905720602493000) (lf 15906513101) (lf 15906513101)) (node (lf 15906726059) (lf 1062927584633225230) (lf 15906726059) (lf 15906726059))) (node (node (lf 954846693886673028) (lf 3408241) (lf 7231979464182001549372) (lf 954846693886673028)) (node (lf 35737953558569) (lf 918821190502875166) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 950373881590972452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186161) (lf 8781505944386189901844) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 532505) (lf 1008895937332641822) (lf 532505) (lf 532505)) (node (lf 11732417495893935570974) (lf 7822284270745919422504) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056415) (lf 127558314950712) (lf 2056415) (lf 2056415)) (node (lf 16577896681) (lf 9002857874867945439268) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 3326217) (lf 9002857878166480322602) (lf 1597579)) (node (lf 3288686629) (lf 954876383787122766) (lf 3288686629) (lf 3288686629)) (node (lf 15503777927) (lf 7822338323837052616762) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1044909887320424456) (lf 16443547813) (lf 16443547813))) (node (node (lf 1663115) (lf 3293509) (lf 855781789896474674) (lf 1663115)) (node (lf 1089971177395601554) (lf 8855274908481676066840) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297862) (lf 9371954909019137376334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630988) (lf 6493992585651732906004) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1677893641) (lf 3416479) (lf 9445669817824467091516) (lf 1677893641)) (node (lf 34638576115755) (lf 9371765731446508404766) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 1044957720237375526) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363505) (lf 8707610890496253411364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 92370051022980) (lf 1144006675268616232) (lf 92370051022980) (lf 92370051022980)) (node (lf 17114325179) (lf 9371954888128416448552) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 1153044112770859068) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 8781713118765142343716) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1351813) (lf 3227941) (lf 9445831937515448074282) (lf 1351813)) (node (lf 11879637135) (lf 131952335093872) (lf 11879637135) (lf 11879637135)) (node (lf 114912455598217) (lf 900825486912454720) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 8707745983091911983112) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3490133) (lf 8560226096787239862322) (lf 13892706439)) (node (lf 31339638464533) (lf 7822338305145354944536) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 936823495659749384) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995278) (lf 8707628896098669903892) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1302683) (lf 89620398637080) (lf 8707800059272789360708) (lf 1302683)) (node (lf 102816351084699) (lf 8265042151815214858270) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464106941382832) (lf 6936768495413189017636) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 15503515783) (lf 13087244340) (lf 15503515783) (lf 15503515783)) (node (lf 8657575999) (lf 105561438289972) (lf 8657575999) (lf 8657575999)) (node (lf 106390194929471084095537232) (lf 6051171642093026263048) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852565098911132447113276) (lf 846767993437749286) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 1153018270220484656) (lf 10134610055)) (node (lf 1071961176731369638) (lf 9371657641756916432920) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15772278987) (lf 9371900858127027437632) (lf 15772278987) (lf 15772278987)) (node (lf 16175145189) (lf 7674584203072756809742) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3228003) (lf 1062953972912341048) (lf 10134659219)) (node (lf 65424767508519) (lf 1143997876692549656) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 1062972117538930708) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 7674647256766074994708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120958896783508) (lf 1080971123154092056) (lf 9445804952201567518828) (lf 120958896783508)) (node (lf 68723839311925) (lf 1008893186271871006) (lf 68723839311925) (lf 68723839311925)) (node (lf 761931) (lf 1062965522348212272) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 9445534696641506197540) (lf 16443662549) (lf 16443662549))) (node (node (lf 57727649128485) (lf 927848738104918074) (lf 57727649128485) (lf 57727649128485)) (node (lf 140750441922736) (lf 131949717749812) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990885) (lf 8707601867903835865096) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 9445669805729839185958) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952513) (lf 936842186350592042) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 1080971125838446656) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7822338331541218279556) (lf 1008906380411404342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 7231916385199915925512) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309476966532) (lf 3522875) (lf 9002947953457562779696) (lf 756688309476966532)) (node (lf 1466419) (lf 6863008534118911098904) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 8855365009061525962828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 8707709957593427836942) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691175943) (lf 3506545) (lf 8781505966376422457404) (lf 3691175943)) (node (lf 35737953542169) (lf 1080950779504132126) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206549) (lf 1062972118612672548) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129454063665) (lf 8707908119275567382548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 89620801880094) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 9371810772940340330536) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 134154579509304) (lf 1728667) (lf 1728667)) (node (lf 16443580633) (lf 8781505953182282924068) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1089541) (lf 3457297) (lf 7674728333653995716650) (lf 1089541)) (node (lf 7315218469) (lf 113262784905294) (lf 7315218469) (lf 7315218469)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 7231970428395444469768) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3424585) (lf 1153019369732112434) (lf 13624500363)) (node (lf 31339638579237) (lf 7527136356769936703512) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 9371954912317672259668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302051044) (lf 7010501419716539875348) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 84628054252196339615170568) (lf 3539325) (lf 9445777904215524180028) (lf 84628054252196339615170568)) (node (lf 105016045559979) (lf 8855274911780210950174) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023641) (lf 116009885696042) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 6567806592340562624548) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 125355399856260) (lf 105564055535668) (lf 125355399856260) (lf 125355399856260)) (node (lf 140200551833759) (lf 864791188308672564) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810645) (lf 1062965523690389572) (lf 1810645) (lf 1810645)) (node (lf 16846315707) (lf 9445831934216913190948) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8560090987698906873904) (lf 13221798021)) (node (lf 16040468623) (lf 6198817661073102192664) (lf 16040468623) (lf 16040468623)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 9002947931467330224136) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288457225) (lf 3490135) (lf 9003074055346641010738) (lf 3288457225)) (node (lf 64325524299813) (lf 9371864807339775852568) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192777) (lf 950362884998135822) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 792714902036152340) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671579283) (lf 837759151089598488) (lf 9445795923012080205892) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 8265060166213724373022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288921) (lf 122607358115888) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 8560081973902582349860) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786663461) (lf 864791194952532022) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 109959484866612) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764496) (lf 7674485120582419595272) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 115457138711704186634747998) (lf 1153012772662345766) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 8560136023695180660784) (lf 13356032135)) (node (lf 1450033) (lf 7527028270378879615000) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 1080969472007602240) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 7674593210272011567118) (lf 16175145161) (lf 16175145161))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 936856480001851448) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7379454321087469649950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898670284) (lf 1004393987374891044) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 846758097833099284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572064459407374) (lf 1144021517937393688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12886450362) (lf 1144001175227432990) (lf 12886450362) (lf 12886450362)) (node (lf 1007699) (lf 1099000916437008432) (lf 1007699) (lf 1007699)) (node (lf 8523800691) (lf 936838887815708708) (lf 8523800691) (lf 8523800691))) (node (node (lf 31339370061833) (lf 102265521143866) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 8264979114614571089974) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 747672308692598792) (lf 1990887) (lf 1990887)) (node (lf 70927023841393) (lf 792726996664057898) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1098971775351849002) (lf 1335429)) (node (lf 1044931881915941000) (lf 1144021520621748288) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9445525674049088651272) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294652502150) (lf 3375425) (lf 9003056039848619868208) (lf 900812294652502150)) (node (lf 92487031319406406334308386) (lf 7822239225953552613400) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465414) (lf 954875279510765644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501035) (lf 8781505941087655018510) (lf 8389501035) (lf 8389501035))) (node (node (lf 12282175639) (lf 3195253) (lf 8560172059089269456956) (lf 12282175639)) (node (lf 11511056563710617616424) (lf 7084369466302363254814) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9003002018649834406036) (lf 1153037514090479652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279994892218925104) (lf 9445795896623801139220) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1351843) (lf 92369915904040) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 9371846801737359360040) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 1004417078730031164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999134936) (lf 8560172045895129923620) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 8707800044979138199594) (lf 2483200005)) (node (lf 7315365937) (lf 1008922877850550356) (lf 7315365937) (lf 7315365937)) (node (lf 57729796874249) (lf 1080966173472718906) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8781496930589865377800) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3457357) (lf 8707709977384637136946) (lf 1171471)) (node (lf 33538661834773) (lf 8855301930079440338968) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 9372026976508780085344) (lf 5436465229) (lf 5436465229)) (node (lf 131957302001868) (lf 9002749779680795328532) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 972861642219094152) (lf 3441023) (lf 9445804925813288452156) (lf 972861642219094152)) (node (lf 138001394393267) (lf 7527136360068471586846) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728663) (lf 950367284923760682) (lf 1728663) (lf 1728663)) (node (lf 141303419314385) (lf 7674611236765148987428) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10847144904496058220550) (lf 113260637044788) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356260921) (lf 1008908577555300404) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 1062972121565462608) (lf 1040479) (lf 1040479)) (node (lf 70926889558125) (lf 6567833615037838524454) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 9445534703238575964208) (lf 2617319431)) (node (lf 12819193999) (lf 7084261376612771282968) (lf 12819193999) (lf 12819193999)) (node (lf 8560262138234951729288) (lf 7822347334334842257472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960348811304) (lf 9445795890026731372552) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5436219407) (lf 3318163) (lf 882808885621522488) (lf 5436219407)) (node (lf 93091568025198314593337364) (lf 8265096191712208519192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858317001) (lf 1071979316391034894) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 8560081965106489327636) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627467) (lf 900827138058944536) (lf 8781713142954398154832) (lf 12550627467)) (node (lf 1548349) (lf 8265069173412979130398) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 1004406082808283184) (lf 1777877) (lf 1777877)) (node (lf 16577880243) (lf 9445525689442251440164) (lf 16577880243) (lf 16577880243))) (node (node (lf 31339370061863) (lf 1008913531129298998) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691421873) (lf 1144026463994478644) (lf 106115691421873) (lf 106115691421873)) (node (lf 843877) (lf 8707529810309797806088) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 8560136018197622521894) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4899020805) (lf 3424565) (lf 9445579739234849751088) (lf 4899020805)) (node (lf 532529) (lf 9371702677753190219800) (lf 532529) (lf 532529)) (node (lf 12249124497688531386436) (lf 8265060189303468556360) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8855486620552901755048) (lf 8560054940210190172174) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981059645083369476) (lf 3342697) (lf 1098992666072973368) (lf 10182981059645083369476)) (node (lf 1107989974220161190) (lf 8264898036627138740254) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942163) (lf 1004399484933111844) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 1098959680723943444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999903581552427150) (lf 878301993499017246) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956091) (lf 1008898681950601256) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 122607492333618) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023655) (lf 1098968476816965668) (lf 2023655) (lf 2023655))) (node (node (lf 89464347826477860678565896) (lf 900825489529700416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46734412128261) (lf 7527136373262611120182) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 8707610875103090622472) (lf 1925315) (lf 1925315)) (node (lf 70927023743041) (lf 7674638261661448142890) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 7674692304856976687146) (lf 1335431)) (node (lf 10994736881380117200906) (lf 954875282128011340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503794375) (lf 8855301948771138011194) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 9445534681248343408648) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3178821) (lf 9445795912016963928112) (lf 5033517067)) (node (lf 133603213631667) (lf 9371765728147973521432) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967755) (lf 9371954907919625748556) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194637) (lf 8781587005880947834894) (lf 7584194637) (lf 7584194637))) (node (node (lf 12282224791) (lf 3187075) (lf 8560226102284798001212) (lf 12282224791)) (node (lf 1531963) (lf 7822239229252087496734) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 122606687027238) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 747687701855387684) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351717) (lf 1008898686447255592) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 8265069178910537269288) (lf 12819325111) (lf 12819325111)) (node (lf 8389402717) (lf 1062972120223285308) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 8707800041680603316260) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 9003056036550084984874) (lf 10000343173)) (node (lf 12819243179) (lf 123156242071648) (lf 12819243179) (lf 12819243179)) (node (lf 110514274869385) (lf 7600959383852160712768) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 7674701293364533772296) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3457359) (lf 8707718984583891894322) (lf 113810124955787)) (node (lf 64324987412501) (lf 8265042148516679974936) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223439) (lf 950362884595482632) (lf 6510223439) (lf 6510223439)) (node (lf 69826438324303) (lf 765693304271880212) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118757524668552) (lf 734173610880778264) (lf 8781532989073698357310) (lf 118757524668552)) (node (lf 105015911276699) (lf 8855301933377975222302) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 1062965521945559082) (lf 2023623) (lf 2023623)) (node (lf 9445818464107210014928) (lf 9002776810074652622884) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11342766215) (lf 123158389325876) (lf 11342766215) (lf 11342766215)) (node (lf 4362592313) (lf 927847081589604404) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 1099008065611399276) (lf 2089183) (lf 2089183)) (node (lf 114852675792889672658419804) (lf 8560081975002093977638) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 1044931877552980016) (lf 9597689991)) (node (lf 16040583335) (lf 7822131139562495524888) (lf 16040583335) (lf 16040583335)) (node (lf 5302231115) (lf 9371873836529263165504) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 6493992582353198022670) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 663601) (lf 3490145) (lf 1071960072789655608) (lf 663601)) (node (lf 31339772796967) (lf 1008889887736987672) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 1004399483859370004) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 9445525680646158417940) (lf 16175194319) (lf 16175194319))) (node (node (lf 1548437) (lf 1008913529116033048) (lf 8781713156148537688168) (lf 1548437)) (node (lf 4094124085) (lf 8855392005370522796062) (lf 4094124085) (lf 4094124085)) (node (lf 15101272217) (lf 950373882396278832) (lf 15101272217) (lf 15101272217)) (node (lf 64329148440629) (lf 7674647265562168016932) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 57728185999399) (lf 107214598537270) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624304816) (lf 116556554731572) (lf 106115624304816) (lf 106115624304816)) (node (lf 942187) (lf 6936714436824497684488) (lf 942187) (lf 942187)) (node (lf 140204578889967) (lf 8707718977986822127654) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 79791760605869319544422404) (lf 3522871) (lf 7674728336952530599984) (lf 79791760605869319544422404)) (node (lf 62126769446953) (lf 900803493190074392) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758980293) (lf 927851482723237960) (lf 13758980293) (lf 13758980293)) (node (lf 7449960491) (lf 8707655914397899292686) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876933) (lf 3244399) (lf 1071986461069115448) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 819741997224329246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 122606552809508) (lf 1728659) (lf 1728659)) (node (lf 70926084186217) (lf 8560136008302017871892) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6509813785) (lf 864777994370547742) (lf 6509813785) (lf 6509813785)) (node (lf 34638576148511) (lf 7084387486198430908456) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 1153037515030003762) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 7674692301558441803812) (lf 17114783975) (lf 17114783975))) (node (node (lf 97318121824393) (lf 927848738507571264) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747322053) (lf 8855301946572114755638) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 6936741458422261956616) (lf 1597603) (lf 1597603)) (node (lf 70926889394241) (lf 9002803834970951778346) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 155653) (lf 141304358904001) (lf 9002812842170206535722) (lf 155653)) (node (lf 128104447385737) (lf 1008911876090257472) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 927841587118587958) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 9445498652451324379144) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 3391803) (lf 8560226095687728234544) (lf 110511187370117)) (node (lf 16174817457) (lf 1080947480969248792) (lf 16174817457) (lf 16174817457)) (node (lf 14832738501) (lf 1080973870054113352) (lf 14832738501) (lf 14832738501)) (node (lf 16846282987) (lf 7231970431693979353102) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3441009) (lf 7674701321951836094524) (lf 1237015)) (node (lf 35737953558553) (lf 927828389891833886) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 1004417077119418404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 9445615752638705991700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 794649) (lf 1008913529518686238) (lf 794649) (lf 794649)) (node (lf 11732696719620923899934) (lf 8265006128515753967656) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1826971) (lf 129749620514872) (lf 1826971) (lf 1826971)) (node (lf 17249001705) (lf 9445579732637779984420) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1335443) (lf 3260687) (lf 9445579735936314867754) (lf 1335443)) (node (lf 4094042155) (lf 1008919577168183374) (lf 4094042155) (lf 4094042155)) (node (lf 8486430125394151096454) (lf 8855355991966666555450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 1062924286098341896) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3342661) (lf 936846584397103154) (lf 11476787339)) (node (lf 1089973376418857106) (lf 837753101896597528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191291231262545068174) (lf 1144027563506499662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 6567779561946705330196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825410069) (lf 3441021) (lf 8707908141265799938108) (lf 3825410069)) (node (lf 67624193450027) (lf 7084387480700872769566) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777875) (lf 950356289807319082) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 8781397866791225835556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125355601207458) (lf 100066497314868) (lf 125355601207458) (lf 125355601207458)) (node (lf 140200551866527) (lf 1080956277868068904) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 1062965523287736382) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 9003074047650059616292) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1613957) (lf 3260709) (lf 801737494453698608) (lf 1613957)) (node (lf 16040468647) (lf 131954482577520) (lf 16040468647) (lf 16040468647)) (node (lf 119310502109321) (lf 9371846814931498893376) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 8560226073697495678984) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13892837519) (lf 3359063) (lf 8707908135768241799218) (lf 13892837519)) (node (lf 64325255864357) (lf 8265060162915189489688) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1004417075240370184) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573198) (lf 9002776801278559600660) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1269907) (lf 107212584681496) (lf 9002947964452679057476) (lf 1269907)) (node (lf 138001260109995) (lf 8855337962174994251806) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 7010555471708161441828) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 127005875298439) (lf 139648916504628) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575929) (lf 1144019866924613684) (lf 4362575929) (lf 4362575929)) (node (lf 141302345474257) (lf 6272532570977943535624) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792886373586534460) (lf 936839987327336486) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 7010609521500759752752) (lf 11208351879)) (node (lf 1071953479747289230) (lf 756688303771942936) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 13893197963) (lf 8855446067257749012544) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 8707601871202370748430) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3309923) (lf 1071961172301299768) (lf 12013707411)) (node (lf 34638307680295) (lf 756691602306826270) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353737) (lf 1099000914557960212) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 8707664924895688933396) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 89620399226904) (lf 9445831973799331790956) (lf 1302559)) (node (lf 8389140541) (lf 9371954882630858309662) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 1062972119417978928) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 846766893926121508) (lf 16443547861) (lf 16443547861))) (node (node (lf 31338833158153) (lf 1008908582051905594) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441906352) (lf 1144046255204073524) (lf 140750441906352) (lf 140750441906352)) (node (lf 1876163) (lf 8781388844198808289288) (lf 1876163) (lf 1876163)) (node (lf 9445881518900173848766) (lf 8707908129171172032550) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 17248821441) (lf 1044928579018096682) (lf 1106053)) (node (lf 8560081976655523119240) (lf 105564056027200) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412634141899923931268) (lf 9371954895824997842998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 7674638242969750470664) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3244351) (lf 9445669811227397324848) (lf 900803497552822404)) (node (lf 32439284441139) (lf 7084369463003828371480) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 927853681746493516) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 8781496933888400261134) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893331) (lf 3391859) (lf 9002866895261339729980) (lf 10268893331)) (node (lf 31339638497305) (lf 86869740519454) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704470204565) (lf 1071972720797663268) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926083956785) (lf 8781695095570539806740) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 319523) (lf 107212987924510) (lf 319523) (lf 319523)) (node (lf 140200686117051) (lf 7527172394363048755240) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056395) (lf 134155384815672) (lf 2056395) (lf 2056395)) (node (lf 17248887001) (lf 9002866882067200196644) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 8560172049193664806954) (lf 1409359877)) (node (lf 7315365931) (lf 1144027565989544014) (lf 7315365931) (lf 7315365931)) (node (lf 44535120437257) (lf 8855446063959214129210) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7674692286165279014920) (lf 7449927719) (lf 7449927719))) (node (node (lf 1679499) (lf 3490121) (lf 7010609522600271380530) (lf 1679499)) (node (lf 31339638579221) (lf 7600923333064909127704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1080980467123880020) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 7231862348601457147924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84122774184073) (lf 3359103) (lf 8781713131959281877052) (lf 84122774184073)) (node (lf 105016045559963) (lf 837756400431480862) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777815) (lf 950362886877184042) (lf 1777815) (lf 1777815)) (node (lf 141303419347153) (lf 765702100364902436) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1368103) (lf 107215269134388) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1008906378532012084) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 1044951125986181200) (lf 1810637) (lf 1810637)) (node (lf 16846250171) (lf 6494019617145101828134) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8707664940288851722288) (lf 1105927)) (node (lf 12819194023) (lf 711652307498156056) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443769540) (lf 8855355995265201438784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040680) (lf 9445669789237164769288) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435940873) (lf 3391835) (lf 9445795913116475555890) (lf 5435940873)) (node (lf 64325524299797) (lf 8855364980474223640600) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510223433) (lf 1004406080526581774) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090831) (lf 6936768486617095995412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671579275) (lf 878304192119652376) (lf 8707908152260916215888) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 8855355976573503766558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 846773492539424816) (lf 5973286937) (lf 5973286937)) (node (lf 111830139851395719213236274) (lf 8707655926492527198244) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31338833174565) (lf 878307492667850806) (lf 31338833174565) (lf 31338833174565)) (node (lf 8657575993) (lf 954875276826345524) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942040) (lf 6272559592575707807752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 115457138711704186634616894) (lf 7010609516003201613862) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 8707709976285125509168) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 8264898033328603856920) (lf 4362477609) (lf 4362477609)) (node (lf 59928551710789) (lf 9372026958916594040896) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145129) (lf 765690005736996878) (lf 16175145129) (lf 16175145129))) (node (node (lf 1220629) (lf 3228009) (lf 1044949469739221048) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 7527028273677414498334) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1080987069898670280) (lf 950352990869733412) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 855765297222058004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999886538786652302) (lf 89620801290270) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 819747494782468136) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 1153037514895786032) (lf 679963) (lf 679963)) (node (lf 8523800631) (lf 1044925280483213348) (lf 8523800631) (lf 8523800631))) (node (node (lf 57728186064937) (lf 107214866972730) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 837769594571014198) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 6936723444023752441864) (lf 1892547) (lf 1892547)) (node (lf 70927023841377) (lf 6936768498711723900970) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1153014971685601322) (lf 1597573)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 7600923351756606799930) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 6936777487219280986120) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294652502148) (lf 3408193) (lf 9445777897618454413360) (lf 900812294652502148)) (node (lf 92487031301390908245950482) (lf 8264961083723387158552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 9371900864724097204300) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 7674728318260832927758) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671546515) (lf 3277173) (lf 8707746011679214305340) (lf 10671546515)) (node (lf 11511025036863824265240) (lf 7379517371482252951582) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002017000365523092) (lf 1153044111160246308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 9445831925420820168724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368227) (lf 819747502097350696) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 7822338313941447966760) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1044951124644003900) (lf 1810525) (lf 1810525)) (node (lf 135256306680024) (lf 8707745998485074772004) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 9002947950159027896362) (lf 4630683653)) (node (lf 7315365925) (lf 116561319788628) (lf 7315365925) (lf 7315365925)) (node (lf 99135164195684672269221896) (lf 9372026955618059157562) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 9002857859474782650376) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301854223) (lf 3490125) (lf 9002857882564526833714) (lf 5301854223)) (node (lf 64325524299827) (lf 864774699660869656) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434569) (lf 1144037459111149664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 9445471637450629873684) (lf 1957999) (lf 1957999))) (node (node (lf 118757524684948) (lf 3473791) (lf 9445831947411052724284) (lf 118757524684948)) (node (lf 103916399583387) (lf 7600923336363444011038) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 950373881993625642) (lf 1827015) (lf 1827015)) (node (lf 141303419314353) (lf 8560054952304818077732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88859811120682653817520134) (lf 113262784528436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592317) (lf 102262903357492) (lf 4362592317) (lf 4362592317)) (node (lf 778271) (lf 1062977069569114216) (lf 778271) (lf 778271)) (node (lf 70926889558077) (lf 792724797640802342) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 846773490995888176) (lf 4764803079)) (node (lf 16040583339) (lf 7379409281792660979736) (lf 16040583339) (lf 16040583339)) (node (lf 8560262142083443769480) (lf 8265069192104676802624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960214593576) (lf 9445831918823750402056) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 401417) (lf 3375457) (lf 936852081955274808) (lf 401417)) (node (lf 93091568025198314593222676) (lf 8855392002071987912728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085573325) (lf 1004392886789505044) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 8707655917696434176020) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269909) (lf 927848735823216664) (lf 9445795929609149972560) (lf 1269909)) (node (lf 35738222026805) (lf 927828392979054622) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564368537) (lf 950363986791481392) (lf 14564368537) (lf 14564368537)) (node (lf 16846315699) (lf 801730897383931940) (lf 16846315699) (lf 16846315699))) (node (node (lf 26940786663433) (lf 1080963977066709046) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744829) (lf 1008919572671742004) (lf 141300197744829) (lf 141300197744829)) (node (lf 876645) (lf 6272631650169745866760) (lf 876645) (lf 876645)) (node (lf 141304358985967) (lf 8707709970787567370278) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2751668233) (lf 3506485) (lf 8707718983484380266544) (lf 2751668233)) (node (lf 7583834161) (lf 819738698689445912) (lf 7583834161) (lf 7583834161)) (node (lf 12249124504285802504266) (lf 8855355999663247949896) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1925227) (lf 8707628892800135020558) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645284720644) (lf 3195245) (lf 1153035862406725688) (lf 10182981059645284720644)) (node (lf 1107989974220161174) (lf 8855193846986918133790) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1745107) (lf 950357388916310052) (lf 1745107) (lf 1745107)) (node (lf 70926084202577) (lf 1153002877057695764) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 8191210140077751713934) (lf 837759151492251678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 7084369471799921393704) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 1004407182454145074) (lf 1827037) (lf 1827037)) (node (lf 2023607) (lf 1153011673150717988) (lf 2023607) (lf 2023607))) (node (node (lf 97318121824421) (lf 918839888039215168) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 9445480638052814864392) (lf 1925283) (lf 1925283)) (node (lf 70927023611969) (lf 8560081977201117233194) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8560136020396645777450) (lf 1597575)) (node (lf 12550758539) (lf 954875284275494988) (lf 12550758539) (lf 12550758539)) (node (lf 13490512007) (lf 864793391358541882) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 846751500763332616) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171595) (lf 3195205) (lf 9445804919216218685488) (lf 1171595)) (node (lf 133603213598867) (lf 7084387477402337886232) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967751) (lf 1144026463994871884) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792429645) (lf 9445669792535699652622) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159239) (lf 3219847) (lf 8707800054874742849596) (lf 12282159239)) (node (lf 34638710399027) (lf 8264961087021922041886) (lf 34638710399027) (lf 34638710399027)) (node (lf 680007) (lf 1004406082137194534) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 6936723459416915230756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557105701) (lf 1008913530189774888) (lf 3557105701) (lf 3557105701)) (node (lf 105015911309471) (lf 8855364989270316662824) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 1153024867290472508) (lf 6241820749) (lf 6241820749)) (node (lf 8523849851) (lf 9002947946860493013028) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 8781713122063677227050) (lf 11074084997)) (node (lf 11879669903) (lf 123158389555296) (lf 11879669903) (lf 11879669903)) (node (lf 114912455614601) (lf 7822320312737077985344) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 8560145008904202862600) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3391829) (lf 8781505960878864318514) (lf 13892706443)) (node (lf 33538930286629) (lf 8855337958876459368472) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583965263) (lf 1004406080123928584) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291535) (lf 7231889370199221420052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080595987) (lf 878288798956634136) (lf 8560226103384309628990) (lf 2080595987)) (node (lf 138001528610995) (lf 864777998195752990) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 1062972119015325738) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014896) (lf 9445498667844487168036) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15503532199) (lf 131952334995508) (lf 15503532199) (lf 15503532199)) (node (lf 70922862583865) (lf 954868679756480564) (lf 70922862583865) (lf 70922862583865)) (node (lf 1826975) (lf 1099008066416705644) (lf 1826975) (lf 1826975)) (node (lf 114852675792889672658419772) (lf 8707655927592038826022) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 1062946276330897456) (lf 10134560903)) (node (lf 16040386703) (lf 8264852997332330070040) (lf 16040386703) (lf 16040386703)) (node (lf 13893214411) (lf 8265096213702441074752) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 738668407972724750) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225023082331226120) (lf 3514795) (lf 1098981670956531768) (lf 1225023082331226120)) (node (lf 34638441930791) (lf 9371954879332323426328) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353743) (lf 122605479067668) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 801722101290909716) (lf 17114718443) (lf 17114718443))) (node (node (lf 1810581) (lf 1080947480969109528) (lf 9445795942803289505896) (lf 1810581)) (node (lf 68723570860085) (lf 954849990743326750) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777865) (lf 1004417077924724784) (lf 1777865) (lf 1777865)) (node (lf 68727329169461) (lf 8707664933691781955620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 57727112241161) (lf 1144014371850010678) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151792) (lf 1080987063388209204) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 7010501413119470108680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 7674728331454972461094) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 92919001325703) (lf 3178809) (lf 8560172052492199690288) (lf 92919001325703)) (node (lf 7583703081) (lf 918817891967991832) (lf 7583703081) (lf 7583703081)) (node (lf 15906480331) (lf 8265096218100487585864) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 6936777490517815869454) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 3285391) (lf 1099008059235991608) (lf 14295441557)) (node (lf 35737953558581) (lf 837756396002246686) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 950362886474530852) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 8707709960891962720276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 532511) (lf 878307491057238046) (lf 532511) (lf 532511)) (node (lf 69823216705591) (lf 7379562412976084877352) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 1153044112099770418) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 8560136017098110894116) (lf 17114783927) (lf 17114783927))) (node (node (lf 128104984289447) (lf 954868685058244672) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907840344261) (lf 864791192335286326) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 7231889363602151653384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926084087873) (lf 9445525692740786323498) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 90119) (lf 141304358772929) (lf 846770192461004842) (lf 90119)) (node (lf 128104984289417) (lf 1008913531800387648) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747289221) (lf 954863184882860086) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 792708304966385672) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3440955) (lf 8707800048277673082928) (lf 110512261111941)) (node (lf 132504104607913) (lf 83571205636120) (lf 132504104607913) (lf 132504104607913)) (node (lf 15906480325) (lf 1144024264971616328) (lf 15906480325) (lf 15906480325)) (node (lf 16040943819) (lf 7674692289463813898254) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691192343) (lf 3457393) (lf 8560145037491505184828) (lf 3691192343)) (node (lf 31339772715033) (lf 954849988058710046) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726246480931749908) (lf 1044957720103157796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084153425) (lf 9002947938064399990804) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6510092313) (lf 1080953531370700830) (lf 6510092313) (lf 6510092313)) (node (lf 106115691405495) (lf 8855301938875533361192) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 129756532932664) (lf 1728715) (lf 1728715)) (node (lf 17248985321) (lf 7674701308757696561188) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597587) (lf 3293455) (lf 7674701312056231444522) (lf 1597587)) (node (lf 7315267627) (lf 1008919579315667022) (lf 7315267627) (lf 7315267627)) (node (lf 1646665) (lf 918836586887086138) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1152996279987929096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3375433) (lf 1062947375842525234) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 9371783742546483036184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297806) (lf 8855446078252865290324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 738671706507608084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31337759285257) (lf 3473789) (lf 8781695117560772362300) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 7600896314765679738910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827033) (lf 1004399485335765034) (lf 1827033) (lf 1827033)) (node (lf 141303419347177) (lf 9445480653445977653284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1026913085091496068) (lf 107214597963828) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819292319) (lf 9372026945722454507560) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 950373883738456132) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 9445795905419894161444) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 6936777509209513541680) (lf 11074183301)) (node (lf 12819243151) (lf 1144046257687216240) (lf 12819243151) (lf 12819243151)) (node (lf 128106595131529) (lf 7600977398250670227520) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 8707800026287440527368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 927828394254614662) (lf 3408215) (lf 8781695112063214223410) (lf 927828394254614662)) (node (lf 64325255864341) (lf 8855355973274968883224) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 1004392886386851854) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541540430) (lf 9445498659048394145812) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269899) (lf 819744752580083736) (lf 9445669822222513602628) (lf 1269899)) (node (lf 7010609527555859234970) (lf 9371846796239801221150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 1153037514493132842) (lf 5973385241) (lf 5973385241)) (node (lf 1990771) (lf 7231916400593078714404) (lf 1990771) (lf 1990771))) (node (node (lf 8486322021408760414342) (lf 139651063988276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575921) (lf 927851479636181044) (lf 4362575921) (lf 4362575921)) (node (lf 141302345441489) (lf 6936615357632695353352) (lf 141302345441489) (lf 141302345441489)) (node (lf 2089087) (lf 1044926379994841126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 7231970450385677025328) (lf 13355835527)) (node (lf 1071961176731336846) (lf 6715371531134182948888) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15772246155) (lf 1008911877969543232) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 9445471634152094990350) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3342691) (lf 1098982770468175928) (lf 12013723795)) (node (lf 34638307581975) (lf 6715371534432717832222) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322191048) (lf 1153037513016737812) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 9002812830075578630164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4228112411) (lf 107212585271320) (lf 4228112411) (lf 4228112411)) (node (lf 8389107765) (lf 1080950780309930014) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 1071972721602969648) (lf 761883) (lf 761883)) (node (lf 134706416615636) (lf 855774093315080228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57728185999397) (lf 1008913531397734458) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 139646433460276) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9445471630853560107016) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 9445795906519405789222) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 141303419248833) (lf 1062942977796014122) (lf 1138821)) (node (lf 1044928033423917192) (lf 107215269625920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 1144014369366966326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 8560081958509419560968) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 3277119) (lf 8707908134668730171440) (lf 900812293645844612)) (node (lf 63225878470707) (lf 7527091320773662916632) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806791) (lf 8265096220299510841420) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 9002857862773317533710) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671562903) (lf 3424627) (lf 9445588753031174275132) (lf 10671562903)) (node (lf 35737953443865) (lf 1144001175226843166) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 1098994318561935396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991998988336) (lf 8781713109969049321492) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 352291) (lf 1144003926154002462) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 8265042157312772997160) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 140752454680632) (lf 1663131) (lf 1663131)) (node (lf 1153056760913527000) (lf 9445588739837034741796) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 9445615764733333897258) (lf 2483101701)) (node (lf 4094042149) (lf 1144027568137027662) (lf 4094042149) (lf 4094042149)) (node (lf 57730333745221) (lf 1008908579434659898) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 8560136001704948105224) (lf 6912794663) (lf 6912794663))) (node (node (lf 1679493) (lf 3375437) (lf 7674692309255023198258) (lf 1679493)) (node (lf 64325255864371) (lf 7822284261949826400280) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 1144030862041382996) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957302051020) (lf 7674584206371291693076) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 119307280490633) (lf 3383707) (lf 9003074060844199149628) (lf 119307280490633)) (node (lf 138001528627387) (lf 9371783745845017919518) (lf 138001528627387) (lf 138001528627387)) (node (lf 1728711) (lf 1004406082405629994) (lf 1728711) (lf 1728711)) (node (lf 141303419347121) (lf 6936741473815424745508) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10846928731713944436742) (lf 109962102112308) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9371810785588751548574) (lf 100063880069172) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 794719) (lf 1044957723055947856) (lf 794719) (lf 794719)) (node (lf 1144052310303654074) (lf 6936741474914936373286) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 8781451916583824146480) (lf 1006706695)) (node (lf 11476983951) (lf 6715326495137909162008) (lf 11476983951) (lf 11476983951)) (node (lf 7969930299079227113608) (lf 918839885421969472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 8707908112678497615880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 401423) (lf 3473755) (lf 9445831941913494585394) (lf 401423)) (node (lf 64324987297813) (lf 927825094444171288) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 950373880114577422) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 7231916391796985692180) (lf 16175194347) (lf 16175194347))) (node (node (lf 12550660251) (lf 864780748853870616) (lf 8781695128555888640080) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 918821193724297246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272277) (lf 950362887279837232) (lf 15101272277) (lf 15101272277)) (node (lf 16846332147) (lf 8781442902787499622436) (lf 16846332147) (lf 16846332147))) (node (node (lf 22542605918217) (lf 927848737836482614) (lf 22542605918217) (lf 22542605918217)) (node (lf 8657575985) (lf 1008918473160097844) (lf 8657575985) (lf 8657575985)) (node (lf 1153045214564942032) (lf 6936642379230459625480) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138711704186097745982) (lf 7231970444888118886438) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3277107) (lf 8781496952580097933360) (lf 1122313)) (node (lf 401449) (lf 8855193843688383250456) (lf 401449) (lf 401449)) (node (lf 59928820162629) (lf 1144019866925105216) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 6936741461720796839950) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801155093) (lf 3260777) (lf 1062963868517138488) (lf 46732801155093)) (node (lf 135801968418983) (lf 7600815249972386922526) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 1004396186398179364) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202601) (lf 936830091722686484) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 999903581552459926) (lf 107212987334686) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244535) (lf 864783491727261736) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 1153044111965552688) (lf 1007691) (lf 1007691)) (node (lf 2023667) (lf 1062939679261130788) (lf 2023667) (lf 2023667))) (node (node (lf 57727649128457) (lf 1144016570873266234) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 9371783759039157452854) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515)) (node (lf 70927023841345) (lf 7010555475006696325162) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 7010609518202224869418) (lf 1138823)) (node (lf 3959775243) (lf 1008916280780783688) (lf 3959775243) (lf 3959775243)) (node (lf 5302181895) (lf 7822284280641524072506) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 7674647250169005228040) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3522881) (lf 8781713125362212110384) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 8855256894083166552088) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 8855446073854818779212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 8560226076996030562318) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282159251) (lf 3252619) (lf 8781532987974186729532) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 7527091324072197799966) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 729159) (lf 950352991003951142) (lf 729159) (lf 729159)) (node (lf 141303419363565) (lf 6272640672762163413028) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1400995) (lf 837761900606865448) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 8265060171711282511912) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 1044957721713770556) (lf 6510321749) (lf 6510321749)) (node (lf 140753999036632) (lf 9002893903664964468772) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 9445669807928862441514) (lf 4630814725)) (node (lf 1351139265865973796) (lf 1080987066810892384) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 99135754527527676485877768) (lf 1144016568390221882) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 9445579717244617195528) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067773902854) (lf 3359055) (lf 9445579740334361378866) (lf 9961593097067773902854)) (node (lf 29140480991253) (lf 9371810764144247308312) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 1144046255204171888) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 6494019607249497178132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 972861642219094152) (lf 3506559) (lf 7674728344649111994430) (lf 972861642219094152)) (node (lf 138001394393259) (lf 7822284265248361283614) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 1004417077522071594) (lf 2023647) (lf 2023647)) (node (lf 132506789224625) (lf 8707628904894762926116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10847144912192639614982) (lf 116559171977268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 70922862583869) (lf 900825483422728244) (lf 70922862583869) (lf 70922862583869)) (node (lf 1843423) (lf 1071984268823871592) (lf 1843423) (lf 1843423)) (node (lf 70926889492541) (lf 6936768496512700645414) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2617368583) (lf 3375401) (lf 855780690384846896) (lf 2617368583)) (node (lf 16040419471) (lf 7526983234382605828120) (lf 16040419471) (lf 16040419471)) (node (lf 8560262142083443753096) (lf 8855365002464456196160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145191) (lf 6936642382528994508814) (lf 16175145191) (lf 16175145191))) (node (node (lf 663561) (lf 3408225) (lf 1044938474622779448) (lf 663561)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 950352989795991572) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 8781442893991406600212) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12684845205) (lf 954870333587488792) (lf 9445804936808404729936) (lf 12684845205)) (node (lf 4362575931) (lf 9371873817837565493278) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 950367285326413872) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 6936777502612443775012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57727649128487) (lf 1080971125167358006) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744817) (lf 113258019799092) (lf 141300197744817) (lf 141300197744817)) (node (lf 876647) (lf 6493992579054663139336) (lf 876647) (lf 876647)) (node (lf 141304358985919) (lf 8781496947082539794470) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4899151881) (lf 3408183) (lf 9002866888664269963312) (lf 4899151881)) (node (lf 925745) (lf 837753097467363352) (lf 925745) (lf 925745)) (node (lf 12249124504285802504260) (lf 8265069196502723313736) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449976939) (lf 6936768483318561112078) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 3162479) (lf 1062977062656868408) (lf 10268876947)) (node (lf 1107986125593821334) (lf 756691607138664478) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728707) (lf 1004400584444756004) (lf 1728707) (lf 1728707)) (node (lf 70926084202545) (lf 7010609506107596963860) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 253977) (lf 878304192522305566) (lf 253977) (lf 253977)) (node (lf 69823350956087) (lf 7600878305864728363048) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 1098994319501459506) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 7010609514903689986084) (lf 17114783987) (lf 17114783987))) (node (node (lf 92919941079177) (lf 918841539252813888) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 6494019600652427411464) (lf 1990851) (lf 1990851)) (node (lf 70926889525345) (lf 8707655929791062081578) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 8707709972986590625834) (lf 1204363)) (node (lf 15772115115) (lf 1008918479804039244) (lf 15772115115) (lf 15772115115)) (node (lf 15503843527) (lf 9371810782835944980538) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 855758700152291336) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269899) (lf 3227973) (lf 9445831940813982957616) (lf 1269899)) (node (lf 837769598262853778) (lf 7527109335172172431384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967695) (lf 8855446074954330406990) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 8707908115977032499214) (lf 7315693645) (lf 7315693645))) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 8781587031169715273788) (lf 6715326495144419672198)) (node (lf 34638710399019) (lf 8855256897381701435422) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 950373881725190182) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 7674593222366639472676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6778429477) (lf 1080956280485314600) (lf 6778429477) (lf 6778429477)) (node (lf 140200551866551) (lf 8855446054063609479208) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 1153037515701092412) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 9445669804630327558180) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 9003074050948594499626) (lf 13221568645)) (node (lf 16040468651) (lf 1144037461594194016) (lf 16040468651) (lf 16040468651)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 9445588724443871952904) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3424597) (lf 9445588747533616136242) (lf 10671480967)) (node (lf 33538930286613) (lf 900803496679899160) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750395977) (lf 936823494854443016) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834702) (lf 7674611227969055965204) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080595979) (lf 756694357796782104) (lf 8707800055974254477374) (lf 2080595979)) (node (lf 105015911211163) (lf 9371810767442782191646) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 1071972721200316458) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 6567833613938326896676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282290311) (lf 131954482479156) (lf 12282290311) (lf 12282290311)) (node (lf 4362592305) (lf 1008911876090232884) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1153051261139943532) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 9445525690541763067942) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3260715) (lf 1071953475719856176) (lf 11208302727)) (node (lf 16040583311) (lf 8855148807692109463576) (lf 16040583311) (lf 16040583311)) (node (lf 15772262603) (lf 8855392024062220468288) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 6936714440123032567822) (lf 15638257833) (lf 15638257833))) (node (node (lf 1204243) (lf 3162467) (lf 1153024867290284088) (lf 1204243)) (node (lf 34638441930775) (lf 1080947481775046680) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085556937) (lf 1004417076045676564) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 6936777493816350752788) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607381) (lf 1080953530968047640) (lf 9445804950002544263272) (lf 14832607381)) (node (lf 8389107771) (lf 9371900839435329765406) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1044951123838697520) (lf 14564270233) (lf 14564270233)) (node (lf 13724904574675183108148) (lf 8781451909986754379812) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31339370061861) (lf 864793393975787578) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441922748) (lf 123153624596532) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 7674584199774221926408) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 8560226090190170095654) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187370119) (lf 3211577) (lf 8707746005082144538672) (lf 110511187370119)) (node (lf 7583834161) (lf 927825091356950552) (lf 7583834161) (lf 7583834161)) (node (lf 14027432133) (lf 8855446071655795523656) (lf 14027432133) (lf 14027432133)) (node (lf 16846266603) (lf 846754799298215950) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235077) (lf 3342703) (lf 1153051255569743928) (lf 117108257235077)) (node (lf 31339772813353) (lf 864777994169122846) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135043605) (lf 1004406082002976804) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 9002857866071852417044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 794655) (lf 927848736225869854) (lf 794655) (lf 794655)) (node (lf 69823216705567) (lf 7527136365566029725736) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827027) (lf 122608163455032) (lf 1827027) (lf 1827027)) (node (lf 16577781943) (lf 8707709969688055742500) (lf 16577781943) (lf 16577781943))) (node (node (lf 128104447402121) (lf 954870336271843392) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 9371810780636921724982) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7674611221371986198536) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 801734195918815274) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 155655) (lf 17248952545) (lf 882798990016839722) (lf 155655)) (node (lf 792726454291169416) (lf 1080969474624847936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412670172896167502018) (lf 8855446061760190873654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 6936768480020026228744) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 3506491) (lf 8781587024572645507120) (lf 110512261243017)) (node (lf 131954281685160) (lf 1143997876691959832) (lf 131954281685160) (lf 131954281685160)) (node (lf 15906611405) (lf 8265069198701746569292) (lf 15906611405) (lf 15906611405)) (node (lf 16040943787) (lf 8560136005003482988558) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 3482023) (lf 8707718990081450033212) (lf 3691241495)) (node (lf 35737953542185) (lf 1008893184392462366) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704738771141) (lf 1062965521542905892) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084153393) (lf 9445669795834234535956) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 794689) (lf 1080971123556745246) (lf 794689) (lf 794689)) (node (lf 12953575611) (lf 864783495753891880) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 129757338239032) (lf 2056403) (lf 2056403)) (node (lf 17248985305) (lf 8707718976887310499876) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 8707718980185845383210) (lf 7158066364012550996100)) (node (lf 4093992997) (lf 1080977173353726030) (lf 4093992997) (lf 4093992997)) (node (lf 57729259987013) (lf 9371873833230728282170) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 7010609499510527197192) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3408201) (lf 1098976173398360114) (lf 11476885643)) (node (lf 33538930286643) (lf 7379562404179991855128) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125265038) (lf 1008922873085821012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 6936714443421567451156) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3825410057) (lf 3506557) (lf 9003056046445689634876) (lf 3825410057)) (node (lf 105016045559987) (lf 8264979101420431556638) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777863) (lf 950357389318963242) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 6494019616045590200356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1026913085091496068) (lf 102265520603188) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 17114325175) (lf 1144006672785571880) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1004417079266902084) (lf 14832804045) (lf 14832804045)) (node (lf 17114816699) (lf 9445804912619148918820) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 7010564485504485965872) (lf 13221666949)) (node (lf 16040583345) (lf 139651063988348) (lf 16040583345) (lf 16040583345)) (node (lf 128107132035209) (lf 7822338327135587500096) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 8781587002582412951560) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 122889) (lf 3424599) (lf 8781713126461723738162) (lf 122889)) (node (lf 33538661720085) (lf 918817895189413912) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965261) (lf 950352989393338382) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538450182222) (lf 6567833605142233874452) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1532059) (lf 878301993096364056) (lf 8707908145663846449220) (lf 1532059)) (node (lf 9224227824150620029098) (lf 7822338308443889827870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 950357389721616432) (lf 6510288969) (lf 6510288969)) (node (lf 8255348851) (lf 7674638258362913259556) (lf 8255348851) (lf 8255348851))) (node (node (lf 1384489) (lf 837769597188259894) (lf 1384489) (lf 1384489)) (node (lf 8657575997) (lf 1008916274136809524) (lf 8657575997) (lf 8657575997)) (node (lf 9445746397716005191888) (lf 7231763262812585050120) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023726655) (lf 1062940778772758566) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 7674692308155511570480) (lf 11208417415)) (node (lf 1071961176328683662) (lf 7084306412609045069848) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8634004080183119200394) (lf 9371954901322555981888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 6936723447322287325198) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013756563) (lf 3178857) (lf 1153025966801928248) (lf 12013756563)) (node (lf 65425170161703) (lf 7084306415907579953182) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080978823360118984) (lf 1153044110086504468) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202605) (lf 9445534687845413175316) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4228112399) (lf 1144003925751349272) (lf 4228112399) (lf 4228112399)) (node (lf 12953559227) (lf 9372026940224896368670) (lf 12953559227) (lf 12953559227)) (node (lf 680011) (lf 1098994319367241776) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 882795691481956388) (lf 2023543) (lf 2023543))) (node (node (lf 57727112224777) (lf 1080966176089964602) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 7084387493895012302902) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 6494001586253917896712) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 6567833617236861780010) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 1071950177184972842) (lf 1204357)) (node (lf 1044931881915957384) (lf 1144019869408149568) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8412670172895966150788) (lf 7379562422871689527354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 8707655911099364409352) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 8781695110963702595632) (lf 7379454317793297612932)) (node (lf 92484965266054652776169490) (lf 7600878297068635340824) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028331806735) (lf 8855392030659290234956) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 9445579720543152078862) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3178869) (lf 7674728343549600366652) (lf 10268893319)) (node (lf 94298575369917379513745432) (lf 6863008537417445982238) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8117540287063797563540) (lf 1099000915631702052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991730552880) (lf 9003074038853966594068) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 417827) (lf 1144021518340046878) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 8855337967672552390696) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 950373883201585212) (lf 2056347) (lf 2056347)) (node (lf 140753999134952) (lf 7674728330355460833316) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 8560226092389193351210) (lf 4630585349)) (node (lf 7315267621) (lf 1008922875703066708) (lf 7315267621) (lf 7315267621)) (node (lf 57729259970569) (lf 9371954898024021098554) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 8707709954294892953608) (lf 16040927463) (lf 16040927463))) (node (node (lf 13691338884) (lf 3391821) (lf 8560136024794692288562) (lf 13691338884)) (node (lf 33538661834789) (lf 8265006119719660945432) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434573) (lf 1080987064193646688) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307833233612) (lf 8707601874500905631764) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 84122707067016) (lf 3408255) (lf 9445795918614033694780) (lf 84122707067016)) (node (lf 103916399648939) (lf 7379562407478526738462) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023635) (lf 950363986388828202) (lf 2023635) (lf 2023635)) (node (lf 132507057660081) (lf 7010528450110397169700) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10847144912192706764834) (lf 112161125400628) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1581121) (lf 864793387331960884) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1062965524495695952) (lf 778319) (lf 778319)) (node (lf 70926889607277) (lf 8707628905994274553894) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 9002812845468741419056) (lf 1543577607)) (node (lf 16040419495) (lf 6862900447727854010392) (lf 16040419495) (lf 16040419495)) (node (lf 8560226109437932765320) (lf 9371864829330008408128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 9003074032256896827400) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 663567) (lf 3490139) (lf 855787287454646328) (lf 663567)) (node (lf 93091568025198314593337380) (lf 9371873814539030609944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7584096337) (lf 1004417075643023374) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 7674638249566820237332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550627475) (lf 878307490654584856) (lf 9445777915210640457808) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9371864810638310735902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 846773493344731184) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 9002803831672416895012) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727112241189) (lf 1008906383028650038) (lf 57727112241189) (lf 57727112241189)) (node (lf 96718788228421268288241712) (lf 112158508154932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564909264) (lf 7674512142180183867400) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138711701987074490430) (lf 7674692302657953431590) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4899020807) (lf 3375413) (lf 9002857881465015205936) (lf 4899020807)) (node (lf 7583703081) (lf 756688308603781144) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114947140) (lf 7600977402648716738632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 7674611224670521081870) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182836929063844724740) (lf 3309929) (lf 1071971067906097208) (lf 10182836929063844724740)) (node (lf 855784546461073558) (lf 7822176178857304195102) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 696403) (lf 950356289404665892) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1062930883168108564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459918) (lf 819744752982736926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 927833887449972776) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 116010422566962) (lf 1007643) (lf 1007643)) (node (lf 2089207) (lf 1071946878650089508) (lf 2089207) (lf 2089207))) (node (node (lf 57728185999369) (lf 1144021520219095098) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (node (lf 70927023743073) (lf 7231916403891613597738) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7231970447087142141994) (lf 1204359)) (node (lf 7181131819) (lf 1080973874818842696) (lf 7181131819) (lf 7181131819)) (node (lf 13893181639) (lf 8265006138411358617658) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 8707664918298619166728) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3547567) (lf 9003074054247129382960) (lf 2885804043)) (node (lf 102816619585683) (lf 819738703387082776) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 1008918475039309900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 8707800029585975410702) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671546503) (lf 3449251) (lf 9445615774628938547260) (lf 10671546503)) (node (lf 11511056563710483300376) (lf 7600878300367170224158) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 974937) (lf 1004399485067329574) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 6494001601647080685604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1466531) (lf 864783498371137576) (lf 1466531) (lf 1466531)) (node (lf 140200686117023) (lf 8855355982071061905448) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1062965523153518652) (lf 6510321741) (lf 6510321741)) (node (lf 140753864818904) (lf 8560226089090658467876) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 1122437) (lf 3473695) (lf 8707908131370195288106) (lf 1122437)) (node (lf 11879669927) (lf 1080987068958376032) (lf 11879669927) (lf 11879669927)) (node (lf 99135754527527676485861384) (lf 7527172407557188288576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 7231979435594699227144) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 3440975) (lf 7674701316454277955634) (lf 10671480971)) (node (lf 64324987412517) (lf 7600959361861928157208) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192783) (lf 950352988990685192) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 6567806583544469602324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118757524684936) (lf 3539327) (lf 8560172060188781084734) (lf 118757524684936)) (node (lf 105015911276715) (lf 8265006123018195828766) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 1044951123436044330) (lf 1826967) (lf 1826967)) (node (lf 141303419117745) (lf 8781415881189735350308) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282306727) (lf 123156241842228) (lf 12282306727) (lf 12282306727)) (node (lf 35738356228145) (lf 918839882200645684) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 1071986467847127148) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 7674638259462424887334) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 882802288551723056) (lf 4765048839)) (node (lf 12819161231) (lf 7600770210677578252312) (lf 12819161231) (lf 12819161231)) (node (lf 1663051) (lf 927847084676726848) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 6272631653468280750094) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219401) (lf 3473761) (lf 1062952873400696888) (lf 5436219401)) (node (lf 34638441930803) (lf 8855446045267516456984) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 950356288330924052) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 9002803822876323872788) (lf 17114734831) (lf 17114734831))) (node (node (lf 1548443) (lf 1008895936929988632) (lf 9445831958406169002064) (lf 1548443)) (node (lf 68723839311931) (lf 8265096195010743402526) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843417) (lf 1004410480854859824) (lf 1843417) (lf 1843417)) (node (lf 2007157) (lf 7010564478907416199204) (lf 2007157) (lf 2007157))) (node (node (lf 31338833174537) (lf 100066497888310) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728433) (lf 1008922871206674484) (lf 141300197728433) (lf 141300197728433)) (node (lf 942183) (lf 738665109437841416) (lf 942183) (lf 942183)) (node (lf 141304358887615) (lf 9445579733737291612198) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4899282953) (lf 3424567) (lf 9445588746434104508464) (lf 4899282953)) (node (lf 4362477609) (lf 864774695634239512) (lf 4362477609) (lf 4362477609)) (node (lf 14027432139) (lf 8855365006862502707272) (lf 14027432139) (lf 14027432139)) (node (lf 7315742763) (lf 7674638246268285353998) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408787) (lf 3211631) (lf 1071984262045827128) (lf 14295408787)) (node (lf 1107989974220062870) (lf 9371702681051725103134) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990867) (lf 116009483042852) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 7674692292762348781588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4362330137) (lf 864780749256523806) (lf 4362330137) (lf 4362330137)) (node (lf 69823350956063) (lf 8264961092519480180776) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 1099000916571226162) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 7231970443788607258660) (lf 16577880247) (lf 16577880247))) (node (node (lf 128104447402149) (lf 927847087293972544) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 765686707202113544) (lf 1990819) (lf 1990819)) (node (lf 70926889525313) (lf 8781442906086034505770) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 8781496949281563050026) (lf 1335435)) (node (lf 1053944578863022218) (lf 1080976073842098252) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 8265042167208377647162) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 936823494652919816) (lf 16443547845) (lf 16443547845))) (node (node (lf 1400971) (lf 3260741) (lf 846774590507515954) (lf 1400971)) (node (lf 1089973376620322978) (lf 8264979098121896673304) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717199) (lf 1008919574550937678) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389501005) (lf 6272631656766815633428) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 3391869) (lf 9002947960054632546364) (lf 1253401)) (node (lf 33539064487979) (lf 819742001921966110) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 1004417077253636134) (lf 581655) (lf 581655)) (node (lf 141303419363537) (lf 8560036937906308562980) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88255274414891845003001860) (lf 92369916493864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 1008898683830009896) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1153024867290570812) (lf 8389369933) (lf 8389369933)) (node (lf 8523833459) (lf 8707908128071660404772) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1220741) (lf 3195173) (lf 9445795908718429044778) (lf 1220741)) (node (lf 12819243175) (lf 1144037463741677664) (lf 12819243175) (lf 12819243175)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3473749) (lf 7674728338052042227762) (lf 113810124955783)) (node (lf 64325524332597) (lf 9371846792941266337816) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843418185) (lf 950373879711924232) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573222) (lf 8560054943508725055508) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3959676955) (lf 878294296514854936) (lf 9445795919713545322558) (lf 3959676955)) (node (lf 138001528610987) (lf 7822320294045380313118) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 1071979318270083114) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107209818288) (lf 792723698129174564) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15503646887) (lf 10939760692) (lf 15503646887) (lf 15503646887)) (node (lf 70922862583857) (lf 1080969471201902644) (lf 70922862583857) (lf 70922862583857)) (node (lf 8657838161) (lf 1153051261945249900) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672121417788) (lf 7674647266661679644710) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 1098975073886732336) (lf 13355786375)) (node (lf 855780697633505422) (lf 711652312329994264) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13758980235) (lf 954868682440998976) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 7010501416418004992014) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3422724115) (lf 3195235) (lf 936853181466918968) (lf 3422724115)) (node (lf 31339772698647) (lf 9372026936926361485336) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 1062965520469164052) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 7010564470111323176980) (lf 17114718415) (lf 17114718415))) (node (node (lf 1810621) (lf 1080947480969371672) (lf 9445831971600308535400) (lf 1810621)) (node (lf 4362575925) (lf 8855446048566051340318) (lf 4362575925) (lf 4362575925)) (node (lf 1777817) (lf 1044957720908464176) (lf 1777817) (lf 1777817)) (node (lf 13724936101521842143284) (lf 9002812838871671652388) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 26940786647049) (lf 878307492936286266) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151792) (lf 1144037459110920244) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 8707800042780114944038) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111943) (lf 3277113) (lf 9002893910262034235440) (lf 110512261111943)) (node (lf 12953460905) (lf 954846689523826712) (lf 12953460905) (lf 12953460905)) (node (lf 14832771277) (lf 1008916276016054344) (lf 14832771277) (lf 14832771277)) (node (lf 15906726091) (lf 936826793187803150) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 3375473) (lf 1153055653616320568) (lf 14295408773)) (node (lf 31339772813337) (lf 900806791724957726) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 1004410480049553444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186193) (lf 9445579723841686962196) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6510092319) (lf 954870333990141982) (lf 6510092319) (lf 6510092319)) (node (lf 69823216672799) (lf 7600923341861002149928) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 122609505796152) (lf 1827019) (lf 1827019)) (node (lf 17249001717) (lf 8781496945983028166692) (lf 17249001717) (lf 17249001717))) (node (node (lf 97318121808009) (lf 1008911876090232867) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 8265042165009354391606) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 8560054936911655288840) (lf 7315726437) (lf 7315726437)) (node (lf 17249067233) (lf 6936777505910978658346) (lf 17249067233) (lf 17249067233)))))))
set_option maxRecDepth 524288 in
private def p36779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dc11c8ded1c72072c8e951ffa3d60a0c35651fd923220f40cf51fb81e2089c6ee51f98baa06d28fbc09f015d47d60b38380a3e7065c3a782a0a3e3065c3a982a09143234445051ef921e20f28f6c5e10bde1aba8f5c47b090e16428f4c7c718d9479e23c8590a3cb1f1c35f51e3844e08cc6fe8e4511db027c47651e18836009a408c19701e23774110822f1bfa391404f8810a3bf00c4472440f8c3203c46ee8029006a00c471f8dcf07ce142c20751dd8396387a8ecc54f0a7d475e70581dd1c3d464e389867080d301a40e247978c7a14fa023c04723251e3e3c785290f2d23ae48a88ea82a319ec354414f82a2053c01351cf90b620548d548b78cf2391a16fc6810d5106a630e86a881e3387c0788e0b084e187472282311c5608946fe85df0322027c10f83291c7222dc70a83190c4239240d081c70352473c1db82d705bd474e0c582db035e06b431580551c8e09546e451d18de2192a8e7c18f0e920a4416b82d91c72092c6f651bb89f613f471f91b787ce103e242840e8c170f9430584fd07ed459e0c89166a36b246443351b18c3a069e0c881a6a35f0f9c20741a38322068a8c7c191236d33060c891ae997b038c8e0490f92322122170c1910c4201040d341a985c238540d48e1e8d8f1b1c42448e582b2373a40ac8151099206e2ed881b11c906a60c882ab055a373c72480450c4206a2170c0f11c1606441708dcf008a038c0d485e10c3a0a8c72288b7844a08c48dd8dfc90b319f433f859082bb05742c841c38bf6009c0e185fb004e1df408d82f690230cbc47646c79022239c32542e19c3e0b1436340f18322387c8da8dcf01e20b14170482d92362162078c0f1103b07cc0d0c19100820682170ce490c420b82147c0df051d205e39686a89027051c1a4475f832206a2078c0f10d8f3924216c621084f0644170c04103510b7e1888867123221ea078cded032203c416f8e430402474a16fd1d11c2a0b5470f82db1c720b84715818b0c52076416f87b70f663914725861d0e5a1aa433986811bfa09146e480972356212c409885906ba086216fce1f03b218a430091b51b9e20b43278425231e1d7c487881110920b7a170c19123610b7e70f8601236a373c0ec8629105a193c212918f0ebe244c40b889f0c960b8416f82db0eae330465e91cf0e8e38fc1f28033085a109c1fb8521118e207445b89310d8e1a64722474787ce0124311840a8d8f23d446e86e30c5218040c58cc10c3a1aac339867b0d02176c7238dfd0e8e1bb48d587cb0d8e116424951cfa36a373c23491cf1c7e0f9401983f6a39f46d465f83e70092188c20685a70aa214428c7c4fb09fa38fc488c3e70092188c206482d8c0246d46e7819111d2204c488875f09fa20b2476c681043d03c66f691b51b9e47640e382011c86180431480f109f613f471f83e70092188c20684250c9e23b440b887f239d03c66f6819101e220b671f8049231d03c68ec82011c8618a430081c7031646d46e7803323ae1b8c32588e711d220444098849105a115400380f0a3af46d46e7803323b208047218629038e062c8eb91dca39f473c70f51dd87ca180444c88e7121e0fdc325875f08d2477a8ecd1b51b9e387c0d28e3f07ca182c01984fd23aa390c31481d923b21d7c8ee88491022226447383f70c9611a437191df8d2a1ab472251dd9c3e076431491db831606ba8ecc1d90c52062c48791d7902221240d751d58322474e30b81a290af246442b51d1831646d46e78e1f01be1d2416c829310ce204448791d1034a38fc30584fd0eb9474670f82d903161d248da8dcf01be0a4c433881110f6071c8e7d16b062546d60c88045236a391430e81a8a39b212c8e4c91b10d146d68da91c91bf9472e2a98136a39305641158e2aa36b064402281a90c2e390c0d08e1f236a08f411c828104fe391c71c86e507722efa8e3c52b05ed47162a791c38b52144244ec915113947063a782a2a37f06440d041a58322012431181a4a37b245442051b98d1602a410f51b5a36a373c8dc8e1ea3770cbc71551b9857a0aac1628e2b1c2a392419791b78c421d3c151800f035146d602281a90bc2188470f8e49057e0ab47158e15065e038c15151b39b9e37741608e1e91c3205447085daa3630c9c8d7c29d053e003c2f081a88d6316842a685c88d5b1ab42ef86b0a357063402a81b0906b148441a8917118d31be8d58c6f18e612c463b4c6f898e12ec63751ad832e050c0a382a2a357133426084b5191146a616482cd1b99469e0288629036146962da84f30a9a14fa8d1c5b50aae201c2e551a1828205aa8cfc5b722f946760c58189031a3c528cdc6850dc146661a691978f561ea42fd51958296009a22ac6290365113e22a8527089d464e1f3850b0c3e103a8c8c191231f188c0d446858d0a1a0c2c8518d88c2164434184a8a317157409a51898286051401351878aba04da8c2c8d50ca7248445d46518ca617443285183924223528c0c463095145fe2db841708b61344251517d882e129a8bdc7a70fc145e622d8488a2ef1e9c3a982a29bcf379c70281d91c1904e62af8136825f04e4295812e868f0ccc053821e868b0d1c2c78344a2eb189c33c86c0a2e705340b651718a7214a40438450a2df1bbc3749122a2db05040b6516b9b9e048c70f5169813a02842c85167808a06a28b2c0e30541) (ReplayFast.packedGroup 6 0x4348b9446588ca1642339c5b50d6118f62a8879088ab153c2d4850e868f169c1fc850e852b1e9c147c77b0fbd01a60c9863d00d1039e3b88796805317bc2f980e70545000e0148e1501e237740c48cbf1986000c705828f044208bc1168dfd1c8a38ac0ca868111da0d1c19a91eb02b2373c01882b501be1154339819f107a246443382950e920f2c7244673998632fc0018e0b01e237741178e45044237f41168e2b032a1a041a388ed066a47ac2fe86ae88ab000c489440f8c221aba14ec0291c2a03c44088ddc851f0a7471c80291c2a0c846fe81950632000c70580f11bba23b41178e44835f1a1c002c19522d5000e14e8e39005238540788ddd031206bc72482b70c1a1d2400283211bfa08ec11b823d1b9237b4723805505c618ac0da88491096246448d883d10d20a4c00191dd033d00160148e15035e39243a480f11bba0adc14e8e3903120a3c6fe80051bda090422a8dc9012e086442d891510d621041484005851e37f40148e15035e39243a480f11bba0adc14e8e3903120b8c148886d11f6213c42e840f1b92092472386790c560012207c09700aa47e410c428f805238540d78e490e9203c46ee82b7053a38e40c4823b046e08f46e48ded1c8e0b8c02a862b052247340da41af81e2377414781af0bfa18243028e451c861ca416f8dfd01e2377414781af0c0a390c3048e4523f6473c715428f8ce60a3c723840f1c8a186438c86a8851f00a470a829d1c7219cc33a8e450c320a3c18c831b1c561aa42ecc28306d10a3e0788ddd031211546f685d50052385414e8e3905c619e46fe823b1b9201540da884b123621a42ec828e88ab08dc12188b71bf906be14e8e39005238540d7845510830b5c70f4455853a38e40148e1501e237740c484551c8e08f412182491bfa37b46e4832100aa025c10c885b122a21348ee81ac88ab175c14e8e39005238540788ddd031218ac6f68237048237f46e48321012e086442d891510d60a3e4088290835f06bc722840f051e391a207c0f11bba08f41148dfc851f06bc722829d1c7200a470a80f11bba0624207891b10d208a46fe823b046e37246f6805505c606d4426891511f21154725828f06320c6c90c8e2a851f00a470a829d1c7208dc6f682e301e237740c482331c56210414788e4908303c40ac91b2881f06bc722829d1c7223dc2078e4b08ab1f1c37386be881f480c47481af1c8a1b940788ddd23c6192a0d7c29d1c7200a470a80f11bba0624207861910fa390c8eb8e2b08aa37f419081af1bda09046e480970432216c48a884123a6478e0f28e1ea3a700a470a80f11bba06248e941af853a38e40148e1510fa390c20791d71c5603c46ee818905c6073c0d78849123220f48e9d1d3033d115614e8e39005238540788ddd031208ec11b823d0d0237246f68e470d52015417181cf0dc61cb422a8e4b23bf21343e3891511f21afa8ebc29d1c7200a470a80f11bba062415782271bfa08ec11b8dc91bda015417181cf08aa47bc0cf487d881e0a7471c80291c2a03c46ee81890e52473c715831b055e089c6fe823b046e37246f6805505c606d4424884d1232245441e888b033e21f40e38286a39f1ca430c86a90cfa1ab465f8cc32377055c8f54005836a001410c429d853a03c46ee91bb047e47746f651bb853a244e07891d71bb90a760788ddd122637b411f824b053a382a489d1df1c5646ec6fe80f11bba062448983190442382c12282471b92391c04b86790c56473c10c51dfa37647ec6fe51d3856a2392489d1bb1bfa03c46ee82211226382a8ddc0f11bba065411c8e0b045a08bc7158e45065223b2408c2a91c3d00a60148e0b01e2377411688111c5545ae04f821e9c7f0b6c315920087971864357429d844237f2053c0a70b2100a60148197053a48448f18e2b07a2387c90c81591c9645ac09783cb14ed244e1e88368853b00a40788ddd066e0c9c6fe82271c5500a6489829d1c7203c46ee8cbf1986051c71f8e2b0466089c7228dfd068647ac0144e3f9c3e03c46ee815922d604bc6e783b9058229da014c29d1c3e03c46ee8189065e027c71580af057600a40218e3f0c1e08dc8e98ded1092072c8fe4913853a03c46ee8cbf1986244c6fe832f06820d0c715823323fe3912489c29d01e2377411383671c5521f61d791f48ebb156c29f429d832e488c90c80f1242a38e4905820d2426391471c8e1f1c960eec90892152416390c0e380f11bba18148ef883f123621f418882d5108623ec4899211032e0a7c14e85e10e8a1d3c00780e31c92373c8dd875ca3bf03c46ee818923be067a905c1c72422387c0788ddd03f637b416d887b243a38ac90c8e4b0776482a90ec19723c5485690a921ca447478c71552159c3e03c46ee81e51c8632fc66192151c8a1ca430886a90d5a17bc33f867d0b5648868d68590a43f17bc354521da43a48440cb91e31c56298c0ac916aa3c703c48f18ddca43b065c09780e3053a486e0888138a4330f5c1b452178abe1dbc3c9487b831221ec43f891911f6212442181af035a1744000819ea42b03c46ee8e1f039637b4909c0f11bba08a411b8dfc86270b5418952119c3e03c46ee82c10586373c7248cbd832e32f2907c0e3241b065c14e520b8622387a904c5a10a21481e3b992058ab619bc3c952038f0a390a900c189039606ba8e9c0f11bba)) (q (ReplayFast.packedGroup 6 0x46c47ec05f0a7d100e201920091f714e422548f5822a009a479c8b5115921263b0884890b71ff442d48f18b6e463246dc0412321225e16592808b8319f4354429383b6469a0d6c18b0359063e0c782928523063c14841b1831606c20dac18b036908660c6821887e70f941f943f587ca0fd21fbc3e507ed124e2d784928a0713bc28144ff89de13fa282c4ef0a0916b62d685c08f9716c43e541698b6605a23e6c5b10f991f262d887c88fa316c43e844978b5e125a248c5af092112562d78494833f06240cf4865912e2192444c8971111232e46d88ca9193236c464482b91b620aa455c8db1155233648d88cc9137246c44d483f923620fa471c91b11e522c648388b090c7241c4314829920e20a23a5c9170e95148648b852090e3245c43848dd92422372463c921118d22be49088ae90c324844304881925a2202447c88f11f9234644788f09147223c451482591a2209240fc8d1103d223647d888c90ff23ec43f482f91f620ba2edc9190bb5237e48c88f48e9724343a548dd92161d2a2edc8dd0bb5233e47185da919b237c2ed4571919a15c2465c8cf0ae1231e46585708a43231c29048c991921482462c8c50a414a9631481b3831606ca91ac5ad24694a8e00e82a28a1b153c2d3850ca543050494fc10d02d91f3e2d887cea4db157c936517d89b245f222ac4f308a9182e019860aa34316ec8d051c1832e47028bdc5b922f546062db9180a2ef065c8bb440787ce101a206c3e708191d5627b875481d313e407441c5832607122e6c5b50b9917262da85c88b8f16d42e3451389e6144a287c4f30a1d119e1f5846688130f9c204440b87ce102a251c5b70945173e2da85ce88470fa4211421f832a087a252c5b7094912862db84a0894f16dc25344a98b6e12a23f2c5b90fc91f762dc87dc8fc316e43f042a3832e0a8a152c19705490a860cb82a0853f065c14f5165832e45920b8c5bb02e105ae2dd816a82db16ec0b647df8b721f7a3f1c5b90fc549ce2aa927291db065447651b9832a46e294ec0271b9e042c098529b8b4a172e2da85550b954a662da85570b954a5e02c8089001a031294ac059007a0222949c141252304641d281738b7605ca8b6c5bb22d94a3e20c853ea51b005c080528b829a0e7c0b7c5bb02dd4a1e2dc9286a51300dc044528782320ea48b652858f264a0e29e8132a5030b141668f62a4eb10f429f4d6789fa359a939c5b524e5240e2da855b100e49d2454c903115149fe49388b391b622ca93ec8c1124d49ee3ab878ea4f3185c3385277822204d293ac4e30b9d49ce2d184dd0b9149c62d184d309111ac62da86b0908321041e7517d8db245f2495c92d0b6224ac3e5526f8f4216c41bd876b0f9549b63b98794851f16ec1d4828e914b22d4452517d8b76030c8be450189de1402935c5b50b9549a620984349207245c48152678f2a18cc29f48198ede1e42004c00911a22062932c6110bf50a562dc8294a4c714ec0985261899a420a460c8db118122d649688b4a4bf392447f450d89e614321a3c4f3068d24164838904a4bb14ac29e8790a4b71dc432a878ca4b30e8c2dc86b0a4af16ec35851738b7645ca6f3cfb903de379a92ac4d9233d494e48f889285e3116c2c842ef85de14f4178525186b61ef2927c0fb249b04442a9813290fb16ec43e4295873a0a5243ac13f10e9471627991c4a4971574099487585d20c9443a88839242220a924c4ef07de13fa923c79b1c3d491601b80aea3af16940a085bb021a15648b691a10b960f4c8eb81609c8716a472152438db64902461c413125a230c29052418eea1de42fd523f8b7248541cb853d0fbd470e27991c2912b225c44a523d926622e648388b8a47716ec1d191729c2b465c70a5239870a0d9c1ec52378282473a91ac54709921702919c4f70b2138561cc834906960a6470a52318c6a19c2917d169004d48b605b8026998716d42ab8cc2a4571dcc3c852298b760e248b9520989e6482241dc8971075489e1648f60a44b0ba443bc91710ed20c648b8830a4471dc43b685faa43b24ac13e892d24392106420892aa43b22441e752198b720e5c3ef858f02d948562dc839722d9484e3d287a30bf548463088670a41716e43d383a30fc9144627985108a1b0fe428652038c221aa2900c4f30a19236646d88d8812716e41d586d70fc50246048800b0125216e330885aa32718bc3089192a3ff0a2c85a51fd8db61b742fd51fb8c261d928fcc79d06ae1ef28fac28b2155478e36486cf0bf5477617f82e8a3af04dc8e9c09b00b2373a8e7c5bb071e04640b651cd8abe21328d9c55f0265460e2d2816090f3225c43c481186c220428b5c55b0cd21e5248ac5b50aae2452724c92d1255391e2d8876b06ea1f2a721c0fb02c1387e2d8876b06fe1f2a70ac21d0bf5244e2da89129bdb19a43a049138aa216844894ddd8ed60dd44364dcf81f203d40134cc38b4a172a48fc921123d22f645e87bd122e248a65fc28b05a124562d289139016172a45dc437114f22ec49088a691cb157c43348b7922e22f243ec39b023245ca436c5b10f361fb440887cb10d7247c490892e90d31e9c3b785b910020e2c3ef4867821a04ca42ed183123d216e3b785b90caa17ec3d286c90fb921360888132909313cc3b186850bf520e646d8838908324b444848118fda1e5e3cd87bc8d63) (q (ReplayFast.packedGroup 6 0x4292a16cf071f3a0b0487946d18da21074250542b888a185401e840ca557156c955533b8a864ceaa14c6110c321e32a13c547284b16642d65423954e1434554542182320e3c0b8530f896e1adca1087c90a2e14742d6930f0921508649989351172236424885150b59507e07d850ea83b507480d8f7b044241a2a0ed41d044608b4799541d9e92089c7f9541b884a0fcaa0cc0e305494f2e0908078943f073c0ea8f40942f285c50f8f8704623dd250fc22d045e441a50bcf4320e608cc8314a13a796287c50b84c31425287e26484bd143d4f2e51b8a15096628929c8d39103064f2a828d05120c20ab415582a9213a3b649d18f50a82f410c82a83211fd13ce679c8fa3044a3d3aa0ac2b71e25504e040807b004d3f9e0ff91be9e533ca47f3904b04423d6a7f3c22504523cf2794d0011fce08bc79454118336503e17e8f52a81b5034a078f5f058a3a8aa07c2c305823b92a06d0a71db60b347a9540b8c3a068aa04c5a10a9a49aaa03c4c5099e2b12a02c14d068a08ec0b754038b2e16b2a00c597098616b29ffc0bf0172009a9fec0450092143a9fdc5a924014fe62cc8597179d4fde34b8699179d4fd62d493aea7e719643698740a7e31b7c8bd522da79248b29f7c56d09214fb69e493e1245b45b40a0816f01fe045c91653eb8cda114a9f4c463004d0d1e2a78346a7cf00fc021850ea7cb0d745ee52f986964be41a253e38c22082a8cad3c902e205bc08b9194a48349043f153e18b5245b49e481410a56045c0b7850f0136010c01353df80824e4a9eec79d0f794f6e90992438fbe490c3f053d9833e19344688846a7af05042d58160a7ab1e8449553d38b1612229e8c14d02dd4f3e295853b08a14f361178f2ea79705f452753c98292044c0b653c785660ba29a2d34507e546460a49190a78b088482253c3822648a29e0c14102c14efe24e84e8a567116424a5219822e4aca402c805277a49ac294852b24314ef62bd8579072e4bb49ddc3970fbd4ee601b92e0a76f0e4c0b848c38b5e230a9c2c5a327094ed63ce86950f7d4ece061816ea7630a2c1bc835b21554ebe0a3836702c14cee2cd83ef267521ce465892685a3140c43982d0a75b1a7c3df4cbf90e632fa9d5cb2b154605e461653a9844208bc116901ca74f089c114906aa74b038408e528d80164a329d1c045274318843af539f95b605d45b1539d801a007408046318c6618c429f539b8b2a140a45dc4bf11754e6656b817516bd4e26113822d1ff5489e9c49399244e42d29ccc2b3056e3e0a9c4cfa9271244ca9cbc183150d4e563b5892b925616b29c9c61d0ebd4e465938175153d4e3e5838c0582ea2a025adcc0516b60dfc656450187de14029c6c8d90b594e2e3a79164a7130abc8665387807e040243cc879126d21be65f926f1c9221ba439c8c110e54e1627085cc825301d40944cbf86b632fa912c76b244a24c29a7c41709b2114a22ac147269d100620080ff08a94e0e36b87e2a7031dcc9b4492b9256234a9bfc00d01154df61c683daa6f7155c91553798d0206a29bbc6d926eb1354252537380ba4a229b8c2a126df007400780aea6db0fac2c8536b8dae45ea9b4c80922d54d9e141838707b54d961a887bca6c71d6c928536187de443a9afc3950dbe1f8a9aec62f24254d6e90987dca6b309fc9abc1b704114d5630c93538cf617ea9a8c801103149463ce9250a69f1e9c1a4534d8cde1e529a5c21d06954d262d58590a68f077c83053459146211a9a1c559267d4d060a580b902d54bf633992fd088204ba99fc5a524d54cf601b92eea67713fc45f8474a673041c923876b0a4224c2444c325111224a299bc10f01194cd63d387e4a667105c2505331822204da98bc07b021e4c5a997c04308114cb62af928326514cae021861f08194ca62af93278cd61e52992c66b0f1d4c8e05b80bd004d4c862d5918902c145e626a9178a63f1ff43b78794a63b1dbc3ee475585321d5298dc76b25614c6633385faa62f157c09a53158c4646ba989c10d23414c4629e8136a61f22e446b530d821a04da985c56d08e54a76087929ca613392445a879b0d6e1f2428e8496a60f19ec355530580ba0822981c3a902d94c0627985910a1e010c23c92d091770fbc2cd88bb0a014bfe35987c8a5fb143c97dc04308154be63a99164a5ef49f43dc52f5915e11d2464c5b1020a1dac46489350f914bce248923d0f914bc605f91a0a5df026c05752ed8a7a05b2963c4d9258d4bae239856d0f714ba62ce80ed0eb6140a973c03d01154b962a7876307fe4802971c66f0cce102a970c05901154b7e1d192dd8f4e1f7a96dc481015d4b663cd87c8a5af14e43ca52d58ada1f22969c21b06954b468b480aea59f17ec966c4610d961282965c3430b21229e01c808a886f10dc45384fea59300dc05780150115127e342849f08cd4b1e20b84a2a58b02ac01352c38c96233447452c1807a102295fc6190f254af630c86a8a57711742c852b98a76128a95bc557100e173a47ac11b11e94ad68c284fe917f22c445f52b38226009a958c79b0f954abe34a870ca55b14ac8d052ab92421142954c61f08154a9e22d84a0a503155c8d3c5a50b91464608980e8919f0024467518d8c2a102a496c4590921248629c8792923715b43df4919836e0bba48bc7730f25243620b844a921700e401e850e920f) (ReplayFast.packedGroup 6 0x232a8ac17b030e2d5aa89c17b030e2c1aa88c92f11060c92a87c4ef0b36231aa86c6d9266548f635b87cf247a4acaa85c0bb230125c64b78971004d54264c4898b004d541e087807d0261541676d95030c3e4f9c205550381f6470aa80c39f22e553fe2aa84d70b9153f60bd8a5ea9f704641d2916c8a03166c28040e1822e038401354f986da0dc459054bd82f6061c52d53b58b3e4ed245dc54311754c263f49308814b15dc05254bb8d021aaaa2fc37528bd50d60f29434a873044c0b553a7858a50e23a5c221274d13c6278874aa96f16e4a7c53ef8b2a52f29f4c79b296d4dce0fc9372a74b016c9d24fe780763f9a9bdc80b26f54c0e08c9302a5d315149745229821a48a28ecc54d2975235e35b93ef0f99129e25384a5083e4fa23bcd2350992235c48287108eeb1de43ba921323c61f8224fc4f323b10296052849ea9f313d41f4855f0ede14fa987c7a1261d53de1ab93b4a9eb40c48428223223553ce2a48545146153c640483e2a9df53bca7882bf05923db2a78d0d7225a0b0c7be54efa1f63e8c15d912ca9db0a2ca0648bd8eb622f2a75d38d124d22f645e8502a9d3167c97554e78aa24feaa72c75b1371538e76d85f50bc61d9276dc5a91db5538649794df923e1e5a938c3e707d649c2a6ec54d0b424802a6dc24707b953663b788012875535e3d68590a9ab17c42f186a8a9a7157c9a854d182fa28fa8a6d14b21061bac8a654cfa81a3bc41548eb0a98f07fc0d3541f82fa05d44ac540f87ce0fa42ae8450867b0cf42c853c589824cea9ded23f201a08bc7f4523f844208a482d5177a95a0f7a7aed3c51ea93b6e2a9941e946705042c848b19162235a4f5c20123a927667ae87ef0ff61fd42fd87e707ce0094506940f148e531c90a93bd247e48dc295810d275e27048bb89d90a1e25944f5828b05fe28cc0768edaa98f0f9c3b794c7299b1544a65c5a90a1d531e4c587650f22157c0bc8964a98b1544287540f8fde1fd43f3940ea987157c27a83e90ee6044429f540f8bf6004c0128a47281e03eca08c18312c9503e3b281010abe2062871c55b26993d762fd8f5d140a1fdc51d4f5d8bf63d744dc4f898d520d7434b901c9ebb531c2fd87e7002600943af94c513ca0a8ca6583d11f123d7487189d1051609fca08899aa1c70fac1f482ef0ee61f8c51f86b70482530a7c4c3d100261d7c13f824313360bbc0cd89d10516503a7aec9e500260094010801b1f1209fc6c0899b03363cdc1908f5ca1771dcc3f14f89a1c63e2415490baa997009415194cb299a0e344e854cd93ca0a2c1ac909f05fa09fc4cd54cb8fce0f72a62c8692989531ea6385faa99315440ac850ea98f1f9c1f08395298b28fc3f48a3aa98712a4512526982ea260a454c4b324d222a438854c18ffa4c72a5fd3070d4e19f43ee54bd8a8216b297bc59d25ee140a957c4c7255d243626c890ca977168428754b9836e0e6417b54b78fda391aa5ac3a125b94c6632e9318a96718bc34185fa8f8709d4a5847bb8f76158c3e154b18d2e1c32a57c17b161934b620684889a4b52b41ec4d219a4a3484696822d19d934861118d209a4b354467882271a4952b61c388eca957002ca54c015015d341668294a9045a08cc6b154a999e208c468454a797122b9c1bf8b72a36f010c30d91b6a94b130461e54a39a2636841168d6ca91f523c68154a18da61b342fd549f836e0bd2a4ec47d015d526e0c18a5ca933319459d81791565525e0cb8195069934ee69d8d2d0452366269dc227046634eaa4ac1cb19f90a4e0c58292a92747bc0cf549180ba0222a47cd5b045a36426c0c195043e17c40134d21844233f268ccd19078a0f1c6b64d199aa20f346d04d059b3235441178cfc99d334646748d0503963482674c1d903ca33a268ccd191b02073c67c548d80d6009aa45c2211ad95226335880ea90f185c10194858076069aa37c1fd28dd520e46f88e6a9030814a3fc735050d51f62dc85b50e6e203a65accb50fe632baa3dc447011930d629b852502652fae2dc85bb28f62fac61a837f165551ee2dc85bb28f630341bc8b68a8f70df41bd8b1ea8f30e341ec54778c6a071246ed477078a2372a3bcd51079235f2a3ac05d00b2098aa39d45b167951c61be8be69a2f51c46a48cf10396345aa38d47119d2077468c547183a2072467c546f8c6a51b602e81c4a8d73194a34c17d167545d62479174a8cf33f46a881c91a35519601c808ca8c747bca2854618a8e30ea587c37706ea0dc4587545f86fe0dec591545d80a25132a2dc37918390a463a48290a8b30b6c8ed4cb38ff61fc43fb8cb2a8af16dc2dd809b287d515637894538c4e1932a28c055289923761e18d48918b2374462544f8c5e16dc2dc867b0e261b82a26c62b0361512e573817d1705512604d80c4a88f015431481b0a88b06c4a21c64d28832344429543f80b20312a1ed43d15e2060c524543d82fa05d45355437a86e36046a481e119f150ee2af8794a8730af41608f80a86f50dc6af81e519e150de0ee81eb1a0950d60f081e71c09023e2ad855f011d4e9609593a4a8671d1c205803d042150c6a188edb058e3d4aa18c2b1055e3a92a17c17902fe2ab2851ca1b1432009a770cee11dda3da415a90a29e7b0b041558f3c9dc350bc77082c11eb150be15482ab1d593d6ea1782c105563d6aa17cf6d056a)))) (q (q (ReplayFast.packedGroup 6 0x147497f84a8a5af149c96b5649a85600f4206861f0f25591e1cc94b905ee06f40464c8598821fcc642564586120bfc5fd564387424cd2b20c6d7298158fe3238778ac3b0d94b0e563d8eb656c2b1dc5990a8222f2a6fd4df11a9561e0719586ac734c6410856378c2e459ab1ac32705ed58ce30c8764ac631ee415f87beac5f1e6c3df562d89f213dc150562b80764e8246bc7cf0a3a235a40cc7fd103158a632a85faac4f589c63687f518d5589e3f787eb18d158963f58ab297c758945f287f517c558963f787eb17c1588eb118adf0fea2b82b11c7ef0fd62b72b10d17f04925802b0fc45b2abd587634b87beab9f16dc22d84d52b9e4a9ab03c0872c314c2e1cc96071c29198e261930a8caf198c32b561b808247dab0cc55d279e04d232bc6570bf54db627a936cac2f16643df5615a3121642b09c4b91871584626584cf187d583e3108f78ac1b0d6460d560b8b321e5ab04c45b0949575e42e87be913f20bc44f44ff8b2a13fa9bac79d0d2e575a035c1b900d5143e22d937485e316dc1784405880a143aa86c45b2a19555e2db845b09aa1b448bc86a50d4648ca9bbc45b26ed02ee05d9556ac0f06fc13256058c9a0fccb01c89b11d154be13a952eac03116c2689332abff135422d86d10b6e105c96692330d4a0fec8bc52338bf6465c91955fd8ef60e443f1522f8a62043c91755fb883a14faafcc0fb025d4c462949310a5a7053c96980268eeb1dd43ef5497828e525aa2dd47128b62ff2afbc02d0c12067aafac561092157ce4478852abe3143c9548510abdf238c47b4bed86ee2fb2af6c1d328b94716a9f91c4abd7065c0ca8344abd30114ab155e78af21f7aaf2c413095a10caaf1c3a122f5578603181c4abbf186c30c9200abbb179c35455db8b3a22f2aecc5f30d5156c61b295b0abaf0d743df55af8b3a56baaeac059004d574e016819ea65f11f499754e9915e247ca7444e18b4613842e455b18d2e1eea237c46f2b621ee21fcc3f91db5574694688a6ab9f14b42c855cd89a61722ae5c5fb0d46572622e821d0d19571e13994b08937126c29f55c58d3e4c2c9d655c3920a2492a38c37f28e156e622c95b8ab8309dc5ce486590ca24a2adfc90b02694eb62cf8363275956f6139952e8b8f155426b85c6ab771a2c23355b98962124aadbcdaf0b214dae1d0936aa413153490451e187d24782aa3c3632a8d56562a693e72b2956d63bd83a7270556ce263869908e556c61f6875729b956be07688bcab5b08847c155ab8f361e7460e550f88b2543aaa8c59f2aa156a61bb83731815002600488508843108431f55a7828a16422b8c8b90ae15696ad28c1706ee30baad2c36f06fa319aad1d0db058e3dc2a18d4311ec6427c15a8ee8a4a3222492840e781ce07127f1cf9f21ea072c7f154d78bea17c41f594d6ab430fac2318dce920f05142c481112a4254c44838dceab3f1574046559d82220bdaacdc395270554ee17b82ef0eee0a8a6bdcd1319ce0ad46bd531584ea54ea024c0492629101e20484070e8e00f430a8210a9771864a5d55998bbe17843d6559781c60a8a934d26912b1425e8969097045a3e8aacac54d24124aa48ec55938882242c205559182a61642ac7c22d1f4911d6340821e88e311c42b08474ab1b56341be837918155636617837f17d1559e6e89566a31b14a429582f4887f10fc8c6558b84fe0f62ac4c1470f4e0d2aac3c045020156163db915aab071d343d65581883601fc228557f88b255f60598492aaf701640444dd18246049c6e8411585de0bdc08a82a2aaf306f417b5577a0b643d437890f8aaeb187c02191aeaae73d6c7778eaf2ae30aa4771556f8a4a1642ab6c5b92372027c2c887a5043d55ae0db825eaad3186430d8512aacf3bbc0908e22aacb1a7c1b287baaac718840d35543a38a550aab0d0231ff608b479d555f883e12a2aaec5a90b21556e7f38f82aab316dc20b849eaaaf0304013438b871645eaaaac5770b1a0582982d305042155463ce9550aaa714a48e35305a60a022aaa8c35d2759553e14183deaa9b1a7c239550d89b25432070c14122da05bc04d80e0a56b017404644bd897a0fbc95a85acaa971294254841709d955260cd8f7caa8f1a7c3dd4b8f80ea2e3aaa2c35d220d4bae48f88af0b3e1a7c97555438e8e144aa81c5532a0553e6294852b29712fb61b9836f17d92c3e58794f91659494e1e792530f7555067248e1ea617158c985553f81ee03fc013553d8d321a7c618553b898e1a6423a87112a7322cc4845537a70e05826dbcf4b0e963fd26d9cd611b661bc46db5535967605d45594e639d12398c1138e72a003400481390b9063e441a800d535203a0c6c800553586420c748585533843e177c3af553187d213d429f552f8d321c32a96d52d21261c9c84c552d8e621cac846552b848608fc3f2529d9db6154c9549502a07b14ac94e4ff9847208dc17b4f399e723fe4117822120793fe684b82291ff154a608580e8aa4f41947a2823320f9549629195238a6204ca941c529250501ae087806aaa43065c0c982f4aa3f14bc27b82a305e95476832906f09fa3b2a881d107220211b488152638a4e498aa8dd51b07860f24838551ba0c20f1486e43bd877a0f0c1dc83c920c50ef61de9055078a433a1dec3bd0766414aa7cc36f29f154162d485532a09546602c9517806e) (q (ReplayFast.packedGroup 6 0x156c3ca5741ae822a5448a8183180d5bc60a0836707125bc2ba0d73f163a24540be8c06ae7f0e4c950573d821646cab9dd03d026d5ce62ad8452887b14fc21e8136abcf1dbcaf3965cae6f065c0c982eeae6b1fbc3f48b9eacc3180cb305733829a1e9c1d1834aae6314cc293853b0a5a18c4102843d0ce11b1e36381b09b933a546e4842f1d2537f6814842f1bf95cbe1d580c30fca162c2c784a90a7605caa44c63d29121e4ab96c7730abe49b43c886132c955caeb1691650ea61642b94c087230d5c9e991825127915c96a5b8a10a5e3043c97840a7a3721a04053821e8a1b13a428684eaae472bfc1f78b04ae4313dc151571faaca49fcaa6525186f24942b8ec11105ee04dc099805d28c95c6e086816aae3303acaed5717827e1d6c928571584e25c4e136827517095c461d592a0ae1f167caa6570d821e23f2b85c4d7018957762ee95dcaba71834ae9570983260654131522f89021ab224cc10b245d119e342849908cd5c1e4039342881b1544206475d8ce21dcc3ae516fae0e45bc88c86e522355c1e88e91250df644aa3a5d70727521d2c7f557079e823df41128f2cae0b43747c181cb1fad5c0e2a192f6ae031c74a605585829605aa8afd58522bd568e0f181d71e353ba67e781cb1ef1225e77488972b455bfe1648f5285670acc853438f87120e3c14f56fdadfa0ab41618f54adfb3d8c15b909eadf7038c8b28385054510de26083ef086d1b2e3659332adf350ec30994d2adef157c9a656f5865e0a8a957c6b709761e6c95788ff125b22d4724892d0a3a1f22b79c77305e55bc62d2816101c300fc07056ef82220bcaae6c5a32b995bb61c483dcaa9f1d943c953858726553a406c80d27095bae1c983d8a8072174a0156e990021f8c9a887df0f2a1b743099212adcf023409a56e5871a0a0c1f055118516544493753578136373a873d35721ce0f4483050e7a1ce4d5e1e983d720a94c0e14081b726ae58ac107428f851e163c98156e38b4a468ab70d2bb0bf5530642d87a3298122263ce88890f7949463ce828b06b64942b6fc7ff26855b762ac91a6adb70d84b6cc2fb079d5b5e1cd92a0adab04648b656d3873e0d22b68c10f00fa461a966d12f1f0645e611490228da313548bc92cd0da25b3e35285faad9b18443c756cb823205b2b64c7a706d15b1e1c3821ead8b0174223809128ca46cc088946e8a271dbc3f14511aad2144c28884850a9e4beab13d62718c6319c3f48c64ad871854206546388da10ac1f9406780d20714033853ea167518c0cf4f5f987a12d46294ee5802a003404642af9ebe42ccb6182c9055e3b927afd6c51ebe3e0415c8f549ebf0ac41658f5ead8b3a8c75382b31d615b0e8598edd056e3bf2859c2cd058e0ad485956c1802a00340444f03806a00c478156bfaaf6016495080c4ad7b18341668031033d5aee302819ead73072c0cf56b78fda58bab5ac55d23c2009c03e844ca7670e4c9d956b39b9e219a9cac7eb27295ac672488b50d6e15ac0b388d6a527030c949533782664cdc09752fdaa063b6c30f80fb0b52154c97e53f581f64fd291ec4af247903be07782c1056a42a2077cef305523b9a06fc0df01dd5abe0e681df1f795ab6a898afd02fa2ef2b55ca81030e29daa5ed4bd14a205f455756a9ad525aac75982b11ec15aae16382af1dcd5aa67c18eff056a42d2b53ce35085e445ab52c41908a15a8e0108013015d5a8600f8011015d5a7e30f92faad3b156c2ab84ecad3700d444d869907e55a6623084a8ad2f1bc437e9160ad2b1adc2b5569380d2071431a8450ad230d6cb1d568f834a069c30b8450ad1b249c46c93eea42b043490a568bad16424c377908aad171bdc378914ead131d3c14f5687827e041c1bc8168ad0b17fc31484310df61932b41c60305265a061f9967f9136212ab33c60f107e226cb33819eacfb153c9f3545983a2516286dc689043d429e86d8f5f21660aec85350dbacfa3e0415490daacfb0a9c1578f70ac2b04bc09b80f90a6214dc087961498ef12e463b567b946e05f44c356798b7605049b6456b916a39242b556778aae173ab3ac55f0f2159cea628764ace300ec3af566f80aa06c2b36cf3f1ed6075478c566b9d4a0ae47b85669828205ba9e1c0c109c94b563a695990ec948b678990ff05823ea241ac4f309ee1d922b7c14107124f0c1b393af245a54da2b5c497092a147496a45698ad21f2c49889350a4220e42b581688ad315bc2b4883502d11f763d387dcaccf03b41fa5665801e00341979663843e17bc1515661885e0fcab2fd611187a13346314ee99dd23bc41648ea4acbb155c3ff926a90db16743ad88bd0a2e21b2b2dc80129a653643ef87e30e9e184ca5956598aae1ffc99f56578182587ab2ac9c92ca70444a90c7732a41541e3f58bfa984f199432d92129827304c1be836f18b1304e6098377184d32b6a8387f30ff232b2a83cc5f0fd63182642cc850fd61fe46214bed8b321fd49ba44038ec615442014b0f97da2c3aa7bc7f729ed02962c680a4a73715049cd44ff8a8213fa3aac7770ea914062a18500a8731574a834149829250e297ac59b25e94c062d49300a67316c499c44378a8610da987c7ef261d53de2cf94f6aca321242864c77899e132c63b51c7a38e1e52acdc76f1002566ab27c0910005593628e87d0ac971d3c3b252ff8822) (ReplayFast.packedGroup 6 0x54242ce898712e216d41d7876707ce17c427a85eb0b4a5b7c4c786e1075a535c35b8ddd2272442427e81551e01146e2d788c70a3655f2270c55709c127863d086b70f992736275800293670f9c1f585ab0911024e3b787fd012525f6145836d2141254e3d388798b6a16940a3936c8ecf21e44fc87670302254a3b3c87913f21d9c0bd897c9023051c1d6476793c228942ac85b5021a54c43b3877313991d9e4f08a250b6a1564086953107ce1d9c51094dd0efe50223b3ca27145a21e44fc837513c228942ac810d0b6a28a43f695310ece4ac4497891f10221d6c4d948118b3a289c516887913f220444d94a2793c25b7c51249e190f2061c4fc4913a81a533c15582b51ee121e648989cd0bc617d443c876526f6289491b817d12f9244e4d988791442004c2fa80250bc6244c4a9810101da0bfc51487650eb63bc2489c915144a05f4b9f897c90f30f9c76d80250bea289c1508913144a21e44f094c912a605e44be8389280a0f62bdcc3e71db5289e1f38edb0aa21dccbde897d12265ee243cc913144a26cc5148551144e28b40be87eb12fa21e44e697b78ee65ef243cc3e706f621e476d8952944f00942fa8319054626cc514835b2992244c51285f10bf217ac2f188012f7e273414590b513b25edc51357bf900217d41c8976507b553261f385a929915ef62dd81192a615ee6bdc8a24af7703ac8e657b982f2254abdbc7eb2b3628b2362c5870b0214fa361c1b7050d175636185d50d8930ce1b78c32af6b403419090a4af67223c42f57b190b2480aae9c2c32ba55ebe87e82a721955eb6310964aaf571664b469362abcb381c452c0cd1b89124e20983ef08b257944528492af531d6c9cd57a782b2239240dc18b0c56206abd2cdd903a63c6abd1cf5b1ddd3ef60ee8fbcaf430dec43cc76b10f249babcfc0c326ed5e760e59058a5a7525c969579b8b2211dc96853278ee64c9a8eec58d091121e643c810505164772bccc77705320bca46bce49116a1adc25d88d6a38715448e15797895e1a543cd96b70d6e147e496891c82d3147c0b444738f36167c34a84c708b21adc49688ad08e55e56061928aaf2709241239668af234ff49d0578f888e13b2bc6d04b07a242e2bc5c76d2ce95e261c383e0aeef1674bbb57878af21a32bc2c10f026d5e0e3b886550f294d563b8876d26a9462e29e9171010e011c8c553558e864d543a05781871a0f82bbfc28307260f82bbec2a305e559860179660997f1d6c07692e905fe32fabbdc5510f29309e3b7855b184e1e52bbccfc503c23ecabbbc5430a055dd6ad18deaa6bb1dbc289935d0fbd5dce3b794c128752fe63b78bf8a5db1b5c1d5809325da1f827d8c58726393eae7d58fb5063e3ec2bb8c4f909e61624a9b576f87264fb2976c58f25d95db601f8160886f166c21b576b901a1aba8fac36d23e921d6145887480130024a2657698c221c4c354432b86560cb48f54825904a2142bb3d6030c9110fe23e843eaecb42ec3bd824302295d8e30a92faaec318a40ec80550d8d00ae092802b00f15d7e313864d11ce243c14951e78086479c968575d8aa64802badd2832875492e02e9373038a0234088924aa887076ca215755806e026ca8c82492eaa5804057464f91de193aa21c629085e00bc303968305261a64a2157598e6e0a1ababc617084d227e27e889eaeab0914b5f5445839e18a402a9444aea7055c2c85751a85608142229503012110262208409011548c60fd9230accf23a44779667103e01e2ba7c6290d8d531e01d94c6ae9b17bc30c83690eca16a40a38858913f227c079574b884a022aba3c753054552e608894b888134a74204554d806e022aa90d70d28c952de0c0882915014d5e3bd82f6a4f71a7c2384829821a468441488e501f203d45f089b9136e4c8a91ec413096a125a8e9c86b0f9936d608694b697cb1164aa64be191ca03d407c810d23424a840c38be12e7e26ac9914be1872626a24e2c7eb1385270608680c3234126be334927a934b03ec2a9886690535b7c4148be510525b7425593430fce169408691a101624a841b58807137e27045f089a5179226bc5ea86b70826125c45c89330f9a1f3c3d0876b176621f45d649af821a468497880b91b9e46ca4d2d27329fe2f3c5ea84590d6e48f424a876b11722eb4499887d0f9a1e845d948298b4a468cb6f8829138626bcba389b4905304348d085bb1052473490d94c323a520a62ac810d2342219c09b8059105226949ab49bd828216ec27a9679065a535a414c10d2342156409b80592dba01b4433891509564d0c3f396df01624a841b5809b1b9e27144de89ab263609f4499882901b526ee37586fd1b6926be9a187e72dba04348d080b125420dac4dd9521134626bc07591b2935f12ac3b5931b125e24cc32988b92e9626c491e86b7135e125c939841313595d2e26984d7135e14044d65749873e1ac2ba3cedb2dba11f497e52dd8ede4b72965c34125955d163b792deae7319bcb9c56e990164a629b2d36507b95ace0979283088e50ea9dbc10d276d495e265892a980f18c43384bf9872a157cb744b1d8ec21d8c8fe4a958ffe52d245ec59d0a8622f24eac39f24ad274e4ea89d3180d2756ba0818717f1274e4e997451529274eba08bf913a62754b59817b16395ace2ab810d234202dc05e96b2ae8b5d040c08bf8ae87))) (q (ReplayFast.packedGroup 6 0x28c4ade8901123e5394aa3451b928615ac4c187670be200842f5801b0f8a244c4a386e10a3602cc0628cd11d220dfc4e894c3283d146e4a1851b140a04741c389e4928f250c28d8a05023a38644f249139286146c502811d13ca1d9c35b8e19146d146e4a1856b0a3521e61b08a268ad7250c08e887913ca15ac4ea89588ad706042b548798ad6047443c894713de275448949478ffe0eacaf3487993f2155cbdb876713aa21e44a3818112c9251e3f886b7097606044a3837511ae23fcae348798b4a468c0c089608ad715ac48a887888e71fa42394879adc6155cbdb811d0ece277c4e58a090976283443c933f0f321e9c3f38a111ae61adc49989050f8515ae4a18a05128604744f28869147e1d9c2b586b7129515ae1c4814d02de02c44348a3f0ad6252e51b83671de115ae2f885f50bf217ac2f184bb13b215ac47f87c31475250eb51894b0ece12e40be8183030e250c49d894f14260e241b3896512d24f443f580b11de2258435b8ff7a61223fc3e14ef190124e124a1c94b128627544bd49439296250c1f38edb142616ac91493af131e25fc075898b0fd61e6c1b2963a9c7b1dbc3fe94b49c330a0c40497889ae71adc3b587c8929704740c389df1ae6060c4a54d73823a5cfc0be8974948f169ca624a2d8ede52d2514ca290fe61fe45234a29941a1fac5084a158ede1ff496f4a138f4e16e41f584f5028e4d224fec86b0f7d27d61cb929e9337060c4c14955a03e3fdc1168f3692a340647f8822d1e61250e414896c927f06044ac4913830225a2463c86b2d6d1f8e8119071044a44ba28dc17b1305125e8ec93a329b90b460c18a04823b231c28d899b122624fc168876f0b720474a9885510a361d9c4cd84b9092e566c3f1493f8306266a08ec4970a360b444cd893f0ede200408e852b0f2a060c35980130036022c4008767097217c42fa85f90bd6178c4b28951128619ac2758961000609fc4ec908b284e032446988b52479250e2f585e32b3619c249fc2d110021dbc2dc851b0ab654c449f811c8fc717c42fa85f90bd6178c4b28961128625544ec97aa823b009400d95fd0fc60e5c08e493f85a21dbc2dc855b2a62200492e875726d2125c1f483e70a36006c00990e3011211443208767133612e42f885f50bf217ac2f186b3072a1f7c3cc818312ca258449f859913b209ec3878901123e4d924cdc2d10ede146c24b88c70632004c2f885f5004a17e42f585e3003628144ac880124d20e5c9dd85130b1e27d415289fd0ab64da451b89d913364d34044499b8ab627441f383e90bd6006c228866f133607140398df31c7a0b8c70c49fd892e0b444638a050ece146c4ac80130036022c50a84b500ea2736acd89cc93eb046417b825b02e5244e0c1894e8b2748dcba044bd8a8212f2168c767092e146c48983190be217d44fa87ad13fa26e416885932cf249a2168c51b092e25644638a0524d20d6cb3c92370b52274451894f305fe0a2c3ad80ed05a127f625c87eb283e060c4a1893b2f5659e42d4895493eb125c51d851b2821244e4b48183147d20ee489940d055a0adcb35451b8a360c6401285f510760b54152855f092e0f9c00985f10bc63b6c4fa875f0eca534c3d6973f13fa28b450994ed145128b618c80250bea0b5415285350f220f4c514828b1ae527d628d8497107627d45168319004a17d416a82a51de2521cb9f8a2905163c02778c497107628b418c80250bea0b54152855f261a28a41458ef11e03429c6da96ff2df93bc600985e30ebd36d685382bf2df928b61f394e2945326e40be896c93eb0f9c76d85f50abe178c4fa853d2a9d27f61bc837b131d27d600d80210a365cfc06291b30be253642f5883b13fa1b841f38edb05aa157c18c85f50bc627d43d687650f2614d450983d904fe087c0e2826694270fac27a815d82aa05724fac51b2e7e0f9c76d84970ece004c2fa80250042178c00d87650f1e1f9c4fa89832a1225b44bf84b92f5527d628d83d500360084b9f80c50be253642f5883b13fa1b8424b8767145227d427594d51366284cb3d914d29a21adc84386fd22a128a61ea82d50be200842f5801b038a5b1c13149fd87ce3b6c2fa85e310121d943c7451b892e231c3b383e7140a12e4514897b1db627f42a0851b141928a60be8a049077157c24b88c7107628144e597b7144b05f44bd49f5810e19bca07483b892e0c6441d89d1071a27d241dc31900260094010801b107627d40be92a112e12886400851293eb17d401281110ee65df241dc013004a008400d838d02fa0e4c4b8483790125b9228dc5990f3a157cbdb810d13965c941bd9394892f231c3b3883b122a0c645108a0d0b6a530c4e580b32d0e20dc45c8833027e1e7424b89f508b212c42cf851a892f1e742da94c3139602ccb4385a309c2282425d84972cba284241dc8c71076245418c8a2193f225ea41dc8c7122a05d44a74497907624dc41b88b90d6e0df4b268496918f28840bd88c69443061c0c08a210b76289418c8db509ea05045148a1d0b56535a514ca250b76530c6da89d113720d4c1f38edb146228fc2cd8a3b144f1d6c6ee4a25863227e2510c31912b227e62ab85bb09ea16940a0933f0ffe535a13cc30104f20f3a463c1871306060449d9707004a004c00d80210b6a530c4b8836d063254241ab97b912fe006c0108013004a) (q (ReplayFast.packedGroup 6 0x1c67581ab290e001c67581ab00764e842e841ab835634a265bd6030c9906ae65b800719d614c42918d1519aa04d40928d2b1a6e010469181ab274229e41628d409a57001cbab8cea9a4f14c429181369a4713cc296852308a2114c23e80489a2b13cc27c85310a46011409b8100998f18843c94007800e34a2596c72b0d4d2c9630281cf0c521932579c8451142182a306c42501210c5e3178316835713cc0d5431b885e3fda18bc4f709ea18449a9418f806e01740fe947a800f001c691818f045a34aa003c18f000e34542c485870b0a14b42978531048654ac120823f0952331c697817306960c5c0b38b250c1a2cb218bc0071a2a08fc1208d2f198e059c0038d1509ee16240c78587047e0d2c27c8d2b1a5e0c6c69382a5037a14c412081730a5a161412184a9062e0d745a94317862e09fc29880071a2a09042c4823f02e6331c1218d3d0a5e161ca95848f1a66183457b81e503c634dc65b868d888e545a306c0071a2a090c69e8241198e123c699831704fe0a0c2988589047e05cc35b8af303ca078c69b96c5196d0c5e0c78d2b000e345411f8d2f076216242c3834b0a6209040b98cc70a5a161412184a91a7a14bca9584f709f20c5c15281b702ce2b9c5998b3d03ca1f1c35b8d371a8a1ccc59c43179a5e0ec429785311a4e0bcc18d82d717cd06ce421887f062d06ae212842f086234c49978d32831f056466a812302b254940038d15036632dc0ac8cd5035613cc53f860d03f2298c0f28d37285634c427e818f1a8118360d580071a2a06cc65b8d2303ba298c0fe85d1249208bc69c41b382b233540d580071a2a13cc298852300da078c092813514c629fc0d98d4109fa34c42e881fb1a46010c21f91b48ba314bc2918792836706ac29181590a6201b409a8cd5024a078c53180071a2a066492481b3018e331a0d9c06d0326161c2c2825b0d1a090427b84f52c7106ae15d82c10ba234aa0c7c6131069001e0d5800703660aec154818f1bce34ac1938d26836706cc16c8d2709ee0b549b141b3836620f44878007039618328dac0d71a6518368ed81ad0c56015469e825d198d175e09380788ba3056466a41b389e606cc2fe860d106a3502003c4f3000e183c3048d31236e34e2003c007109620fc297853103560bdc0c784f303675ae401a80311a6233548db930902b234aa003c52f0a6206ac17b818f1a5e0b6c0e584f3000e46d441e85d7254a06cc69b85d12d7200d40168d31285632da2ebc1cb09e6000402896b92d7632dc3078d37285634c20c7c2a92c5a349a003cd2f05b6072c8ed8d2f05b6072c2eb93651a4e063c00381aca6cb14bc29881ab05ee58b29b1c4f905414d5e01b84f509f2026caea534985b2268a985d3091a0e08ac67553098466089c69c52df8a4655ba95bc1cd255f18aca289271abe61b02934c7472bd24802924c6191069455e26584cf18e5429e279955c9e03225c193883a9dfb150c9244c71898e133c6384eb1a1e6448415f9156912f225c75893a71d4e0b0c77e42b385665bf485342b385663c02758c897274e0aec15f8eb0867b0cfc19e523da47a423c37c9094a47b1b9c376908c89b7136c95b4e45885e3912905cbdb03362e7289cc7290d5944263f492ae9fef00bcb414fc58c1e5a6a4a3c59f128d01ae03d806a9f7304449ab4fb386ce5bb278fc60728c53c5e3b796f89de31c1cb4b44bd8b2e12f26f3c4f91bcd28c63078a309d23078cae946cb8cf65da2230c4610d9502962c280a4815302a4add44038b4e100a710d27102393866b84930a83875cdc0e149078b06241a6f7c7f72b8d37a6263952e9bcf14c4a8f4cd18fd6582a5f2c59d26c516862d09594952b0ddca384a31806a0fda513c17d03062c244148a82943b0e34a374a138ee218d4a1d4a118bba17a43b8865d13f35dec3b249ef837e0bda3aac7a90ea927962d585a9235d277e0cd8dd71ed6076c78c49d9856a0ae47d444058b4e10124e8c9d113b23d1c0ea8f9693b3073c0e4908293a33f747db81e11e39272e85282e321c1263e4c789cb1bce07ac0f48dee9397263c6f48fb303da3f124c7c98f1396074c0ea8e209397263c70281db20b1263e0e881d903ae38324c5c98f131659b40e881d91e91263e4c7977903ba07947dc498f9e323c5c0f58f1e931707240e7979c92f70b8c7a949698b761644298816c92cb177c41a859092c317bc2ef8764814706540068021014646524a9c1a3237e177c006821e9297412c7a582b51da5251e2588be49287250c051839321b646e42dd814122da14c40af859092870e4cb34430f90f60c3a489c6df2e5d1fc62af930c8ecf453c8a986e522a915ae27a94d68a37482c29e923a823b146c48a89430ad604744ba851b0ece17c4b7189130bd61b844c7898b130e25ec35b84bb0fe20d8c4c589870be2178c354869702b244aa3f8c98b0fe20f9c8ec897f0b3a0d8c34b95c72b865ada4a1c51b02f6250c4a3894b12a628424a5c9150a35251e28d85a502f6146c3b3894712961f9c4038a0d14121adc05984bb1fed252e94c851a928f5ba428d494382f6146c08e891513bd244e28d876f15291f3e35b87f10f9d21e62ce88788a37250c08e89e50a3628fc1d08943023a279428d8a3f10d228143b7876725ba4cd43f387fd0d6628dc51d87a70b720fac27a81471426164450e85a9095e) (ReplayFast.packedGroup 6 0x262a5e5c6a32d9d2e4e1149098968f137c04397389583185c6634a1989520472464c76f0fc909e6911853e817f02fc13c8c46817f28645a380bf2e7e2b0205fc8c919262e4c6108a19168e48dc60080bf191a32443f58bca991f0df409f87a1278d2e4e05f8c8d1726061c6234b93817e323450c8b472452060c5604a1b9d62448487982bb057a3e74af48f06919323245a38a19817e05f464648c984f2311c90a8ac1017e060c6464279817e061c64640bfacb2330c3f392f3168e286c50c8c93017e311c8eb92372de22b046008bcb184102fe6488c93214630049f48937112a0dd405f8181158102fe6618807191e16942ab85c90fce4bcc5a38c91021a232405f82792e522e4aaebc75723f12f2ebd08bcaa78f0d6ca8852f382f624546234ff982223fe2851c17b29f62d1a05fd31309ce239405c80bf01ea03e485148c986c22f2a456c79b0ed6041c1bf8e1f125e24c448f88770f721efcb1893c68acf4bcc2b388c888df1adc3cd859f0d2a116449688ad123a11baaa1c37d13c14ff619a833301521642934d3fd24d2558caa1456f8ade0d9c1c495eaabab1564098534985524d22ae9c195032e0e1c1a255c7802200642af855b011556f615082ae931f262c4c791b1807646c2addc19703220abaad6c1cf1f81567e71a8f8303ce44a2aa4c3652a912996acf830905f62992acfcb7305fe299aacacab52c4a2abaab8ccad18b555be5c487eb170555861ba82fb27533bac7b282b52141410e764905f0572410a9c4c3070602268a9b6c66b041142a608e85b726d925464a890a9044e4e22854d3a91ef13ea67d490a91ec20b0c866555daaba3ca27d4cfa91ee60adc87f555d9f72084e15582129fdf089c7f7554f9c0e089c6fa5347aa5e09827ded54f268e51bc7de906103923f227dec1cb1f79553e7b98f5103d207446f2946f1e494d1e9a38e2503ba38429a3c1e3268d4ea64a882231e8d4e2680c822120cd3c9eab08f272b5a41c2793d38904463d42250c3e907d6128408e4db78e9636dc793822304623cd2793cf4b04563c9a6dbc74b275208cc6db55478db21282a9dc73b049e0822a98c09f2d8d3bf62cd8efc9fd33fa47b190050442414a7f4d5311fd208b47955531844e088c79f488b902a222aa97c6d9023a5282a87c5af2a1d084e760821329ab5354750552b8442417aa8fcffb045e40faa6bcf3b1e863d427dcd4d71f71287650e82f4a9e700ec9c94d81813e360291fd32323293ee691f8f3e9d6b54ec17b80e3250537de7dc8eb4897f12fc1f784709b97372c09081231bed372e6e581271d7153b61bd837f15f553ae01d948727421e3aa72c03b03ea46fa801d0031d72404415c8ffca007539476182ab2005539616282ad1d6d415682a96650ebd538ebc89200a9b31dcc92e82f69e8708841128fa49d6b3ad47a154d7a77a3cac1128f6ca9ab3b041128eaea61355c4bd140ef81de4c2475954d18ee60bdaa67c0870cde084208ac74f02294f3686d85909fdb07a47b64f3d9e7a3fb476482b520853fb616082a91d8d3cf679f8f3d1d413ad683982291fd933ce1568cf28427084c1108eb4a5470b3476482211d7148b691692a305860b1475952a39de60b347b950558bbe1784951821ea08f411c82a507581da0c2c7524fb99f723e1c11090269f7308949e64edfa0ea3ee476f507585520aac7545047a0ea0ab48235051a0a2404c11082251ee64f7c87e54c9807646faa5ec29f241a17bc00e821e9d6b48fc1608eb5296b08a4769523fa47e3fa2760cec11d6a08bc74f5483844a4f7c78852ff8dbe13aa21ad2ff08690c3e16d830e96e31fd4bd54a6395c605d40be8a6326862dc2a3dd409268604028c0c0b9230151c615994638bca17dc3b2542b91fe1c328f8c34523e20d2a5cbc4cf098a2e5a885c17d16e142ae26794ea9deb433c7ba90ab05860b048858cbd1de9504e0be8af4a157433c7ba82a921551f7e3b787de971f2e3c536540fa81e24f2a08c7f5174d503e0c18998a48317742f39240a81b162c3ed84a89ed73dac0f181e91e913dae82c81df1ed550162ab85c88ea30a7cb4487512ce9500ea09812e8263043409853e38f4e0d3a4bec2fb12f93ea615482ad1f514f6ea5e93db030605d459b53db830252f29ddc52f0d0a488a9dad3190f1d1eee34a87f70f75326664c87ed192d4e9e2a8853ea72b156c22652c1823a4f6c37050e78fea4b0285ece271bf20c8470947a58f461e948fe92409f1b439c7c682a921794dee44b959705654d967198e350f6238ba9a9d10d26a642d29b1c193032a09828f1c7a30f4a478c92053538642408a997d653139d4c267b982ab1ec14b06261940327691b1e31486050d8d34ae6958deaa54b0a2c5fb4db9872236e4afe5265abae16b2915c85d0f71474669b922aa36b14ac69b925c9e2f1e8c28994d91e2e52ca7fbc017001e04ccacf812e9093163c2bc85510c7a1e5431788489f730b047ab4db99f72090c1f04da9899e274a6a2c00f011935062ff86751a7b192ca4186be9a730154ba74d378c261e52695cd2b1fa134ce30e93e29a630c1c13b9052910322044484d2f9c0e076c8344d2b83ce3c6a694c4f92e41348e420931a9a2b1cf44074ceb88824b0266fccdf1b7213f46d44cd5832a13dc27a868124c918060ea94468ba319ec95e41ab8c4e18040f591d0800f))))) (q (q (q (ReplayFast.packedGroup 6 0x223e9b3936b10be41c45a48b3716c609dc5788b610b3e223c6ee8b1b073257f2447c7572649217e0a38d9d1b424dac14193db254a217c88695eb195204447fc87730abe49b4a61926690bf1b8c18c8245048e08e411f8e8f2262408c7eb80970cf218ac10c885f111e02cc36052678696499c3309196a54b0a0c59b936b16c60a0457892a504d22c6c8c58301079e224472493e916c153466248c5b07de30f299fd5c118c609ec5c1529382225342654d5a918ce0dfc5fb4493819a3a3a0b7c16f19520504249933f0b4a4d0c481852b02c245b48d0803f25c238d41228be981a641c2249cca929f64a4c654816f17d241c42498271270a56d2249cca902de4a4c5f4907104e232a498980c3016e02c40a08e432e7e05bc9498be920e231246298c5b01a6124c71a8c3d010602ba5f4c28305025cbc122910d25422fa4a90572f85020a0c9899521061b0c3486e569d80e65deaa90cb83155e01cc71a945bad8249129a6c0372af54a4e654809302dd4876b53912882df330ca2d8ca92a4205bc63180c32626302e0c08ad682df05bc89080c31227033c747416f922654840a084ed01864c4c949972f2d3a05ba5f4cbe9181630ba0b7c16f02d60dac29e934d030248729a6d34d0619302e1b68c0aa43b2a7c5498adb243a49bab97c0c326264a4cadacc1717ee2abc63397a117795486a0c945b89d24484a2d8c9509623272a2dc4e92242131cbaf541982824eca654d72f2efa32a2993caa700ee299a654d6e3195147fe0c0975c995347fc65492a59b3a368495293da995332a4a2d8b36a54b157c3b9926d239a486c99386692a4147fe8ff95b52c8215e42c787a302c2506485a96ad02f64a9460b51ffab6a59043d191feaefb5cbc14183e2ade707540e481d322525bcc7c1577b80ea2e32bbcc0771571516e1d6945b2219209641280b4aee70e341ee5771805216428ffcb07164e2c6c14f91feaed31d6c89957658abe428abafc4e9190e12ec890575d94aa29641f78a52ae83167cb17573996621a5459d4c33ae825ce46198c6aae832ce45b3837116515ce61bb837d18315cbe66197278d5a5b1c897572384865c12b63d723195e1a6464b54d58bfe5d3a90fc5e1243d52d634487ac9d8353547608221296924665c2891913a5550e3d0950f125e550a783c45d23725b1c7835725806e4c12b91c6970d3e3252aefd5df09595c863cd8544ae3f074c7924e59a99246fc022812e84df066c1378e5893df154c46d97912eb91df63be89eeae135c2456e869f15895c2634b8699158d5c1e7be82a921615bfeb7f86970d323132b7fcc690d3e312ab7ecaa908de2aaab7ccbb707de2ed250ec1110ee64cc4179972d143a49b22b3c07500e62dea257c4b30a961dac2b3446f895e11ba2b3c6b70826159a967c4d9259e5562b79d4871c695bc61ea9052addf2efc3ad8c5ca9c3538498d56ed8cf20144af9c62b036257cc35f534783764d1ab72c60f033d5b165e58488ad0b167cb6255118f425442233c58508cd15be914856e920f065c48344a78942129aae4c7ab2b913fe63b98ff8a3a31dcc8e851758dde45d2b13c5752ee132ce6599626a36b076cb42434f8f4e0d3a879c80121e5174638a85d09e3f14f48da4c0d805e3c7a36ac5531819118626c8460814b15fc05246c98d9e1b2436a811d0bf521d61bc8874a49700dc92556e1852a5d9221ec55d08791b4622d86d0ad9f167cb8f45698b6215a2b33c0312ccd5b163f69796acb7076cbaf55cb8ffa5dca24cc537093154461bd951088cf15dc23349078ede596a096c12d120d51163029444ab5f0654b9345458a8a56ba8f0d1e108a552868cb94a12b954b3e29c8777259d5ade24792aeabf716dc3be95faa4870fa41f58a188f4b1e94921569b86122eaaa14c5510ec619843c64cad963e0bec585430d861a50a2654c3ad161e4432606c0fd08090dce1b98c0c994f32a465687ed194d570613e95c0ad2f13cc20185a72d07465cb7052bb8ee2488c8cb92baaca3169cb2854898ee61544a444ca9995a32a25bbc4a30239272e4e58fc6861b0c0c1868b76acf719543a056798fee2f72b36cc2b0fee30b2b35c193032a097a256c8590d51124e2a184ad0925462e1ba837716352d1e29c866b168e462a5f4c37506e22fa2b32d1191ef2073c7e7565d8a5614f43c6564d95c21fe456d484185f62102b1cc7732ddd58c6b918b00a9731dcca5c542b89761adc46b942aac4b0e94b65560b832606441034cb586d64ac2659ccb319690bce3b981112e5a0bca3e7c7cf159932d665a87f90fda32c2afed10d076e4372af4c3ab12264f2408e923e92270eac48980c30a7a05c21a7c3a3029a0d3a16cc2d916d5579e23b847f0b2154e654082fb152550a6549830114d547f636f811d23f9484e909931ca13f427c7e082e3219d4bce829906305b63ed2440c2fb110149969799264a78f1fec3fc8adca5e71fec3fc8b64a4cb2d843fb8b5ea42b1fec3fc8c30a3c71b7cb21491b9bd254e4ad944958e1a23fc48088b5123e246c24a51d783923de2655c69f0d3232aa879c76f26bd428e3b79429297d3ef6aa584e89e0f162c2c683489d631e3c3b68764998f435c1178f6299271bbc8344775a3c61dd2648d5c30f8532361c696f2988f16643ce835b24c922061b6835305160f3c440832498431dccb3a4c019f7a) (ReplayFast.packedGroup 6 0x173602789eb052f05bc898802b1f06173489482971fae120424286592242445c45086ef085223bc59246598c0a11a424084852242445c01a888e852f44c42e691291f0618140b7804f005611a414b9023090212148909117006a10a41f9889911be45d41208e8e8b9b3e0c0b79131009e00ac23487290c221af47eb8481090a121c89091170da238d4b988205254e5c14baa8e8f091e173432c46d18c1e00d40e6805108565a04a2646bd8c221ca46ce8da1048207ec31a8e8f090244840658e352e6251bc9b981110eb919665cd84cf17310c36340920282df44c4027802b225e05bc18690230452556a186cfe7225e3e0c304823b046e3a3c7eb8055061a44a437281cf2e9d0c367c182371fae08ec747970500aa182433a8469289a212c18691170da211f43749120861b226c315818907ca00d451888cd0d7a42ca0b7d131225e013c01584691c6a0c3402089eb225217fc37286590f3e05ba32cc9eb2252069423e81f322423f5c218965a861b38d4898912f0cea013c01584691f0618241149023061a3f5c0e6865922521b940b786d188fa08ec89096b71d1d1966898862b039a44bc1149023005a182433a802b0cb23a3c859945110961b4488b847d22421ba4b5b46d1913644bc30481890cea11a41f28a31119a1af627d87590e8a47ec89946598476013a186d12f1f0608a48118297846e013a0b7ce3502de445a027c02b08d241c40278297061a448432c803b0c3a1af489481a7038e07d47eb86d1090a445a368c6290e12180c214864d8c9a239c474890f113606c400083f28cb319641869121052e41c40158f830d7a44a43848f27049e09542428fd71d1e445c21494448d7b0a5c3658659861a448414b804f00561284a79913120e211a46ce8da11f063c9c2429117006a183c319912903c210a41f9960328a918ce243847b11da0cf43408195013e00dc24286110d7a099402c814f23d648cc3d4863324061b4432c96be8d7b18440ca805d28de093401b88ed029e3862186c30d052f244c8909071052e1f8c12a881c852f217c4898743224241c489791290dfa1af40279131094219d43f1809f29ca3f5c0ea96b71d1e437401d819120e201641f18251004e4434afe82db13a6246414b95329227217c35e804f005644bc89485ff20e21bf423f89130fc6093c12a8fd71d1e075469c4913a25e44a42ff90710dfa1ceca7287e320e23f5c89481d5007606444898d391d1d244e86e809f20e236746d0805904a20f8c88695fd14120b6c8c4802713a62464bcd829721b5217e35e9487009d0a4e02c808c80a7111c029404f85264f7c027425984b24b02186c48100550a4e897804f1c6a41c43f1885f22420c341278fd72eae44a4149944123690c3689888db0619217e71a802b08d211f488b830d2262093c7eb831b2eae44a2186d1170c0e38d401584692eae44a40f6816fad4e5984b019452809f38d401586bd20e2120402740538e36217a015c16f0056014c01b80af01360c344899120861b0c349ef80531f0641c401b91f70442408a423c7272f1d014e9ef8f83171644a4302959f108e448471a80531b3a36845f4844f0086186c4f292d10cfa1aba5f4c4310b7a0fd43168c710e32445c89886270c9a23a444d84c52cc12e2e89c8052908f014c186c72f0d59014e9ef8e3520e2013c71a90711f06077c01685bd00a644a4302830d084a211c0cf8f2723ee00fc77f82c121b9211e30281df108e234406494551d1e4874898430d9f06181471a907103be13b438b91310c5a5a9ca2a88e7121e03247938e8f049a57b47eb40538c221c9c186402b8056014c7f38f83225e00dc8fb917880a700ac01b8052903b034474746bda25e41c41178f8287eb13148ab402b80561af41fa479f838e46fa35ece35225e27ac894881d1fae510c2edc8db222d0fd6015804100a747dc3f1402b9c6a05bc0158be8809f035c890402b9f0638d49c2912f1f0608a4811823d2262182471a85bd00561094027912123ee00fc0218eff222e014c89494532cce01340288e8f04823f5a029d1f70086445c212823d22621cd4274848b0cea08ec11b8e8f1fae4adca288fc51095013e11490230476032c747402ba25e08f489886750c1200b40c485bd1b36367c015912123ee13b4272803f00861b8c39a848b1dfe445c89483e5298e10bc31388e711d2599c2ed88df107e226c02780530d7a57dcb5e83f50ed21e7c15a8541118900ae11e802b222e101e02191f68057101c898912f0dd212ac2368c0d171631cc4518739104247dc015803f1dfd514e3729452805707ec7eb90dd00a200aaa63c6e30e6a1c8c8949131085e514a9c2c1e321b94a9634086aea4f31874a63521d8e2e4efa447c42907e5217e317820324f118b630d92fa880f10c421591292ec6445a186c6ab0d023c9a0b7ccc302dd0c160ff8201243905be203816f10fa5c9c203816f073e4e14950862d060a0e7c950830d0c5b0e7c95093850c5a0a04838839f2bf918b65fb8aaf21ba0bfc5de440782de101cb934493aa720c0cb4d40578c5a015c0d8430597ee2abc5c1830521b9101e0a38da126ce4f6c20383992bd6157c93694c32f06198470a4407a6ce4f6c42f8493264a4ca45a39505080e445ca8d94d08927217c8389367111e4dac654910d0926499e0bd8b8289275bcc7eb82570925)) (q (ReplayFast.packedGroup 6 0x7b45c7418f8e16290c13b8c69031e446c3d8911e97d300ac027816f217645e40ca8687049e094c12a86df0dba4b04274870b07b6290c13b8be918d2063c3d88fcf223e0724b075179acb245e2641cc830ff231f28bcc3e3237a1dbc8ed91790dbe13a444e80d103ea097ca1d83ab27b545e6337820309da45e28edd61b237b1d2c3438195049e094c36f86dd2582199c10451b582ea2ac28bcc0d301b203c28abc37b06fe2ca285dc02b02de42ea385c7010e16446a85dccc31a970f8c6594c7387be32ca182c7010e0e448a0b7c04f060a352c0d086e30e960954639826d0e3611f40b74fc594221e3a6a5c66b0e861b8c0e3847d02de32de2169324852f17849da416f8e9632dc6a5824f04aa180c0b78d39052d38665cd83ef2ae129c662c87eb18ad0f366098b32860b013c36b83e3009e0c1470c87430cd619a401596771716185c97d8a71079a55c45cd84c126c13866027871b118a0c126a7d22322d528fe2ef8426947748648d04a29945228fc51d87ed1a9d36863a9829e9b3f48640b94d9ba7a24f6a6a7ca291409352e7bb822f222532de0e88f7a98e72fa41178c731ef1286612e83de860b1d2c12a830514310a5e14b8e5c81af397473d82b51ca9034606b80d099375c941084ba380765242521cb85173a1fe45d14a379412290c3fc8a36972323d417a4b8b97222e2a027c04f2eae231264cc3ef222521d60838874974b0e54289463fa51a02222edcba30bb62e72294c3a72175149e29385290c7e4d6a5cdcc8518792e4664c87f90fe6326a5c5cc4d189e1fac6244a718aa216a493449f9a6864a6c04849e58f1e4c743b787a313f1238e04680910abe5c32462c42d0f1d22960f681d31fa1018603080c4913b0104977488f8bfe1ebe028974e8f3f1e7cb4e80750fd62e423cfca6b0fd629c20f4c79f1c5a07a486a479f83da07ac70d475d81a622922edc7eb1749063e62584c52cee318a02bc9d305fe2ac2027c04f1e82015c0c78fb50396414a0c7c04f0bb63d0402b818f20d2079482945db809e381c027874b1e82015c0e68fb5049a193a1dfcdcf26410eee7be888f1ef107461179122809f015c02783bb077e3c6c0e88f62877f013c1dd8057031e3dec0f58f628777015c0ee81c91f82015c0ee81e121aa063e02e802b00ae071c3a5818f28de1cfc12590bb006e02249a183d9196503466e280d11c550b9e1738dd903da3dea173c1e103be38b2027c2e70776013c6ec43bb85ce015c0ef88a485cf015c2ed82e5af4a077c0e48dea80af00ac3a5875d077e41ac8368e070cea1b9c3cf80570e7e419c1728e752c12123cb5b816f0496414c1ed8a1707763152172d06b20da1b9c33a874b04a2093450b8fb50f8e18ac35f88f9102a4bcc8ed40578f3e11a401b906b20da1b9c7a086091a9a1d2c23e847708fe419401a8057196e063c1258b9b20d1015e7a0803507ca41ac37386090cea06246a58d4f0e9609341288fb5142e18ac3e386bf11f223dc8de8815113a2384471819f00ae476c1f98a310d420b8c17282e70a861d643d7479f806e47dc3a545cd8916109427343bf8eba00ac3a585cd118a128439f8b8b13ca1e7c6cd8cfb1ef20efc6394d9b8f3e00ac3a5875d118a1cfc5c589e5094217341178d9717d20efe01b819500b216ac8c48251142e1f1c1df8d9b07c631aa6cdd17b2ad931ce0688e5c97d3446c0688e889233036488d48c58f3e00ac5c585cd0eba31cc6ec88c512312e6e50b86270f8e3502462c74b013e33ec7be803708fe09441268a1717363c6c3e383bf17d218ac6a08f7a8f5f1ebc4624c739a0a11fc23b847d0b9a1d2c04f8195045e365c7179113006e00d43078c7311d232dc0c7805d04961cec8c48a172f361f1c1df90db0f4e0f6c6354cb7852e341404f816f04ca42cc19e90db043e5e6c2ef85ef02a646b4b3982ae98e71d2c04f822f1b2e00dc23e911308fe11a4128824d142e05bc3e383bf17362fa48918b25084a0824a8c4b258c1e00d41f9960316492fa61288059006e065422392e126860f8c2758a0918d646249f8956c9737016426a84df018a4a849704b8b8eba1d2c50cd1f7006e27966ec822f1c5d24660668e5c9227189c3158fd091df0334744481d903a419a3aec02b01a641b43ae864e91d30fa450c475da0d61b9c33a874b049a1d747da4305860a013a205c4250815223e2df96c690bf11b4832481d819639d206bc0d701923a123cfd12b045e3dfa3aec62b04a251748ef8a168d7b18ac938945c8cb306548cb90da82df05bc78d464f818e39d22edc24d0e95173638086f522550c1606482979cea08bc744416f9f6a08bc7e9404f81923972015c04f02de0a5c2e692791c6a27ac894802b03b6090c7eb402b809e0a5c2e6802b24f238d4234848513d6502c88b912903e60c1430196611fae2284314864e8b9b05bc0279723052e05bc027802b0b9a408c1218fd71f06092474786cb225218a432c967f235517360b7823d009d0a5e0b7804f005644bc2e69129052e3e0c2ed8fe71c69176e14b8f8308d2090c7eb86bd0bb6448235ec46908fa0c6c88b45dba36a23a444d96610bb517360b7804f225e27ac7c18297847a45e20b7c04f005644c40b7829724f238d42e691290d7a3f5c0ed86271c6a11a424084852242445cb5386ef0c0632dcb3046bd809e05bc14b81f32815) (q (ReplayFast.packedGroup 6 0x9e439c847d015a1b8c8df802b009e02a45d3851304722fa2283c08f009e09e439c84d5023a02ac0568507032608fc12093db0282367a283c08f012209e40568507237e02a2283c02b174e024c9ed42798cd6013c39a89eb04f2320c6518241046e141a651c08f009e1cd413c8c83136627ac0158ca30d3a328ca6081950a0d328e5d395a31ec607347e045859ef207347e7450796b6032c70c4279811e013c39a89b313d602b4015808d0122006402e810f00be09e4b61975109e6141ca608781174e14fc6be94951a3509e6047804f0e6a26cc2d584890b0a15fc22e86610abe09e2650cf7f0452407a641c04f13d61cd4015808f015638c40018ea7047208ec7138c831b8a4ddc3e3848f18b2328c3fc8ca097d32e3c76e869317d2476c2178e2e97d3510c6958dd8971f2e3c88946098c1244442188e288c1310a42158e2c811f023c65b81a1011f1824141802b0c122fa4047519d9d0e073c72e5179819e3862881c5ff0c0a3df276ed1df2245326688c8f7903ce38aa5f4c6d704862fa25d3cba72ade1fe43f68ba097d31c743c78249047a3864b508b8b0e3a1c8c3718c992a5e1d84aba8be899332e2c371861f0ec62fa65f482a5193246ba753cdd91c5e34ae1148df8994f32147aa82ab1d4d321615482c11db9174e2e986da96b72d6c88d48f791ee3dec6ec81ef1ec523de47b81e303ca38b247bd0d503ce386a470c0c7019e000a3cfd0151eea08a488345d383b2073c7b142a5994e55c2047c08f0c120a360208281237d09de8bc879f174d02a68818d2a811f00ac30482770e721b8c05482812d465a84a55808f0f8a14a49b5869d1c32217c8ce86930ba6015401b8409015e023400e8095084a46bc5c791df0bfe0f9431494451efe3cb433a86bf11f223dc40a88e1105a06d43a28219051a0a947aa485f8a5208fc92081c48ba7386434980552206174c89186c71ef91a7612285128d27217c7e9408f84ee1ce4a5596a12d460a0c14086e3171647ec70c808f04ce321401b80af011a022404a842524da4c4c1d68319235e217c34f86930d3a2e9c8ef86290c92073c4738f2d10ae08628efcf7b0452406a8d7d1231efa51147e94c859716477c272878f2d3e32142a887630f2a488c29c9698811f1b8c13b873905020a0c8fd94ab047e46bc01b8409011e4dcc76d926d038a17742f4876524b546bea5596a12d461ce490e855b24c64f6c9369693038a010c2ee91891c8646ba931c1710a7a45aa90ec4e52cd24f6c93681c500d2177425492fb2b42533464251fb9716090404d9755015e00fc02194cd190a477e21291db10be1a7c5d39103a206073c0ed8dd8a3b744ac8918f7d1c5e3f4c302965aa17715dc2c6976d015d38668de8e888ba746f442f8e1900aa174c2ff95f3224938668de885f00aa5d3c8928e2d2dda406a642cb8b2176448c7179113085e38643a5cc850e961fb464050bb971e1a7c85d51bd9cba08a4736517980ee01cc6429778974f2e7c5d387f3170d440e7bd8e2d039a3f4285dd0bb0e95354627993a68db73f4478d81e51f8102a60158609050609dc39c91f7008600dc01f809f0dc608ec11c8237190602a48918f7d1c5e444c74486db1fa502a65c586e30d261a7c6a885770152531492a8b8b09ca122c3a590bb1c523a0c7bb9115256e3f3285dce1907de329a6a8d0bb09ca156c22893cf1aa142ee254853b1aa305c493193da99074dac3c6d0db0fc109de13b912b1efa1e3480e86790e6a446c37182812956320c7e98d511d1231ccb5b4d51aeaa09147179107039a0144655c7c72be5320e14087352236090474486690196545c7174c738396435a3c6c27723ee00dc7178735223608ec0658e8884ef09dc3c6931d0e6a2fa4334976284ef0a0c8fb8043006e1e3439a86e3047608e411b82810fc22e2c349869f220609dc639846d1eee44547148e83091e4ada639d11d00063de43e381cd174d1e3633496a10e6a1284b8097630e6a12843c68be985062e2c5ad846d171f3ddc114901696b740641148f7890bf3c6c3d8c2291f591e3634480050f521984b14471ba746058236dc42f28891826661804e82df32ac05f404f87c61c6c015804f02de18248348cb30dbe1dbc83586f92e8613ac833965f18ee320c25a8c9c8c131c6c015804f02de18243c6862f0c2e32cc36f86db2582097473a91d50cde080c70384eb0196419a38dc02b009e05bc304871b03411d2e6428c7e8e3732dc304c74b04a61824639874b04a6027c34392dd043d18263a5824f1f6a095473a805504a641ac7a086090f1a1b8c3d8906907be1c6a3d8ca1f2e9d1c6e36c811d0dae1b4c12a8253013e1a1c330871b0cd217ec911906710be16ac056821f1cea418c04f8d4d1aa2051c70a919706921d3c14d906f0f62479c6cf92d320ca539c5ad84fd1d960404063855f2e1a381a42fcb8b2ec6217a4e6c1cd1c0d1e360c881950e950c163b0863c831f063c0e481d51ef5063e78d81e11fa105be027802b02de0c140c7470ba4ca2ce2182c5ab25320f8c0558cb32e2a28b436f86db043e1d2c3c683050e1619bc275478d832232cc056827118c657a436ec17d1671063e85d9659031d09de7e7846d1f99063e015804f02de42ec8bc876f17d21d2c0c886df0dba1b6c08e84e905c21c2c0c78bf9072a4b0430b878d0ab6024463789cd2232) (ReplayFast.packedGroup 6 0x519c34086110d5e195466a87290e4e128431948eb806e238a474c09f24891bce379820711d21bcc17285da91d31bcc17280a9009a45dc452c66b174d1bce026861101521a0439486a88d574d9c4764263a876438c045426181364b6a046c66b0cd202320e9c1d31f6a074c4528dea815301349ef826107c61bcc98e87a3009a19f435582610152098c34288e90902128498c820891d31dbc8519765297e156c9dc8d32903b017c25446f38de609841f146f399661aae130936d015118fe2df8a348bab12042ea426184c20914289863e8d3b1c1437991248a4f0044011810084c3490c054827f0a4e013431f868511d2098231fc527015218c613f8cb28bab1aac33f8fbc8a4f0a0405442618ede08342c287952b8e149a054c0a904c20f8a2c2c6192d99098605482610b0a2e942ed4585850602a2130c0a904c20f8a283c0390c7d0986130804d0ba644e424085852eaa141c5c7458598de161437985bf241603546ec4507819e399c72e81cb1cf90efe05583be84c309841f180a884c3013439485d28153098428380a904c2098c04d804d28ce0b940c78611006e51d434684a12a3255ec224868519664d5c013810b0c62484a130c0a90baa09845d383ab28961a740bd8af08d3b1fe4a0945d5815201340c787270baa419c8eb8fce831f063c7da8a1f20d1175605482e504c654642558dec85cb1a741728fb4815302a42ea8245203d02a62ea82450e9601343949755015120568ce8e668bab17541434651af661b022eac04d0e5217547338e6d1d163974743862b0cf218140e786510f8a2e9a328c6e31a791756026872f0e521b8c173881d0baa3f5489286c71efd17563718a370dc6123c2ea8b9926ee49545ca84c11719175624787f30996175447c88eb102a1944a288fd0903b1b8c5c1881d146f3f3c7bc91190d8f0154363481d898a12e45be850f16fd0b9e02687290e5e033cb3241e983d241a482981ef1c0d079e1738f411c0e079c83440d181a2207470347af8f5e3082510d7b322e91d7674482251cd9193eaf2875d0c9d273621284ec91fb035488d48c580b623f23ecc03b2ac51ebe3c0878924ea238a0e9cd2f03aa074c716478d8af6477234ec2e5139a3d022edc69d0bb51a1668d8a408a0f141c52146378d0a18dc3ec86e08ddb13acb0f84ec8d3b5cd4a088ba08a0f141c3fb87fb173d141e5c187f5170d0eee121823f0a250e2e11e82390715013e0be8a5c809b013c46283bb009e090c1dd804f009a08fc1ee404d877600ac026911f009d0eee283804d0056013c13f83bb0d3a08f411c8a210dda1b6c37c46ed8ba6176a34ec3bb0a0e013c015804d29b63b7436d827f0d3a5d5413385d3072a176a1ddc507009e0eec11c83dc87770eec3d7804e87771e34283804f04fe0eec026802b17d21bb40278ea71a5609141ee85068f1b013c3c687afa9b6141a3c6c50707760134015804f174a09fc2ed878d04ce5d54651478d84fe0914651917916b61bb622386ec8df3448c37391248ddb02b4046965709d50e2e1c5878c8d3b3b74881869301521ebc753450780560eec234804d009e0a1c5cd81c70d2632cc34e8e1900aa141c68d88e91dba320c88186290dda1be423e81b11efa44ac889884b006a1b7c44d941b09d523a633390bb0bea0fac8fe88e88a0f01340158cb3038e013c5208a372176141a34ec2490d3942ee32e866726ba091c90943bb8776013c462c9eb11891b6e37686f922550eee02786db009a13a427684170776090c1208fbd2a1642ea36dc04f0db60eea8d7d4cd0ec91b6e11b82410db545ee121911f847e407e2898cb29f6300dc95a4c7398e63f4a5c7cee921a50eee5c7804d009e0eec27684e9082e3ec401b80af29b6542a7d8c04f009a0eec7d8823d047647dc7de803f2aa93ec60278b8f1d4e34ac12283dc9afb401486b82291ec50eee1dd804f171e00aca6d8be88777013c5c7827f009a00ac1dd84ed09d243cc2ed8d7d088e174a1ddc04f171e536c0278b8f04fe0eec01b975523ee1b6a1ddc02b009e2e3c13f804d077608e45108d7d9946176a1ddcb5b07762e5c5ce43bb9d4e1a4c0e683ba8b0b16147154d2b818e386268dcd1b0fee1fec51c4d1b94021fd45054cb78586447a638c4cd18e12e3e5c7804d009e13b42748417005632cc36f8513263a0914a064ca399465dd47e04ca399460734ad18f62994737640e58e1a98df3f547bf81cd1c612e3e027802b009a2e6c5c781c72d425a8c3498b5b194631bc64185078a0e3b72637c04d005632cc32e866f0cce31bc36f92129947014402a8ea7267a3862641cc8322361be488c4c838dfe1c148914a41948228d43fc8a0697d32fa488e86e722352fa637986ff22552e6e11e809f047232cc3f0c7e122f6436a5c7c04d050e013a3a5c513174d0136027828300991b6e8bc8b5a809b013c140804c811f1d2c5cd404d811e02b48df804d009e1b5c121871d0db600aa026c08f009a137c3348738809b013c140804c8a0f440cba742798b764f6a026c08f04f21ce423e802b015a11a4371804f0a0e047c5f4823f046e090495a91bf0f3e386476e8b8f1d4e00bc026842f2cc2226445188df104201e40f38f7f1efa19d431391e497d3141c0478279015a2fa404691bf0056157c36d85b91f621dbcb8646db974e174e36d85d321aa072c7bd4be9811e)))) (q (q (ReplayFast.packedGroup 6 0x60453993e906ea24bca15891f14922c5cae68a7a95c3155c98688f98fce23e443e827d0302210434b9795151e50ac58c836b11fe4f44058874a91f321f458f44718c76155c3f38ae12436286447c817b0b4a5014255879b06a206042388a57146e1adc58c927311fe240452988b5123e104cafa961c88e3060434b85a52b9a53fc58a8a55124e22cc238852923fd2d4e35b96b111fe52c258cc6b709761f0a58bc6952e812c569d695cd14a92b8631d88070fce0d445708b53171e57e4589827310812c4eb6e84ab162e135c269817b16322c4c5218b1497331d6c99d4b1782f62c5c58c86b7192258f25c7c351100e18ec5a987e716ef09cc4208a4d82f606045264841a7d20dd44204b538fce2c7e4e993e906ea0bec581c937112a09c41e74ae18c76201c2ab85a515c25014a7f95cd09562864afc8b0327d224bc0bd88af160258c493d4b0382f62be2570c7e7142605ec57c8b0304e61a5c1ba942a951b155c9864a7dad0a06045464a49830229f2521c75b0d2a4cea520c543267128de52b968514a928a653e968514f528660bd81811495284e0bd8b0893430ebc1b448fb83022a0a47cc80710bf05ec0c08a5c908f0e849f1463b8c76211c0ac95d4908f18ec40387e70f5e211cb6f817b16d1211e90d83510adb15b40bd8cac8f9f0dd41bb8b1e8adb09ccb6e817b163e0dd41e788911126392446b88af1c8e2d4c2b1856d09a656cc5a647af82f62d923a5c4bb2d291c5e184830317591a76645927318f118ee0c088070fce0d4456e87ff15c218cc542827329fa21f454b876b05f60dd41e788912516392406187ce8c672b8456e8aa306a253f431d8937112a0dc413e86328c7749bca7d8a968c670f3ca7d8609952e0bec54240a582821e9c1d1851b12d20294b3443ff87fe4b3a2f5d55124fe251a2d0c4592d9d14a60ac85a089cb167c6ee43e98b3e02fa1efc18115c10f6e0c094fc84ef16948b6852b0b9106ee55a8175167902a62d292ad0b9101a60c0817b149100ae015804d815201a4120804d015201a40dd934d03264d5c01b945704ee04443d7926c84ef4d3450995e0809b0f8c05480690376096c0318193009a093412b940b01360f6c294874b196628a40f38669108e09dc2af8dcf24ed0f6e02681bb281602a4034825707c6018c0c995e128ee17742f581e70f4a2e9a1ddc00f007e56f20fec7492585074e30481d2837701a4054804d04b6095c0dd81fd07b600dc04d851319664b6c3a041bb815201a412b81bb009a0eec108866f0cd628dc1de965f1c56034c83343bb80d202a412d804d03ee0eec3a08261808209821ddc0a900d2096c12b8513196606ee054806904ae0f7a0c7c5dd11f101a6054819300d2063c121924303760eec02e81f910be32cc1f49372877701a4026818f07760a04a0581bb015208fc12188f70e950eee0c789a1037702a40c78069009a0a0c13f81bb26e63ec42ae86ad090a120447d943a8377063c14180a9048601a402686ad08f61204252804d05061ab42408485089e09fca0580a904860eec2ed8c990d3a31dc50c418f80d202a40c7864f00ba06ec94483e980ba49b42af978303890c5e2c28d4e837702a4034818f0c9e06ec18b8cb2837701743b781ba862f02a4327805d031e01a49be81c50c7606eea1d9288831f01a40548193009a193c0fa858525ae063c1f181bb24861d0424083170a7a488cb4c84e523425ca49ed4317a65245ac64d41bb8f1e06e40c9871707d24d54994916b2a99063e054804d0376064c1f1818f248618cc659418f8b0a063a034c06901520c5c02e85d5806e023218bc069009a1c9c39480d080d302a418b917b0152175402686ad148202a431a86110ce2290c24293952ee601a2521d22f00991756bb9946e862f013405486350c22064c18b8a432486484c659431781524df4a3780d1015201343088a4126fa1754a3b801b0c6a1844338855b032619ec18b944f2446019a520c66b015207f40fd804d0cde2902521c611031f19ec0c74847908e381a520c0d1146f12042764a198c1231f24d0d17b015123e62f386ae831f063c65948479bf208846ec48119bb2373415a8e128c6716149094259adf22eea0c7c63903261b7c12c40a98152063c36b86328fbb12c42628c528c670134054867b0c651a9e16090d28c630394906418f831e0f8c40842e78902211a0c7c2e70c6220440c787dd143202a20e9d1191c5610bc887418f85ce176c026818f0c3a1a9c3ee81d2831f1a9c3ee82e7031e176a353c2e7009a02a433d86110c5e464c370917f0d4d1f7602687dd05ce502c2e985da90230b9c65947dd85ce0134054867b0c2218bc8c986e12c421a9a0e9c18f290a074a389c99f13421fac4cc42e7809a02a438c83e3009a4f7c02680a90e321c4c10482e68de7050440843e987d20fac5bb42e7815201343898719031e2e9a054c2e7009a02a43b787dd11d90b9e054804d05ce1a04319c5850d510b9e31986f30e8202a402682e70c3a1a0424086ae8de70a04026940b05cf18cc02686f305ce12043a048a5802a4dfa173c281050618cc173481591d2082a379c04d01521a042c286ae85cf2e9c054823b05ce2052319c6330de6352c026866b28151bce4f586328d571fa45ef46338c66013430882df015118ce02686330d5602a2319ccb30de602a4452804d0e52) (q (ReplayFast.packedGroup 6 0x3142238cba109762fa20ddc56909762aaa02bc7ff00ad02665db82ff17e1015e238891503762a3402b880701322ac4b7f86ad0d6902662388915013206ec54680570b4a201c3f385b5175a21f4b7f86ad280a34bc69e84ab0b8a31dc50485a529fe14a26b9c13f2a21335617e8bfa995b323c5f841bb88e2245402b88070fce0d44b7f81bb18d2312c59c87ff18d61e6cba0891d1c92387c65641bb8ffe24543f3880708e202642d28057280a3354a7f8a950d5a5bfc0dd8a09156611c448a88072dfe1f9c294c3510a522a9c5548aad162e49fc25f4d4f915a2fba6a5c0bf17ea167c4568b3499ab12ac35696ff152a28242b4451f8d6e147c58b4103991e282a02bc915013211c4403835106d2040c5df8cd516722a3443e805699ab1ffc6358c690fce3354afc91b4820724543f3880708e202643ff83690b4a501425585572b9a16d40818a8d10fa34bc63b8d3d978259145594d2f96a62ad263bc69706d221f40a38351174231dc504879b15562a2c58c925f1ae5040e3f38471122a1ffc2ab95cd0b4a50142558351020615a468d87e708e224543ff85572b9a1694a0284ab06a2040c2b486971a5e2e840dd4d2f922a201c04c8369028e155c2d285b518ee28225d0c79b0d2e2e843e188ff120222d4724891f0f9258bc28e85610b3a12446284b5397860bfc5fe4569956a2acc5288aab04ea2d4a081d5cd0b4a49cc09b8103266257e46978c6d1882317c59d8c5717f6322c2a1841301661dac2b44d2f825e03e40759331026e57e408e8d2f141e2f0c6218c61207a150c22f95db0f325852697c79b1a562ee462888bd187134ae3cd8b1911fe39243a58d7301662c4268dc175167528260ac8dd0892b2a6c9378a8a81331ffc24a814108e22454403809918d6281c50487e70b6a0d445d68c69177e155c0ac95d515625c8462e93e1065a4c0224ac807013211c448a8b390b4a501491781590aae31a463587e706a23354afc94cb156211f424a4cd5977e3174b77859d2e421e5c558891d2436392492389d2995b274c90d91b499235c845df4c6fa43245b25d0c6b717412fa65dc972118a12e966368be915652dce6368bc318c2313c5cc8c4282cb1adc5dc8c4516662fcc0b28c5695cf2b9c5c38b7316f22db46478b88937b2bf4b908b3482cb167c456409982ca026448a85a508e2201c4de94050aae4c340a085a50b6a2e9412291a10a6214f46488c6f2dfe1a5c05680ab141628ea64ccac1084d05962388915175a201c2d294050aae026419681470b6a0564917812f26022e9411f824518de5bfc34b8c6d08e2245413a85a5028e42a43f385b5134202b405581652f361a5c298852d09f2282ca464c6f9c46031c7404a0d95ce05d45334495adfe559a04cc9150b4a11c440385b50132050494f82772daa45b4b3493c90b8a14c429e8c9102b2026c24a8a0d14162acc90c9567015a5bfa24ac1590d2e559c4a7894d14ee125490c8aad00821d6cbd191f321f52fa660d97a117f52e865558c5117725c8462b4873951e51cc5fe40998b4a2eb4a028557013216d440385a5028e31dcafc8471122a125434b95348d6b0564ab344959c4616940638e8102b24f9c04d949d299502662388915100e1694a0280991c3a0564917812f1741026648a85a5175a50142388be90fce31bc134891508e2201c3f38a9501321a3c35689a102cb54d41a8879b02ca12ac1a88175155a2aac2ce86b70166125204cc3192a6a0d443cd809902cb2bf459a854514a1026634b8e231b061e6c14381c70b6205940b38e81049208ec12090f9201a3f1c35a945d109620b410c809902b2559c53b8aad2c7a16744394c91af624afc2564c8b96760dfc5fd4c838b3a22b25d0ceeb1742438263cd5c32c5d2fa648a8471100e2fa263bc4f32bbd2fa62d28be9280931be6368bc318c258f449388c125d22a5455a4be9952a2e925d6c91506d12a560ac812e951f2a545474ba584ea38140ac922f1d92416c5d0c1210d2e2aca5cfc25527a12e3ebda90e095ab4f2491f4a8fa8be2c42530c11913a528aea7d8a8e8f7705ec5308a37162e53fc49391ff0c7722cc93d44718c7611c43ff87bb1052060454347bb8c7611c43ff94ae8c772e7c2ab930d075e2e7c31d87ff0aae2e3c23887e706d21eecae68a2b15aa1d6c08e95b1124e23049748967015602b490c950094572e7c2ab87e70c7611c45c787ff0f76573408e83af06d20d4451582730d2e21f45d282fb24a60dac0c08acf92ce4fb2515c5a5280a1d5c23e94e68f7716941a88a2b17421eeca7f8abf95aa58f449388b311824ba44a38ace8f772b543ad8abf24fa1eea55fc75b25d23bf455f4ad583022b52515c3af06d21694a0284ab0aae05042da83510a5253fc97282730d2e2e845d687bb124e249445989050e22190408e96cf24f6251c22b83ed1456429cb529196975b1d5c0ac9208974b060454c4ba183022b225cfcb9f2dba18ecafc96df171e11c43f38ba109ba05ec5ae8b452c7a1d6c49388c12eee03ac0974ba1adba12acb6f85a502f62d3c5ae86970eb65b3c99d8459168a53fc5aa4b9f8ffe11c45cdc18102f629825c7c471100e2e3c2ac96df02f64c345b34b8f88e2201c570c7ff15c12c560528ae183022b7a4d0c5a509a65012238c9a10c76201c2ab87e706a211c443e8ae1105223ec13986971493) (ReplayFast.packedGroup 6 0x5bfc35681bb2dba169402b85b509ce021c0419713050e53246b0815925a202bc196833101361ac44a58e79177202cc57e41bb81b6100c01c85a51016015c3f3835115522ad42ab8bad15662c5c4938925116624140dd96fd0b3e242c40580db080600e455485a500ae1f9cad984571bd106ee01c840310162ad45598bad1016100c01c80db15522ab41a887e7162e249c4608a770eb63bf455384c70b4a53fc5d040db8ffe036c0dd86332db9036e1a887e7101600e4403846f03765b7426e84d3082612ac02b806d0ac212a46368c611786316413a963d0166249c41580da89535b7426984a90d2e058c6958c511772320c5f944a9adba134c255806d18ae09d4059874b104e036a209cc6918d630fc5df8c5d18aa1e6c2a188bd09de104c0759339239a274a0ddc80b080600e45d6846f02c61f9c4d081ba88df100c01c880b00ae11bcb6e863310160da41a887e7101600e44038057080611bcb6e84d32e92182459d447181d62392237c56d14a1100e0ba87ff06a21f9c01c880b08e212a428e8b3d0b42100c59897392e8224944828927116611bc59984c70b4a153402b890b023e09d4b8794b108af53fc22b86b301164b8440e451d8b4a153402b811f114a5014220851c8953202c2d0880708e2100c08f80390b4a015c3f38b39177e312c452940529fe12ac2208c5529ba11643ab96ce88e31ffc2d08403100e047c01c85a51016015c3f383510e1e1ad4452940529fe12ac38b851f023e11c45e184a918b11c5e6358c9118b90fa62ce83e88807047c2d2880b00ae16d42b687ff0aae1c5c279890b080649cc04592e10032006c02e8be924461dfc3b9876d08ba48240aa90a727764aeca5a83ad04cd1c5e3ff8057023e15b42d0803910161f9c1a881750e1f26f459e460996722cf459a8b330d2e167463c8b188b43202c01c85a1189a201c634811f1a36202c01c87ff18da131c2d280570fce229430494ff0ac6315c35b892d11fe37a2304c80b007231b42d280570fce2294a7f8c5708b21adc48d45a180ae047c2b680391016346a2b6d273114900e63ff803887bf4c4c06184e680731ebc1ef88070072202c02b856d0b421c3c30486ad2dba12ac0bd827d16d22d3c34b8717010e4bf45a28b9916b91c5e14394c915ee066c7a5470f8b4215b440383df2dba00e402b87e7134218cc304811d24e601b40bd827d16d22d744c68b55168a58f43ad85430d2e249c45488c10c8e5ddc57b80eb010201ec8d9810b258918260bd8b668b4315b401c94ae8adb5d241efc03917360f7c01c80570fce0d4445292730ada16840c08aa5150e2b2413e94f729f624a454c889506da5b622d0c80700722b822b6c5a500ae2294a7f811d24e60f7c40380390fce2c540c08a8715922afc1cf8ace8a3b0564a6543df80720f7a254c75b0b41127e34b869f169510ce01a90b284e71dcc0889653239a1c5cad0815528ca527c694856c80730d443f380570866127c403803902b21564ae696dd0b4a53fca8284ab0b6a473401b80af08c6026ca92813325a214ec3cc84a90d66147438786091bde497c3e6403982b209cc21996dd00ae201c01c84e708823b6c2238083023a1f142ac813325061e4c96a94630b4a1262139c159100e10cc02b96dd0072139c043827110160a1c35684411db6020c24f85a50fce16d41a891cd0a3a1c3c304869704e6358419692d0807300e43d747bb82f625aa3d7c80b06d11c5e02e8de72e1915b62c887532b2d00e621996dd0c6615b4939811d100e127c02b87e706a200e4304870f02b2051cb6e85590b4a16d423b922f0e2e0cb4a9185908e2f5b740a385a508ee015c01b86970ab2202c2da82731b460a1c7f381f90b2201ec0998f871fb24384198810b21724d24962470f963e284a139c2730d2e41ca319c47d1db518261bb837515f22c4c4e940398ee604448e680392c8d15b62198807093e1f9c1a8851d0ac305648e6451d8ada1eba24fd7a70865124607a886688671f1402b87e706a2182424f880710be18cc0c08a1902f61e6c2ab85a50b9212ac0368a4f06e209f44208a4d0ee6124452a8a3729ee53fc48e892714a6392445587cb0a2e147421983ed2eba532c5f488a689231dcc13e83710aae57349398a5714a6278435b88d7082624cc47f891d11721c3c24886410ac2575c3c9449f8b4a015c3f38351114a49cca7f87170302127c51485a529fe49cc13e8841145653ec53e449f8b4a15542e4843b088249cc48185b515062b142cf87bb15a653743ab877f1bba298424f47bb90f253ec4e9471780ae22943e289030c1218ce3f381810c6518260bd87bb0e2e201c30485a500ae1f9c1a8885f14322ddc3b98be92a9a49cca7f8181146d1eee0bd88070f8a1694a0284ab0e2e18243f3835110be28640c08a592c7a24944828b1914ae26843dd8a548e2f0604a7e860980ae0d444528555120649cc304887d0fce23e447d93f704e62922304c0570b4a2294481887d0fce0d446a58acd0e2e1822566c27329fe31dc1e7889111ae06045664d4b83022b7263bc37503022a5a5f4c05b00be4692452c8a500365532452d54d114a002c00c805914750c0618083ce975b201c55848c7918e4fa2546d345033d282609f95428a3f31843cd851e8d6b313c5db9721017d15a66308d4b177514a65da8d4f1885147e63080bf0a3e))) (q (ReplayFast.packedGroup 6 0x4cb518e21004a0b444a74025ad4638840c3893e804308cc7a8401b922a004c08e9419283e266c49d4013823a16dca6185f5004a0a84b5180210b560f9c76d80130be217d42f1801b0ebe1d9435484a109ea0fac11e8247068913d608e96a30bc6008400d85f507ce3b6c3b280130ebe157cae685f906ce056441d896c89435a8c2f18021023a006c2fa83e71db61d94009875f0b56157cae685f9248612841b3815910765ab2250c5e30bea0f9c76d8765094208ec1228344894317c42f186a900261d7c1f5c11d0b6e0fac27a8db7067a0acc1ec89aa8043047426a86d90941006e08e96a30be2178c35489b309a20f9c76d855f2b9a004c00d80251b0216ac2db85f5004215ac0a98157025e4a0c99b87650abe004c2f187930ebe28a2010c3e71db617e4010811d21e617e40bd8a248043004c0128021003625fc4c189872a1225d42a0846e8fc731c43f18ffb045642621e3c3c7060126e60ac883a8bf3004c01285f90f5e4c4a4d5c3bd135525b64dc89ab02fe25b2695c1591e7928965128a049a37117442c848899d720046dc4cc787421152656c14127660474bb747cd8eaa53e43e64c9187321df470a4b2b8a8216545954c85a7921ebcb344c83a7825c644144c7d827e494263cc3611a4527be7b282c921c914360e58fd08a13021c10888db13de4f3c8b89619089e5564284850c98ef19cc23e91d88e0309a43808ba098e31f8c1118231207d110e21c84430a7d301e9668c071f4a08ac79d4c07844e08cc81f4bfb81f64f025f4c4bb096a30fa5d6c6e50dd2453a5d1d68b2136457438491548d731ae4841908d0dd2423a35cc6b90df61bbc84a46b98d7242125d0d14d0dee1c0c8ac47018de21c248a846f58dea1c048ac4b9f8456395a07ec55301f92e6e66390529733236ca7140fd81fa56fa5bbc1111d6a0bba48dd43112360af41538ea296ab54a4b5a43f587ea2d52039c11f038e01ccb274b73828e0d2a5aacc7118fa130464a4b4f8f3a5a425a3d3990306013a200c4011c852d167e48df303c63c92595c6952456500258fc6fb20d12c66159920f112d2c5e7588794962b0af47894b1380f65e12587c75b2eed2bde3b5854724ad2b9e2659426882b156c20a4ae183963792355c6ab17b528265048c0695ab157495a414f8f4e053c1a54ac98b2e165405f440181f610045644acf991e32c2566c28b06b642d2529ca8102fa292a526ca4d0306294a526ca4d15b115163ce8544959350e48c44abf82fa2caa3f7c4c50fdd15161ad854494fb0c0489448758f421dac43a4a6186b65da252fc7b51c9d295e7f081db229d295652b8a552d5e5c7a20ec419083a139a52bca551bca07246f94a559c225abc7a84a5382ea2d82526c17d14bd2926083837f244a491a521c2a1056528de65e91c111f604d2515c67b0dc128a61028db691f7005c6a247ef899e2d2a060c8fb16d21fbc5b2406b818201aa47dc7f50fd62d9a35dc8fb21b9042635d810880d7107c0354463adee2d1c99240b98abe19a49a7808300fa009c05c8463258d28662659612942712e462a4a098f0649d24e2c9c5137d233e1c98ad48d731b9484344158ee24a3a084c6b9119e042420a852093c3154418297832d2d26f61d1851b8a362e7cb9949a18fd22c624a5c45f1e0d102601e84088cbb19747e2482b8c4e20aa496d59319d5246e15d8c84920717fca2948fb87a65bc2233c57f08cd23e60fc8fb091e707d45d143058eda0c1246bc039230518b6242862c916314bc95d48498b022122453c78126a921ce16192a29083200478b482b8dca3502413d2492e9920760fc924a874f0e9cb7047ff86a647d23e6d3190f251ebe061811d26451d2e3d5934a809b013483843018fce0132135c26b06011c5e2af97832cea1e3c3b6866129411c3ea8195148d6b12e462246b18b5615ac96246398c721d0231dc183030e2aca319c54128c118261d492a08b43061452f456d83022b622b4c4cb098a30da2a6c8b1128d14a601c93da8a3f1a7c2cf87c08a3b540c62d446f8fea11ba248c92709964e32237c59921562fb222bd09908273d0c81f438b813e0e2a201c4b1128e23cc95943df8fd22c5a139c87913a500e601c8cc2837718ec49341658ee6044417a40db98861fa46204057961e21ca01cc7ff01b606ec97e81bb2dba12ac2ac80db0072169440580570fce16d41a88403100e059427383df04e621cc237845708260fa424884a90d2a2c5c2b48529123a392499d92470eb62ea2248cafd165e2cd45218b388827306c5e08bfb1ae62cea0b2c807080606ec2ac80db0072169440580570fce0d44043808329fe104c2b08ae710e60594237cc6d18c22f0c5fe8b3d183a0fa4b8b416588ae21cc23795ab092212a434a8b1702ca474a254cc19177e323c4e9449196662ce413d910888df306c6348c5f18ae282459d4457989a313c5db8b31195a3042209c11d262612449918a0f140e282c4fb847313e5100e0dd96dd01b612ac2ac803910161f9c403840309ae104c23783512dfe12acbd3845709520fa42b085290ad20fbc99d92f50eb624bc5b99247175112a61f48c4f186e02fc5db879b115a22f4bdd8bf088df5bfc62f8c41189a166c1f79315267619040ac87572509115e5988afd165e2cd45cc8b3a88275bfc6348c4b187e3174b77933a880700e440580db100e) (q (ReplayFast.packedGroup 6 0x3924723932f0302255a12fc9d9282a3aca0bbc195032205dc01c8fe902ee00e40c881951b6e097c0c981970606268c2d2918d082717cc2f285c9082649aa181c177007206440ca8db7032e0acc18181530bf10c0e0c8819704d7246c65341c38612594c4ab41778116280451e8a390fda26dc12f89cf0bee06442f2819703863ea4077876501f6255cb9b8177074a26020e1c1950322064c0cb81c3101e262c3928785137236da12fc08b0ce600e45008a3d06060bec51c93e9126e22543f6835104be0dac0ca819720a209ac0e14673832206546db819706060acc12f82d5011619cc50082fb1fd113961b084e48ce7022c37985f98b4a17cc01180110bca0584a3d94630ce6104e2408b2c8607097c16a808b0322064c4db89c313521bcc01c841306064e244a08991105215649a18e4311ae533cb05820912d60eb43f389b5135a26fc0958783292e13bc2a186c508224ce2209c039032a06447f4425f8116097c4db89a900720ef212fc191032e097c01c8a01147a0564ab0425f877a06540cb834503222774507828b06f63bd485082bb1ead084e0ca8197068a064c4be82fb13d20d8484f41c38322064c4cc936d101d022e2f9808b0bca25b400985f3004617e40458011003e17942fb83d303860f5c0ca8191032e3ee47948df705ae056410989a2811717e401c808b136e26fc12f84130fea0a0c2fa44138026022c2f980230bf2097c008801f0bca17dc1e881c3134626fc0cb82830bea1aa434b86ff227d097e045825f132226fc2fc8039136e06440c9841318022714389c7f50c7f566c2fa4413871a5cda12fc5f90072022c4db89bf0b3217cc0ca81910326179410486410cd619bc2fa86a9135a1fd434b84130ef1022e12f808b0c7e17e41b381910326082401c85f7032a00442f2819702be056441d96730cd619bc954847d090a3b84794828b12b1097e045863f0bf200e42fb85f3032a06440c985e504be0e541c387ad101a1c4c0cd82fd1a2e3ee467b91bb0d5d097e31f83e08117097c045838d13ad022e04585f904be18fc01c81910326205c4e7899318021fac1ca89da902f0e3412f480d8322065c22bc15901dd022e31f845703260644104960b0022006433796530115115e0c885f90c7e064c10480390be6179433586a908ad097e31f85f9007206440c9880d2e6e273c4eb936d032a0644008801f0326264c12f93630db21b5c4ed87eb2d7e2952406c63f0bf200e42f985e50d525cdc22b46bb82b23b0222bc1950322275c40b89d30d2e115a31fc5f90c7e004c2f9802307a2004400f85e50bee070c01c89cf0d764a840c189448c7f17942fb880d0eca17e41e880390322065c49f863f01de253c1428999030603ec49e494f8bf20f440c88269032e18fc7c6893f0bca17cc35486ff129e1a5c13f899c929f17e40cb863f032203bc2f2880d0bee1d9401c8a39030603ec4b146ffa1960b5c87e463f8bf20f4449f85e50bee20343b28551106a00e44a787950c7e1c4c4cf89990a261fd438e899c8c7f17942fb880d0eca15442fc883507a2253c3ca85f300720a1410286a92bf218fc17f895d12ae1fd44b1463f80720644008801f0326065c4e580af02b2291c23e8ee10dfe18fa4a7c5350ede17dc2f9836702b216a4a6681570f5a479a49fc1910326065c0cd82fd1eca25ec78c480d901a17e240bc9cf13a61fd44eb480d8322065c4dc46bb92de05f44e745f98bee064401180110bca065c2fc86bb101a5024a3d8765055d203640586bb8bf206540cb86bb068a25fc2f981910bca0c044ba880d127e253c9a98f550452205c800480d802606540cb83450bee17cc0c880230022007c0c985e5101a3bd40e189c705ae427a4bac5f9032a065c35d834512fe0c040c889751e4d25fe1b2835913d125d60ca81911b6e17942f9896d90121aa235dc5f90be606540c885e512da25d46db86a9101206540c88db70bca17cc357848112a21aec79383650b7e28e24bac96d0bf217dc0c885e5032e0f5435d82b306ca0d643b28a3913d24fd47d9896302f226224b6c5f90bee06442f2819712da0acc3b283d5281125b62f98195032217946db976b0d5125664f184cf13cd1aee0ca8191032e0c047c190b520460aa411086ba901b06540cb834503223ffc7aa880d033609fc4ca494f927e17e41ac8195032e0d140c883211de924fe2fc8359032a06440cb8fff1e5a0aa4802480d8322065c7ae45f98bf20e544e1880d0bea17cc0ca81910bca26fc35487e9127736dc1ea8c068bf3574c4d3880d0be606540c885e5032e17e449d831d06423d5411486a9200124eeae989a7101a17d42f985e5137e1aa434b95448bf3574c4d385f9101b06540c88011003e0a0c6db80af090220344a889b70972132c4d8950d135917e62fa89bf0be606542f28f888be32f8c3558bdc8bc7178c2f88a828beb178c541856b0be306045df45e38bc620a458445e38ad605ec5df456b944e24545ed44f5821e1dfcb86813689b7169401c93c0894320a40be8b0887d715e49e943c9a0c2404c11290fc878b0c0488642d1841e58dc103411d89a65b72012c025078a0f2486b4025a0d60f0c82d401b9c1e10bc83e40138036004c1f582d1004a136c08e43eb8306004e009801b129e047401284db030e25621f3c4291c750b460c08a04804b17c42f186a90036) (ReplayFast.packedGroup 6 0x20043188bcf0a12235443086728a1317d42618039246a50049f78bc90a922f642848a848c634fe40b781a1085a109c2ef85e1074e17d49fb819906a218c45e8962f124a218c339c275046918c62fa84c302de0684216842700824fdc356803906ce055c0af95990c6202bc27680a11b6256da318d2050a5e17e629a92d08b7f05bc0d0842d084e177c2f083a70bea4fdc46d803906a22f345ee85bf10022f7c1ef836702b2533448e892717622f5c72488b3097e49bc5e39207175516fe009801127690e9e00980110fce4ed20b7c16f0b7e0e9c3f385f1072a0f822edc36712850e9e356816f0bea4fdc1d385bf0bb60f4c01c835106ce05640ab815f0bf24fdc318809f237223a486d8dd112d2294a318c01300223b040918a8114f62a1453a817d21ce292c2a093e114fd17e60af815906ce0f4c2df816f0bea4fdc3568829025e00dc8fb92ef1bee09d46b18ff51cf21aec0b3904b06422bea2edcfa51b7a36fc84c822106ee40fa2dfc3a702de17d49fb86ad07ae16fc7d283d707a244fc1b381591e22176c09185f9254245b491b8a730c621bfa2fcc27f14c5176e0e581e503c63f948ad8e510c6a20722dfc01307ae0f441d3816f0bea4fdc3568011007217c40ac85db0fbe210461385bf1501176e009816f02b217c41eb83d1074e17d49fb86ad00221fd43ef8841150a309c2dfd2c91ba10e9e009816f0d5a17d49fb85db07ae43f42f883d1002200e41c583a70b7e1f7c8768c2709d90e9e43487df17621e8c5c783a7053d17c601c85f08bb74fdc6c38d8506ee3ee20b7c36702dd0ea61c0888d104505be1d4816f26de48320b7c5f9075205bc9b783d707a20a8c8e085e10eee536487192310f1d05be00985f907ae0f440af815902de066c33983a9002200e43bd8685001e0a8c8e085e1245a1e942ed4685a9561a123bdc12f16ee06fc40e4685a5120f5c35680390d0a08a46e597088d0b559c5358a6f14da1fd46df86ba8bf305640b786730d5a3b0416093bc82df19cc35685f91f7217e40af815907521ab401c83d719f23db47528f732d8e16fc7b484ed0d7600dcb3e812f02dd17e60af815907521ab42fc877b0d0a3abc1628fa326de470221cc551299a57c421c8d508ef704bc01b86ba8ef30b1479c46bb9a5202bc968801d2e8d1a1601c86852d8d17e629285371a12334c09985f88ce70ea400285ef2dea003c8fb45f982465c2222bcd7f058233720b7d70901da05ba1d4c3a90d5a17e435683a908ae0f440ac86730d763a7c7518ea91d5e0c84379d53d18461a5c61246bb8fce1ab401c8f5b2d8e16fc77084ed2d661a160c197088ce719cc15a82c11eb608a47fe4673a61208a475c82a91d6d115e2fc83d708ad17e67948fb905561aea060c0c102f2588a293cd011a061642258ccf919ea0aac66943cf8b224b7c2978d3710690ea64dc91b902ae057c00285df0bde1a243b292df27ce47da1a7cb650d322d32181c303069e39ba181c3a91d0a586c730823306050ea66678ccd06ef0d9c1b7437184fe254a1b7d1b9013e055c0af93cc869f0d3c74286ad02b23a5c11482252d8e398473b81831fce04bcb84434f84560c0e3568e9684270c0c10984b109723252181c4bb098e133c6434213993a131464441c3904e0f2a0bbd1910f5d007e7c2913d04524092008c08b003e00440bb8183129905de109808b003e157c50589a9002216f45038685038625dc267886701d605da109c08b003e157c50589a9002217dc0c885e5032e084c43380eb01f627ec3b2875b2f520acc45b83511246334440c8a0e8427007c0458977038705f4008417781f627ec9f791852f51040e3ad84bc80470884759401f830e00460458195032e0044011801f136e19cc0bd8981069e040c1b483008207007c008802302f62604081827d012628d2081c01f032e06540088023136e05ec4c0834f13c628e408189cf06da1e7433981c311020f3c2b28893123e2f948fc8a2f0eae154440c93751469040e3bd8193032e0ea408c82f88047022c500801facb20046181801f00221f9c9a1808b135200e4a0482128023022c00f830306e200444bb89a90046051c0bb8102842717dc2f287650a4e56ea0bbc08b135200e40c881971c8651c2011c97700462772081c1751299008e0ba894d02065952008c08b02ee2774a7d802309b60044a3d87e70b4a022c4d4803913920ddcbd08bfb129905de01c839f2bd5007e0bb830306de0dc410982690046004400f80190bf205ec0c0893926861f9cb29898912e20bec63c45f986060dc43dd8213842620a40c0894084270ddc2d282130072064c0cb8bfb0bf204643b982f48bf306044a242138046004426d947b06ee00e42d28bfb0fce03ac17d85f90eae084c1cf8181129221bc4b145f9807206440cb82b286ef00e40c8819728e10dc618183710116283c2d289c3007206440cb818112ce2feca384371931a022c0bd8a0e86df0c0c01c808b032a065c1b5834506e2270c50789ed0ffe0dbc4ed96d513190dc60ca8197060600e41b5834501160dc44ee837b06fa2724a7d897686e306540cb803906d60d141bb837506e225cca7d89c68607022c5008a3d0bf20c0a339c36114710c0e51e817704d226dc0458a01038628e41b087ed0f360f3c181889083870bec0e189ce8bf30ddc1ba83711302273c43e89e28607)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c07d840118ee5a7a139c9e704e62d924f3c7e7239a2d94075886d8f360d8443649e3ab0a009a4f0c99d0f25088600389e10446088467d49e19a9a089c67749db9f96389c88091052886441a4ecc03f02a647ac96849d793b2275c84649d9844608c481b49d784563fca4e7cb77025e2b5409949cb860244ba4e4c15b2b21271e88d8f79045e419a4e2c6870bf5270e0cd8f6c8f9b1dcc47a82f68027004c3e649bf80263242200c013080126de0098b548177004c05d49b580264ffa467c013119d26ce00996508173004c05c471780261c5a4d8c01313c10ffe00983fe862f004c18b43bf80260efa32cc0130cb126b60098b909357004c51d49a98026367a4d3c0132d05268e00996c49163004c458499f80262f2a4cec0132445266e00993b4932b004ca014841802621023bac0130ee921260098848914f004c45349938026309a4c8c0132b952636009973a9313004c58e4987802648624c1c0132b5d260600991c492fb004c5fc497b802653024bac01325a515be009856e920f004c4834973802658524b8c0132d69195e009865692df004caab496d802657fa4b5c0132465038600980e092d3004c81e4967802654fa47ac01311e9258e00994b292af004c98c495380264f824a7c0132329253600993ec9293004c99049458026373a42dc01310b5250e00991889283004c8cb493f802646622fdc0130bf5009e009802690d749bc4359550927b0ca4193955c92731794aec49379ba63c540eb8f2a923708cc48d8e23039637c248dc1e3039a3f1a44fc89f1f3e089c81b489f846608ac799489191220794ad648919e3607647b1450da1aa14347bd486fa2963f7c0ec90ec829f004c0a741d190de3dec0e8906890df21bc1168233211921be7cf82311e9121861118dd290473e047d182311e9d206601c880e902f0cdc1ec47db912e00fc0098011112e0acc07187db02022c648b287a90b5214dc0a390a7102e54fc29593fb08f252aa40bc5370a6245a2406c80d196e3de2406c2bb057e3e6a3ffca6505fa0c1c1858a8a8fb7004458c8897056645943d4815b0933004c24c47a59dea27bc15f82bb1f151e461b2835f170d1dee43e91f28b4f1864b2545278a4e33dc6c482b71add149e2938cf31a19149e15482c31ae913f62af879283bb20040aac36700722ec45ef837d06f62c1c91b8baa806300c4019c36711d900c69ef8199090a1204243815507a617c40088031257a480c35485fd02b255a401981b3815602b43df4033833211a41d781dd00663b3483f8f4520f6415c160812303ca06ccb5e403389fa3a8479f80331e9d13f601a84fd0a4e422476788730fb5149e27e85271dae424416087908a4f00d443987910fb63b4227ec03500723b2482f887309fa2c145eb81790f4907760cc84690b4e1dec11087ff03ba404480588730a4d077611081dd101a3afc76188730f21203601a82c10f22067c57990388fff00d475e900920660b343ed477b833211a406c8f9b1d5a00cc7b445a78b4e3e447558f951ece3e3c38482c50be9169e11090071d7640ac81482c10a4f1c242fa4031a7be0664242847b0902121c0aa83d30be2487c33e852706ce00c2190cd551ace335a018c5df08d200e40ab815912d259cc0188d1b0ef6001c6a995251a8e0c849c8403199b233c46a48d571ad20b3401887da8a4f19f433d85df27be0664242847b0902121c2f88469243e0d9c0ab81592ce6149c2d382211a8634d469f88730dee17d22d3ccd31a1e33fc67c803380660b143ed45278332346c3bd8007107608842fa85270dee342a0aad21f0332055430c96330b4e12140ac96728ad7056491641558be20f840cc856b27be05542348485295a05648098f3b208240b49168ec51e061f6e09187a48ad74f7c2f8815503320d9c0ab8159245a0f842b587ff0fb6522c68947ff9ad6088468847db8902121c8f584ad2f6256643ed968b1f4e088484d47918c1e00d40f28429268a5aea2f8c19908f6121c2f8921f2c660f5c2c285c102ae1bfc2c2879109591efe0098c6e8f774a0cb3a47a5913e182a2f8c199090a0564523415582b21f9c2c2815503321aa4242850882ab1f9c2c286a90cfe19f431885f103321bfc1b3877b02aa4f7c41d41558fce1bfc2c286a90cfe19f40cc85ab02ba05543c8d2df0a5e1e423bdc5ab1a525dc237fc5250a6a1e42379d3c9064e464216cc2a905b11a165a2868503ae2b82342ce25039a3dca339d38f02fa198e0c18a4a8c63004caee86a90be619ec90945bf83c6380224fd39106ba29320ccc16f0332198c14bc0130022109c0d085df052d06660ac85bf0ce60f4c1b386f300725b1c3188663033205bc3428cc1246e0d3c0bc9709025e5394949434f893e0d3a342d003044a411ca0b83211d8e0b14827467382de28fc1b380048c63198c1eb863102dd198e216816e8c6327ac3c745bf82de10b431845098bde46ba15cc5090b7e429415c90fa8c6305bc0ac836703321ab43188d8721f63bbc020815f05721aec852463182b20d9c0cc816f0d5a16fc33182c519c218c2331c36702de1ab46dd86318082057c35d45bf8a120b1415590c88a133c3c77182ad1ddd06660b781a104fe004c0b781a1085a109c2ef85e1002206649da43a78cc61efa0ccc5bf27f205bc0d0842d084e177c2f083a70c2e17d49fb819906a2) (ReplayFast.packedGroup 6 0x5ab2331c6b106ce198a358c039160e061c57e466395f62c2c3ce819916020d443b786630eae147c49388c10d622c1477e936915fd1ac63b78803002250a43b086c910b62792331c039160e534c331421f8d0e087a107c6210f0a59c410746918c3a05422f5c98702d5178e35c87010dfa2e822c9c7290e5a1e3a28dc8db09110e161808d9c842b180c21486272c09013e62b875b18a100260278a5d00122b7c4ae8215070a2ac41cac397071306cc0cc4385842a00e41be4215809e29740048adf075608545588385009e29740048adf12ba4a1c28d81b313a62a84356970906da441a10ac385009e29740048adf12ba20141cb81b304290e160278a5d00122b7c1a88add06ba0d8c5508ab10712146a1bec18700e5085635697091002272a027c04f02fa0baa06ec1d71f69013e0bd8ab08013013c558800902f62972004c37d00122a844ae80a980e601c626d839f01c100261be94fb13a601cc26d803f0b4a0024562804f15620504977816b015214ac255926b0fce49bc49788af123e571456e4009809e2ac44ae895f12b60df4039803909b649cc070803f01562aec452835504e226ac12882451fd6381c10a806f00ee01c43d7825704ba03740718fab001241b21bec37d009f2b74175895d070a0e54027854d871206ca1cac5f505d616643f58aa106ba0e544e9926f125e247c3cb895d0eb6323c5698cad14b90e561759237009d0e1617583850b26013a1c2cac505d61fac1c2886b15410e16175804f05d6501c56287eb028e257465693b315a62b2c2a693ee86ff47044d6437d830e2ac20aed1b902b90c961d28c8481af035c9a142eb922a01ce2f1807305d6164c9cc42eb80e6274c2f1924f05d61f9c2af8a1c85d717d4657807313a6178c9278ca50eb616741758c2b246e2d7c1928cb106fa04fc1ae811111120a2464643258bc601cc67589d285d7178c1b385e300e6274c1c2801f07b90b5618090dc80e70b542f18a3505d60e1c19292292f2a540464281b32b162b5c295853b006e010c2748213173a1134039432596be178c175838705aa32bc2fa836506020c94658837f221a007c9cc43258bc621a4175c2d5195e178c615835d060217d419282eb16be323c9d89399120e32c2192c2d5195e178c1ae830107260e545678b5e85d70b5465785e306ba0c0451a8141276606cc64e85eb19290b5665785e306ce30ac3ce85f505160d4416a86b115ae22d4b9f836b072a0f4c5af80310ea232c4083813f0ed621d419282fd110a221c4418877107224bc17596870fa2033405992af0d225e3245ac6b115ae178c1d7834d0d622b5c9508b5f0bc60d9c61585f506a228d44be8cb107c221d413f82fd17391ac62f18367185617d46578a35023e32fc6528cad2731178e63185e316be22d43588c2a916b318c1aa8c0b116a0c042f18b5f18c64a849898985048a09c483848b586d2178c5af8c630d630e7c9508c0a8bc705ec63144a98fce5d14659443d873255e21a6c01f01ae318c181c17d1309035e00f85e3002226143f380390b4a5b74b6f89e7095605ec6358c6918ba1d6c2ce80d713a612a41bf931b115a051c497893302c2194c45c80eb0a0a140cbbb8515187e49cc26b8c4b18aa11acabe40d7adbe31ac3cd89e718ba5b748e680eb06ca16743ad84ab2bb61ef445e8515123a30fc45a927309ae312cabf8c54803f20044c287e7003e46cc941812f021e022c06b836727ea051c9d783bf0af200dc35691f7069a2dcc49d94872f5a13f206bc08b2366043c0858537025e00dc4a180d70d6215e40cc816081af04bc8d9810f006e042c6c08537239a4a0c2af89430932009c358815f01361ab42fa920d19321e9406b893b02ce3bd200fc8010abe1f9c07c80fb002217d400f83d307aa0e1c1c6830322ce46fc5609599162614bc29a894502b645a2181cb1925aa0c0c90f9632860724ec682815302b654c48dc8964803f17d407a8985003e1e940ac88011016562c72c8303087a3bd23d2c35906ca30c221ec17d2b190c0e72c83d90abe04443b992932c723fe4b8e8241197a34a415187a5122e487c0b3843d1a76331200fc5f50022202c4c2836707b2562c72c89e924364a4c0de8ff92eaa090c4a283bf01421ab47de954b0426007c0b3830293d3051c1b380f901ea562c72c80110abe4be48fb821b077e263408796d100be26d41a482b30efe1b124dad1f3054217842f4876d0ce213f24c2c4a125420e4c139c4a1021a46cc139898518c61284414801126261f9c07580f901ea03ec4da8c5d18aa12e49f788d50ca65ea4634498593d212861398b39094224545af47ef806e250a1dfc0ad077d12861398b39100209cc59c8b650fce12841b2859916ce1e6c3f785ab130a2d649fa924f07f22ca44e98b4306f62bda4c2c79b06ca1d6cb1d8cd101d624748e693af1c92274c8ab931a8fdf2d942de898503322d2c3f7834f0d5a446cba084ed124e100446c93ef16b109ce13989ef2dbe061c5af49ef8abe219c989809b0022251402c930c84e709cc1d78b67148a4c4c40784db13db03e407a87ae84e70ebc3e2880f04e627a698984db016e02f44bac011128909ce2fa898513ce2d642ac96dd0b4a00e43e283af04e60dac6198375028e274c0b0803f022203d43b9921b13d25b4421d86c512e927a62ac94b90ee65c724f3c0392a06)) (q (ReplayFast.packedGroup 6 0x229252cd3e5176124ee49d85012dc62ef249dc3af0a0224ea529c82916151d8e3b195028a0316f428096ac92775b8c45fc3af296e5ab2280c8290a011dde1b18355176514062de81832d5512fe28088bf097d195e11093df147111860b0803f23ed0ffe23084f30a9e5564afd877707fe195c4864887910e24ea10ac6ef04291f36b9b87cc93c300444f042d983960b6251ac7f5165514262ef8508877701041dd443d8bda28d208dc11b0879221e134888694971b9c5d64a298ea628a24e2c19513890a661cc95eb12820d243a582990bf5291e0cb874f0bf522c629a88b0914f1dfc4534465928211942fd4a4590b21aba51ec01101c128eeaa78dd49473001c51c82230456358251ccd4d044a365a51ac5e90bba0a049a34a339b8a08ac6e14a2f800a46e42ef8d2c8c7318d431c45678ace4c9a516cd7d145a3cac119900c945b089c1158f6c94530d0ca5a4a27944a33bc683823119f52896512822d04663582512cd97045e353250ed30b000e365c1148cfa8f674d943d98a5f1ca51ece3d987b71ca123ee8cf88fb094d284e5099084941f28745128a0f1ba9289611782311bb128767078de1045a38ba509c2331e8d283e1198e06940b19e404b82188b2b2ff40bd8b2086130d4404983090072281417d8d3d1a5e2ab42ca8aae940b00e41a88a9115322a4c54b85958b2a537c9f7430985fe0c24b228b532e422fd24fecd5d1abe1642233c74308ce1cea4e2c62f138927ee3b984fc935f52d4182939c90331cd440c4335866a436a4d6c83b02b236d24c8c99105860aa46bb49919a1e0ab467a42b79b160adc67c487b93720aca1d8d0df04724022188c2bb07620b6c43d831093133b7c9d4497da3e64e2cb9e4965945a32ca4afc95f12ca416c82582ab1da525964b2897d05563b543728ed092fb4164372905c92cb4134372904892bf257c37586fd1e16431415590f692bf55dc4af82ab1e121bc4786495fa1861bc4863495d8ede2624b21495b8ea61eb2185c09300720c1c18595949277377c0f58dd6920f157c08048eb96762cdc3f58b3c8eeb1ff43ba45279a52149a45ec0f9128a5c344c6470b80721c2a45ac7f5182d126e2db849a910b024c7709689110922963a79672911316ec519445788ae340a442c8851d5a3e6c1628f68910b221478282c31dd9221616082cd21e1097e12f8f61110a4332443c1ed1ed522161668ee6880b00442a78405068e02ac07b88838f5e26aa43ac4c529491fde43587f72cbd21ae26284c700e51fde43587f72c02133c62547f78fee284a435c073189258043fb4389899e0e22402c03924ce2bc23fbc4cf0976314a1c4c4bb07111c2e0bd870b0fee1fec5b0438980722d440bd8c5284c700e45a4817b189105be4358285033205bc1c483d7002202b40558805132a04bc941801704c521ae1c4816f002200e40af93db025e4a0c04091b328761264b648281101d20dea8a8b3502fa316a389c32f29790e261408389106e0e240088c8500821c4a1c4c01107a20e22434c23b047259a242dc0731073060c0044837873e0da240cc7370f1d05be102812f100a27ac008866b0e260f440d9816e8e270044049803906d212a41cf97952f260e540d9880f0e25201601c93db100a0a145268697293601ca402c03927b60a140bc8697149905e603981790011200e52c818516ad1fe60bd834e8fa31c9440c42f5ac6a0bd23b0c72d0e5249b23a8c03b15821d7a389c21309d250b2387c8590c361aba380c3af00724f6c04987570eb61c3a1cac76f26690556b649640812700e40498155177a0e54a8944438c3e592441a84428d9359e45de43958072024c0aa94b7177907762ce879682ab077401c8673072a06640aa86ab87a6124600881b2872b20240aac155033200e424881dd002206cc3394155892205541ca826907c10556049959b02a90e562488395050641da31fc1591db112460ee8039072619ca1bcc1591e2107761ca803901262f7424885f50d2e09d40ee8379006242641e8913e86f30774049803910522c1c1b38bb106f205546dc8baa83bb00e404984910bea09d45ee869707a60f5c01881dd20e5124640486c8872b0e5431f84910fce5dfa1cac63f092200e40498bdd00220e54355463f8072024c31f8bdd0d56058c3f386730d93157c0ac932d02664a0c09795250a6e198e8b588ea8c7f024c01c801112fa3012237c59913f9024e0be84910c7e198c2488093105211bc0c18713150911be9cb81830fd62a12049c49108de024a358c6d7132118fe31f86b08d730e7c64246b182fe1242237c0111959101607f8404812712441a886b110521ae431f818314ee29fc53a92370b2a2a14539846f0bea20240498a8724de1dac1bd892f27aa247c2658797135e29e235cc5410a9229fa358c4910c7e0d9c331c829030629da31fc18510520ebc01c96aa89231ac401c86731616124401c8b0706ce2bec9278b050a8211bc41b85f48923124401c8672892300e458384910c7e2c2c3fa87eb0bea566c586463f80722c1c57e87f91615124601c8b0706a21ac4585859906ce2bec35c8b0d0cc618fca8183f90eae2bfc9ee8547092118fe35c8b0d0d622c2c01c8b0706ce2bec582854108de18fa35cc6b100722c1c1b38afb16162be41a8876b29da4ac4497891f19a22fb43ab85f502b220243dd46b18072) (q (ReplayFast.packedGroup 6 0x2eaa0dacb47149a19cc34b954880cb019403382830d5a24e41eb8abb036a33a414186ad07ae24e455d81b50b56019c1ea9293008a09fc2af801f039e174495e86810cfe19f4133975512e5073e2d584ab09fa14e4988928308f65d540a984a32e560acc04ac095096613245e94095978e12dc5e2406585061ab403281b500ce09fc14183d507ae588436592030d0219f41338b73252e073a032c06707ae2a642e94045812a075c2f283d704fe502c032804500ce0a0c1ea86ad0366202c526943d152e174a0ebc3d704fe0254a05804500ce0a0c1ea81d705421aa40a8867d04ce2dccabd880b039d0a8604a828305bd075e04a8283015a1ab20e7c9390d5a06cca1e8a4d27220d746514065839e02540da804500ce09fc14183d512721ab436581b32c0202ac2408485015a099c3c580c52af6019422641cf812a0a0c18641b584fe0a0caee9210808b0a0c13f80952bba0f5c0458a650d5a2aec908806707aa120494984851db60efc087801708f602ac2d5921f254258cc15088010abe46cc3c9898d02a614e4baa84a32eaa0114159855f0d5a121424095dd0f2614bc29a84ad233617f40da81cf03ae42b47df8f59216e072c18841cf9ed23f0c8748e7f21de073c21941d783ae3e1478e82d703b22daa0ebc1e505b22dbc57180b31cd106d67cb90eb1fba0b648604045a4f2011409740958326025205ac5bd05d502561a7880b012a08ec11e806704fe0a0c1ea83d72cd2075c5608a4d0d2e06d404880b5006e02242df8fe2816b02d47b681cf1f8d16fe2ad84470f0636c46d788c4836b0ebc651891b06ba3db40da8f2083af202c04a823b047a0654033827f05060f5c21a8a651ff2157c00f85ab077e2aec99b80170dda03ec0eb89b5016a3ba44a584892d8616fc437434f9016025411d823d032a09fc14183d507ae0d3c2d59669287a02b41df8ff90abe2aec99b86ed01f628bc4f4910b15c516fe1198f968ac72e340be8ae88a1b180c21941d7a1a643b41198f68836b075c6ed8de31b82059c16d862b00aa06d44458380886b29948fb434f847609fc8fb8a65152102d60ec81e51e421b94791409590160f5c562806704fe0f5404a834f016a2a44516830f0122111c44f889103b229ca05ac3d707aa019c5628095069e0ea429b8167145a287413f8283276e2994250850d086a08ac119869719da3c5457a80b503b2209444f443580ce0f5c5168ac50a1a1f9c13f809508fa0f541a783a90a6e059c9db8283094209a413386b30e1a242446c85bf016a01b445588ff1c92299423b8a1d1db6022c1df96d109d616dc36f84351682191c3cf889e886b4fbc5ae8b3f2c7e151c3238563086916fe5788edb27de2bba286c3d714ca0f540338095069e4edc1d4853702ce28b450e827f0a1a3df47e981cb05b64a4c572450d85061284033827f07ae1a5c2df8cfd15ea328c448850d104b111c3cfc78311c516fe1148fad03962bd229bca630f3d0ea673191bd046623da1a7c27f0506026cbaa830f069e299409780f5011625a405d918709d50c3e1878a2c869f50f4a0781b2812b0f5c516806704fe0a0c274848b012a4bbcbaa80c314ca50f4187cca3016b246c550893703ae08ac790409587ae52ac516806704fe0f54b348095287a4a242df8ca3045608cc49b409587ae28b4033827f05060f5453280af012a02d4187834f202a08a47ba434facd20ea472e8167069d0ea61148e6d1f5a059c0e584a10d322baa187ca7f1cc63df47e9816703960b6c02a8825035902d608f83d7145a019c1ea83af14c602d415d822704663ebc0e5830e816b0f5453183d714ca02bc04a9669145a019c14183af11ee059c1a78f211e6a0b6c02a831d075202d2033c28307ae08dc12182410a6e202c0338a811562299405780a12a963ef4565c213158b2d6c562822b04663cc2562d031044e3e62558ca8104fe3962540c19300ce202c29b8241046e09fc14183d507ae28b49b99669287a2a042dfcac51562089c2df4ac59d4e078c7be4ac1acd22d1a033c0670327010413f91be80cf14dc120823703260f5c0338ac111ee031c5658aa0958308dc1208227046639cc56080c71c012b060c98aca956323dc0638aa19ba608ac6f048f7973e398a033c23707ae14dc516880b048209fc1ea88f7113e18d4550806726e650f475381e3018e3972033c63507ae09fc0338193158923de1eb880b0482064c13f83d50c8223dc5628a650156157c4c648f7a6e623dc548d669287914de14186ad05065774558824104fe502c54883d507ae2a8456088f70a6e202ca1e45378a6e2b069b98ac111f12ac60c9828307ae18449188ab115974dcc562c05d077d2ac62428481090e064c9ca852d0a66106cbd880ad1285011630e8045034d2a465488ab11583064c14183d70d5a2aeeb6883be95630a0caee88f90a6f09fc033c55f1a4e04dc98893310a6e019a548c80b15212a86a108171022e0712548ca911533293454bc3650ce52a4612083d52cd12a1e1a48004950740ec89582271f412a061a781752e1129fe531910694f7038426d489f913e3b7253cc3651275168e2d1940494e70794790822b1e2929b60a391f083df07bc6ea4a6394c608ac1138f8694c73cbc1199026927724ec1418a6294cb00dc01f812e94c724ec04994f0944b28946774a5f890a59ca52ec619090a) (ReplayFast.packedGroup 6 0xa0c2ec80930502041c12182490e421c8c38e81f1033608d414480cf1f3a295ca6480f085130684732423585020a0c2ec8155020e1b643698247049208d401c8c53166e02cc04986b303e2066c391872100220da46328147080631240d088b11cc2397c4458ca913660bcc9ed4235850617640aa803902fa23aa0f8c0392895041e0498281050617640aa80390fc2066c4718887106e4f6c455828d04d20a242b081070fd63e7406780d51cca5d546f24107807251ac3cd8369166e2fdc083876b01261d6c2ce81470336004401c835102be07c439c868f046a21943e041f189de190433486610caa30f44a080770a8607c421b88551892230cae78c52851300e4a35879b01261d6c1b4814700220d4413487e703ba24744938923124a392446c88c110e2218c16782d3051203ac8e682350d3e242459b8e1f17ed24260be93ef09fe2cc426583ed015a02ac4db8b2e91ef132c25c84c5011e29c4a868b8a91c7319c0be8b3c916316dc66280b318a522ae141873500721cdc9ed81592eb5165601c85952a0e2fda445ca191ebd221e14185a90aa20a342ec809300720a043f093db03363b6c07d93e7025e4cdcbaa84411cb6033c7b447eb8fd651a2437cb3d03ba2cd2380c0930faa1c0494583688e03090494a89de8bb3061c437803902f617645b18155850605522ecc28302f600e4437809310c20c1c0cd835104d217645b087ed0e022c6c8c58d228e0300e40bd8b610fda1c049ed809306a20e644438289059e21c449181dd249e20da443c0392c724f6a437c0390506050443781812c4a221c1b48011012600e41cf89d515262534568887915b121be141886e910f1f5456d486f942a0da2430c2810506209601c87e1030e060440287d514d51f86a258b830306299c3ead2a1048a4c4a3d8d1230636444a3cfc7b11fa51c1604f82390fc11bb674e8e87045639c236fc3652c1909ae135943081bb381c06e90528d3b4194703906906363ed22fcc6870cf636da0eec75b03b90f761ee804507b1174604d8a65025e16fe02c80268afb04441ff929c8aeb046497891cd268225122b1c52f0a46326228dc4f3236e28e2190c8db064107de0fb91d4864314b4291851b064227ac7f384508a37010427984f90a620404b9481a086434f7c020851b032215f4279852d0a6215d42918563085a068421386172c0e11449ab961b000e195c9d791a1064200e404986bb017e0ae434f8a4c8ac7010429685230ac61144337968e8ac7146cb0d819126ae14c40d08657010e4684294451b832213e429180410342109c30b958103ad0c8666f82250641132643d8092896f0d3c07184b3856624ea250c9ad1ea5126679389510e0a50721eaca3b045a0f521ebcd11045a35aa157c2af12750f564308dd4861b1ab41ea830d008a3494186804507ae0f541ec93df1a42088419c430da7be47b41eb83d5069e0c341ee4433800e088c6ac43d78c320f5435686af0d0219fc33e83d7007e054c0ad96e925be202421992d107c614d489c87948867148c2978385000e1e5411182270e5219aca058cee87af1864357867d0d5a47b43b288350a1216a42a893e725f617e49b443d58332055c0ac815f07aa49241e586190a12216497d853526d10f561b393df02be05640ab8199012620ec69488090dfe161452241efa726146a0e5c80903de0a840e5804507aa1ab424089510ba2202c3c2941d05ae2d1a1eac0450d5a12044a885d1003e1e14a0e82d78e121bbc1ea41cb839600440f780450542202416b82211a42299421983d70b1e054c24c4433808a0a840e581ef101208846908a6500220b5c21989d9093312648d94433808a0f643ea83872b31072e405804505423fa40f7880905ae088469083d9039627642c787d507ae566419d8db50ce50f564aa83d520d90f5e16b84ac87ab089c7a6434f912e24ea19cc93b112e0acc0ad89d90ea65bea188cabf18590c3649d96fb05650b6619d833923d50b5e24386ac854307bc404803084ef4044a958f70842702b40eb41ef808a36dc1b380451b6e3ee41e980930072056476082c1058a0aac79c8f2923825a240728017001e1e149ac89cf251250f444381ef1e91075e0558026839f13a456541cb912e19ca045c08b077d06d649388d92849064eb688944816b06cc5a340a39c9a38b41158dfe812b45cc051898680cb22c43c94045808a12ac14183d500ca06d404a8193016a12ec26384cd0d39064e1ea8045095601940da82830426064c25d84cf144606ca0c9c06502c60a0c0e5409580ca058c14180950326072e03989851071064e04a83d5008a019414183d70d2e064a0dac0c3276605c42c692b8832759a443480c3042606cc0cb95eb12b224e4800409580ca011425583d504ed0196405804504fe0a0c1eb8065287a022c04a8abb0ac61334039817d094102565cb8073098e2e52032c19300c9019e51681d7047a08cc86c406580ca0114033827f05060f541eb81b5252602540e786e90d2e072c150819b05fa075a150c4cf17b9075e516823d1edd073e141801e812b02542fa89d303360bf47b64095836a02547b68f871e42073c16d81cb9b52302204acc7303360044255891b044e072c516823d047610d4b048abb0129072e0cd801103963ebc21a9755047a2aec1df961f0129073e7be8f6d1f0e3c841b282db099e)))) (q (q (ReplayFast.packedGroup 6 0x239c42b88df140a1b0433a901c82e328dc92a83cd18260c1c576416b811a045c399855f0ffa00043b987930222059417b874f0732565c8d9408d82d602343b0811682d7198c04640b784d624ea046c14b2dc6041c1418c0706020f1c04680010dae02da046c11702d600dc088926d2ca630843b9808d0cd2591c00a8017037a0dfa0b5c11724365b8c083814b180e0c0414180010dae10520a5c14b047a00043fe870482973fe408bd6e305064f6c08b94fb25da000208bc2832dc64f6ca7d87fd000103967538aa10466089c70040b7abc6141a000d6e300020a0c140816b016e05cc0728733029608dc0b8811712761ffc3c8928913bd052e396810705060a0449d87ff14590396072814b0001039678f80e482e702dc0b5810705060a0449d87ff05aa1cdc0ce817282d7039400086170c42052c295853d0f25052e8b68245234102de3ea800080af052c05b816a80030a3400080e50bc21774083828100ae1c6430c86a52956071449d83bb23ee4bbc1334155991631b202bc0e50bc2041c02b8067896e290c49d4057adc6000408382830502015c39b81550d621cdc11b823b01ca184c083828305021b8c49d81a505a61e4403389c2834b0c042e984031f0505560aa85690789015e072861f000217942ef8107050607c41f58057000a0a240d28017001e2522144d38b02a60d2202bc53716e6015a0f8d36f034a00fc0a991f725f2015c29b41a5927647cc135400181ca041c14182810472091c3318001034a1cdc40c8621145a4d0c3ff893a834b039433088070e7100061b582390cc60a0c1d68319048e091407285fd020e0a0437186a10e6e1ccc14481a50c42000421a83b121aa436480290d303e239f221ad00d21f243d474081f121d90ec6115900b20220ec4735900f200e1edc3138675091e11b421a400185020a0c08380e50472091412386630d420a240d287330e6e0eb418c823f0bfa1b8c2b486d900023eb480d8e6d00aa0764a6a40018db219dc00091190dda44944898a05091e1942000c6770e02399c7428e8b1d060764236974f00020852380d761012e3f3c7ea8a2104311b667e98e892ec2448a144c2830502041c11c8663145a0a242b4c2d312750a261b582390cc6041c140828301ca091412386a10e6e2b14399889f07521f9c11f85fd0dc60a2444885688d431a8439a878f0c421ac66038a2d12760b4c18046a18cc21ce2331c0e50e5a16122ecce871cce28cca218e828aef05ec57a45699a721e7a2b3c35f0a1f0d94a3545078dbe24ea21bcf1d04663f7a21ac6c12bde1a8220ad5e3080b24ec187c35f0dbd019e0338233061e3dca201c3011d1e29f43638fd6861f1ed41da91e882e308e411d817085f705ec0c38af085e70c047bc87371f050a2608382831f063dd4390872d0e6608e412283ad1efe3dec79683a9063207c68ba97b3140904d61b2835f05065b8c63284c5099612e46268c412a1a315a072c281034624ec0728107050604d40ce835f0dbe0d943c88e3d033607c4403872d18ca28b426284b9047631349bb8c5683e312acb3b8f7311ee31920cec4ab020e3d8c0cd819d03e228b4396967705a907c608386e3047a08ec11b90d91cfa3f0402a96b72e9e19d486a872921ad04d614081a31276041c1418135047a08e411b81730e5e1cd439b815503e2437486b90d921aa174c3e3882a83e30a0414181071276068c0b98819106a1cdc39a8135046e00441af86df0f22087467489df133a198a0b9d0d31ed2066c3c84135945a1cbc8698f69044e4022072c10705060a040f880111276068c16980e5047208fc1228247026a2b1439a873702e6301c14491a3060104d60d1893b05a60b3c1d487ff002212ac24782f3026a143c252925529565684a8288972c9609aa179c307061e0bf401b88fb17e50b3e6508a82826b2dfc17d8b7481cb0a04141893b0ffe157c0d1810705e604d420187ff015a03940a980fb059d100e09a823d05e60a04141893b0ffe157c0d1801103e2041c58c95c90e2e1ccc4f042cfa7161d942f7874d150d039644b826b2c9647cc1a3801701ca5b9a09ac1f105020a0c49d82d3020e0bcc27083010346301c39987210a6e00443ff86b10abe1f5402b95c9028e0d145b9899d13c247c497c8a470b020394167813485e70044140828312761ffc35881a303e2041c179853726de1f54536805685e70a04141893b086a1ffa169c35f06ca33543c842cf943a231420a9516851315dcbc341f180221ca43968283050224ec3ff85850abe50ec0b98b170a7a14d433e86a30cfe429c8e594ab0fdd05ce3ff899d2875055686790e104663d92083c10701260a0c14081550faa53ec3ff4155820e0a0c2ec80930072218417e93db0ac22c440be8bf6820f041c39a828d05061764049803905021f840cd8f6901aa033c6eb97551cb5041e083815505060da4008839f2a0225342958f1f162d055614082830bb2041c3ea873702aa07c4146817300da113c380882482e70504001945b2d82004420280370a0e261cabd817325220e7c44241f18122159c0014155820e0a0c2ec803902aa07c4445979f0ad107c614185d902aa12e408387d522fa060c55541558fce041c3ea82830bb20554049803906a2319c55781f122fa1f746248405046b316cb908c6483e30a0c2ec8039111621d4bcf8c48820f) (q (ReplayFast.packedGroup 6 0x24c1a88b2f10de132c42e9426809f0b342af80110346024c01c83510fce05f402780b9162204444fd8773243601f404180872ac60a2c40782f701f616a476d83f907fe10e42048b310fba115a145c083059a1f9c2dc87fd04e6133c1698b3501f616a41fc84388173013c0be82cd012600e495089a501721ff430492590fae09cc5fa8be70fee2dc205cc9a5009e0b34049803906a21f9c40780b905165b5c5fa8bfd2d1a0772145c9a529f62fd4bd58be68173004426284b906d20504b6b8bf117e616ac4b6404f82fa0b342cc855f0022068c049803906a21f9c16a880f05f20504950810d134a0dacb94828b098a12e4174879b263624bc48f87bd009e02e41b480f50de50ba60088c4f18b216ac4b6836885174a841b580930516234c724931b18c25eac4ea8c1c851716649f785ad18c22e0428c851726360bf4498887705d20a2c4ea8c1485f316640498351167a0bdca818edb07f21d5c1f68b310f2e13140dd42f7966a21bc3ad892711b223049f784ff09720fb44868b3285ab05f416687e70b721ff413984cf05a60da40a387a7056e496459a42d381264fbc46a891f2c790b3601c97a728d50ade07d8553260104de09b822520050a361979054850f200c59a41a38f0a5d5c0ac81a284df051c2d589a68347068c41d80928347024c3c281a306ce34a4137905502b20adc1b7426f834609bc02287852eae0a020d1c1a30f061e2c3c28369065e0c9c1ca86cb059a068c1b48327072a0a1c1249668850f068c143820502b204bc29442878ffa0a1a0d1c039051a1f443c2803906d20cbc40786610cd6068c14042cd99320a0215bc2b71b16343c1608ce2856f0adc16182cd19b50ade66982c519f10a9e00a80172cc50a36399880e8503024c0ac82811f710a262938092826f04dc82142818ef23b02137c7250061099e4c882b71ae1026604c8aa884b324ec2fa41f1847a23220b5ccc72ad9059616182ad094104de09b82c50556413a09bced7055a3b1a096c827257904ae2da8278823b260c0a440d791ea0be2035c001050d015e0ac816e808f06440ca8db6804b5b7c2d291a30022035c4f393430fce1564532812d01d6059409b806d008e01ec03e802500ae01ac13d812b1882317c3238543117622a4626811d18ad04aeb6f93430fce00444f38a65025a03ac2ac8165026e011c03d807d004a015c03580f5002a220c036812b176a2cbc61d8c430eb616743cd92f70f7222b428b891d17de39243b98cb52e3904ae2d291a301ae09ec9a187e72dba12ac323871111fe2404329812b0a8622ec58788a9176e04745dc412b9c925b7c2d291a30022035c4f393430fce5b742558559166a3184b58924718a22fd4ae6812a80d72e245b68b8717022dec3cd875b2e05015e012855902ca04dc023807b0b4a468c06b80570d2e2e1a02bc011004a015c532812d01ea011c00a88830ab2059409b805900f616948d180d72956396434b811d17822cec62b80b304dd009602b8a65025a03d40088047002a220c2ac8165026e017403d85a52346035c9a196dd007216d4a558e592e2a120401286970aee262c3c18a251189009601c802480af011c2ac8165026e01ec2d291a3050d011e2ac8165026e2994096815301ea0044b6f85a52346035c9a196dd00720efc20480270256015c04f86ad00d605ac02381f1143901ae01c8011077e04ac532812d02a616d42d280f5004e0284b9591a30d5a027cb6e855902ca04dc20480d713ce5bfc13a806b1b6e41f482d906b20960684153808704b101ae2d291a32dba0a1c035808709cd011e2da80a12e56468c356809f0136156409b80110072011c3b687710f061dfc0b581f1145a18941dc8465075a14da0b5c6ad0ff20092023c0390b6a14fc3a8841d0876108c6db8a2d0752519447c849b040a0f0c0e3808d113e1b948588f7d0552011a0b2ca65025a00442d291a30ab200e42da85310a7a0444086810f274a22f41df809b013e326435680e5018e0ea2096c0110b4a00e40b091b3021e250a095d21b239a1dcc09685a5007205ac8d185590b6a118435687511b6e0a1c36194b90d760592035c06b0ab257342d294ff0022279c3ea803904fe000435696ff01ae29944a188d701d604ac0f894ef176e2ed425f8bba83e332647f3931082571564ae696ff0d5a5b7c07c91f7015e004407a80bb0b4a53fc9a187e72dba12ac07d80390b6a1d5c216877f0f0a099c50e83a9018e07c407294b9025614fc2088281166a317c6308bf507d222b2140c4ef050230dc6278b3117e229046264281a676166c5f78b2f188622b46204267976e2ed499d8bba83e31694008801500720efc2da92d125de05142ac96df25aa566427e89e10a7223c20e2cc1702fa2c8a0dfc1f528d906f64e38a13046208b47cc41a597d231542668c38833b5e0c2fd41738176557c0134171aa063b6c200969e82d703e48e640a582be02941b440478126227c3c98a2d008e0f0c7be91130a1a3f4a0a5c5b90c321dd42564001851a000209ac0bb094d045e1d095888003000449d408d95060b3c11582331e6d00060468733022e157c3fe80010ee61e4c3968107029628b4b298111113e1cdc562872105060a043718135059e189c0b58241047e06fc0de83a90a6e58e4247874f0faa46b40b8831916e626fc2c586c50bfa129421184250c92) (ReplayFast.packedGroup 6 0x28fca9842a1913a01641df401f808a013c1ec8393003d0a367f8822b20cd007e00f880b149a20245a38045009e06bc34b867306ca09d4835401f9012202c0d78045009e36dc023801f0abe236c0d0975719322c4c8b883bf09da0fd414694f4853f088c700428d84c6275c118822b0df63fc2131c2630e062c7a131d1190dfa419a0e5d06b22461bc489541af835e0c34240847b090e1214022804f015a072c2dd81410022195c2b781ef0366346c8f583972b060ce413142878bee1eb20e5c1af27be072a131c30d090e05042a691eb2b3212b20d1c7250e2a10844cf40a5814a01140d18cbd24724e2a0d1c04f008a02943a781a3235a05842d483d9014a2584a9841af808a013c69241a3814a065c022804f1b6e072c186854d197a4f5a052c197008a013c052830d034634840e58221028247ac0d98753071d068e05280a7035e0c342d581a3009e54dc05280a7061a16ac02780e302c106be052830d0b5613cc13181cb014e06bc900852504e723b41a191ea84c70c342d585bb028248dc23d972b0a2106be242830c8347029418685ab014a01140278d25061a120424281a3008a013c69081cb0442346c91489f512b647aa0d1c0a70282072a053c58f0b0616242bd8341014d04de09b909682f31e9c86d4137904608cc117906e814b01140278db7102e01140278db7000a17bca3c829e809f056402780a502c604dc1398031033200e413181a3003e05e209bc04f04e600c40cc80a502c60f4c0228093085a056413185ab0082109c0d081570156177c2f09533026e34a415b8cc082bb0d9c0ae4137826e0ae2052c159007209cc14380a5130a2d1a052c27304c60a1c027803103320f4c022809300720a3434b81a3085a02ac056842703422934a9985e1014a0a7c09b41a3809e0f4c02281a301260a8416681af12bd0a361398263050e013c018819907a601140d18093051a0a84ab982cd8e2634a40088039015602b41bb88f526b250dc4e7943c851b09cc131804f033216ac143803107a60114049842d0572055c21381a1051a34a466085df0bc20ade1518017056e20044ad42b785e25124ab54287809e1aac0cc42739012013a131c367009d0296097928303ea5672027c04f014a14a211ad1c3012600e411a817b050e1d6c2d08b60846b52643ad8287285e316a0dac183030e299a052c0a506d105963ee8c48814b21f40528165046a00e463387e70346013c0c181b4846b1f9c0d1804f014a05940da81830fce013c0528165034600e40da823501262fdcbd08263182d05be0b7957284c700441cf894c846b024c01c8351030608d20dac09300720d445458aaf15662ad40da8aad0eb6077448e89271c922364460931b092a4fbc27f836b09560fb48b697950a5614ec2258a18836b2ad45598039155e2a2c008835104c64c6c4978935123e2364573859919a258bc3ab869f284505960b28039014a013c3f381b50302061c56d41b5830206d401c863b15b106d601c83510f36061c5498e4706ea2c0a0b2c039014a013c0d187e7036a05940ebc18709250596049803906a234f469785b103ae2a2c557876b02ca2ab427785410eb60774184891d1246392498d849525b20b74bca8521091a2aaa0b2cd2f1a7a075c545876b00722abc3cd809306a2154413987cb125e247c66887570f264fec8e1876d22ca236c0b242738022098e1b5894c83af024c01c82ff03062fda0dad6d507360da2052c7fd0072203c00895e9015a0292087c009183231a42a28c5c810703ac5a7404f809e05ec01c87e701065e9c0da880f04e6043c0c3876f02f600e40eb89251252241444a8561163605ec049803904fa5b6c1b5836d164e4cd48f186b307121f0a0ebd63d012506d63fe80832f4e05640bd80930072061c8e68b6116c621e458d4083af4e020c01c95150072203c2dc855f002213cca8185a91db657e427a890b12865b248f3410f82f600e405cc18716c1020ebd380390106493ca8a408384e2157c04980b92a0603ec2d48b9912fa3cf4396806b02de020a05cc0392a29020e04991cd12fa55ca027c2cd0072013c08780b90b72020c62d8369028e1e9c15b40838ac21f9c0d182cd009e020c08780b90ffa485c27d8961257a167401c8073166e024c5fb8c7d182e051c3d382750d2e25f40da83a103e2211a0dac09320b610b482582a91e95043e04980390eae1d6c28e40b9859a013c01c8c670f36020c59b801101260d443f380b90222043c0858bf7248e24bc48f851f03ba098c62d86d503ad02e6027803918ce020c59b82cd0abe024c1a887e70ac22fdc923892f123e077462d80fb0265020e02782cd012600e41a887e702824a844d2836b18b61d6c2ce971118ce1e5c48e8e49263658945fb404f859a00440d1809300720d443f38599009e020c95089a506d618cc05c87fd05a60a2c43e85752b56222c0da87bc85174a841b589a50b320a2c16a8c4329c22fba16ac4cb284e2354329847127350a2e319859905150b4e31985990eae1d6c4fd828b98c22fd461d879b0ed6495a05cc04f01062694319810d059a024c01c87e7101e0d34b08923b05a6305434b8c468107020c3fe87e7059a013c1a6961102fa16640498b2f05a648d459a88d52a06247c3ab95b08107013c166859906a21f9c04195030eae05f45978b3d0996537ca13408382fa))) (q (ReplayFast.packedGroup 6 0xae6019804f1fce4f7c1e493df1fce10b419a8093058a0d1c15c8fe7009e18fa1a3c09327be3f9c2168335058a013c1bc42b981264f7c7f3842d066a0b14019804f044a0564762412d904e186415c812c84cf099c02794ea866b00cc027904122c6089484e4267806e0cd40d98347033252ac1428266868f0cd40d983d1009e024c0ac815f06ce48b407791c12d12005c1a88375114a49341a392e686a3056402785dd0c2620740ae4335809e024c1868487090a0ccc30c8159114a03ba199c04f0ad6024a0d9c033009e535c0d9951e865f00dc04d85be86534f24a1f42b9833a592a152c5f100d5099e01e8088836700cc02794d71e862e4a0aec773238d045691e87070de9041e1ad915d22b61bac84940338066041c08a82830061045608a8032820f00cc0838115807221a4199410786ce0da40d9815d00660dc41e880930072041c2ed8267106a00f408a871302b20dbcab9898905722faa133c5df000906ce0198369009e0e2a0aec03302ba0454389415d80660dc4144804f012620ec133815d007a26bc86d40ed812600e401e82a501da05b6aca964d0fda1fcc56c4033806606cc0b68368836705640d9803306d106ce19a842d00660ca41978011009e024c01c815f039e0dcc6bd835103665e549fe433586fe00cc008803906d22584194803d066a0ddc1e54335809e027c19a803306d20ca41bf87df007a0cbc01c83890e7609546cd4389807a10b404980390c2619ac1ba957313123cf45d382a5045e0f0483a959486ff0564019801106d20ca44a98372866700f49ed403380660cca0cec011009e0c142a8819c8667013c049809f066a0ccc194953123725e042ef8713084e05640af815713720f3cab98f3d045e12c2199c04f07c10a5e027829682db05b419784c882db5d5c02783732cba0ccc194816c86ef06cc9ed4375809e024c077964b24590dce01e852886b73bc484c86e50dfa426a1a8c04f012635e468882b519c90d368338c9320d90d0e1d78501117d0bde17b87fb0d910c2e7698ecb04663a82183c47d080d0bf6333862480271dcc00942f58c320b7a174c37316d10b2e87f82cb1de504be2f085e90ce102060408368822b1dcc027823704720bbc08a94d881030d9c035405b80720c2c5d3403d80b6013c097972d022249b43b982fd0102157c90d8edb088a00f451b92b505e904be17e808100b647cc00795632d12013c19392dd2f4e024c01c836700d60c1c5d382e9025e066c79f4307ad120d9c03591f3001e558c197938b009e024c9b7815f14ba535c0cd8306867316bcadc84590ae10c1e01c8805030e512a174c2e9012504be01c82f880b705640278307025e46ccbad805b0ba90c261cc9638860f2a5417e80810fb2024c183806b2e2a34aa183c199002205640ab8037015646cca94805b004d0bf6027878f012602048ea89b9009e59d43b6925d184245948d942f984da2e9a174c30705fa1652040c04f02b21eec0ac812f009e53ac0408159262e157c008809305d24ca442691b312fa042c077802705f202ac0cc42f9809e00e44b2836885d3056494141cf816a32ca0a5c7bf27b502d63f380b50ede4e0a05ac01105f20ba43f387df2cb221040a580b50331052e3f387df0612052c1a181ce86130be40a587e706120ce40e742f9acb20ba403987e725ba096417c80730dba01cc950883885f30be4180870b254206149e342e985d21fec1a687f506a22cec950863a86a305f4174434d85d21fd43f387df2cb20d340cc8011108206cc526434d8fce052c3ef81cf06860ce60c887df0f46144c341835085d3052c3f387df0f46144c34182e90672073c0c8834d06a3266c0d0434d86721f7c1a1c58f0af21c6a19cc7df0a2659643b7819900220c24424899326560fac87984ea86134d443ef87a30a2600440cc96590ab61e3c4b1861525fe0faa174c2e90fce4b741b442e9acb21f9c96e83010d920be41748c6485f30d4c90a966c85ef2f043fa8bbc85d30d6c45a42dd983231a41ad825882971f9c28986cb0fbe163c2c385790022052c3c741cf8fce1f7c289868325ba0014b2c83010fce4b7429b83b5039e0b5636f8baf06ba2f020e7c7e70fbe163c2bc81cf147a05820e7d65906021f9c96e87df039e25fc1b2835910824eaa0e7d6590fce1dbc16a893b26be073a16ad6590fce1f7c96e83010022210405680ab0f7e127a169c7a504b10b361668e39226a10bc89d42cd859a38dc2189136859b10ac1f342b78fce2e9c659898f0e8509ae01a96ba840f46e49e641e38b56027c12981af237211dc1d08d14835f0cf49e640a5813e5e6c38f8179101d007e027804507b2013c02281af008e078c01b801f056e289c4748d05119e02944a585ab040e54c434485911392250c135805b236602449398672811736cc4dd8d5d0dca359203dc07b0115092e1b28258840f007c0f182070076013c02283d90ebe177ca984207803e013c02283d9049608243c28045003e013c1ec8393035e54c4345868903c6027c5138d05014a011c1598207139216440a18995101619ca103c5ab11d1078e0f1804f008a0adc00f83d90496081a0f1c045009e5bac00f804f035e011415b809f008e202c40481e30abe29944c641e3941e293415c81e328790ae634b8b4683c7078c0ef8fec83c7416c0f18f4a856f007c027804507b2) (q (ReplayFast.packedGroup 6 0x4477d80e30e9e0a8c8f989c92ba2009c19d9553162501b6036800f1d12031c717415f801e01144fc89ca82af003c0ab415980d6055e02289151395052e3098a46825b05fc0c28985001104ae01d81bf03ea17740d34127801e26f2076c00f1a4208844ec40c1801e03049d180ed0d5a4af4690822108f619f44e440c18022003c30c93a30182048c0768d21024e003c9d18d210c32030409185fb0e9a276424386ae8247003c27b8221032a1a042fd40c1801e03040c784810c7213849d180ed1e4e19543a086cf001e08241f182b68183003c9d180ed1a42088409380c10245049e33e867f1391048e00793a301da088469086190d5e11ec4e4874d01df00442fd40c18e5617b40c788a701560302076c00f032a1a0430c82f50d5e120423d848701da1c9424284e1013e00149d1815312de007c4538787018225ac299948f11ba112c44540c18bd203044b3963281db138407686d32cf503b6007800526ce054c04f819527461964523896b2da6528c68c893b0a1e0c02060c1c1034502d60078f9d2242089c81a4093801e0c041e380568103003c3ae8e7480cf003c02093df085a46fcbab875f11b6071c89391230bc217f488880671fce07cc00790d51c5a3f4404080c71d0d0206007802f024e020445183e525de08ec12484692036449430583f70cee3be440d945d0eb21d2442790af10fe0c4c8b24081801e014442980c71d0e0924a26912480cf5d5c033800f223203648344067801e5d5c9ef912320d2089480d809f008254cc21691271b26365405785ab028e5e6c3d38a29215e003c834827504b20ab486a40658c52193202dc00f0c261964523834880af0d94a4c404f801e12ca01ec00f02c100e600780011b6e027c5138d0500720d3c00e803d007e1cf43fe8807101247dc0a98255049e087c0f1928b131608243e68a17077a529a01ec01d0f1d00e640c800f1b6e0c1c01c94e70abe0d3c25b93868073003c00e8db7060e189404f8a271a0a011c01c803f02a6056c0578065040d00e6007834e80673e9c11991608063003c1e3401d801e19ac00891d5069e12dc00e87830f161ccc6828db7144e00c4007809f02a6056c45e95368063003c32a8661013e196433591d5069e00fc00884b7004e19a449d82b3054e0d0485394e708f25d8a00ec00f0cd6475400e863d060a1dcc033401d801e19ac8ea834f007e0074011c00f096e0d3c033978b02010076007834f007e12dc6108100801f003c2168296801f008c02b8033009e024c0ac8157001e0a24140883b06d20f8400e830d0b720e446d091ea803b0c3401886a3009e256c37f91ea801f00e40ab815902be008c02b8033009e024c1b483e103320c347dc8ec105563ca4b4491c107220074007938125521424452895b0c26474423392de807305640af8057012600e42408a5d1dc2036479e403980ae013c011836907c2056401980931f723b041558f29071a5a22011c03d06ce015c0118033012600e402d8fb902b224f47608123016a05b202dc03904f2056402b815f004600cc027809300b60204288827710e608d4752974501d9020600880392492070c05680ab0656052a02dc159028e0044027805b0b0a19740408835128247ac0e140818046013c04980391e024c940e7405b8046013c049805b052a1ffa02bc057007a030202bc08102b20da4011804f007212a4379806b00ae1dec99240c18a5202061e88023016a0f44141808109220662040c02300720a0c01e80c1149a2d1c3f4939e80af015c0b7809280af015c1338023009e00e40408cb30b0a18c2040c36900ae004402787290e5e1c642c986191422250404080ef0a4a14d43ca40ef8072008c01e816d2492051c008804f0126070c413812d0b560bc44d88317011e01d4077829d2ba23b82077c0390302222a040c619009e279202bc081009e1614008830d090e11ec15287290b261a8c924899d033a1e54b1985250e9a5d4a011c023052e0ccc011c25f056a05640ab815f004604ac0278093152a03bcb4491cf05720cb40d98057064d0cb602780931e223e9416090fc864f0ad41e8812b009e024c01c943d149a066c3428fa504821a5c1418ac085732974186425f8eae097a15ac02306d1097e027842d03424f7c1938334846b1d5c01e82348047056401182b5028e00cc02780931d8a33946738eb304523c440af885905721abc8f583310f52297c12f42b9809e0ad40198ec500463acc1148f1101261864916402380460ad4027815903424f7c02b8f108047056401182b50066013c76294831db1008e15a8033009e056476280231db10ad60a38011009e024c07582b9065a258415a842d0366169cb1986190796057c23d8d7b0bd225aa15ac32d085a0ae4196896101d6051c0278093056a169cb199249079635ec3a691ea856b0d9c035832d01d600f402780930072015c7d293db056a1bcc43e91f321950d1eb2e9172865b03ac0278093052e48b2193c05722c50ae607591c301d6004415c832712a600f41b385288573533421685a909e6051c02780931af6479c01e8367002200e4196895327b5099e142803082570ae4133812b036601ac02b82b902560d1c02780931f4a0b041bc412b82b20ae4133804f012648b4077812d186a04aa1a3c2b904ce00cc02780931b1a404c7b9822921fa0564916812d01dd) (ReplayFast.packedGroup 6 0x3c0ef817d03da078c57d41ed83be069c1b28829030629d20f1c3650055077e0ef83110306077cb9f8aa283bf060c00f817d03c6077c52941e3950a077e1ac81a680334a249a680191355073e0e7829f1c1d073e11582311be9045634b803a820f04540834021846200820e6cdfd205d072e00f83e28393003c88c902f044e3e5a0e1c00f029a0e7c1a541c188be569a0dfc00f16e506ce05580ad110506be00784811b6d06ae98b93da834f003c01541a3802205820ccc00f03323da415e8f788333003c16386a68313052412293c882ff003c79388ed033a06240bf8199061a23a48fb8a55007e068c30c82af066e5b8c1a3944b001e09c402683b320ed068e0078f2703324a920cec00f1e4e1a040cc840e8313003c0bf8f270d02065404f81990346184431a85fb127606243a7819d112d068e0078f27049a093c0cc874111d20c1c0d18e8f1c6a032483841a3801e0664793824f0e8223a412686e30d1e068c840952d1ea2426c708860f006a50d43139061085e0aec9ec41a3845a37940648e6482ff003c793819903461c9c40a800f03323c9c340893b02fe06dc35785e126e1068e00781991e4e027c340893b02fe06749f981a3049e1d040a5834e8347003c7938199254a23a4699419d807e02ba0bfc00f02fd06660078f2711da11eca518487033a1a943518195090206620cec00f1e4e528c270819d0312029e053827283334fcc0cc419d801e0f5c1c24199828e25aa0c4c00f1276502c0bfd22701825aa20b8c16d02e210ac70182231c2105c68408223205905b684582232069057e00796590ffa00aa0aec00f143e41a40e48f7a82b3003c1724157801e05c2036c00f0d25014e4a295288077003c036906b11de003c01d912b00da014c12a8db680a7003c0ab803b225605644e5871f277e01b423e825b1fa6026c12e849d08d2011c02987b11c5e0ca41974053801e055c01d912b00da41ac029818882b3003c036906b11de003c0368047007644ac0ac84db04ba03820acc00f02ae00ec895849d00da41ac04d943f0311055e007819d00db003c01d912b00da092474480c71c5e09fc0af40e7804a002203dc143004d01b6007803b225608f480e806d1fa6062c134806b038e01ec74480cf018e446c7178723290200dc0ff912321ae3df412386290c0a441c8d5816707720b6c425884f111a0e041c18319042e40041918197190a25e459c8a8f119a1da40ae87e70e1a497c3e4407b801e00ec124912a80db003c01d8243225500ee007803b223601b40b680d51c5d01b6007906b123200ee007803b1c5e0564069906a8077003c0ac906b11de1acc036803b01cd01963018064807700ec0c8809b113a01ecb00943f07261efa03dc00f2a3201ec97040e7801e01b40c881990076039c15092e081cf003c0ac86b300da068c10181cb2246039c7e9819902ae1094220817e8347003c0738fd3033201640ac806d0076055c35982930d1a10942209123039605fe889860300ca11a444e40e7801e01b40c8815902fe06641978059007641ac0ab8d971b3207d447992b50aba042c21d90d701ce14fc12b82ed220e0d1480083b716f10666007815900da0664a728fd28333003c744906b02ae01b4315966f10a6521c468912321ae06ac216912c82ff003c036803b02b241aca4391230c4e05fc0fa90d71fa6066474481a3225a06ac473890f28b2094488341a3ac5601b20ccc00f00da180442988d103564e84896417fa99201b20acc00f02b2003c036804102da38bc10081f31fa6003c0638e89013602bc0c784690f6105b603681ff02d9055e007806d02fe38bc00781c7033241ac0ab806a8333003c0e381ed23aa448a0bfc00f038e05b4835819902fe448a0ccc00f03d6435a0bfd1d500d905b60af806a80db003c7be806d02fe05b40cc8e2f00b2003c0e3868d2246079486b4199801e077c0e6819882db003c036816d1b6e41ac023817f04a206240078059065e23a401b93c9077e512426892e08313034c717416d801e3df40b68e2f005a05fc0368189048208ec1228fd3203a18aca2e86790136212c41f818f22260f9430788cd033e1d14008815729de01ac86b820d2e0e0b043098efb007e459465e91ad11ea1df414c418f88fa010c977416d801e01b486b818f04b2003c036805902fe05b489182050d1905b6007806d21ae063c359816d02fe3df436d912f2eb209140fc91071fa638fc04d8037015e212c23e883f04d6444a0ced11b01b241aa0ccd06b04823f4a0bfc00f21ae05fc71786b30332448c0ce800f02fe38bc036818f223608ec83586f704b106766db816d040a01aa0ccc00f00da05fc71790d7031e446c3778258831f003c7be97070582004477d80e3065d0616a2e8851103e19e40288079096a133435e417f801e23f20b7c1af04c9058600783be80db003c03688ef20d501b600786b300da38bc0b68e891efa01ac0b081c703f208148b78fd30d8e448a0b6c00f008a057c4e5912f040a0a142de91230db60baa0b0c00f00da38bc7448f7d031252040359123038e07e486b86050c4e3f4ca28884b105a0584474936f295640742048679140a444c18c83e5006a2334859874505465c1a0b0c00f038e3a247e994511096226c86b80371efa365c6cc8469015611f423b9113006a0fcc51890b3084a13eca7782c12e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc620928113e229ec61b8695073e303c91782bf86ba00ea14cc87d181d084600f8c41042239240bf81e9003e58440be8b2f134a4a845f08c3b06d65eac98d8c0f24b2310a108c01f03d2234c10889a504fb05f45974211803e05fc0f48c3b2cbe4fba0f4c01f187a09f4640817b168208445ff82991572269463d81e9178d0a6600f82be8423007c61e8211183e05ec43e8b4084fb007c61e82cb003e30f41088c1f07464a8414c4211803e30f4165801f0422320461e803100e609f400f821119022f1c61e8c7f05f22ffc018807306da0d5c180879d2db622044498565123e4dd217cc211250e320215fc1811879084600f8c3d0596007c5e38c3d04220afc3d089a518f60be448e8be518fd0be600f8c3d1c92391ca7d8bfe859705ec5a042bf803e30f414cc181157108461808353178d07a643c8c7e83c3007c0f08c75004a2adc0c08c3883c3007c0c38c38833b1c94393821082570b1c12f81e903b2079415a812b0565066e0ae82b503c20e420b2c72b245d04761e583b308620f540e940c1800a0d0204ac11d1105024e0b281a12dc60004011c02b003e0594b71803105f2007c49d96e302ca00c4049800100465b8c180893b1d420af479f409383362e9a011c01f012a198449d80110caa0004b71809300720674180830f028e0a6415f803f0c5a539c0114093803e03043c48781068200841da848f013e056c0a98207117a087402d839f0125025600f96e3000224ec008878f01820d04010873b007e027c129821f012a159c18042bf8cd20afc060878e857f19a41a08743007e137c8fb428f803e2832108c38903da10ac117420985960afc58a41d7828226a20b2c165264a19ac000842d2a760d020b2c01102ca1b343358001062e075c00093df1935059633580010e7605940ebc65d0b0a19ac008855f08c64ca458b876d1db6267ca194165800219ac39d93250cd600449ef8211041200dc02e9305128645ac18b85350eda19f433f90a72c6500c60088031263e1b5c4bd415f828e0e4a02bc01f02ca131435a4031803e59642af93db00ae24ec1af96590062157c3fe828f03ae080a02bc01f092628542af96591276015c0af4493803e0b540af4387803e2ea20c2c383030a0dfa0bfc01f060205fc1af86df06ca12a4a35434f803e4f6a17bc01f28d505fe00f82f704b100ae0bf8020803f245400f4021870e0084015834e80430084ac74387809a008484c4215806a085212bce6104663a5a00fc257003d085e01d82170dca0d9a1a6c4930929095e1c38256801f003c1a641d3801e074a131c00f04c50c2e007830a851b003c1464499801e176224ac00f0df1124e00786da859f003c167416b801e05aa09bc00f026d011e007804685af003c16b40b7801e02da1eac00f07a9123e0078a26891b003c24c4471801e1a72233c00f0a35037600780dc85e7003c17942af801e0aba232c00f0bf111860078812822f003c08b445f801e287222bc00f1471028e00780a281cb003c0724455801e1eca14cc00f05310236007808c8883003c51640d1801e034221dc00f141d10e6007889e886b003c5624423801e1182210c00f0a6d08860078220883b003c4ed41bd801e06f220ac00f2179074600781d0829f003c0a74411801e1f6a207c00f190510260078cc6880f003c4df4403801e2032200c00f0fc50ffe0078c0687f3003c9bd43f7801e2e6a026c00f00990fd60078ca287d3003c53043e7801e56221f1c00f15990f86007874a8603003c18041e9801e07a20f3c00f03cd0f76007881087b3003c32743d7801e54721e9c00f12250f460078d30879f003c7f443cd801e286a1e5c00f12a10f260079626878f003c8b743c5801e225a1e0c00f2bd50ea600783a8877f003ca9343bd801e523a1ddc00f1a410ede00794f4876b003c68243b3801e50721d8c00f27ad0ebe0078454875b003c4a4439b801e390a1cbc00f23510e4e007893e8723003c78d438f801e3f421c6c00f1d050e2e00790d08713003c88b4385801e38a21c1c00f202d0e06007906486ff003c7e64379801e443a1bbc00f1d090dd6007911486e7003c88e4371801e41b21b7c00f1c610da6007912486cf003c898435b801e3a2a1acc00f21b10d460078fd4869f003c7c1434b801e3dfa1a4c00f1e590d1e0078f76868b003c6ec4341801e36da19dc00f1d950cde00790ac866b003c6a64333801e418a198c00f1b210cb60078d8e8657003c72a4329801e3bfa193c00f1b990c8e0078e128627003c77b4311801e32e2186c00f19750c160078cc885e3003c82242ed801e389a175c00f22310b960078e2c858f003c83442b9801e435215bc00f1c650ad60078fb48567003c7a042ad801e419a155c00f1f9d0a9e0078f78854b003c71542a3801e399a150c00f1f810a7e0078dea853b003c8694297801e381a14ac00f1cf50a4e0078cca8513003c7464285801e3a1a141c00f1cb90a06007901884ff003c7d64279801e406a13bc00f204509ce007902084d7003c6fc4269801e3712133c00f1cf9097e007905284bb003c70d4257801e0f7211ac00f1ce908be0079120842f003c8944203801e43720f6c00f1c69078e00791328397003c7474045801e41c2015c22f0075007e00781cb001e011400f802b03bf29641b283591859007e00f800f03be078c1ae802a83c7) (q (ReplayFast.packedGroup 6 0x15c408741d581220044989810d01360cbc02c85e8812300dcb60809100320d3c939945a834707540d141d9858e033414241d583d6076415a41a38572097c0ea82a0825f04bc0d18090825f00dc008878b0f0a04bc03e894323aa0094173815b078a219c2d042e7807a251404f806b068104be3c187850f16004401280371dca04bca8c93371356521c2d084a510f60fe48b2839d2e39037606e89eb07e904c613d806b07b20b1c372813104b60dc2147c1db046b1b941b781e5818e0d6a0edc2e5018e0a12098c6fd052e076c15a406380c601ac09883d8833710bc1c0413180d6502c0989289012201740cd815d0347111c22496c1006e00648d3834e83375b0401b801900d105760ae819b071d04c60128063262604c4a0582fb0ae208d408780cf05ce0ab2087c1e50565018e147806b013604c4a05810f269a079c0ac806328ee18d42f8921129f65c2c940410f851e01ac098940b004a142c02c8571066a0e9c0d1810f030e01cc30a82c7001e096c0cd46158c2254642ae945714120044085832e8ae3175413d830283470e9c156410f804a068c087450b83ce0564031921b28ed0e9e15980590d1a07960f282c6851f04c434787e7051e4d3402c802505f6058c4d289850c2a15c42bd850b02c22b245cb93ef0ad22354457891f074e141a30ac28f269a009417d810d00b2026c0c38999065e17a64a28ff685f70bec2f4428f8c2a120430f406980d20a3a30fc1310d59185603581310bba181615680d5052d180e06c80d3054904c6301872d0c0a036406a8131052d07960f2825e826301649a6803702611816301809b0e5a1cac15680d3054a00dc9a680590022058405746038e5a1cac300c60101b203341bb4601855a17f606782348bf70e2c14e8429057117e615682c708520e020a2c1450082051ca9945cf8dd61b94163437f86de0dd42178368861f0a7c1bf842f071d074e22781d301050b5616a830f0eed15562aa85ce8bef05244f145f582ea124a03fc07f0105105e20b80828be353ec1a745cb8b96020a14cc697053117b62aa8082821f21ac2a684cf0aa5007e00f810e814b007c0524155803e055216ec01f05b9026600f8098836b007c0da42d5803e0b52187c01f061d17a600f944a8bcb007c47141a5803e0692012c01f0049071600f81c48bbb007cb8a45db803e30ca2ecc01f2e71175600f933e8ba7007c65445bf803e5bfa2d8c01f291116be00f86c28b4f007ca3f45a1803e5ab22cdc01f2b49165600f947c8b27007c5054585803e281a2c1c01f13ed15ee00f8b828af3007c5014577803e27fa2bac01f12ed15c600f89968adf007c500406b803e01aa2b5c01f189d15a600f8b7c8acf007c6224565803e2eda2b0c01f1661156600f8bf08aa7007c625454d803e31222a2c01f13e5150e00f8c508a7f007c5dc4537803e3152294c01f18b1149e00f8bf28a43007c629451f803e318228ec01f1829146e00f8aac8a33007c62d4517803e315a289c01f18d1144600f8c648a1f007c626450d803e2e12285c01f1701141e00f8b868a03007c55444ff803e2aca27ec01f155d13ee00f8a8a89ef007c55a44f5803e2eba273c01f17cd132600f8c10897f007c54d44b7803e305a259c01f13b912c600f8bc08953007c5de44a7803e29da252c01f101d128600f8c6c893f007c59b449b803e2ce224ac01f1669124e00f8b2288c7007c59d442d803e2cf2206c01f15f9101600f8a5087ab007c5e143a3803e31721c9c01f18d50e2600f8c6686db007c60e4317803e306a0d5c01f1831027600f8bf6807312140d588db06820c5c04e847d0072051c10f873d0f0a1cfa0d5c01f062e010c1b6858f0b1a16242bd84e100d622240a981ab12850db60c88197062e163c2c685830b12272405b435791b60d021a1c55b08190c5e46d84850072120c18b850b00790c5e2428039062e187c3a68764862f007c242847908fa010c24192df062e14b427c84f30686123c22f8195013e00e40358027265601fc9f5434389e60c844884317890a11e4241859111b600041da42f9803e2e92165c07701050a2e661834305150a661b1803a8517007c6618501177909f6bab8340823b04740cec44f010503e60a0971b01f200dc02c813183464bba07cc01f134a050494f971b04a206840358341236e026c01280f9076206bc05680f5080a0c04098801112e2020a098c341033a047207cc1412e364bbc07c855f0261021e0438082842349cc04141e188b6036e9998082817b02f44d540838106060406d85a50aae49aca0281e10106039c0f4c69706c6059401d4115890204520f0c01f01b6009404181811579036e06d81e881cf007cb7180e681b7061c041408fa5e20582041c1e10062007c04180db011e084462081e903062a9c4d28be118761d6c1b2828a8107007c1088c4101b607a4943887d011e303c0c18aa7134a2f848e680831875084600f80db04fa07a20f0c01f1882007c0f08b2f01b607a414c821103062a9a108c01f028200f406d89f104224c4c07a8bef065e486a14cc01f03c22cbc61f80db02fe07a42d485ab187618cc61b940111aa247c0c18aa704222f845f78be50531078606d817d03d1036e00f80db165e00940ba8aa681b7007c4f88a7b06d65b8c61f96590aae310462180db0596573413a869728560782165c01f2dc6) (ReplayFast.packedGroup 6 0x9a441e8245121e38fc176404581a2034c0178049005601140e9809b005a01ac0e381fb0d5a11a407980b105820de4155860f00a251348f796b8816300b407982c1024a0614016860f08562a3204dc0d1009201140e9861101a602c406a8331065a0ddc189809b007e02bc2438153095902c605880de808b0344240804481a300bc024802b0076039416782290706034413b80c900d6071c01d8229048201b40289443289a10e4425883f08823a443c2827281a31f9c18080d10266155404140d180761b9c18087e701a2020c27184dd01f20322068c07501a21cd4065c025001100be1a2834b021e03240248347021e04bc0158345019610d42d381fb00da071c028944d10a2207c427887f088200bc122842105b6175c03a83b90629032e01d8c0d01962264141890f048201ac03681c728b904be0248347021e00ec3038349068a00ac0e98439095610bc31386e500d6020cb2d81c70722240c473885711be04bc27182f2825f19e42d78241047e274c35f83a908420dec502410f80920d14069810f025748bc0e9410f81aa018415340f3853a0e2c1ac86d1054103a6308815080f3226445088a3121e211441081ad033e0bfc03c40d3809200ac397872903a5033e04f8144809300ac069847d009208ec06780df81aa031c1bb404991b6034c23e804901ca035421a40d391b6010c97791f700920394064c0c70751029601d83c7047a10d437d8438810312940d34049890a011601580010d5900ae0228049090a1ab40978045009218b4242802a809304bc022848100c201240748083005648bc022406189021c9c356402b8e56138c015404587b2020402280a503ee0324074838100760b1c2ff8297113a096c234837100c259843139766819304bc0c783d88103011405281f7025e01240c7847d060e0204064812a814b01141ec9757008a2274234812f031e012423840458876034c1a0810f025e0d041838165010603a421d82b500a2056404f83b5091e00ec02380df007e054c0ad83d908465e6c103825504a257243d480a5008a255c00c40df810601d4159833b03260cec159802d068200ecafb883d1086243c41780f301be0f5c17886130e9e2714a2e837082cb10ec15a805102b200ec159802d0682027c2128165015e00fc19d819b2bee211440f93ca83370acc0c9c2c107ed05960978341060e11a426e804d08e219bc00c415d8afe07ba0a2c179094904ce1c1842b050102961b883330cea1b9c655404984ea09c40e980490b0a034c188830d026611fc2408477007610ec112804104d605140a3833d014a01c4012849b02ea0022052c1a7014a0e542524145813e051410341338d5a04ae01d843b044a586c1354049adc60c0413681d301a607b4024872b00760894135810f849a0f62085c4df010503e6a5592ef0b4a009401f800909b601d4a2485c7010500ae180804d03da00ac064889d039503d607a81da81230244024804102ca00ec34b819101f2042c23e80ab021e091c11e81d7083a1264063816704ba0ee4231410f81f20594147803a8217059401d85bf0d2e1a640ed817b046a5e4c5a640f981220924130818f0076019c07ac6e506de0d44a218374812303d41ec804104ea4bbc0c7846908e101862e783710dfa0da2024c0490e6e03d4403804100921cdc1ec809b01f2042c26a809101a609ac4c1834f00c204e2085c0f900921cdc395803b2c36034c08540f980921cdc395803b0dc60a5c163888f056903a614b819b058d034613c842f07050246024872b044a00ea024c09103a60344021809b01f24f7c0c886230e7a043c3a380490a9e114c8f0853b0836050c07b80e913021d3ca97410f8072074a085c297044a09aa07cc09101eb082c00c409180d6074c46d820c80fb2324252406380c61c0c374837080c70ab43758372803300640488063004a01f4056806b0072011c0b0801701ea043c1ec826d0f5e0bea07ac01900fa018c035804702c20094048805900ba4c4c30082fb0e6206840ae407d80320094048806300d6011c07a83d92626180401b82fb0e62076407c855d00fa250c085813302b63964173410b822209b409540f98e620f6495a81a281eb0064031806b008e009404880f905f603d4085832f025e227439881e681eb018c0358047003203d47fb85d081eb026c01280f5128a064c19793c3025d03e600c8091021a540407c40cf854a033c134413181b217f2090c015013617da00cc0190122018c090412f8c061812090c06b28b60f64977889d007e10ec1a080d3049a0c2c0ac81212dc606d45354019812213841a780ad015601ac01c8019021e09b413881b50af5043e14b838101aa0ab426f8731010610bc16340dd82621402048c011012102f62a286950b250246087809100c600ec05e928101ba07540c081eb0bba04ba0f5c5bf00750756031803b021e02f494080dd0122002413d812f2e1104c634a84fe825f49cc03582cb052d037606e8181001229bc34a811514d1037628685070d2a04542b440bd821e02f40da857b030229aa05ec10f069e0244031803b01ba060c004827b01790376087834f0122018c01d80730baa02f609880dd0be251dc00580150179043e048806300760094087855f24364c3417d85a1026204e43c291d50821043e1818072812301ac0d08091004a018c09781d505f6))) (q (ReplayFast.packedGroup 6 0x68c4c2860913a6144c1f4968907c5068e42d808f811e038426d803f004a16942c2800901560b4c4d5802b00b25d2c054c10f2809023e00481ab0d5a16fc15f85128013038443e89d301c202a4ba283930ed6330c1c9858501c2025c039818300124a844d2836b0746144c2ce85410f3624ac26284b90aa6023c29b40a98b0a03840b189850012060c0544123882e128a070c0e100e605f409140a5814a04020cfc23903e1066e12b837680a7050c029403380660d9a0ccc2e90941064e21b82aa831f1fb4436415daf5e00ea090c57302b900360068120808b19040224081843a0202010c097004106360e7802a831716ac0e0418588660cb20a7c3c1029d05fe21284ea8107114c04141718896020a0b6c44d0105059e268808282cb1364041415b87fa020a0acc66d0105054e3348082810b021404141458cbe020a09ac3fb010504ce32d808282631994041412f888a020a096c41b010504ae20c8082824b156c04141098ed60422091c0e100e6126c09685bd034e2d9424d836104b1038601280e081bf037c725411d8cde020a087c4dd01050406131803a81f3066407c8ead05760c4a07cc1991dd903d64eb803b058e089413c40f384ea4982003d4870a5a0c8400393570946020c07982710446069419640f38b12161c6aa8d59085227f2074c171005500b6227808301d203cc0168e0a81e710a42188e0881d3113c074808281db10a4217800281d3420c706842b20f503961e583b3085217e47f78f4481c3002442f81750935037e8a7842f2289015602a802a81ab031c07240a3a2b63944217914880a340bc8a5822b05d50126015804901460144215822b2055034e0b6822e81a30a341db40c989ae020a05dc66b260627ea05cc097071212dc27e97a1013902c617b817b017102862a8890681371574041409782fe1f9c0494081828e02049b78465068219fc33e81470776429c8db80810d5a025c3958725023a00dc1e580910b4a17cc09a832f00ae04c41e183ce812f0d040a3808101261ab2048c3410cfa19fc2f385df02460eec2c84081868219f42d580ed007901e6217842b03a21cc40de406f82fe01ba036c3bf046201b2037c4a5004101b61df822d1f25019e53c8a4c80ab37f41158e4522810146726842b228d012621884291c8208ac6fd4045889e020c6e484310852371a017c2cd0339006e00d908c805b41e42179082805700ac024802d13d6024431092ab00aa00b402880910c4200ac02489eb03a601e4022803b005e01ac0f981c70082064404184ed09d60dfc187806708d2122c33a808100da4abc07180bb04d10156016802b009227ac0e980910c42125c02a846909ba020c033808100da0094ac34055809200b424b805100824dbc02a80250201019e024802b005a27ac03581f3008a00ec0338079038e0c3c03794d48123109c0164079808a00bc015802d009227ac0e9806b03e6071c04880788103011401d802f005600b402489eb00d607cc0e3838506de0b9415b83270c0e0f4c372860b2c06192a036c045007600bc015802d009227ac03581f3038e0e141b7829f05ca0adc19183e50c0e0f4c33a86e5031607f202ac02b009200b44f581d3005e010497780af01423ef42d281912956250c01e40458056012401689eb013500be024802b005a27ac0e98723005e18742409306805f00ac024802d13d6091c124823d00d607cc0e3803b093200bc1c2826b053e0b941f28607031a19dc04b80550c52511c425882d1136233410c8745063210548c79597056e0c9c305869929a900be015802d009227ac03581f3049208f401d80c7093100b6015802d04860114017406181aa0392022c02b005a08f438e80e901ca0924064402f805600b402481d30e4648bc024802b005a08f401d80e5087201b4a21834704520e0a016c02b005e011411d802c808b00ac11b802e805b012401681d3005e0114028922f0056014411c809f00c202040a281f109490206028802b0092074c11c841d007601840ca85c3004a29ec2e28081001201d404184dd08a2108c29c858f028e1f942ed4081809203d2030c1a700c201e61a6821680c31694012800900ea172a028c00100550116024802d005601ac0e38385068a0dbc14f82e504d2183c1e9944710a6234402286e30c9501161a28049070a00d4307836f005600b40e9806b038e42cc172802f008a0e5c1ee82b70e9e46b402894bb007619d437289030b9a4aba028c47f00790116015823905da0c34188809f032a00fc070815302b602bcbcd848102ce05e401d80810dca009442f849a805b00bc04f8195009200ac03581c703f600b41c2834506de097414f80350c1e08ec13490b305820b0c1548327056e0c8c01f8613271632f40a988f5080d00b6015802f009208ec0f2823b005a031c141402d80d6071c0fd823b01be018401d809f008a5174425883f2bee031c182829304ce00b416182a9007e0a2414a80af02b632f423b92ca808b031c151402d805a0e3415182670656183ca2e82c1292500be024802b005e0344069804506de0dd4058860f005a01ac35681c703f611a4240835906a20dcc028842b00f20fca058c04901a2026e069812a808b0344069802f009201140958049070a00d4307830d0622034c015806b0d5a071c0fd848704ba0a7c901867d13b20c9c16090b3033e) (q (ReplayFast.packedGroup 6 0x488410389c90032250c0a2850900fe0abc0bf40678902005c16a803b007a02b40008047035e5d5c07a81a129ca07f42ff81c703de1a5cba78009009607c4085403d802e058a00dc01702c6009408780ad0156000424080472e9601644d5801709021384004809b041607f200bc0ad000212040a3801b002e521c01e85b509c2043c26980250c1a5d2c0fa8067023601a41d087a7075e58b4af340698012007c01285b50aae01a2033c05908fe000429780670c6e51d419f826480d309d4ba5811b03ca115c0458d6104a61a5c0aa8d52807b051c01e806708ee11fc96f801b0ea2005a033c52f03d900f604b801b015a000424080470f4e00f40fb840102161c7ca3a81f0807b1e9c2c08587012e006c00b9487028e02b405580010902011c23f8a29067e00f408581670012129413a810720ee426412a824f0c6e1a5c0a680d702a900f60008481015602b400d80170f4e28a4023804f03420cfc3d38a29290e07d4177803d04ca1c7c049404f865e0164029974a807b025c00484a502fe09d4083849d20ee42640a6869702a9005e00d8147015a0004240804708ee11fc0d783b5091e579c965833d0f4e00f4033802100de02dc02781f1002e028446240678002051c27084d3004a5d2c02e805904ca18dc2ab81e48037051c240847d000200ac00d843b076a123c03680812bce1e9c3d4803d00ee10bc0e88067004a007c023895700d1019e010807900dd00f6000810b021e01ba00dc0ad0002120402386b92eae006c0008481008e11fc0a3803d274600ac05681a10ebe0b442f081b7037245940b0840900cd006e240847d00021384087801b0011019e03384a50f1d006e13a801b00271a5c0fe4001800201ac004808d0322158c0f98fe7040211f423f8481041a028c08a8147002600f49d181890b2a12943d395e6831300ac23481fd0d2e457c22a914906363f9208ac02b013603561ae81fc814706240d94013803e07f4046847f028e00f49d185b50ac6579c3d587a70f320094269810f00020834240847d1fce00ac03582010322002434b80a3002608640e5408d89020454000820d07fe002404684a5022e026c10581fd07561242046c115015a000410683ff0b2a11fc22f810f09a61714b2c8025038a051c04695e7049218dc1d481e501a9071600080090136082c0fe81410312579c0d985f3050d023608a808d2cb2000410683ff09a6002400f81fd03d207ec0e24115822a08363f38cc3012d082e34b82be822b08341058239047a00042d581152cb201f42c3858f2ad90456106820b047206540008009094a29ec16a811503f90836240820b032a01ac10e847d041a26743bf82fc841b082c000823d047216541068195094a00942e2821714521e642c380ad14f6134c087821b046e00240f280d70056072c0fe821983d207ec1c383d5095e129a10bc1470792579a106c147043605e4b21852f2bcd082e000800910d207f40fd828a83fb02c401281d683f70d9408a41f7812e129420041f182c25d2a0f7c03b056a089413f41ed8a6a579a0a6c39f029a59ac4d441eb8e8646c40114071824a01c20f3c5250b7214cc252803902e10796462974a8263238409841cf974606663a0800882ab05543e7819882e7296c0bd84fc828b16340a1817281070514041400f839e003c38486f706d1075e1ed81d682cb059400441db800200220ecc00126f1075e27f817508c5057e0af809a83ab186c35441cf801e0bac3788372809f1dfc02741cd899a05b206fc0df033900be01781d282633a6474a86e51d2d03be3aa89fb026203ba031c0630075053e1d0814e835714a4937852680ab496404d402f833a00bc26681ab03990126024805500a104ae01b94a92e95020e095808281bf133406f41cb83960d8c1b2853e8397145c1af8bd4838b0f5435b853e820f041c39d8008838314ac29d8170836b1304265854c835b501425241ab86d60c741f3809a834f168c252415982b200220a9c72509c2008a099c5a50bda1722091c5e30e7a0022065c153001101c609980708137026c0c0809b0196139ca7d85f48197032cb7181aa8197048c0d380090966124c0d680cb198629ecb2c84db0fce0dac1b68317263624bc329891f0966026c27a92e90a3a03dc0d984c905aa0f7a0d6c183013506ae04d81830195069e0ba809a8247060404d40e188b6048a04dc0e10136009406541a589c2002204dc09b01c1063e0048153031d039e0739312813716f40c384b3038a4c4c04d84c901cf058402c81628137061c18b85bd012e061c0e289a50a3a13149f788d50ca613d4bd4875b01d612f404d886681c312fc07080e7154629d40d296590b4a12fc1b081a7153a0454a0241a7897e2a942cf8695118e2a240bd94fb149d069607084be806300c400441a3adc600220b1c2d5005504e6043813881c3061c065c4b702c603840659711164d063e0b2841702e1038625b80e102c7060454f40e1985e12dc0658b27254226941b58c2917622394075818f1859032e0bd84b680e304ac0b84009801201c41be408f824a105c0414073a5e225d2038c0cb0302002200fc071073e0f02004c0090356038412c808f012e01cc0b183930f42144c16e81a30746007c2a097ab081e13142d5855282c7058c1d181a3811e01cc07089a51071058e047809704b200240d580e102c6) (ReplayFast.packedGroup 6 0x36404380ab0b56013402985bb040e026a029c17d03061012026c007034a025c01c80030002034c1e581f5041e049449081708087013426580ab007a010c0668001001e001c1258376809b000400380ab007a010c138826d034a15ec29084b5019a0ddc667804d045a07d4730404d800e069400080ab0b56025c74d8377199a08c411181df1d2e39bc033847b011605ba021c059018a004c056974a807b001c056804302ce007602c81f0801f001c0d2800f003a09c428884b90996010c28b401d800e069400e803d0ada1442021c001000e010a01ec001000e003c265803d0087116c20b8188807b003c25c81870a2d007600080070072000c016801103fa004e00e9312801f001c01c81a5000600040fe8491002600b400793130022007602c8160801f000400381a503fa124400982ad00360d5400781de802709c42c985110036039c007c18309fd001e13a800f099a000400381bd0082034404f8003024607dc12a809b00264212007c0010006001c091800f0086007404f825503ee026c009801d0002000c0038123013e07dc007804300ce09540708253049e11e42418047020209d46b190851ac23eec83982410b2212ec825825105c6035c60183630a4d00760038357001f00040018007020209d400780d10976007420b81ca801f001c0008275000600b401b83eb0246011c04f81f704a6086c007802701c60eb2007c001000600b402f801c800f09d40018001090a00b401e805f001e000413a8003090a00b401e805d00b2001c1158147099a03cc2fc90891e8e41e473b89d11f6e0b2401a944723de5b9201ec00104ea000c242802d006e001c04f814703da009c27c803d099a5d2c1de80a700a500f624280030002003c001800109f2001c05b8681090e06dc2998417014e07a403b81ad0152025c0e74007800209d40018485005a00dc24381ed036e001c24680e5077608841e583b305ae00740968417029a1f4c8b4807b23d500760018001001f04940b84007800209d40018485005a00dc23d8487036607b40db81a903f6187409080071a36003c121814101a9000e00e806b040a058c001401d807a007400180012cee09d40008097009a422c26781de807b016c00e803d0b56018c03784cd015101be0498275000201ba031c03d003a024c02d82750002018c037c3cb1cee521c06380f080c7007400184cf099a077c08e801880b70074034803d012607b4031805a80d316d42dc804e80c70004291852d08ce06149ab81cc80b700f400e8611048e07b40a885ab000600040a2818b0286050402d92a7083e084a02dc0c500b20354015403d803a000c00080ab04fa07dc10e8062803b000c00085ab03b60074034803909121174bab80c0803b076c0d28097000200740378081000a100200ec1db034a025c000803902a602ac0aa948701d20564a054003807a000c02d80690f0a007202dc1a52eae008a01ec1db0007000c26684bb000209d401e8093013e0244050803b0056018c12f8697290e04bc12a862f04a61a1c159878d01c22f5402d82c3026d028600080a104aa057e07081ca814300040f081ca812300f426684bb000201ac11e820503c2072c015403d807a09f40358201040a018201ec4cd0976133c00084870d96078401e806b040a02a40158c9f06c6148201ec61103da06dc050817f08f6121c24284cd0002019c056815f037e024496f8121046a521c296816c8007000413a80031ab6356401e83cb01a2064430b81b3036e090a01ec03d0127184410f403d8002000cbab81bc800700040358201000600f410680b480070004035820500060804049823b02fe031c0cd403d80d6080400084350c221b2c12381a7007a23220a6c6e31455026e0a6809a801307ac004415382a60022128c6e30c6d093637189cc81df03bc04d40078dc6001a124c6e309d1058e18c816280fb1b8c03e41ad8dc606b20d3c6e3034d053e0a7809a83ab1b8c0ea40e78632039a05dc0bb001102e618c80b883bf0c640ef42478dc61702067c6e3019d007e00f809a848709bc04d4241a596026a060c319018100e601c80088047008c004423f86320be211ac2d90135016e02d809a803b007400441c38386026a115c6e305e908a6184809a843f1b8c16f42078632081a10ec31905a9049e093809a8437118404d4117822e026a10cc57d0011085e21e80088417257404d41fb8dc61a420d4c6e3035106fe0df809a83ef0c6410f4005863200120f9d79501350546371815083db1b8c49c41e98812026a0f1d799013507168f1809a83730f8404d41b78dc657720d9c6e3243d06be37185be8343268c0044189aa8e00220bfc6e32405059e9bb800882ab0c6423a41478dc64de20a2c6e32f61046e4ea809a822b1b8c95e410f92d6026a085c3190b35041e37186ac816f0c644764029863200a2050c9410135025614d809a8127087404d408d8d460022045c71500110206366800880f31b4c00440778dc61b82037c73f001101b6352800880d31c940044067828e026a027c6e3094900f61d0809a80430e6404d401b873e026a00bc20903c5000601e801b012e005c05680ab0002120402380210282025419295e9076217ac200920f094a013c0854021802e0b5401e801b015a02ac0008481008e11dc23f847d00ce087c00290db2a6617bc1da848f0042)))) (q (q (ReplayFast.packedGroup 6 0x68c00d8ac300262b643cd84fd004e2a4c9f4892f123e4eb2013c00502825b2c1d28004803727bc00240198abe4c4c4f68866800b096400d8005030e0062011c2c50651006600d800500321d5ca81817b03462d5c3ad8b608033006c00281a30032008c5b0836103b602ec1e88af08047006c0bd8004803300c40d1800502f600045b08b4916c6139458d40058002068c00980230af215342bb849f0b6600c428883890b3e1e6c00c85d3013a4c6c3b5892f126224cc49a8653123e22e4013851909de00b412c88ad0eb60774014869b1dfa11b41f8846b000a232c290813d027602ccabe92b30a2a140c08482b109e100b600081a3002600c41c48511263624bc48f80270a32194c2a6859f07da0964014c75b03ba141415e82b11491009e00081a30ade055a00cc0010346008c2af856f0222006476d95030b5203ec3b191cb01fa096449682190816015c04382e101f1006600081a3004600c41c485110f3615342cf849f0a3213bc013813f021600a400c85210166543c19c883302d100a6000802703461464288854d036a0fbc00981bb2aa1009e00081a30a3214442a682590eb6019c08880210d3e0d943be81b903c64f1401d963301dd00662af81650031008e000817d0ac2118c018842d004e008c46a402780021584262857500264fbc0ab84948047247c009879b0d3e092cb0b401d800216642cb850e8037068c0b9818702fa101200cc111082e16dc0658005011e1dcc48b8d510885004e0d18096801f00040954009849600aa003c35f00550016092818e8007325c000c00703b600141088001036607b4035800900fe021404381ff0146084c1d680f701c658cc43d86728003001c035800903fe00140ed800300020834108800f086a08f43b380cf033e013a007c005000e0844000806b001207fc0ed8003014a083403f80850976133c0ef800f07fe053c027400f800e0014000823b02bd0026002800703b6000c000819d026a003c0098009047208f410f820d013e1964108807d0ece00cc52586ef22b5002600780050002000c0ce83ed001212140304013800a0004001819d02b604d4003806b0686020a007c001000a000c46d819c800b001c0ed806b00060004266800503fe003c11d823d03b204c2007c00700d600140ff80030002003c46d8048801f0004003806b000a07fc0ed88e1041a003c0018485090e037c02281ad048a00ba007c00700d600140ff802b0322076c26680030002003c0288485090e083402080df035a57a400c400f800e01ac00281ff03b6133400180010476238474a4005800e076c2668003000200146d582eb1b5a07247cb820d0466453c8a581a7014e02dc0f44005800e076c2668001000a03b40078435041a00dc24381ed016a06b4af48013003307f41ae81168027000400280ed000e076c266800f086a07b400c8487041a02d40d6806900d607e41f681c700060a9c15585fb006a004cb72883d121e511c1bb4019806e0072009c001054e0cb400381db036607b420182a92c66045419b8d1b0052082a007c00700d6000400280ed03f20fb40ed8645099a071c001823b047a003c15382ab06ee0f1c1b985fb006a42cc1158402801f001c0ca806b0002001407681f903b6190c26681c7041a00dc2d580a303e207f4025835d06ca019c00980352dca20f448781b11a3e3f8468e800f0325004e00381db032a028c00081fd0d2e16ac7cc8d011a063e74007c0a702d606b2002c00703b61334004800f041a0012007c007047a076c001800106f2004c1e34005800e076c2668009001e0012009c68103a9003e003823d0472076c26680030002027c24184850ece06b40bc88c8800b001c0048237047208ec0ed806b038e00047c78da51b4e3a4c89a8fdb0466511c8a0884b0d0208ac00280a72392450c85f82c905c60a42004c001086a12147c79029044e0de2003c00f000e00e400180010012004c12585f88027004400080070072000c05585ab034a004c00c806d011a055403380230332079c038801a8047004c00380ab00320554033808d00da004400485ab034a025c04580791ada006e23d810e8033004c00080070072000c004802d001e11a4091824f003207441df825906ca0acc59282b4802700040038039000600240168013068200660018001024a05c429c87508027001c01c80030002002401694f3000e02340368011001216ac0078039034a000c000846900460eec1d983cb011611ec009835d00ce01c40874013870200641598371038e0852004c007034a0004138800903220654023856f00460f2c04584cb097207842c14009801e001c01c80030002002412581d2801309c41368007034a010c004857b010e13f40098175093d004e0098043000e000401c800303824682009c04304e2001c0d2826d001215ec03f80ab010a021c01e80c5003653ecaf480b904b1002605680430012003c01e80010156016406280130112006c1ae87af09f205042d585bb040e009c06c93df0795009e13680070072000c0008469024603d401d825b044a07bc032838280371ebc27c85bb0b56001c01c8001003628f40bb8095004e090410b81a0804f000c000858b08f6070c12a8122801309b400080070156069400180ad004e0024026809b05f50136007835d0031009e0218271015601fc4a1802709f2) (q (ReplayFast.packedGroup 5 0x2a014c003003607cc032804922a5009e0c18510802f013c001401582ea118c01e840c801f00f4254400d819204ca005c0b90951000e006800f001a002c0c38002801700340128181001500360038029005a53ec00a85a5002e00a4016940509b603ac0138a7b06d600d40098025001a00ac082931b126224cc4188905005e00c40648059006500c62a58128805f0054012805e8053005401281750019005eb2c8015812e00a400a8031002e0024022802d005e01a2022c17d005100be02a89a52f5600ba00bc0310052005404b804d0eae1d6c00b878f005e03fca738045087e0f32026c029009a009c2a08549005e0174006404d806200a400a8097284a235448f804c80d3060c006404b8eb600e400e93ef29d2235201bc03703c900f6024803d06ca00ea011c04b2c65005e10480170046080a002c76f03890006000824d0009019600280010491018e00080bd0009018600080dd0009017e000809880bb00040ab405b946a001202cc9a10009015e00085d9000901460028001035d013e2398004809b56c4002404b800247b2024c001020e0012023d30f0009011600092e2808709d400240418d32001201ec697000900e634a8004806b00042b540338002159a018c0010ac900be00080be805b00042b0402b80021562014c0010a99009e0008544803b130c002401b898e001200ac4cf0009004e3f48004801f0004287400d80021402005c001158d00260278004800f000400281070531001600281830002001c0d1854d0a221a7c004800b0eae001408f801304b20d94ab2803b124e186435788b30cfe19ec4a38521001e0032004c00703460024288400b84b2000400280070346002c00a85190a9a144400992e90eb622dc4919564802b539c00082590b5213cc00381a300161534288800502ea127c2dd814100021a7c1b2870f007500360b280da8017060c002400783020016006800700364a2400880150016001400380591355001e00287f1000d0066086934100e5001e0038258801b006400e8139000209640088005000e00dc00680ae803b09640088005022604340038037065e0014086811904b200a40138013003a0dac0c380010a0213fc27d879b0d3e0d94237931a800f001c015836509fd0076008894e803300140088019004e061c0008259004e151c26581a300521f140028013003a140427f85ad11a6235472481030a3600b43ab91c30b6228f427d836b263500b600084ff0a02004c9754029805a00a401884f6805b00a40168031094100b612c8001002600144d280290062147c013856b098a5eac08d4029830e009e0d1801b004e00c456d40278002) (ReplayFast.packedGroup 4 0x1400381870ad9001e0038004801700644334005800a0124028821d00750016002800b001a59641ea803d094100360078510800b01242de800d03e6001400585e4801b000c2de801d012e01940be8183001a454c0048067024e02c4008804b08190046029839b09290036001800b0072015c03080550941002e0058015001a004402e400d802e00943e2820d001a0024009851100420274937892f123e2f9425440218006009428880392e5a3084254802302b9004e001801b041a00340be801327de15044698e490042015c2318c47081900863e2820d001a05049899625018606aa00bc025001a14640be8013092a27042a140138006165c22c8046801b005c006811b03f900360338017004a0e6c08d800d0a3205f424a400d8006019c00980170f8a0094004800d0f36167c01c811b00421ee402d891d013a550424f40218eb60a2a00bc00b002b13fc01e84a6801b04440108229184249b40dc877d0295002e00a800b003e002c00a811f002e00340618075234214ac06191a10a7a14ec2988149001a136c01f85a50b7600dc01388832302027c02497930319009e0cb81950826018c70b803b063e380200bc0150f8a53ec106811f004e005c11f84b0804f149cbd0853e80170054a7d8003004e00e43e2820d0012005408f80290306))) (q (ReplayFast.packedGroup 2 0x3c8424007800e075a001c0410005004e00d80028023001c542400583020012006c35f0009002e00381fd00120324092800b0019003e3ea800c80130014004800f10520094a8940098006003c0048049008200ea004c0050006001c012801b012e0044004835300aa07f2008c00506be08ba007d281001b) (q (ReplayFast.packedGroup 1 0x42000c00700020022001c0030092003401d40078006012401d800d001616840058025000d002e024800300760874005801f00260124021800300ca) (ReplayFast.packedGroup 0 0x40128003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36779 : (runProg 6 (evenMask 217) (s36779,get4 s36779 0) p36779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h78 h87 h90 h92 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3297 124),Z7584,(R u1 Z3 1)⟩,⟨Z1028,Z4570,Z1028,Z1028⟩,⟨Z1772,Z5681,Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z6814,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z181,Z3589,Z7672,Z181⟩,⟨(R u87 Z1234 87),(R Z4986 u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u70 Z1985 70),Z5810,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2714 113),(R Z7133 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3827,Z7769,(R Z509 u90 90)⟩,⟨Z1418,(R Z5239 u90 90),Z1418,Z1418⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨Z2855,Z7269,Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4234,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1593 u23 23),Z5376,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2320 109),(R Z6552 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3080 124),Z7459,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7603,(R u65 Z30 65)⟩,⟨(R u22 Z1096 22),Z4652,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1830 107),Z5726,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z6843 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3639,(R Z7689 u92 92),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1304 u90 90),Z5008,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2043,Z5846,Z2043,Z2043⟩,⟨Z2755,Z7190,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z576 16),Z3875,Z7786,(R u16 Z576 16)⟩,⟨Z1477,Z5257,Z1477,Z1477⟩,⟨(R u43 Z2225 43),Z6384,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2875,Z7407,Z2875,Z2875⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z4310,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u87 Z1613 87),Z5411,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z6600,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),Z7483,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3491,Z7632,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1180 87),(R Z4714 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1876,(R Z5759 u126 126),Z1876,Z1876⟩,⟨Z2628,Z6865,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z3713,Z7718,(R u87 Z345 87)⟩,⟨Z1321,Z5030,Z1321,Z1321⟩,⟨(R u8 Z2062 8),Z6007,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2810 u23 23),Z7223,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4070 u90 90),Z7819,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,Z5280,Z1509,Z1509⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2891,Z7425,Z2891,Z2891⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4464 u90 90) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u16 Z1635 16),(R (R Z5615 u90 90) u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2456,Z6733,Z2456,Z2456⟩,⟨Z3183,(R Z7522 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R Z7651 u92 92),(R u65 Z125 65)⟩,⟨(R u87 Z1196 87),Z4936,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z1930 109),Z5778,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2665 124),Z7076,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R Z7744 u92 92),(R u65 Z434 65)⟩,⟨Z1369,(R Z5056 u126 126),Z1369,Z1369⟩,⟨Z2089,Z6220,Z2089,Z2089⟩,⟨Z2834,Z7242,Z2834,Z2834⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4108,Z7850,(R (R u78 Z720 78) u80 80)⟩,⟨Z1532,(R Z5305 u126 126),Z1532,Z1532⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2975 124),Z7443,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z1002,Z4528,Z1002,Z1002⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z5648 u90 90) u126 126),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),Z6789,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z7556,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3308 124),(R Z7591 u92 92),(R u1 Z18 1)⟩,⟨(R Z1037 u92 92),Z4576,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1779,(R Z5700 u126 126),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6822,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3596,Z7676,(R Z188 u72 72)⟩,⟨Z1254,Z4991,Z1254,Z1254⟩,⟨Z1990,Z5819,Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z7141,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3831,Z7773,(R u43 Z532 43)⟩,⟨Z1425,(R Z5243 u90 90),Z1425,Z1425⟩,⟨Z2200,Z6336,Z2200,Z2200⟩,⟨Z2859,Z7283,Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4246 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z5381,Z1601,Z1601⟩,⟨(R u109 Z2324 109),(R Z6562 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3092 124),Z7465,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z7612,Z35⟩,⟨(R u22 Z1102 22),(R Z4668 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6849,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R Z7696 u92 92),(R u65 Z239 65)⟩,⟨Z1309,Z5013,Z1309,Z1309⟩,⟨Z2048,Z5856,Z2048,Z2048⟩,⟨(R (R Z2782 u86 86) u126 126),Z7194,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z589,Z3879,Z7790,Z589⟩,⟨Z1494,Z5264,Z1494,Z1494⟩,⟨(R u107 Z2229 107),(R Z6410 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,Z7412,Z2879,Z2879⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4430 u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1617,(R Z5588 u90 90),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6638,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3150 109),Z7488,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7638,(R u65 Z71 65)⟩,⟨(R u87 Z1184 87),Z4921,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1883,Z5763,Z1883,Z1883⟩,⟨(R Z2649 u60 60),Z6872,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z359 8),Z3722,Z7728,(R u8 Z359 8)⟩,⟨Z1325,Z5035,Z1325,Z1325⟩,⟨Z2066,Z6134,Z2066,Z2066⟩,⟨Z2815,(R Z7228 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z657 109),Z4078,Z7829,(R u109 Z657 109)⟩,⟨Z1515,Z5287,Z1515,Z1515⟩,⟨(R u43 Z2249 43),(R Z6456 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),Z7429,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z990,Z4474,Z990,Z990⟩,⟨(R u16 Z1642 16),(R (R Z5623 u90 90) u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2483 u80 80),Z6742,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3232,(R Z7530 u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,Z7655,(R u65 Z130 65)⟩,⟨Z1201,Z4944,Z1201,Z1201⟩,⟨Z1943,(R Z5784 u126 126),Z1943,Z1943⟩,⟨(R u124 Z2671 124),Z7089,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z455,Z3794,(R Z7748 u92 92),Z455⟩,⟨Z1383,Z5199,Z1383,Z1383⟩,⟨(R Z2099 u72 72),Z6296,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2843,(R Z7248 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z750,Z4120,Z750,Z750⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z5312 u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u45 Z2307 45),Z6488,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3011 43),(R Z7447 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1006,(R Z4546 u126 126),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5658,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6796 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3266,(R Z7568 u92 92),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R Z7595 u92 92),(R u65 Z22 65)⟩,⟨(R Z1041 u92 92),Z4588,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1784,Z5709,Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6828,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3614,Z7680,(R Z192 u72 72)⟩,⟨Z1276,Z4996,Z1276,Z1276⟩,⟨Z2017,(R Z5826 u126 126),Z2017,Z2017⟩,⟨(R u22 Z2743 22),Z7149,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u107 Z548 107),Z3843,Z7777,(R u107 Z548 107)⟩,⟨(R Z1435 u60 60),Z5248,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2204,Z6346,Z2204,Z2204⟩,⟨Z2866,Z7289,Z2866,Z2866⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4262 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5389,Z1605,Z1605⟩,⟨(R u109 Z2328 109),Z6580,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7469,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7619,(R u1 Z43 1)⟩,⟨(R u22 Z1110 22),Z4676,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1856,(R Z5748 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6853,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3675,Z7701,Z300⟩,⟨Z1313,Z5017,Z1313,Z1313⟩,⟨(R u8 Z2053 8),Z5865,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2786 u86 86) u126 126),Z7200,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z3883,Z7795,(R Z613 u80 80)⟩,⟨Z1499,Z5269,Z1499,Z1499⟩,⟨(R u107 Z2234 107),Z6422,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2883,Z7417,Z2883,Z2883⟩⟩,⟨⟨(R Z959 u23 23),(R Z4442 u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1626,(R Z5603 u90 90),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6660,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3169,Z7501,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7642,(R u1 Z91 1)⟩,⟨(R u87 Z1188 87),Z4927,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1887,Z5768,Z1887,Z1887⟩,⟨(R Z2653 u60 60),Z6880,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z363 8),Z3756,(R Z7734 u92 92),(R u8 Z363 8)⟩,⟨Z1330,Z5042,Z1330,Z1330⟩,⟨Z2076,Z6160,Z2076,Z2076⟩,⟨Z2819,Z7233,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z664 109),Z4088,Z7837,(R u109 Z664 109)⟩,⟨Z1519,Z5293,Z1519,Z1519⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6460,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2934 113),Z7433,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z994,Z4496,Z994,Z994⟩,⟨Z1653,(R Z5631 u90 90),Z1653,Z1653⟩,⟨(R u49 Z2490 49),Z6760,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7534,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3566,Z7659,(R u8 Z154 8)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z4951,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R Z1966 u6 6),Z5791,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2677,Z7102,Z2677,Z2677⟩⟩,⟨⟨(R Z484 u14 14),Z3800,(R Z7757 u92 92),(R Z484 u14 14)⟩,⟨(R Z1408 u92 92),Z5203,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6304,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z7255 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z775 u80 80),Z4208,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,(R Z5347 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R Z6496 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7451 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1015,Z4554,Z1015,Z1015⟩,⟨Z1749,Z5664,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6802,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3273,Z7572,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,Z7599,(R u65 Z26 65)⟩,⟨(R Z1068 u23 23),Z4626,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1818 107),Z5713,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6838,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3632,Z7684,(R u1 Z213 1)⟩,⟨Z1293,Z5001,Z1293,Z1293⟩,⟨Z2025,Z5831,Z2025,Z2025⟩,⟨(R u22 Z2750 22),Z7160,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 Z557 107),Z3866,Z7782,(R u107 Z557 107)⟩,⟨Z1466,Z5252,Z1466,Z1466⟩,⟨(R u43 Z2214 43),(R Z6364 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R Z7401 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z883,Z4294,Z883,Z883⟩,⟨(R u87 Z1609 87),Z5398,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2332 45),Z6588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z7475,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7625,(R u65 Z63 65)⟩,⟨(R u87 Z1176 87),(R Z4702 u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1867,Z5754,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3684,Z7708,Z341⟩,⟨Z1317,Z5024,Z1317,Z1317⟩,⟨(R u8 Z2058 8),Z5994,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2801,(R Z7217 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4054,Z7800,(R (R Z617 u80 80) u92 92)⟩,⟨Z1504,Z5273,Z1504,Z1504⟩,⟨(R u107 Z2238 107),Z6434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2887,Z7421,Z2887,Z2887⟩⟩,⟨⟨(R u87 Z968 87),(R Z4452 u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u16 Z1631 16),(R Z5610 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6694,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3179,Z7507,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R Z7647 u92 92),(R u65 Z115 65)⟩,⟨(R u87 Z1192 87),Z4931,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z1892 45),Z5773,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,Z7070,Z2661,Z2661⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3762,(R Z7738 u92 92),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1362,(R Z5049 u126 126),Z1362,Z1362⟩,⟨Z2081,Z6188,Z2081,Z2081⟩,⟨(R u87 Z2823 87),Z7237,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4104,Z7843,(R u78 (R u70 Z714 70) 78)⟩,⟨(R u22 Z1524 22),Z5299,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2275 107),Z6470,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2956,Z7438,Z2956,Z2956⟩⟩,⟨⟨Z998,(R Z4508 u126 126),Z998,Z998⟩,⟨(R (R Z1672 u80 80) u92 92),(R (R Z5641 u90 90) u126 126),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u49 Z2499 49),Z6784,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3248,Z7542,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z165,Z3579,Z7667,Z165⟩,⟨Z1219,(R Z4982 u90 90),Z1219,Z1219⟩,⟨(R u70 Z1976 70),(R Z5800 u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2694 49),Z7114,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3821,(R Z7763 u92 92),(R u78 Z496 78)⟩,⟨Z1412,(R Z5235 u90 90),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2851,Z7260,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z784 16),Z4215,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1584,Z5363,Z1584,Z1584⟩,⟨(R u109 Z2316 109),Z6530,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),Z7455,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1021,Z4564,Z1021,Z1021⟩,⟨Z1768,Z5668,Z1768,Z1768⟩,⟨(R u113 Z2520 113),Z6809,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3280,Z7576,Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3299,Z7586,(R u1 Z5 1)⟩,⟨Z1031,Z4571,Z1031,Z1031⟩,⟨Z1774,(R Z5691 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6817,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z3591,Z7673,Z182⟩,⟨(R u87 Z1236 87),(R Z4987 u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u70 Z1987 70),(R Z5812 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2718 113),Z7138,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z3828,Z7770,Z512⟩,⟨Z1419,(R Z5240 u90 90),Z1419,Z1419⟩,⟨Z2178,Z6328,Z2178,Z2178⟩,⟨Z2856,Z7277,Z2856,Z2856⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4236,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1597 u23 23),Z5377,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2321 109),(R Z6553 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3083 124),Z7460,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z7604,(R u65 Z31 65)⟩,⟨(R u22 Z1097 22),Z4654,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1833,Z5728,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6844 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R Z7691 u92 92),(R u65 Z232 65)⟩,⟨(R Z1305 u90 90),(R Z5010 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2044,(R Z5852 u126 126),Z2044,Z2044⟩,⟨Z2763,Z7191,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z577 16),Z3876,Z7787,(R u16 Z577 16)⟩,⟨Z1481,Z5258,Z1481,Z1481⟩,⟨(R u107 Z2226 107),Z6402,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,Z7408,Z2876,Z2876⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4422 u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1614,(R Z5413 u126 126),Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z6614,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),Z7484,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3493,(R Z7633 u92 92),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1181 87),(R Z4716 u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1878,Z5760,Z1878,Z1878⟩,⟨Z2634,Z6869,Z2634,Z2634⟩⟩,⟨⟨(R u87 Z346 87),Z3716,Z7723,(R u87 Z346 87)⟩,⟨Z1322,Z5031,Z1322,Z1322⟩,⟨Z2063,Z6008,Z2063,Z2063⟩,⟨(R Z2811 u23 23),Z7225,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4072 u90 90),Z7821,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,Z5281,Z1510,Z1510⟩,⟨(R u43 Z2244 43),Z6444,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2892,Z7426,Z2892,Z2892⟩⟩,⟨⟨Z982,(R Z4466 u90 90),Z982,Z982⟩,⟨(R u16 Z1637 16),(R Z5616 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2475,Z6735,Z2475,Z2475⟩,⟨Z3184,(R Z7525 u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7652,(R u65 Z126 65)⟩,⟨(R u87 Z1197 87),(R Z4939 u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z1931 109),Z5779,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,Z7078,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7745 u92 92),(R u65 Z440 65)⟩,⟨Z1371,(R Z5195 u90 90),Z1371,Z1371⟩,⟨Z2092,Z6228,Z2092,Z2092⟩,⟨Z2840,Z7244,Z2840,Z2840⟩⟩,⟨⟨Z724,(R Z4114 u126 126),Z7851,Z724⟩,⟨(R u22 Z1534 22),Z5306,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2300 45),Z6480,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2986 124),(R Z7444 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z1003,Z4534,Z1003,Z1003⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z5649 u90 90),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2509 113),Z6790,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3262,Z7557,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3309 124),(R Z7592 u92 92),(R u65 Z19 65)⟩,⟨Z1038,(R Z4582 u126 126),Z1038,Z1038⟩,⟨Z1780,Z5701,Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z6823,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3609,Z7677,(R Z189 u72 72)⟩,⟨Z1255,Z4992,Z1255,Z1255⟩,⟨Z1996,(R Z5821 u126 126),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7142,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3835,Z7774,(R u107 Z542 107)⟩,⟨Z1427,(R (R Z5245 u90 90) u126 126),Z1427,Z1427⟩,⟨Z2201,Z6338,Z2201,Z2201⟩,⟨Z2860,Z7284,Z2860,Z2860⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4248 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,Z5382,Z1602,Z1602⟩,⟨(R u109 Z2325 109),(R Z6564 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3095 124),Z7466,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,Z7613,(R u1 Z37 1)⟩,⟨(R u22 Z1104 22),Z4670,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1850,Z5743,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6850,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3658,Z7697,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1310,Z5014,Z1310,Z1310⟩,⟨Z2049,(R Z5858 u126 126),Z2049,Z2049⟩,⟨(R Z2783 u86 86),Z7195,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z593,Z3880,Z7791,Z593⟩,⟨Z1495,(R Z5266 u126 126),Z1495,Z1495⟩,⟨(R u107 Z2230 107),Z6414,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2880,(R Z7413 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z936,(R Z4432 u90 90),Z936,Z936⟩,⟨(R u87 Z1618 87),(R Z5593 u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6654,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3151 109),Z7489,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7639,Z88⟩,⟨(R u87 Z1185 87),(R Z4924 u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1884,Z5764,Z1884,Z1884⟩,⟨(R Z2650 u60 60),Z6873,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3735,Z7729,(R u8 Z360 8)⟩,⟨Z1326,Z5038,Z1326,Z1326⟩,⟨(R u8 Z2067 8),Z6136,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2816,Z7229,Z2816,Z2816⟩⟩,⟨⟨(R u109 Z659 109),Z4080,Z7833,(R u109 Z659 109)⟩,⟨Z1516,Z5288,Z1516,Z1516⟩,⟨(R u43 Z2251 43),Z6457,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2916,Z7430,Z2916,Z2916⟩⟩,⟨⟨Z991,Z4476,Z991,Z991⟩,⟨(R u16 Z1644 16),(R Z5626 u90 90),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2484 u80 80),Z6751,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3234,Z7531,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z139,Z3557,Z7656,Z139⟩,⟨(R u22 Z1212 22),Z4947,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1949,Z5785,Z1949,Z1949⟩,⟨(R u124 Z2672 124),(R Z7097 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z459,Z3795,(R Z7754 u92 92),Z459⟩,⟨Z1386,Z5200,Z1386,Z1386⟩,⟨(R Z2100 u72 72),Z6298,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,(R Z7249 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R Z772 u80 80),(R Z4202 u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1572,(R Z5340 u90 90),Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z6490,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3018 43),(R Z7448 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1007,(R Z4548 u126 126),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5661 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6797,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3267,Z7569,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R Z7596 u92 92),(R u65 Z23 65)⟩,⟨Z1042,Z4592,Z1042,Z1042⟩,⟨(R u43 Z1789 43),Z5710,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6830,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3615,Z7681,(R Z193 u72 72)⟩,⟨Z1278,Z4997,Z1278,Z1278⟩,⟨Z2018,Z5827,Z2018,Z2018⟩,⟨(R u22 Z2744 22),Z7152,(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨(R u107 Z551 107),Z3847,Z7778,(R u107 Z551 107)⟩,⟨(R Z1437 u60 60),Z5249,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2206,Z6348,Z2206,Z2206⟩,⟨Z2867,Z7292,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1606 87),Z5391,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2329,Z6582,Z2329,Z2329⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7470,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7621,(R u1 Z44 1)⟩,⟨(R u22 Z1113 22),(R Z4688 u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1859,Z5749,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6854,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3677,Z7703,(R u8 Z309 8)⟩,⟨Z1314,(R Z5019 u126 126),Z1314,Z1314⟩,⟨Z2055,(R Z5868 u126 126),Z2055,Z2055⟩,⟨Z2787,Z7201,Z2787,Z2787⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3884,Z7796,(R (R Z614 u80 80) u92 92)⟩,⟨Z1500,Z5270,Z1500,Z1500⟩,⟨(R u107 Z2235 107),Z6426,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2884,Z7418,Z2884,Z2884⟩⟩,⟨⟨Z960,(R Z4444 u90 90),Z960,Z960⟩,⟨(R u16 Z1628 16),(R (R Z5606 u90 90) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6674,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3171,(R Z7502 u92 92),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R Z7643 u92 92),(R u1 Z92 1)⟩,⟨(R u87 Z1189 87),Z4928,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1888,Z5769,Z1888,Z1888⟩,⟨(R Z2654 u60 60),Z6883,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3758,(R Z7735 u92 92),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1333,Z5043,Z1333,Z1333⟩,⟨Z2077,Z6176,Z2077,Z2077⟩,⟨(R u87 Z2820 87),Z7234,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4096,Z7839,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1520,(R Z5296 u126 126),Z1520,Z1520⟩,⟨(R u107 Z2272 107),Z6462,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2937 113),(R Z7434 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z995,Z4498,Z995,Z995⟩,⟨Z1655,(R Z5633 u90 90),Z1655,Z1655⟩,⟨(R u49 Z2491 49),Z6780,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3239,Z7535,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3569,Z7663,(R u8 Z158 8)⟩,⟨(R u22 Z1216 22),(R Z4979 u90 90),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z1967 u6 6),Z5792,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2681,Z7103,Z2681,Z2681⟩⟩,⟨⟨(R Z485 u14 14),Z3811,(R Z7758 u92 92),(R Z485 u14 14)⟩,⟨(R Z1409 u92 92),Z5204,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6306,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2848,(R Z7256 u92 92),Z2848,Z2848⟩⟩,⟨⟨Z776,Z4210,Z776,Z776⟩,⟨Z1578,Z5353,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6504,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7452 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z1016,Z4558,Z1016,Z1016⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6805,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3274,Z7573,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,Z7600,(R u65 Z27 65)⟩,⟨(R u87 Z1082 87),Z4628,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1819 107),(R Z5715 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6839 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3633,Z7686,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1299,Z5002,Z1299,Z1299⟩,⟨Z2028,(R Z5837 u126 126),Z2028,Z2028⟩,⟨Z2751,Z7162,Z2751,Z2751⟩⟩,⟨⟨(R u107 Z558 107),Z3868,Z7783,(R u107 Z558 107)⟩,⟨Z1467,Z5253,Z1467,Z1467⟩,⟨(R u43 Z2216 43),Z6368,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,Z7402,Z2872,Z2872⟩⟩,⟨⟨(R u22 Z894 22),Z4296,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1610,Z5399,Z1610,Z1610⟩,⟨(R u45 Z2334 45),Z6597,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3108 45),Z7477,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7627,(R u65 Z64 65)⟩,⟨(R u87 Z1177 87),(R Z4704 u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1870,Z5755,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3708,Z7709,(R u87 Z342 87)⟩,⟨Z1318,Z5025,Z1318,Z1318⟩,⟨(R u8 Z2059 8),Z5996,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2804,Z7220,Z2804,Z2804⟩⟩,⟨⟨(R u45 Z631 45),Z4056,Z7803,(R u45 Z631 45)⟩,⟨Z1505,(R Z5275 u126 126),Z1505,Z1505⟩,⟨(R u107 Z2239 107),Z6436,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2888,Z7422,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z969 87),(R Z4454 u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1632,(R Z5611 u90 90),Z1632,Z1632⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6696,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3180,Z7508,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z7648 u92 92),(R u65 Z116 65)⟩,⟨(R u87 Z1193 87),Z4932,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1918 109),Z5774,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2662 124),(R Z7072 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3763,(R Z7739 u92 92),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1365,Z5050,Z1365,Z1365⟩,⟨Z2083,(R Z6196 u92 92),Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R Z7238 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4105,Z7845,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1526,(R Z5301 u126 126),Z1526,Z1526⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6472,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2965,Z7440,Z2965,Z2965⟩⟩,⟨⟨Z999,Z4510,Z999,Z999⟩,⟨(R Z1673 u92 92),(R Z5643 u90 90),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2505 49),Z6785,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,Z7546,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z175,Z3581,Z7668,Z175⟩,⟨(R u8 Z1220 8),(R Z4983 u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u70 Z1979 70),Z5802,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2708 113),Z7119,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3823,(R Z7764 u92 92),(R u78 Z498 78)⟩,⟨Z1414,(R Z5236 u90 90),Z1414,Z1414⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨Z2852,Z7261,Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4216,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1585,Z5373,Z1585,Z1585⟩,⟨(R u109 Z2317 109),Z6532,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),Z7456,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1022,Z4566,Z1022,Z1022⟩,⟨Z1769,(R Z5670 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6811,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3284,Z7577,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3300,(R Z7588 u92 92),(R u1 Z8 1)⟩,⟨Z1034,Z4572,Z1034,Z1034⟩,⟨Z1775,(R Z5696 u126 126),Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R Z6819 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3593,Z7674,Z183⟩,⟨Z1245,(R (R Z4989 u90 90) u126 126),Z1245,Z1245⟩,⟨(R u70 Z1988 70),(R Z5816 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2719 113),Z7139,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3829,Z7771,(R u43 Z522 43)⟩,⟨Z1421,(R Z5241 u90 90),Z1421,Z1421⟩,⟨Z2180,Z6332,Z2180,Z2180⟩,⟨Z2857,Z7281,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z796 16),Z4238,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1599,Z5378,Z1599,Z1599⟩,⟨(R u109 Z2322 109),(R Z6554 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3089 124),Z7462,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7606,(R u65 Z32 65)⟩,⟨(R u22 Z1099 22),Z4656,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1837,(R Z5730 u126 126),Z1837,Z1837⟩,⟨Z2574,(R Z6847 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R Z7693 u92 92),(R u65 Z233 65)⟩,⟨Z1306,Z5011,Z1306,Z1306⟩,⟨Z2046,Z5853,Z2046,Z2046⟩,⟨Z2772,(R Z7192 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z579,Z3877,Z7788,Z579⟩,⟨Z1489,Z5261,Z1489,Z1489⟩,⟨(R u107 Z2227 107),Z6404,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2877,Z7410,Z2877,Z2877⟩⟩,⟨⟨(R Z932 u86 86),(R Z4424 u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u87 Z1615 87),Z5414,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6630,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),Z7485,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7634,(R u65 Z69 65)⟩,⟨(R u87 Z1182 87),Z4718,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1879,Z5761,Z1879,Z1879⟩,⟨Z2640,Z6870,Z2640,Z2640⟩⟩,⟨⟨(R Z348 u72 72),Z3718,Z7724,(R Z348 u72 72)⟩,⟨Z1323,Z5032,Z1323,Z1323⟩,⟨(R u8 Z2064 8),Z6112,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2812 u23 23),Z7226,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4074,Z7822,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1513,Z5284,Z1513,Z1513⟩,⟨(R u43 Z2246 43),Z6446,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2893,Z7427,Z2893,Z2893⟩⟩,⟨⟨Z986,(R Z4468 u90 90),Z986,Z986⟩,⟨(R u16 Z1639 16),(R Z5618 u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2478,Z6739,Z2478,Z2478⟩,⟨Z3211,(R Z7526 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,Z7653,(R u65 Z127 65)⟩,⟨(R u87 Z1199 87),Z4940,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1936 109),(R Z5781 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2668 124),Z7081,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7746 u92 92),(R u65 Z446 65)⟩,⟨Z1377,Z5196,Z1377,Z1377⟩,⟨(R Z2097 u72 72),Z6230,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,Z7246,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z727 16),(R Z4116 u126 126),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u22 Z1537 22),(R Z5308 u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2301 45),Z6482,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7445 u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1004,Z4536,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5652 u90 90) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6792,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z7563,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3310,(R Z7593 u92 92),(R u65 Z20 65)⟩,⟨(R Z1039 u92 92),(R Z4584 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1781,(R Z5707 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6824,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3610,Z7678,(R Z190 u72 72)⟩,⟨Z1267,Z4994,Z1267,Z1267⟩,⟨Z2002,Z5823,Z2002,Z2002⟩,⟨Z2731,Z7143,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z545 107),Z3837,Z7775,(R u107 Z545 107)⟩,⟨Z1430,(R Z5246 u90 90),Z1430,Z1430⟩,⟨Z2202,Z6342,Z2202,Z2202⟩,⟨Z2864,Z7287,Z2864,Z2864⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4250,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1603 87),Z5385,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2326 109),(R Z6568 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3099 124),Z7467,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z7617,(R u1 Z38 1)⟩,⟨(R u22 Z1106 22),Z4672,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1851,(R Z5745 u126 126),Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6851,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3671,Z7699,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1311,Z5015,Z1311,Z1311⟩,⟨Z2050,(R Z5862 u126 126),Z2050,Z2050⟩,⟨(R (R Z2784 u86 86) u126 126),Z7196,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z606,Z3881,Z7792,Z606⟩,⟨Z1496,Z5267,Z1496,Z1496⟩,⟨(R u107 Z2232 107),Z6416,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2881,Z7414,Z2881,Z2881⟩⟩,⟨⟨(R Z957 u23 23),(R Z4434 u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1621,(R (R Z5596 u90 90) u126 126),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6656,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u126 126),Z7492,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,Z7640,(R u1 Z89 1)⟩,⟨(R u87 Z1186 87),Z4925,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1885,(R Z5766 u126 126),Z1885,Z1885⟩,⟨Z2651,Z6874,Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3738,Z7732,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1327,(R Z5040 u126 126),Z1327,Z1327⟩,⟨(R u8 Z2068 8),Z6146,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2817 87),Z7231,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4082,Z7834,(R u109 Z660 109)⟩,⟨Z1517,(R Z5290 u126 126),Z1517,Z1517⟩,⟨(R u107 Z2269 107),Z6458,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2924 113),Z7431,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z992,Z4488,Z992,Z992⟩,⟨(R u16 Z1645 16),(R Z5627 u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R Z2485 u80 80),Z6755,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3235,Z7532,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3559,Z7657,Z141⟩,⟨(R u22 (R u8 Z1213 8) 22),Z4948,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z1955,(R Z5788 u126 126),Z1955,Z1955⟩,⟨Z2673,Z7098,Z2673,Z2673⟩⟩,⟨⟨Z475,Z3797,(R Z7755 u92 92),Z475⟩,⟨Z1401,Z5201,Z1401,Z1401⟩,⟨(R Z2101 u72 72),Z6300,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2845,(R Z7251 u92 92),Z2845,Z2845⟩⟩,⟨⟨(R Z773 u80 80),(R Z4204 u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1573,(R Z5342 u90 90),Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z6492,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7449 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1008,Z4550,Z1008,Z1008⟩,⟨Z1731,Z5662,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3268,Z7570,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,Z7597,(R u65 Z24 65)⟩,⟨(R u22 Z1050 22),Z4604,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R u43 Z1802 43),Z5711,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3619,Z7682,Z194⟩,⟨Z1279,Z4998,Z1279,Z1279⟩,⟨Z2020,Z5828,Z2020,Z2020⟩,⟨Z2748,Z7158,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z554 107),Z3854,Z7779,(R u107 Z554 107)⟩,⟨(R Z1438 u60 60),Z5250,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u43 Z2212 43),Z6350,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2868,Z7398,Z2868,Z2868⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1607 87),Z5392,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2330 45),Z6584,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7472,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7622,(R u1 Z45 1)⟩,⟨(R u22 (R Z1121 u6 6) 22),Z4694,(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z1862,(R Z5752 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z6855,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3680,Z7704,(R Z326 u23 23)⟩,⟨Z1315,Z5020,Z1315,Z1315⟩,⟨(R u8 Z2056 8),(R Z5871 u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2789,Z7215,Z2789,Z2789⟩⟩,⟨⟨(R Z615 u92 92),Z3885,Z7797,(R Z615 u92 92)⟩,⟨Z1501,Z5271,Z1501,Z1501⟩,⟨(R u107 Z2236 107),Z6428,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2885,Z7419,Z2885,Z2885⟩⟩,⟨⟨(R Z962 u23 23),(R Z4446 u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1629,(R Z5608 u90 90),Z1629,Z1629⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6678,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3173,Z7503,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3508,(R Z7644 u92 92),(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),Z4929,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1889,Z5770,Z1889,Z1889⟩,⟨(R u124 Z2659 124),Z7044,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3759,(R Z7736 u92 92),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1360,Z5046,Z1360,Z1360⟩,⟨Z2078,Z6182,Z2078,Z2078⟩,⟨Z2821,Z7235,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z703 78),Z4100,Z7841,(R u78 Z703 78)⟩,⟨(R u22 Z1521 22),Z5297,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2273 107),Z6466,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,Z7435,Z2942,Z2942⟩⟩,⟨⟨Z996,Z4500,Z996,Z996⟩,⟨Z1660,(R (R Z5636 u90 90) u126 126),Z1660,Z1660⟩,⟨(R u49 Z2495 49),Z6781,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3241,Z7536,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3574,Z7665,(R u8 Z159 8)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z4980 u90 90),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z1969 u6 6),Z5797,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2682 49),Z7109,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3818,(R Z7759 u92 92),(R u78 Z486 78)⟩,⟨(R Z1410 u92 92),(R Z5206 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6308,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2849,Z7257,Z2849,Z2849⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4212,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1579,Z5356,Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z6526,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),Z7453,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1018,Z4560,Z1018,Z1018⟩,⟨Z1755,Z5666,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6806,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3278,Z7574,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,Z7601,(R u65 Z28 65)⟩,⟨(R u87 Z1083 87),Z4632,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1827 107),Z5716,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6840 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3635,Z7687,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1301 u90 90),Z5004,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2032,Z5843,Z2032,Z2032⟩,⟨(R u22 Z2753 22),Z7163,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z559,Z3873,Z7784,Z559⟩,⟨Z1468,Z5254,Z1468,Z1468⟩,⟨(R u43 Z2222 43),Z6378,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,Z7405,Z2873,Z2873⟩⟩,⟨⟨(R u22 Z901 22),Z4298,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1611,Z5408,Z1611,Z1611⟩,⟨(R u45 Z2335 45),Z6598,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3115 45),Z7478,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7628,(R u65 Z65 65)⟩,⟨(R u87 Z1178 87),Z4706,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1873,Z5756,Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z6862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3710,Z7711,(R u87 Z343 87)⟩,⟨Z1319,(R Z5027 u126 126),Z1319,Z1319⟩,⟨Z2060,Z6005,Z2060,Z2060⟩,⟨Z2808,Z7221,Z2808,Z2808⟩⟩,⟨⟨(R u45 Z633 45),Z4058,Z7804,(R u45 Z633 45)⟩,⟨Z1506,Z5276,Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z6438,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,Z7423,Z2889,Z2889⟩⟩,⟨⟨(R u87 Z979 87),(R Z4456 u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u16 Z1633 16),(R Z5612 u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2435,Z6698,Z2435,Z2435⟩,⟨Z3181,Z7511,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3522,(R Z7649 u92 92),(R u65 Z117 65)⟩,⟨(R u87 Z1194 87),Z4933,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z1924 109),Z5775,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2663 124),Z7073,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z406,Z3765,(R Z7740 u92 92),Z406⟩,⟨Z1366,(R Z5052 u126 126),Z1366,Z1366⟩,⟨Z2086,Z6212,Z2086,Z2086⟩,⟨(R u87 Z2831 87),Z7239,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z716 78),Z4106,Z7847,(R u78 Z716 78)⟩,⟨(R u22 Z1528 22),Z5302,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2277 107),Z6474,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2970 u60 60),Z7441,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z1000,Z4514,Z1000,Z1000⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5645 u90 90) u126 126),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2506 113),Z6787,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z7552,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z176,Z3582,Z7669,Z176⟩,⟨(R u8 Z1221 8),(R Z4984 u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u70 Z1982 70),Z5807,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2712 113),(R Z7128 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z500,Z3825,(R Z7765 u92 92),Z500⟩,⟨Z1415,(R Z5237 u90 90),Z1415,Z1415⟩,⟨Z2175,Z6316,Z2175,Z2175⟩,⟨Z2853,Z7263,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4228,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1588,Z5374,Z1588,Z1588⟩,⟨(R u109 Z2318 109),(R Z6536 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u107 Z3045 107),Z7457,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1025,Z4568,Z1025,Z1025⟩,⟨Z1770,Z5671,Z1770,Z1770⟩,⟨Z2522,Z6812,Z2522,Z2522⟩,⟨(R u124 Z3295 124),(R Z7578 u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3307 124),(R Z7590 u92 92),(R u1 Z9 1)⟩,⟨(R Z1036 u92 92),Z4574,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1778,Z5698,Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z6820,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3595,Z7675,Z187⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z4990 u90 90),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u70 Z1989 70),Z5818,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2720 113),Z7140,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3830,Z7772,(R u43 Z531 43)⟩,⟨Z1424,(R Z5242 u90 90),Z1424,Z1424⟩,⟨Z2195,Z6334,Z2195,Z2195⟩,⟨Z2858,Z7282,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4240,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u87 Z1600 87),(R Z5380 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2323 109),(R Z6556 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3090 124),Z7464,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z7608,(R u65 Z34 65)⟩,⟨(R u22 Z1100 22),Z4660,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1840,Z5737,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3653,(R Z7695 u92 92),(R u65 Z237 65)⟩,⟨Z1308,Z5012,Z1308,Z1308⟩,⟨Z2047,(R Z5855 u126 126),Z2047,Z2047⟩,⟨(R Z2781 u126 126),Z7193,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z582 16),Z3878,Z7789,(R u16 Z582 16)⟩,⟨Z1493,Z5263,Z1493,Z1493⟩,⟨(R u107 Z2228 107),Z6406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,Z7411,Z2878,Z2878⟩⟩,⟨⟨(R Z933 u90 90),(R Z4426 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1616 87),(R Z5417 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2360 109),Z6632,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3147 109),Z7487,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7635,(R u65 Z70 65)⟩,⟨(R u87 Z1183 87),(R Z4732 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1882,Z5762,Z1882,Z1882⟩,⟨Z2647,Z6871,Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3719,Z7727,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1324,(R Z5034 u126 126),Z1324,Z1324⟩,⟨(R u8 Z2065 8),Z6118,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2813 u23 23),Z7227,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4076,Z7823,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1514,Z5286,Z1514,Z1514⟩,⟨(R u43 Z2247 43),Z6450,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2898 49),Z7428,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z989,Z4470,Z989,Z989⟩,⟨(R u16 Z1641 16),(R Z5620 u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2482,Z6741,Z2482,Z2482⟩,⟨Z3220,(R Z7527 u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7654,(R u65 Z128 65)⟩,⟨(R u87 Z1200 87),Z4942,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1939,Z5782,Z1939,Z1939⟩,⟨(R u124 Z2669 124),Z7086,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R Z7747 u92 92),(R u65 Z449 65)⟩,⟨Z1378,Z5198,Z1378,Z1378⟩,⟨(R Z2098 u72 72),Z6232,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2842,Z7247,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z732 16),Z4118,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u78 Z1548 78),Z5309,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2306 45),Z6486,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R Z7446 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z1005,Z4538,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5653,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6794,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3264,Z7567,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3314 u126 126),(R Z7594 u92 92),(R u65 Z21 65)⟩,⟨(R Z1040 u92 92),Z4586,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1782,Z5708,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6825,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3613,Z7679,Z191⟩,⟨Z1275,Z4995,Z1275,Z1275⟩,⟨Z2006,Z5824,Z2006,Z2006⟩,⟨Z2734,Z7144,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z547 107),Z3842,Z7776,(R u107 Z547 107)⟩,⟨Z1434,Z5247,Z1434,Z1434⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨Z2865,Z7288,Z2865,Z2865⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4252,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5386,Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6578,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7468,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7618,(R u1 Z39 1)⟩,⟨(R u22 Z1108 22),Z4674,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6852,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3672,Z7700,(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1312,Z5016,Z1312,Z1312⟩,⟨Z2052,(R Z5864 u126 126),Z2052,Z2052⟩,⟨(R (R Z2785 u86 86) u126 126),Z7198,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3882,Z7793,(R (R Z612 u80 80) u92 92)⟩,⟨Z1497,Z5268,Z1497,Z1497⟩,⟨(R u107 Z2233 107),Z6418,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2882,Z7415,Z2882,Z2882⟩⟩,⟨⟨(R Z958 u23 23),(R Z4438 u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1625,(R Z5598 u90 90),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6658,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3160,Z7497,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,Z7641,(R u1 Z90 1)⟩,⟨(R u87 Z1187 87),Z4926,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1886,Z5767,Z1886,Z1886⟩,⟨(R Z2652 u60 60),Z6879,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3739,(R Z7733 u92 92),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1329,Z5041,Z1329,Z1329⟩,⟨(R u8 Z2069 8),Z6148,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2818,Z7232,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z663 109),Z4084,Z7836,(R u109 Z663 109)⟩,⟨Z1518,Z5291,Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z6459,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),Z7432,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z993,Z4494,Z993,Z993⟩,⟨Z1647,(R (R Z5630 u90 90) u126 126),Z1647,Z1647⟩,⟨(R Z2486 u80 80),Z6758,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3236,Z7533,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3563,Z7658,(R u8 Z148 8)⟩,⟨(R u22 Z1214 22),(R Z4950 u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1964,Z5789,Z1964,Z1964⟩,⟨(R u124 Z2674 124),Z7101,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z480 u14 14),Z3799,(R Z7756 u92 92),(R Z480 u14 14)⟩,⟨(R Z1407 u92 92),Z5202,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6302,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7253 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R Z774 u80 80),Z4206,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,(R Z5345 u90 90),Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z6494 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7450 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1009,Z4552,Z1009,Z1009⟩,⟨Z1742,Z5663,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3272,Z7571,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,Z7598,(R u65 Z25 65)⟩,⟨(R u22 Z1051 22),Z4608,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u107 Z1815 107),Z5712,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6835,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z7683,(R u1 Z206 1)⟩,⟨Z1292,(R Z5000 u126 126),Z1292,Z1292⟩,⟨Z2021,(R Z5830 u126 126),Z2021,Z2021⟩,⟨(R u22 Z2749 22),Z7159,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 Z556 107),Z3861,Z7781,(R u107 Z556 107)⟩,⟨(R Z1439 u60 60),Z5251,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2213 43),Z6356,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,Z7399,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4274,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1608,Z5393,Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z6586,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7474,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3464,Z7623,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1175 87),Z4696,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1863,Z5753,Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z6856,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3683,Z7706,(R u87 Z340 87)⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨Z2057,Z5978,Z2057,Z2057⟩,⟨Z2795,Z7216,Z2795,Z2795⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3886,Z7798,(R (R Z616 u80 80) u92 92)⟩,⟨Z1503,Z5272,Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6430,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2886,Z7420,Z2886,Z2886⟩⟩,⟨⟨(R u87 Z967 87),(R Z4450 u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1630,(R Z5609 u90 90),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6690,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3176,Z7506,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7645 u92 92),(R u1 Z104 1)⟩,⟨(R u87 Z1191 87),Z4930,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1890,(R Z5772 u126 126),Z1890,Z1890⟩,⟨Z2660,Z7069,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z372 8),Z3761,(R Z7737 u92 92),(R u8 Z372 8)⟩,⟨Z1361,Z5047,Z1361,Z1361⟩,⟨Z2080,Z6186,Z2080,Z2080⟩,⟨(R u87 Z2822 87),Z7236,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4102,Z7842,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1523,Z5298,Z1523,Z1523⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6468,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2946,Z7436,Z2946,Z2946⟩⟩,⟨⟨Z997,(R Z4506 u126 126),Z997,Z997⟩,⟨Z1666,(R Z5638 u90 90),Z1666,Z1666⟩,⟨(R u49 Z2496 49),(R Z6783 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3246,Z7538,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3575,Z7666,(R u8 Z160 8)⟩,⟨(R u8 Z1218 8),(R Z4981 u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u70 Z1973 70),Z5798,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2688 49),Z7112,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3820,(R Z7760 u92 92),(R u78 Z492 78)⟩,⟨(R Z1411 u92 92),Z5207,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,Z7259,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z783 16),Z4214,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1582,Z5358,Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z6528,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),Z7454,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1019,Z4562,Z1019,Z1019⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6808 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3279,Z7575,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,Z7602,(R u65 Z29 65)⟩,⟨(R Z1093 u86 86),Z4636,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1828 107),Z5720,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6842 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3637,(R Z7688 u92 92),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1302 u90 90),Z5007,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2038,(R Z5845 u126 126),Z2038,Z2038⟩,⟨(R u22 Z2754 22),Z7189,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z565,Z3874,Z7785,Z565⟩,⟨Z1471,(R Z5256 u126 126),Z1471,Z1471⟩,⟨(R u43 Z2223 43),Z6380,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2874,Z7406,Z2874,Z2874⟩⟩,⟨⟨Z907,(R Z4306 u126 126),Z907,Z907⟩,⟨(R u87 Z1612 87),(R Z5410 u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2337 45),Z6599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3117 45),Z7479,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3489,Z7629,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1179 87),Z4708,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1875,Z5757,Z1875,Z1875⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨Z344,Z3712,Z7712,Z344⟩,⟨Z1320,Z5028,Z1320,Z1320⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨(R Z2809 u23 23),Z7222,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z634 45),Z4060,Z7814,(R u45 Z634 45)⟩,⟨Z1507,Z5279,Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z6440,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2890,(R Z7424 u92 92),Z2890,Z2890⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4462 u90 90) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1634,(R Z5613 u90 90),Z1634,Z1634⟩,⟨(R u16 Z2455 16),Z6700,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3182,Z7516,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R Z7650 u92 92),(R u65 Z118 65)⟩,⟨(R u87 Z1195 87),(R Z4935 u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z1925 109),(R Z5777 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,Z7074,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R Z7742 u92 92),(R u1 Z414 1)⟩,⟨Z1368,Z5053,Z1368,Z1368⟩,⟨Z2087,Z6218,Z2087,Z2087⟩,⟨(R u87 Z2833 87),Z7240,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4107,Z7848,(R u78 (R u70 Z717 70) 78)⟩,⟨(R u22 Z1530 22),Z5303,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6476,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z2972 u60 60),Z7442,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z1001,Z4516,Z1001,Z1001⟩,⟨(R Z1675 u80 80),(R Z5646 u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z7553,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z177,Z3585,Z7671,Z177⟩,⟨(R u87 Z1232 87),(R Z4985 u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u70 Z1984 70),(R Z5809 u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2713 113),(R Z7131 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3826,(R Z7768 u92 92),(R u78 Z503 78)⟩,⟨Z1416,(R Z5238 u90 90),Z1416,Z1416⟩,⟨Z2176,Z6324,Z2176,Z2176⟩,⟨Z2854,Z7264,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z787 16),Z4232,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1591,Z5375,Z1591,Z1591⟩,⟨(R u109 Z2319 109),(R Z6548 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3079 124),Z7458,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1027,Z4569,Z1027,Z1027⟩,⟨Z1771,Z5675,Z1771,Z1771⟩,⟨(R u49 Z2523 49),Z6813,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3296 124),Z7579,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36779 ok36779)
