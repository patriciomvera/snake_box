import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s24388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 26941189349391) (lf 1080950780309930014) (lf 26941189349391) (lf 26941189349391)) (node (lf 1613893) (lf 1117024657439916144) (lf 1613893) (lf 1613893)) (node (lf 9150666052578913616040) (lf 6936804525309719674918) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198828687) (lf 107212987924510) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174817457) (lf 1116994970222805036) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 950363986388828202) (lf 62127843434569) (lf 62127843434569)) (node (lf 7583965233) (lf 8707718983484380266544) (lf 7583965233) (lf 7583965233))) (node (node (lf 12550627475) (lf 13087244364) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 1008901982499110958) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 7010528434717234380808) (lf 14564368537) (lf 14564368537)) (lf 8389566525)) (node (node (lf 57727649128487) (lf 1080947480969445400) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356211759) (lf 9150666030031676768320) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 6789194534027151147028) (lf 1990891) (lf 1990891)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 783718702461075496) (lf 61026049777679) (lf 61026049777679)) (node (lf 15503777927) (lf 1071979315988381704) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930605) (lf 8560226090190170095654) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 837765199141748782) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 1080980466318344236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16175079633) (lf 1044957720908464176) (lf 16175079633) (lf 16175079633)) (node (lf 1085497268139327664) (lf 8707709980683172020280) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6509813785) (lf 1117024662070427760) (lf 6509813785) (lf 6509813785)) (node (lf 12953526425) (lf 9150593966940080570422) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 7010609499510527197192) (lf 2056413) (lf 2056413)) (lf 8523620417)) (node (node (lf 92919941079177) (lf 6862945487022662680606) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691405495) (lf 1008916276150272072) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564517) (lf 8707610890496253411364) (lf 7852564517) (lf 7852564517)) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 105015105904783) (lf 9150485872852442087464) (lf 105015105904783) (lf 105015105904783)) (node (lf 7969930299079227113608) (lf 1004393987374891044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110620845065368920025317422) (lf 8781478934883053535274) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3691241495) (lf 1008913531129298998) (lf 3691241495) (lf 3691241495)) (node (lf 12684927125) (lf 8264961095818015064110) (lf 12684927125) (lf 12684927125)) (node (lf 9003002018649834406036) (lf 1071979319478042684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498644) (lf 8707908141265799938108) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88255274378863047984037892) (lf 7084306412609045069848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550600218) (lf 1008908579434659898) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 9002947931467330224136) (lf 8389369933) (lf 8389369933)) (lf 3293443)) (node (node (lf 6789194545579406164104) (lf 8855220868584682405918) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356260921) (lf 123153624596556) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257831) (lf 8707655926492527198244) (lf 15638257831) (lf 15638257831)) (lf 3277117))) (node (node (node (lf 13490266249) (lf 107212584878104) (lf 13490266249) (lf 13490266249)) (node (lf 35737416605737) (lf 1116985074887098408) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806735) (lf 1004399485067329574) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946225) (lf 6936777509209513541680) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410057) (lf 1080971125838446656) (lf 3825410057) (lf 3825410057)) (node (lf 105015777091763) (lf 7600959373956556062766) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 7674512142180183867400) (lf 2023647) (lf 2023647)) (node (lf 136905641238713) (lf 9003074071839315427408) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 100616656707719) (lf 7084387477402337886232) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548349) (lf 105561438388288) (lf 1548349) (lf 1548349)) (node (lf 123709958062288) (lf 7231970431693979353102) (lf 123709958062288) (lf 123709958062288)) (lf 3277077)) (node (node (lf 128654538793122) (lf 864777998195752990) (lf 128654538793122) (lf 128654538793122)) (node (lf 4362543153) (lf 8855446078252865290324) (lf 4362543153) (lf 4362543153)) (node (lf 136905372803303) (lf 8560226089090658467876) (lf 136905372803303) (lf 136905372803303)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 61026184060967) (lf 954855485616783400) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681079912863791333380) (lf 1004392885984198664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 8781478932684030279718) (lf 7449960491) (lf 7449960491))) (node (node (lf 1712271) (lf 1008898686447255592) (lf 1712271) (lf 1712271)) (node (lf 63225878470707) (lf 1116998268757737516) (lf 63225878470707) (lf 63225878470707)) (node (lf 62128917192781) (lf 1044951123436044330) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 8781587024572645507120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1810581) (lf 113262784905294) (lf 1810581) (lf 1810581)) (node (lf 11511308769138242404376) (lf 1116988373421981742) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16711885001) (lf 6789194527430081380360) (lf 16711885001) (lf 16711885001)) (lf 8523800687)) (node (node (lf 31339370061861) (lf 8855446045267516456984) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956079) (lf 1116998269160849472) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 8707691946493453205524) (lf 1990819) (lf 1990819)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 97318524510375) (lf 819747499480105000) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874309) (lf 1004396184921784334) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957302051044) (lf 7010555475006696325162) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1243039678052057092) (lf 107214061273134) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685041829) (lf 1080987063388209196) (lf 12685041829) (lf 12685041829)) (node (lf 1728707) (lf 1004407182454145074) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 7231979464182001549372) (lf 16846315699) (lf 16846315699))) (node (node (lf 1335331) (lf 136352529105016) (lf 1335331) (lf 1335331)) (node (lf 16711622809) (lf 1080963974449463350) (lf 16711622809) (lf 16711622809)) (node (lf 1826971) (lf 8707709954294892953608) (lf 1826971) (lf 1826971)) (lf 8389533793)) (node (node (lf 128104984289447) (lf 783713199668428830) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691372703) (lf 1117002667073142856) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241477) (lf 7010528450110397169700) (lf 15638241477) (lf 15638241477)) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458746023) (lf 8855364989270316662824) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443753096) (lf 1004399484933111844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192090799) (lf 8560136020396645777450) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282175639) (lf 878307492936286266) (lf 12282175639) (lf 12282175639)) (node (lf 846777896962130068) (lf 7084387489496965791790) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 581655) (lf 1062972120357503038) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 9003074060844199149628) (lf 16712130803) (lf 16712130803))) (node (node (lf 125355601207458) (lf 8855193843688383250456) (lf 125355601207458) (lf 125355601207458)) (node (lf 105015911276715) (lf 1116994970491748410) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 6936714440123032567822) (lf 778319) (lf 778319)) (lf 3547567)) (node (node (lf 8560118009301034107016) (lf 6863008537417445982238) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362592313) (lf 131949851967564) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 7231952429390097743908) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 43433863667727) (lf 107212585271320) (lf 43433863667727) (lf 43433863667727)) (node (lf 91882494649641645491191848) (lf 837765192095219756) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644900102929465358) (lf 1004410480183771174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211025) (lf 7231952435987167510576) (lf 7584211025) (lf 7584211025))) (node (node (lf 828746454143238280) (lf 105564056043584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841255) (lf 900815591442022446) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 6493992579054663139336) (lf 2023575) (lf 2023575)) (lf 1121531563521802424)) (node (node (lf 6715398561535624495238) (lf 7379562404179991855128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1423172670715281452) (lf 8855365002464456196160) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876647) (lf 8781505941087655018510) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 33538393350187) (lf 1008893184392658974) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115557171377) (lf 1080980467123880020) (lf 106115557171377) (lf 106115557171377)) (node (lf 136905372803301) (lf 8781713118765142343716) (lf 136905372803301) (lf 136905372803301)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 34637770743847) (lf 92367432810536) (lf 34637770743847) (lf 34637770743847)) (node (lf 125357748953282) (lf 1004399483054063624) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726059) (lf 8560136018197622521894) (lf 15906726059) (lf 15906726059))) (node (node (lf 1450121) (lf 107213659013160) (lf 1450121) (lf 1450121)) (node (lf 11289920815357025861650) (lf 1117002666804314156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573321) (lf 1071972721200316458) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856689) (lf 9003074054247129382960) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 86441664369572064459407374) (lf 1117009268907638868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416639145) (lf 8264979114614571089974) (lf 12416639145) (lf 12416639145)) (node (lf 761931) (lf 8560081958509419560968) (lf 761931) (lf 761931)) (lf 8523849841)) (node (node (lf 57728185999397) (lf 9150666008041444212760) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216705591) (lf 1080973869248512072) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 8707800032884510294036) (lf 7315726437) (lf 7315726437)) (lf 3457327))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155303) (lf 837761898123837480) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745161) (lf 1004407180038225934) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906717924) (lf 8707655929791062081578) (lf 15906717924) (lf 15906717924))) (node (node (lf 1220755) (lf 1080971124630487086) (lf 1220755) (lf 1220755)) (node (lf 16443138213) (lf 1117024657037197356) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 1062972119954849848) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 8781505966376422457404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 417827) (lf 6862900447727854010392) (lf 417827) (lf 417827)) (node (lf 9150449853405433495704) (lf 100064014860342) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2056395) (lf 7674701293364533772296) (lf 2056395) (lf 2056395)) (lf 8121098305)) (node (node (lf 101716705222821) (lf 1116979577059901470) (lf 101716705222821) (lf 101716705222821)) (node (lf 105015911243935) (lf 1080977167783411788) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906676901) (lf 8781415881189735350308) (lf 15906676901) (lf 15906676901)) (lf 3178809))) (node (node (node (lf 9740205152083657170950) (lf 878294296514854936) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8781505959783715651750) (lf 9150539916047970631720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128656686538946) (lf 1004407181514620964) (lf 128656686538946) (lf 128656686538946)) (node (lf 1080995317913796782) (lf 7674701312056231444522) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282224791) (lf 107214866972730) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675520786580) (lf 837765196524503086) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1827033) (lf 1071984269629177960) (lf 1827033) (lf 1827033)) (node (lf 1117028513516142774) (lf 8560226103384309628990) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 56628540153895) (lf 1116976278525018136) (lf 56628540153895) (lf 56628540153895)) (node (lf 102816351084699) (lf 8265042170506912530496) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 8781397854696597929998) (lf 1827023) (lf 1827023)) (lf 3260681)) (node (node (lf 58827831894059) (lf 8264979101420431556638) (lf 58827831894059) (lf 58827831894059)) (node (lf 532543) (lf 8855446074954330406990) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 7231970443788607258660) (lf 66528037642281) (lf 66528037642281)) (lf 3293511))) (node (node (node (lf 10671480967) (lf 878304192522305566) (lf 10671480967) (lf 10671480967)) (node (lf 11879702697) (lf 1080959575597105196) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 1071979318001647654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 7010609521500759752752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 1008916280780783688) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 8855364992568851546158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 6494001586253917896712) (lf 5973385241) (lf 5973385241)) (lf 8523849851)) (node (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559227) (lf 8855392024062220468288) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 6493992585651732906004) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 59927477723179) (lf 8855364983772758523934) (lf 59927477723179) (lf 59927477723179)) (node (lf 106115624304816) (lf 116556689277012) (lf 106115624304816) (lf 106115624304816)) (node (lf 136905372803241) (lf 7010528451209908797478) (lf 136905372803241) (lf 136905372803241)) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 61027123585067) (lf 783718699239850024) (lf 61027123585067) (lf 61027123585067)) (node (lf 98531217785703672605851654) (lf 1004417075240370184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 7231979452087373643814) (lf 15772246187) (lf 15772246187))) (node (node (lf 114361021612168) (lf 131948912074796) (lf 114361021612168) (lf 114361021612168)) (node (lf 12550824083) (lf 136347495530540) (lf 12550824083) (lf 12550824083)) (node (lf 16174948559) (lf 950362887279837232) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587504) (lf 8707718984583891894322) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 999903581552459918) (lf 123156242071648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 7674647250169005228040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523817057)) (node (node (lf 57727649128457) (lf 1116976278928293912) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638307647519) (lf 8855365006862502707272) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852630117) (lf 6789149506826970382372) (lf 7852630117) (lf 7852630117)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 8855301938875533361192) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035269) (lf 1071979316391034894) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574767) (lf 8781451913285289263146) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1745045) (lf 107214061666350) (lf 1745045) (lf 1745045)) (node (lf 16443220153) (lf 136347898544172) (lf 16443220153) (lf 16443220153)) (node (lf 121510330671253) (lf 1062952873400885308) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114419) (lf 8781532987974186729532) (lf 16712114419) (lf 16712114419))) (node (node (lf 1466531) (lf 9150296712871999160344) (lf 1466531) (lf 1466531)) (node (lf 33539064487979) (lf 864793391492759610) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 8707745983091911983112) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 128105521160357) (lf 6862972508620426952734) (lf 128105521160357) (lf 128105521160357)) (node (lf 864796144299262110) (lf 1117009263874179148) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7449944167) (lf 7010555471708161441828) (lf 7449944167) (lf 7449944167)) (lf 3440955))) (node (node (node (lf 13490004103) (lf 878301993096364056) (lf 13490004103) (lf 13490004103)) (node (lf 1450033) (lf 1008898683964227624) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 1062972118612672548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 8707800044979138199594) (lf 1974385) (lf 1974385))) (node (node (lf 1677910025) (lf 107215269232704) (lf 1677910025) (lf 1677910025)) (node (lf 34638441930791) (lf 8855301942174068244526) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 8121131065) (lf 9003074065242245660740) (lf 8121131065) (lf 8121131065))) (node (node (lf 88859811120682653817520134) (lf 9150368770466037219352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224227824150620029082) (lf 900825487046672448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714764496) (lf 6936768483318561112078) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244303)) (node (node (lf 90068884532266470469812234) (lf 7822284265248361283614) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362575921) (lf 1080977168723214414) (lf 4362575921) (lf 4362575921)) (node (lf 108807456308923179341512744) (lf 8781496945983028166692) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457353))) (node (node (node (lf 13892837519) (lf 1008913529518686238) (lf 13892837519) (lf 13892837519)) (node (lf 16174686383) (lf 864791188308672556) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 950360687853895722) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 8707709976285125509168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 113262784528460) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 954858786836348974) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 8707610875103090622472) (lf 5973286937) (lf 5973286937)) (lf 16846250171)) (node (node (lf 22542605918217) (lf 864774699795087384) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244535) (lf 8855446067257749012544) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876131) (lf 6789167512429386874900) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 59927477723173) (lf 9150593953745941037086) (lf 59927477723173) (lf 59927477723173)) (node (lf 565315) (lf 1117015861212676192) (lf 565315) (lf 565315)) (node (lf 9150666052579048063144) (lf 7674638259462424887334) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 61026184060971) (lf 1080950780444147742) (lf 61026184060971) (lf 61026184060971)) (node (lf 46734412161093) (lf 131949852065904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 7010591501604692099110) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354310790) (lf 107212987940894) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1080969475564880040) (lf 102263037575212) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 62128917192783) (lf 1004407181917274154) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 8707746005082144538672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269909) (lf 13087260748) (lf 1269909) (lf 1269909)) (node (lf 35737953443865) (lf 9150666020136072118318) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 7674611221371986198536) (lf 15101272265) (lf 15101272265)) (lf 8389500989)) (node (node (lf 31338833174537) (lf 83571205832728) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356211743) (lf 1080969472007602240) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 6936768486617095995412) (lf 1925315) (lf 1925315)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 61027123585039) (lf 783718702595293224) (lf 61027123585039) (lf 61027123585039)) (node (lf 1646665) (lf 1004392886386851854) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 8781713119864653971494) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 878304193596047406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090995) (lf 1117009263874179116) (lf 12685090995) (lf 12685090995)) (node (lf 1080987069898670280) (lf 1062965522348212272) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7852679219) (lf 8707746009480191049784) (lf 7852679219) (lf 7852679219))) (node (node (lf 6510092319) (lf 131954482577520) (lf 6510092319) (lf 6510092319)) (node (lf 16711688377) (lf 1008906380411404342) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 7231970428395444469768) (lf 1810587) (lf 1810587)) (lf 8389599345)) (node (node (lf 128104447402149) (lf 7084306415907579953182) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405487) (lf 9150666034429723279432) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778560549) (lf 6494019616045590200356) (lf 6778560549) (lf 6778560549)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746027) (lf 1080956277062467624) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560226109437932765320) (lf 950352990869733412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110621361578709332567638062) (lf 7010609518202224869418) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893331) (lf 107214598537270) (lf 10268893331) (lf 10268893331)) (node (lf 16443220133) (lf 9150404811357684154414) (lf 16443220133) (lf 16443220133)) (node (lf 9002984002601856041108) (lf 1099000917242314812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 8781695117560772362300) (lf 2023543) (lf 2023543))) (node (node (lf 10773348921001831055364) (lf 7379454317788934766616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105016045559987) (lf 1008908579568877626) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305045) (lf 9003074032256896827400) (lf 15101305045) (lf 15101305045)) (lf 3318163)) (node (node (lf 8560118009301034123428) (lf 9150368773764572102686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362592317) (lf 123153758814284) (lf 4362592317) (lf 4362592317)) (node (lf 16577847527) (lf 9002803831672416895012) (lf 16577847527) (lf 16577847527)) (lf 3309885))) (node (node (node (lf 900812294652502150) (lf 1008913529116033048) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695672361) (lf 1116985075021316136) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028197556239) (lf 1004403883113906214) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211049) (lf 8707664940288851722288) (lf 7584211049) (lf 7584211049))) (node (node (lf 84628054252196339615170568) (lf 1116999922857476160) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957927) (lf 8855337970971087274030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 8707529810309797806088) (lf 1826967) (lf 1826967)) (node (lf 136904835801273) (lf 8781713156148537688168) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 100617059360903) (lf 8264979098121896673304) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738222026797) (lf 105561572606016) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 8560136005003482988558) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 128655344099490) (lf 864777998329970718) (lf 128655344099490) (lf 128655344099490)) (node (lf 532537) (lf 1008922873085821012) (lf 532537) (lf 532537)) (node (lf 132506789404841) (lf 8707800041680603316260) (lf 132506789404841) (lf 132506789404841)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 34637904994319) (lf 1008898681950535720) (lf 34637904994319) (lf 34637904994319)) (node (lf 97926681115941660810297348) (lf 1004393985495842824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 7010609516003201613862) (lf 16040960235) (lf 16040960235))) (node (node (lf 11879440521) (lf 1008913530189774888) (lf 11879440521) (lf 11879440521)) (node (lf 11289668611578869858322) (lf 105561438289964) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192777) (lf 1044957720505810986) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 8707908134668730171440) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1810621) (lf 113262784921678) (lf 1810621) (lf 1810621)) (node (lf 11511308765289750265880) (lf 1116988373556199470) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564270233) (lf 6936768480020026228744) (lf 14564270233) (lf 14564270233)) (lf 8523735103)) (node (node (lf 26940786647049) (lf 9150593950447406153752) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956063) (lf 105561572999232) (lf 69823350956063) (lf 69823350956063)) (node (lf 1597603) (lf 8560136008302017871892) (lf 1597603) (lf 1597603)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155307) (lf 819747499614322728) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535120437257) (lf 1004399483456716814) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957302051044) (lf 7231916403891613597738) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1243039678253408260) (lf 954858789453594670) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12685041813) (lf 1117015860944044076) (lf 12685041813) (lf 12685041813)) (node (lf 1990867) (lf 1004406083345154104) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 7674701321951836094524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 10939777148) (lf 303139) (lf 303139)) (node (lf 136902151184553) (lf 1080963974583681078) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728715) (lf 8781496930589865377800) (lf 1728715) (lf 1728715)) (lf 8389533761)) (node (node (lf 101716168335497) (lf 819741997224263710) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691307167) (lf 1117002667207360584) (lf 106115691307167) (lf 106115691307167)) (node (lf 15638241445) (lf 7674611236765148987428) (lf 15638241445) (lf 15638241445)) (lf 3408183))) (node (node (node (lf 9740061028098481635332) (lf 107214061027363) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 9150512894450206359592) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 1004403882979688484) (lf 5302231115) (lf 5302231115)) (node (lf 132507192058031) (lf 8707709972986590625834) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675520901284) (lf 7600896323561772761134) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 974871) (lf 1071979319612260414) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 7674728344649111994430) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368103) (lf 9150341748868272947224) (lf 1368103) (lf 1368103)) (node (lf 138001528610995) (lf 1116994970625966138) (lf 138001528610995) (lf 138001528610995)) (node (lf 1040479) (lf 8707601871202370748430) (lf 1040479) (lf 1040479)) (lf 3178761)) (node (node (lf 32438747504683) (lf 7084369466302363254814) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592313) (lf 136347764326476) (lf 4362592313) (lf 4362592313)) (node (lf 9076870068535266164902) (lf 8560118002699601379364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741))) (node (node (node (lf 9961448981879698046982) (lf 89620399243288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 864786790262095916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644899552838074382) (lf 1004417077253636134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210993) (lf 8560118009296671146032) (lf 7584210993) (lf 7584210993))) (node (node (lf 972861642219094152) (lf 107215269642304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322663) (lf 1080959575597350958) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002143725928598) (lf 6936714436824497684488) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9187586568371679461560)) (node (node (lf 8486322024707362447522) (lf 864774696439644184) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11658900736126696767532) (lf 9150512907644345892928) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 942183) (lf 8707745986390446866446) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 59926672416811) (lf 1080950779504328734) (lf 59926672416811) (lf 59926672416811)) (node (lf 869299194305118384) (lf 1080980467258097748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136904835899561) (lf 9003074047650059616292) (lf 136904835899561) (lf 136904835899561)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 6715398561528040243240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1026937276696404162) (lf 1004403881100640264) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943819) (lf 8707709970787567370278) (lf 16040943819) (lf 16040943819))) (node (node (lf 1712265) (lf 107214597963820) (lf 1712265) (lf 1712265)) (node (lf 12550856883) (lf 109959484866604) (lf 12550856883) (lf 12550856883)) (node (lf 14027448521) (lf 1071979318270083114) (lf 14027448521) (lf 14027448521)) (node (lf 132507057660081) (lf 6936804531906789441586) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014031999119) (lf 116561319788628) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416639129) (lf 9150422830154240180278) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 8707655911099364409352) (lf 778315) (lf 778315)) (lf 8523849825)) (node (node (lf 57727112224777) (lf 1080947481775046680) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576082975) (lf 1117002666804346952) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349)) (lf 3506479))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 864783492532666408) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135754527527676485877828) (lf 1004417075643023374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16108069092) (lf 9002803834970951778346) (lf 16108069092) (lf 16108069092))) (node (node (lf 14295408787) (lf 1116988376039227438) (lf 14295408787) (lf 14295408787)) (node (lf 16443138197) (lf 131949717749804) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632900) (lf 1071979319209607224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272316500) (lf 7674728343549600366652) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 8560145008904202862600) (lf 1663131) (lf 1663131)) (lf 8120967233)) (node (node (lf 97318121808009) (lf 86869740453918) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015642808479) (lf 113258019799116) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443547845) (lf 6567833613938326896676) (lf 16443547845) (lf 16443547845)) (lf 3211577))) (node (node (node (lf 9740205152083657170948) (lf 107212584615960) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8781442908838841073806) (lf 8855446054063609479208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 1004417077119418404) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913600174) (lf 8707718980185845383210) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12282159239) (lf 102265521160250) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 837765196658720814) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 1071986468652433516) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 8707800059272789360708) (lf 2039929) (lf 2039929))) (node (node (lf 88858040197222780681601030) (lf 7084333434206809341976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138001260109995) (lf 8855337980866691924032) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826975) (lf 6936741461720796839950) (lf 1826975) (lf 1826975)) (lf 3293449)) (node (node (lf 90067113590792198824411146) (lf 837756400565698590) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738222010417) (lf 1008919574550937678) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129453998121) (lf 7674692301558441803812) (lf 62129453998121) (lf 62129453998121)) (lf 3375433))) (node (node (node (lf 11745222791) (lf 878307491057238046) (lf 11745222791) (lf 11745222791)) (node (lf 132503030849705) (lf 1116988373152940076) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125265038) (lf 950356289807319082) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 7231970450385677025328) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850651272) (lf 1080973874818842696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 9150512897748741242926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 6936723444023752441864) (lf 6510288969) (lf 6510288969)) (lf 8389615675)) (node (node (lf 1384489) (lf 8855301930079440338968) (lf 1384489) (lf 1384489)) (node (lf 1548475) (lf 9150539929242110165056) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 6936714443421567451156) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 33538393350181) (lf 927828393113272350) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115624272048) (lf 9150666047623862812768) (lf 106115624272048) (lf 106115624272048)) (node (lf 132506789159081) (lf 8781415882289246978086) (lf 132506789159081) (lf 132506789159081)) (lf 3391829)))) (node (node (node (node (lf 106663500726406) (lf 3309929) (lf 106663500726406) (lf 106663500726406)) (node (lf 61026049810447) (lf 8264925063722461151272) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893181639) (lf 1044909887320645640) (lf 13893181639) (lf 13893181639)) (node (lf 9224444023324234301610) (lf 8781505954281794551846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 136352529055788) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 8322121772) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353737) (lf 1004406082808283184) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 8707746006181656166450) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999903581552427150) (lf 123158389555296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 136901614297257) (lf 864791192335286326) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827037) (lf 6936804508817045258248) (lf 1827037) (lf 1827037)) (lf 8523817025)) (node (node (lf 57728185999369) (lf 83571340443672) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216672815) (lf 8855446071655795523656) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 6936723459416915230756) (lf 7315693637) (lf 7315693637)) (lf 3260721))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 105015105904807) (lf 864783495753891880) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595131529) (lf 950352989795991572) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856700463) (lf 6936804527508742930474) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 95668451393582) (lf 1237015) (lf 1237015)) (node (lf 12416491669) (lf 8456732716) (lf 12416491669) (lf 12416491669)) (node (lf 134704470204565) (lf 1062965523153518652) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 8560226102284798001212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351717) (lf 711652312329994264) (lf 1351717) (lf 1351717)) (node (lf 33539064487963) (lf 900822188377571386) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321741) (lf 8560226073697495678984) (lf 6510321741) (lf 6510321741)) (lf 3219847)) (node (node (lf 128104447385737) (lf 7084333437505344225310) (lf 128104447385737) (lf 128104447385737)) (node (lf 864796144030826654) (lf 116556554731596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274535) (lf 7231916400593078714404) (lf 7047274535) (lf 7047274535)) (lf 3506491))) (node (node (node (lf 110511187370119) (lf 878304192119652376) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189365801) (lf 9150666016837537234984) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249124504285802504266) (lf 1071979317867429924) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856946281) (lf 8707908131370195288106) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893641) (lf 954870336271843392) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680295) (lf 9150449847353957941294) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 6272559592575707807752) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 8707908152260916215888) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100617059377319) (lf 783709906368053272) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150619963546) (lf 1008911876090331200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764496) (lf 8707655914397899292686) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293455)) (node (node (lf 129205167055019) (lf 8265006123018195828766) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362575921) (lf 1117005965608026190) (lf 4362575921) (lf 4362575921)) (node (lf 108807751456828358694338600) (lf 9002857874867945439268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375437))) (node (node (node (lf 13892968591) (lf 1080971123556745246) (lf 13892968591) (lf 13892968591)) (node (lf 12953460905) (lf 1080963973643681836) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412365) (lf 1004403883382341674) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161873) (lf 8781496952580097933360) (lf 7584161873) (lf 7584161873))) (node (node (lf 1532059) (lf 123158389325900) (lf 1532059) (lf 1532059)) (node (lf 35737953558553) (lf 8855446057362144362542) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 6494019600652427411464) (lf 15101272277) (lf 15101272277)) (lf 138004951548090)) (node (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244527) (lf 9150593972437638709312) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925351) (lf 6936741465019331723284) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 1433647) (lf 1008893186271871006) (lf 1433647) (lf 1433647)) (node (lf 1614019) (lf 1117015861346893920) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 8560081975002093977638) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 34637904994343) (lf 1116979577463177246) (lf 34637904994343) (lf 34637904994343)) (node (lf 55531042086981) (lf 136347898577016) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449976939) (lf 8560118003799113007142) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171593) (lf 783718705078321192) (lf 1171593) (lf 1171593)) (node (lf 1466419) (lf 1008911876090232876) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 950367284923760682) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 8560226095687728234544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1548443) (lf 1008919579315667022) (lf 1548443) (lf 1548443)) (node (lf 11511056563710617518104) (lf 1080959576402952238) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711950553) (lf 8707628889501600137224) (lf 16711950553) (lf 16711950553)) (lf 8389369917)) (node (node (lf 57728185999399) (lf 8265069170114444247064) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956087) (lf 1080969472141819968) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 8707655917696434176020) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 7084369471799921393704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120453641) (lf 1004393985898496014) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 6789194546121779052586) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 878307492130979886) (lf 1220629) (lf 1220629)) (node (lf 12416606373) (lf 116556554731564) (lf 12416606373) (lf 12416606373)) (node (lf 696403) (lf 1062972119417978928) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 9002893914660080746552) (lf 16443662515) (lf 16443662515))) (node (node (lf 6510092313) (lf 131954482593904) (lf 6510092313) (lf 6510092313)) (node (lf 12416524441) (lf 1008906380545622070) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 7674692286165279014920) (lf 1827019) (lf 1827019)) (lf 8389599329)) (node (node (lf 101716705222823) (lf 8855193846986918133790) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691405471) (lf 1080973870054113352) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906709733) (lf 6789167521225479897124) (lf 15906709733) (lf 15906709733)) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 1116985074618302504) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 1004396186398179364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110621361578709332299202606) (lf 7231970447087142141994) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671562903) (lf 107214598553654) (lf 10671562903) (lf 10671562903)) (node (lf 16443220117) (lf 819750798014988334) (lf 16443220117) (lf 16443220117)) (node (lf 9003002017000365523092) (lf 1004410481794383934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 9003056046445689634876) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773348923200854310916) (lf 7600815246673852039192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105016045559979) (lf 9150666026733141884986) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843421) (lf 6272631653468280750094) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 8560081976655523119240) (lf 783713204902936606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362592317) (lf 1117024657037197388) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 6936777502612443775012) (lf 16040911015) (lf 16040911015)) (lf 3350935))) (node (node (node (lf 2885804043) (lf 1080971123154092056) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446957) (lf 92367433465896) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197523471) (lf 1004406082137194534) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913489) (lf 6936804530807277813808) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84122774184073) (lf 105564056027200) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 9150485876150976970798) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 6125057697579801018376) (lf 2023623) (lf 2023623)) (lf 1121531563521933528)) (node (node (lf 127005875364007) (lf 9150422813661565763608) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570860077) (lf 7822347334334842257472) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 8707709957593427836942) (lf 876645) (lf 876645)) (lf 3522841)) (node (node (lf 1053944579064422562) (lf 900806795214782494) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 532529) (lf 1008922873220038740) (lf 532529) (lf 532529)) (node (lf 136904835915945) (lf 8781587017975575740452) (lf 136904835915945) (lf 136904835915945)) (lf 3408207)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 61027123601455) (lf 1116985074618040360) (lf 61027123601455) (lf 61027123601455)) (node (lf 97926681115943859833552900) (lf 950352988990685192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 7231970444888118886438) (lf 16846266603) (lf 16846266603))) (node (node (lf 14026924169) (lf 1080971124227833896) (lf 14026924169) (lf 14026924169)) (node (lf 11289920815357227327522) (lf 105561572507692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12396716465226540220488) (lf 1062965521945559082) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507191877809) (lf 8781695110963702595632) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120958896783508) (lf 1008922877850550356) (lf 120958896783508) (lf 120958896783508)) (node (lf 11511308769138242289688) (lf 95665968349230) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711884953) (lf 7231916385199915925512) (lf 16711884953) (lf 16711884953)) (lf 115457101795695841518534718)) (node (node (lf 57727649128485) (lf 1008889887736987672) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576148527) (lf 927851479636213832) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 8707709960891962720276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510351) (lf 7084387486198430908456) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259970569) (lf 1004403881503293454) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302051044) (lf 7674638261661448142890) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268876947) (lf 954870335063883822) (lf 10268876947) (lf 10268876947)) (node (lf 16443220147) (lf 123153624596524) (lf 16443220147) (lf 16443220147)) (node (lf 1728659) (lf 1004407182856798264) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 8560145037491505184828) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 13087260796) (lf 319523) (lf 319523)) (node (lf 136902151184537) (lf 1116992771468492854) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056403) (lf 9002857859474782650376) (lf 2056403) (lf 2056403)) (lf 8389402689)) (node (node (lf 128105521160359) (lf 837756396002181150) (lf 128105521160359) (lf 128105521160359)) (node (lf 105015911309487) (lf 109959619510344) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443613413) (lf 8560054952304818077732) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 9740205152082650513412) (lf 95668450910254) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 927833890671411240) (lf 131404458745999) (lf 131404458745999)) (node (lf 7181279307) (lf 950362886474530852) (lf 7181279307) (lf 7181279307)) (node (lf 132507191861423) (lf 8781496949281563050026) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282159251) (lf 1116999922454822970) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675520901268) (lf 8264979110216524578862) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 103367511432038938879508502) (lf 1099000917376532542) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130743) (lf 8560172060188781084734) (lf 16712130743) (lf 16712130743))) (node (node (lf 30239724216359) (lf 1008889885857513496) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911211163) (lf 102263038115898) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 6936723447322287325198) (lf 778271) (lf 778271)) (lf 3211529)) (node (node (lf 32438613270539) (lf 819742002056183838) (lf 32438613270539) (lf 32438613270539)) (node (lf 4362592305) (lf 136347898544204) (lf 4362592305) (lf 4362592305)) (node (lf 1908841) (lf 8707691955289546227748) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 9961593105863866925062) (lf 107212585287704) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333678120) (lf 927837185984806956) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8781650092566125297862) (lf 1044957720237375526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856716849) (lf 8707691961886615994416) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667668) (lf 109964249628744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010591510958326464662) (lf 1116988373153185838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (lf 1121531562716496056)) (node (node (lf 8486285992611741450374) (lf 7600923333064909127704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1423205656265465900) (lf 927847084676726848) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 942187) (lf 8781713106670514438158) (lf 942187) (lf 942187)) (lf 3277089)) (node (node (lf 33538124898341) (lf 86869740716062) (lf 33538124898341) (lf 33538124898341)) (node (lf 869299194305118384) (lf 1117009264142909524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474212521) (lf 6494019617145101828134) (lf 128108474212521) (lf 128108474212521)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 6862972514117985091624) (lf 61026049810471) (lf 61026049810471)) (node (lf 125358554259650) (lf 1004406080123928584) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943787) (lf 8781496947082539794470) (lf 16040943787) (lf 16040943787))) (node (node (lf 1712305) (lf 107214866432044) (lf 1712305) (lf 1712305)) (node (lf 12282388627) (lf 123151745384492) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353743) (lf 1098994318964588586) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 8560136024794692288562) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 999886538786652302) (lf 1080987068958376032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16711622839) (lf 837769594571014198) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 8781442887394336833544) (lf 680011) (lf 680011)) (lf 8523849793)) (node (node (lf 31339370061833) (lf 1080947481909264408) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216705583) (lf 109959484899400) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258181) (lf 6272640672762163413028) (lf 7047258181) (lf 7047258181)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 7600923341861002149928) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135164195684672269221896) (lf 1044957718626762766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 6936777505910978658346) (lf 1957999) (lf 1957999))) (node (node (lf 1253525) (lf 1116999921649516590) (lf 1253525) (lf 1253525)) (node (lf 12685090981) (lf 131949851967532) (lf 12685090981) (lf 12685090981)) (node (lf 102762089264516544363790356) (lf 1004407183125233724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 8560172059089269456956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 711652309108768792) (lf 1368227) (lf 1368227)) (node (lf 34638710399027) (lf 8265006138411358617658) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 7674728314962298044424) (lf 2056347) (lf 2056347)) (lf 7584096321)) (node (node (lf 128104984289445) (lf 86869874671646) (lf 128104984289445) (lf 128104984289445)) (node (lf 864796144299327662) (lf 1008922871206674508) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16443547813) (lf 6789194542823244169252) (lf 16443547813) (lf 16443547813)) (lf 3277113))) (node (node (node (lf 10268778631) (lf 783715955561054232) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715651726) (lf 9150593959243499175976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 1044957720103157796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317645164718) (lf 8781505956480817807402) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1253401) (lf 107214866989114) (lf 1253401) (lf 1253401)) (node (lf 34638441930803) (lf 7379562416274619760686) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023641) (lf 1099008066416705644) (lf 2023641) (lf 2023641)) (node (lf 66528440393833) (lf 8707908145663846449220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811120685952419553314) (lf 8264925054926368129048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7010609527555859234970) (lf 9150485886046581620800) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 8707628892800135020558) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 90068884532267570048622626) (lf 7379562407478526738462) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362575929) (lf 9150666037728258162766) (lf 4362575929) (lf 4362575929)) (node (lf 66527500509225) (lf 8560136017098110894116) (lf 66527500509225) (lf 66527500509225)) (lf 3408201))) (node (node (node (lf 13892706439) (lf 900827138461597726) (lf 13892706439) (lf 13892706439)) (node (lf 12953460911) (lf 95665833492524) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092016033906830) (lf 1004399485335765034) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194641) (lf 7674692308155511570480) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959676955) (lf 1117002671837872200) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651826838) (lf 927837189072076846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 7674593206973476683784) (lf 6510288921) (lf 6510288921)) (lf 8523833403)) (node (node (lf 26940786663461) (lf 9150449835259330035736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581245) (lf 954868682440998976) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 6936723450620822208532) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 59926672416805) (lf 8265096195010743402526) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115490054320) (lf 1080987064193646688) (lf 106115490054320) (lf 106115490054320)) (node (lf 136904835670185) (lf 6789194543922755797030) (lf 136904835670185) (lf 136904835670185)) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 8855220874082240544808) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512007) (lf 1044957718224109576) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 9002866883166711824422) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 13087244332) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 1117005965339246636) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 1004407182319927344) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367919390896) (lf 7010609525898806263864) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140077751713934) (lf 123156242088032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136901614297241) (lf 864791192469504054) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810643) (lf 7674674271766769500168) (lf 1810643) (lf 1810643)) (lf 8523751521)) (node (node (lf 97318121824421) (lf 6420223629252828135454) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216672799) (lf 9150593976835685220424) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 7674593222366639472676) (lf 7315693605) (lf 7315693605)) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 864783495888109608) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 1004403881905946644) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438094895) (lf 7010591503803715354666) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080579607) (lf 107214061682734) (lf 2080579607) (lf 2080579607)) (node (lf 16443187365) (lf 6863008546213539004462) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406084) (lf 1062952873400983612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114405) (lf 8707800054874742849596) (lf 16712114405) (lf 16712114405))) (node (node (lf 10773096719422698307588) (lf 711652312464211992) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 34638576115755) (lf 8855446063959214129210) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 8707800026287440527368) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 128105521225897) (lf 7379481342685233922078) (lf 128105521225897) (lf 128105521225897)) (node (lf 860289795624386718) (lf 116556688949324) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7449927719) (lf 7674638258362913259556) (lf 7449927719) (lf 7449927719)) (lf 3178813))) (node (node (node (lf 11342651529) (lf 878307490654584856) (lf 11342651529) (lf 11342651529)) (node (lf 35737416622125) (lf 1080956277868068904) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504260) (lf 950352991003951142) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7584211053) (lf 8781713122063677227050) (lf 7584211053) (lf 7584211053))) (node (node (lf 3825410069) (lf 1008911880586788928) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 864786794288775214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 6493920521460625080328) (lf 1728663) (lf 1728663)) (node (lf 8121032761) (lf 8781695128555888640080) (lf 8121032761) (lf 8121032761))) (node (node (lf 96218610196615) (lf 783709906502271000) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224218816401005428890) (lf 1080969471202000960) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958095064) (lf 6936804512115580141582) (lf 123709958095064) (lf 123709958095064)) (lf 3178773)) (node (node (lf 102266259726498) (lf 8855301933377975222302) (lf 102266259726498) (lf 102266259726498)) (node (lf 532541) (lf 1117005965742243918) (lf 532541) (lf 532541)) (node (lf 108807751488355205487591464) (lf 8707718976887310499876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391821))) (node (node (node (lf 96217938911367) (lf 1116999920575774750) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607913) (lf 100064014286892) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434573) (lf 950362886877184042) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161841) (lf 9002857881465015205936) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671579283) (lf 131954482479180) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023607) (lf 9150593962542034059310) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 6789167505832317108232) (lf 14564368585) (lf 14564368585)) (lf 8389615677)) (node (node (lf 31339370061863) (lf 8265042148516679974936) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244511) (lf 1008911877969543232) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 7010528441314304147476) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 26941189349415) (lf 1008893186406088734) (lf 26941189349415) (lf 26941189349415)) (node (lf 1630403) (lf 123153759043680) (lf 1630403) (lf 1630403)) (node (lf 9150634525732254580904) (lf 8707655927592038826022) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 86869875327006) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734412128261) (lf 1004380791356112904) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315742763) (lf 8707691956389057855526) (lf 7315742763) (lf 7315742763))) (node (node (lf 1450127) (lf 878297596123529256) (lf 1450127) (lf 1450127)) (node (lf 32439284424723) (lf 1080969471201902636) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843418185) (lf 950373881993625642) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 8707800048277673082928) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1548437) (lf 1117005970372755534) (lf 1548437) (lf 1548437)) (node (lf 11511308769138242404392) (lf 1080959576537169966) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272217) (lf 6567833598545164107784) (lf 15101272217) (lf 15101272217)) (lf 68727329366077)) (node (node (lf 57727112241161) (lf 9150539907251877609496) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356146207) (lf 1116998269026631744) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 6936804515414115024916) (lf 1990851) (lf 1990851)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 8264961092519480180776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 57729259986953) (lf 950352989393338382) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630956) (lf 6936768498711723900970) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1243006692703223812) (lf 95668450983982) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606357) (lf 116556688949292) (lf 12416606357) (lf 12416606357)) (node (lf 1745107) (lf 1071979318672736304) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 9003074058645175894072) (lf 16577880243) (lf 16577880243))) (node (node (lf 158336117375000) (lf 136352529088632) (lf 158336117375000) (lf 158336117375000)) (node (lf 16711622825) (lf 9150666024534118629430) (lf 16711622825) (lf 16711622825)) (node (lf 2056415) (lf 8560136001704948105224) (lf 2056415) (lf 2056415)) (lf 8389599297)) (node (node (lf 97318121824393) (lf 756691607272882206) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691372719) (lf 1080973870188331080) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443580645) (lf 6936741473815424745508) (lf 16443580645) (lf 16443580645)) (lf 3277107))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 92367433072680) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 950356289404665892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192090831) (lf 7674692304856976687146) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268893319) (lf 864793393975787578) (lf 10268893319) (lf 10268893319)) (node (lf 16443023509) (lf 819750798149206062) (lf 16443023509) (lf 16443023509)) (node (lf 974919) (lf 1004417078864248894) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 8781713131959281877052) (lf 8523800631) (lf 8523800631))) (node (node (lf 15369314469) (lf 7822176175558769311768) (lf 15369314469) (lf 15369314469)) (node (lf 103916399648939) (lf 1080966173606936634) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810645) (lf 6493992582353198022670) (lf 1810645) (lf 1810645)) (lf 3514795)) (node (node (lf 8560118009301034123400) (lf 783713205037154334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356228145) (lf 131949717749836) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577781927) (lf 6936804524210208047140) (lf 16577781927) (lf 16577781927)) (lf 3195205))) (node (node (node (lf 1171471) (lf 1116999920173121560) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681343016) (lf 819750793317302316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929465414) (lf 1004407181648838694) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913457) (lf 7010591507102250238000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094446217) (lf 107215269625920) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 900815591307804718) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 6272631650169745866760) (lf 1630359) (lf 1630359)) (lf 1121531563521933496)) (node (node (lf 127005338427527) (lf 837753102030815256) (lf 127005338427527) (lf 127005338427527)) (node (lf 68723839311917) (lf 8265069192104676802624) (lf 68723839311917) (lf 68723839311917)) (node (lf 827459) (lf 8781496933888400261134) (lf 827459) (lf 827459)) (lf 3408159)) (node (node (lf 26941055131685) (lf 900806795349000222) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691389105) (lf 9150666041026793046100) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608430249) (lf 8707908128071660404772) (lf 128108608430249) (lf 128108608430249)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 92367298592808) (lf 61026184060943) (lf 61026184060943)) (node (lf 116561655931074) (lf 1004396184519131144) (lf 116561655931074) (lf 116561655931074)) (node (lf 15906726091) (lf 7674692302657953431590) (lf 15906726091) (lf 15906726091))) (node (node (lf 14027202703) (lf 1116999921246863400) (lf 14027202703) (lf 14027202703)) (node (lf 11289920813158002606098) (lf 1080973869248479276) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12396716473473078771784) (lf 1062972119015325738) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057856721) (lf 8781713125362212110384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4228112399) (lf 1080980471888609364) (lf 4228112399) (lf 4228112399)) (node (lf 12953526455) (lf 7084387493895012302902) (lf 12953526455) (lf 12953526455)) (node (lf 9150593986187708924056) (lf 7674638242969750470664) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8523849849)) (node (node (lf 31338833158153) (lf 1008889887871205400) (lf 31338833158153) (lf 31338833158153)) (node (lf 34638576148511) (lf 1008916274136842312) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 8707745989688981749780) (lf 1876069) (lf 1876069)) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221931) (lf 8264979106917989695528) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 1004406080526581774) (lf 57729796874249) (lf 57729796874249)) (node (lf 16108069098) (lf 8560081977201117233194) (lf 16108069098) (lf 16108069098))) (node (node (lf 10268876947) (lf 1008913530592428078) (lf 10268876947) (lf 10268876947)) (node (lf 12013838485) (lf 123153758814252) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 1044957721445335096) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 8707718990081450033212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 352291) (lf 711652306961285144) (lf 352291) (lf 352291)) (node (lf 136901614182553) (lf 1116992771602710582) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728667) (lf 7231979435594699227144) (lf 1728667) (lf 1728667)) (lf 8121098337)) (node (node (lf 128104447402121) (lf 1008893184392396830) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911309471) (lf 1008919572671742028) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 8707628904894762926116) (lf 15906676933) (lf 15906676933)) (lf 3506487))) (node (node (node (lf 79791760605869319544422404) (lf 878288798956634136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010555477762724118670) (lf 8855392010868080934952) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772278987) (lf 1004406082002976804) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 9002857878166480322602) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671546503) (lf 102265521143866) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675118133396) (lf 8855274920576303972398) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1777875) (lf 1099000917779185732) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 8707746012778725933118) (lf 16577880247) (lf 16577880247))) (node (node (lf 30239321546759) (lf 1080947480969183256) (lf 30239321546759) (lf 30239321546759)) (node (lf 138001528610987) (lf 7600959383852160712768) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 8707610878401625505806) (lf 1843423) (lf 1843423)) (lf 3227913)) (node (node (lf 58827831877675) (lf 7084387480700872769566) (lf 58827831877675) (lf 58827831877675)) (node (lf 4362592305) (lf 8456732748) (lf 4362592305) (lf 4362592305)) (node (lf 66528037642313) (lf 7010609514903689986084) (lf 66528037642313) (lf 66528037642313)) (lf 3342661))) (node (node (node (lf 9961593105864873598982) (lf 878297595452440606) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124835161333661736) (lf 1008901980485435436) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8191291231262545068174) (lf 1062972118746890278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 8781478938181588418608) (lf 7584194665) (lf 7584194665))) (node (node (lf 7969822186296669536392) (lf 927851487487967304) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 95665833738286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 8707601867903835865096) (lf 5973385289) (lf 5973385289)) (lf 1121530463204868280)) (node (node (lf 8486322021408760414342) (lf 7822284261949826400280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559227) (lf 8265096213702441074752) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 6272631656766815633428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293473)) (node (node (lf 59926403964965) (lf 8265069173412979130398) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115624304824) (lf 1117009264277127252) (lf 106115624304824) (lf 106115624304824)) (node (lf 136905372803273) (lf 6936741474914936373286) (lf 136905372803273) (lf 136905372803273)) (lf 3293521)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 7084333443002902364200) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302198343) (lf 950373879711924232) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 9002857875967457067046) (lf 16846250155) (lf 16846250155))) (node (node (lf 14027202697) (lf 107215269134380) (lf 14027202697) (lf 14027202697)) (node (lf 16308953267) (lf 131948912148524) (lf 16308953267) (lf 16308953267)) (node (lf 15101206735) (lf 1004403883784994864) (lf 15101206735) (lf 15101206735)) (node (lf 1085498367919587536) (lf 8707709977384637136946) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 999903581552459926) (lf 1117015865977405536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719529) (lf 837769594705231926) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007691) (lf 6936777487219280986120) (lf 1007691) (lf 1007691)) (lf 8523817073)) (node (node (lf 57728186064937) (lf 1116976278794076184) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216705567) (lf 8265069196502723313736) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258149) (lf 6494001601647080685604) (lf 7047258149) (lf 7047258149)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 8265006128515753967656) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485877768) (lf 1062972117136277518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574799) (lf 8707664936990316838954) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295441557) (lf 95668451377198) (lf 14295441557) (lf 14295441557)) (node (lf 12685090965) (lf 136347764326444) (lf 12685090965) (lf 12685090965)) (node (lf 102762974726248130400632852) (lf 1004417078730031164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936103172250566740) (lf 8707746011679214305340) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1400995) (lf 7822131139562495524888) (lf 1400995) (lf 1400995)) (node (lf 34638710399019) (lf 864793391358541882) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956932425629850) (lf 8560172030501967134728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371)) (node (node (lf 101716168319113) (lf 6715398556030482104350) (lf 101716168319113) (lf 101716168319113)) (node (lf 864796144299327646) (lf 1080980466318344268) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369543845) (lf 6936768495413189017636) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 11342520455) (lf 878297595049787416) (lf 11342520455) (lf 11342520455)) (node (lf 8781505959783715618958) (lf 1008898683830009896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052440094493458500) (lf 1062965521542905892) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1076488969238724782) (lf 8707746001783609655338) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13745439023113) (lf 900827140743299136) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 6936615357632695353352) (lf 1777815) (lf 1777815)) (node (lf 8121131113) (lf 9003056050843736145988) (lf 8121131113) (lf 8121131113))) (node (node (lf 88859811084653856798556166) (lf 8855220865286147522584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227824150620029098) (lf 900825486912454720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794705) (lf 8781415869095107444750) (lf 794705) (lf 794705)) (lf 3162383)) (node (node (lf 90068884478223274941366282) (lf 864777994974527518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362575929) (lf 1080977168588996686) (lf 4362575929) (lf 4362575929)) (node (lf 108807751488355205487820840) (lf 8707709969688055742500) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424585))) (node (node (node (lf 11745353871) (lf 107212987531294) (lf 11745353871) (lf 11745353871)) (node (lf 132504104607919) (lf 95665967710252) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 950357389318963242) (lf 1712209) (lf 1712209)) (node (lf 7584194609) (lf 8560136023695180660784) (lf 7584194609) (lf 7584194609))) (node (node (lf 1302683) (lf 109964250021960) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 9150539919346505515054) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 8560036922513145774088) (lf 8120901705) (lf 8120901705)) (lf 16846315707)) (node (node (lf 31338833174565) (lf 864774699660869656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 954868682575216704) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 6494019607249497178132) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 59927477755949) (lf 954849990743326750) (lf 59927477755949) (lf 59927477755949)) (node (lf 1597507) (lf 1080987064327864416) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063176) (lf 6936768496512700645414) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473749)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 9150368779262130241576) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893165191) (lf 1062972116733624328) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930637) (lf 8707745999584586399782) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 13087260716) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 113258019799084) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948553) (lf 1004417077924724784) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367650955440) (lf 8560136028093227171896) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4362330137) (lf 123158389571680) (lf 4362330137) (lf 4362330137)) (node (lf 12953526441) (lf 8855446061760190873654) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 8707691939896383438856) (lf 1810635) (lf 1810635)) (lf 8523751489)) (node (node (lf 101716168335525) (lf 6715371534432717832222) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823216607263) (lf 1008916276016054344) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564549) (lf 8560036937906308562980) (lf 7852564549) (lf 7852564549)) (lf 3326257))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 8855337967672552390696) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 1004407180440879124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110621361578709332567834670) (lf 8707691958588081111082) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3691192343) (lf 878307492667850806) (lf 3691192343) (lf 3691192343)) (node (lf 16443187349) (lf 7084369475098456277038) (lf 16443187349) (lf 16443187349)) (node (lf 8117540287063797563540) (lf 1062972120223285308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114389) (lf 8781587031169715273788) (lf 16712114389) (lf 16712114389))) (node (node (lf 10773348923201055662114) (lf 6420223625954293252120) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 32439015923739) (lf 9150593969139103825978) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 8781587002582412951560) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 128105521160329) (lf 8264925058224903012382) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581121) (lf 1080987063388209228) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 8560081973902582349860) (lf 16040927463) (lf 16040927463)) (lf 3195197))) (node (node (node (lf 13490135177) (lf 900827138058944536) (lf 13490135177) (lf 13490135177)) (node (lf 62125695688749) (lf 1080956278002286632) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 1004396186532397094) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 9003074050948594499626) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 864786794422992942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 6936642379230459625480) (lf 1827015) (lf 1827015)) (node (lf 136905775456441) (lf 8781713142954398154832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005338443943) (lf 7084369463003828371480) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224227823600260169882) (lf 1116998268757835840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095056) (lf 8781478919489890746382) (lf 123709958095056) (lf 123709958095056)) (lf 3195157)) (node (node (lf 1053944579064422562) (lf 9150449838557864919070) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 4362543153) (lf 113258154393678) (lf 4362543153) (lf 4362543153)) (node (lf 108807751488355205353373736) (lf 8707745998485074772004) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440973))) (node (node (node (lf 113811198697607) (lf 89620801880094) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686377) (lf 1080966172666970156) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412361) (lf 1004406082405629994) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 7231979457584931782704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660251) (lf 136352529055820) (lf 12550660251) (lf 12550660251)) (node (lf 31339772715033) (lf 1008901982364893230) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 6936741458422261956616) (lf 16711885013) (lf 16711885013)) (lf 8389566573)) (node (node (lf 26940786663433) (lf 1008889885857775640) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956091) (lf 1008911878103760960) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 8707628896098669903892) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 34637904994347) (lf 9150666011339979096094) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663171) (lf 1117024657305698416) (lf 1663171) (lf 1663171)) (node (lf 9150666052579047833768) (lf 6936777503711955402790) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p24388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e23e5c7cb106720a441948218c4e09a47a5882094130c2c6a081131a1e04cc60b82c1056a338468e81491e4616ac69a8d3b0962065c36d8a09098628327a6c03d02d93d2e41e87969e9307ec0898d0f026608240f28d3e904704cc0a447458e8a208a7a3c83b0ef90f6e32c83db04d13d1639e87808edb20a43b6434783d607dc1a38d029e5f19643284f2d8c1a183c29b4f258c16194278dcd031a1e18040ff82e91a611ece3be883b0f2911263058d3c83b320f43c54113822606740ec8d31046204cc224814883b3044c78d8f2f03b111267968ce10b6a3504089819d1e4616ac22184af1e4a347469d86db0b1e15c479b8d031e3634d401283f9026605ac0b68029007a33640328449061234c41748d1901361a8c00786b30f661cda224c2d31e5a33842da8d410226067479185ab088612bc7928d1d1a761b6c2c78f1b03b234c417484489e6f06740998229029215cc0f04f1b833a04cc09781311a06346411481490ae215cc0b582931e353cbe09983330612340c11481dc86130cdc19e83089e3708a40ef43098ec634620eccf2d19c2044c0ce8f231a6a3c6c6a084b10b3e3c9468e8133029216ac2d88d3b1a7a1b6c0ec83091a4a0aa4224cd190d46112435987a10f6720ec417430999c212c42cf8d1d07821c1c35b88310e761ecc774830883b316c469e85711e363504089819d1e4a347409982d305aa05bc0b58d19007a07ec11482a919b2340c692806503e20f0438381d906d53c6e089819d061704cc2da814882270c2c6a081131e6d112604d828a8227044c698830b1a82112419a840c8893112478d8d029e4303ec1ac4f1b99ea3c9468e81131a620b641858d410b6a04b47968ce1026605240b981b5056234ec68c85bb01360a2c3d1873b0efe05540fd821f1e3111267928d1d022634c467a82d9061635042da812d1e5a33840998211066e05240b981b5056234ec68c85bb01360554799828a83b3074c79787bc82270c2c6a08f1b0586349469e81131a0607c43038cf5025a3cb46708f251a3a0ac468c809b05ae0ce414587a50e7a1e3479081d882270c2c6a085b519ea3cb47928d1d026608ac0a48173036a0ac469d8d1905ae338468c809b0b7604b460b8c1903c207742c186190c2a0ccc1a68d3f05161e8c39d877f02aa1124110802919b2006c05184e7022611b40414f1b8616350478d8f378586349278dc30b1a8216d40998f371a0605240b9830b1a8204cc2da82b11a320ce467a812d1e4a347416b8f2d19c2026c14587a30e761dfc0a481b51a7616ec0438f1a9e830c1c3d08f3990761ec279bc61104560782206c2b11a310c2e67a8133061634ec0da8f3886170c2c68c82a91a4a1c047928d1d0db6164c7968ce1030a16ec7a085db084612bc35b88330e7e1f2c2eb8aa5081a34d2552c3fb0b6e1042206cf2d19c2108c25785930d5a305c1fc8401004a103479b8f451a7a188c5524f458cb216c4316860b0cc634fa257c4af096234d47a1c3fb0b6e104a7a0cf251a3a1b6c2c98f2d19c2205c39d88310d6e12bc2588d351e7f0fec2db84149e7b18440f1476385523492261c4ff09851d0e3a187629e7704cc79cc5ab02913cde2a384c49e5f20ec3c4430b825a3cb46708f251a3a026c35182d7051e1e8439c882f06163c8c69a859f09621b64359430b9e4a347416b812d0d463cb4670809b051e1e8439c87b102e606d469d86db1dd20c2a796c1331e5a34f42d88149036a0b0415782c71a76349468c8d410b261c047974f3582aa0a34799c77f1e6320f43d14f2d9e4a347409982c1055e0b1c6928d191a821c1c09886a30b323cbc0a485710ae616ac69d86db0d6220bc39c877d0f423cb467a8f31051a0ccc19c81e31a053cc616982d502d608c46984f2d8262061416b8f2c9e5f1a8c0988f251a3a05cc0ce81b519ea34ec16b86db0d6220bc39c877d0f423cb62248f2b800e0a3a794c4fd0a8e13023e4c8370f913c9e11581dc9e4b06c47918d350266052415d82a5057a0ad42b9858f0b62338468c8d411a4a34f404d84b102621a8c38386b5105e1ce43d0829106660ce419a8d031a6208ac0ef4f23826616dc0a44f2180ca021c66c4f1f857a35023bac8370ee93c7630c81e2868f0d1c6924f1b9e2e336278ccd3f0c6718540f0455b8a8613ec2ad462f8c5e15cc3194f17825e00c410981569e231b5c7884f15805a16ec0ab4f13941a174c5484a4f94ba296c3578a4e9e2319bc37f8bfe9e1f071c0e085ab0bed3c3618f83f49e1707a419c8a688fb320b43ec460199ea343c0fe8d02893b153c281849d0ab501c60388f048bff18042b885fe99db06040ba8cec9e13153c783c5050ab93c1607b81149df3154477c4f038c2e0782780c35d1dff1be437b858c889316ec0ac44438892134c22144bb87f612ec2d984149dfb03e400d45df907e1fca2eec5df0ac6177277dc44b08ad1d1e3a387ea9df3106c23946558836153c248846e83cb18540f246538caa15ec3294ef7863a1434078435783ba078407d861701e7186429b40e981e6135c074435586ae14d41aa4ef58c0e189a779c24b02e13bc62d385f69ddf15ec2b8862c9ddb03fc08b49f98cca197c76049399272277c5bd812112e924e649c89f9023e262a775c0f7022d24e6092812312713ba667080dd1a393b9e69f8d3d0cc2343a772c12b0281) (q (ReplayFast.packedGroup 6 0x180416d834706890b6e67a883502e60024681812f022618042cc81b91a7616ec002878b0e761dfc0aa82db1a623c5c66c87890e721e540828d0f049a34fc333826a800b33d441a8599037234ec2dd800902261804681810502e6001419c82b51a49001609781d503a615b4002800b02ae3ccc14845998012044c3008cf51a0604bc082883502e634742cc86271a320b5c0aa877f0e761e2c3d186cf1a4a0ce4408856d03a91b3e0048d03025e0b04670809b051e1a8c7a946278226347468786cf0b320024089860119ea340c082883502e60aa469282b11a82189c69e86070e0e1e9c3a14627906a044c0e385ab0c4e182c341862c8c4f34fc0898d0f0012180468e88350e6e04140b98d0319ea166430486270e8704bc3be878902ae00140eb47378226343c367c3d30ec516662b58835022600243008cf51a0604bc0b987370e86349415482c11a323384367809b000a16623a1c737106a044c67a85691a3a00243008d03025e04140b98d0f07a61ec40eb80050e86054a3d8c1131a1e34741e98737106a33d400486011a0604bc0b987890f161ce439d87b10efe0c140a980050d9e34641578ee88f4f1ce43de836c8e6f002408986011a3a15a467a85bd1a7e0b5c68c82a91a4a343c1e982d91a62340c09781050e6e1ce43c481d700ca336412683f514d51cde68e8cf505ae34641548d25056235043de81131a1e0f4c082870106d90d1e19983468d9f0024089860119ea340c0978105106a05cc2b4856b0b76075c69d878b0f1a06e439d873d1a3a1dfc3d282d71e56054a2ccc28f1e66054a1b4c737001d0d160048d030226343c15a82a51a4a3c2c68c4009906a05cc0898d0f0266002468e836907a60f1c6928d3105820d1416182a919c2350468c809b0d4604c42cc8cf51e920b5c14787a30e761dfc0aa85bd1a7e090c0f24599801234740898d0f06d20f1c69883d31a4a0d14099823b03b90da61b48d310b3233d411d8835034604140898d0f02663d040ee81e10c22185469f869b150e29c41d0820f14f233622ccc3691a62002468e8105106a05cc0898d0f02661b3c16b8d1905520d241588d251e9235040ee81e30486180c3088d3d1dce166438388208d9f04b41b48d3100123474082883502e6044c68786cf03f6090c1208cd90f4e1df439c879504d2196478f8ee68d9f0da469881050226343c09981dd03c2185469f820914d60e8453343698012347441a81730226343c09983690e721df43678cf5025a081416c8f5502aa16f478c46cf9126305c08288350226343c0998f4114f63cd40ad86ce9e8320d40d18d3b0226343c09986730cce34f469f8611047e078279aca7102b629ea60bc835034634ec44981470012347408281131a1e0b5468c82a9056234946a08c191a7a19cc3838ab294f308f401e81e10af605c2449c3690e721df479a865906ee20d40a380091a3a04140b981131a1e04cc0f181e1066607ec7aa826919ea1e5c0ae815b02be1cec3df889305aa346415482b11a4a3504380836a9127224c53c801b0b1a0dbc14c8c169e6b002468e883502e6044c68786110c2a34fc34d820d034633d409682d90b7a05521b4c105106a05cc0898d0f02661e541b4865904d207ec367c20d1e310da641a8147001204140898d0f02660da454388971e3e34f477386730c2a34ec0f185bf0b1a0a6c0d183771a3a33d416c86cf14f10da63ca8105106a05cc0898d0f1e3e0da430a8d3f1dce083413443698f7a041409981e306660dbc1b48d249e3f20d40a386110c55305e2c386f70036226608083588d9f1b3c1774811825a0b5c14647a783f63d540188d311eae055a3a1c77d0c4f20ec3ca82668013189c30a80088c4f20d40cf8cf5025a06e469d81050226343c69f8667056a0af41528d251a8234642c986a30012184469e869b0e0e2264313400980120ccc09981e2801300243a1473f8b6218aa004c009068f20d40cf8cf5025a0af415d8d4119c21a8c04d8290801320d40b9819f19ea06e469d85bb0f461cec3bf83470226343c099800904123c62004cf1f106a067c67a87a30e761dfc0968173037234ec2dd815700120d1c3d3873f102204cc2c986a30ade180c0f04347825a07ec0aa815705b600c4698824119b1041641a81730226343c09981050ae616ac2d885b51a7634f46a081eb03ee340c69281e103c607ec1998347068a346469881310d46305c68e819f19ea16ec16d8f34982f044c68781050b6234f40fb8d2503d6340c2b9813303c60d1469883471a320ccc0f085b51a8216ac69d883502e61b6c60b83c705aa3d027abc5bd048634fa082c1051a4a044c68781f71a7a07a460c8d029eab07ec09682d902aa054c2de80311a7e091466c4c1782621a8c60b828c983318443184c1785aa0b5c698823b19e904160898d0f0266305c60c8f551a7a07ac68183730216041478e81e30c2e14da7aacc1718323d523d9c7b304d93d5608581051e5a18c27a9c2c31a81282639c87a1051d20d60998149106a044c68781330ae616c469e81eb03ee340c692837303c51d763ae876590761e823a4c7490ec920d65048d25061635040898d0f0266207c69e87070cee05242d586a115651d0e1528d188d6b1ad405487431069207e09985b10291189e30285b90c4e15bc40f883b101d10561fd84149ea316fc2fd4f4f8b7e) (ReplayFast.packedGroup 6 0x4e41504eed81923bda08dc553023504562a98114822f154c08b4a8d826e3cf2175c13505d52a1e09b8f1c815b006c05680c301d52a165428a871513151453f4a878efa2a24543871715193bae2a2849c9dd314242f786ea823b154c08e4d418aa63baa260c4ff0a8e129c05c84c095173a9c2588ea2950b2a146a08a8a9dcf154c03880850036032c78244c18d7e13026a0c713151934fe03b80ff076204662a981188167151c059810c9a7b13a40764743882e3bec21a87430fb91d8e3b184328faf20e43eb4d3b8d9a0c7437647eb86520c2225ac4a5096915762a7855c8ba317442ea8a8e8e83100c219414982920b2a007c00f10161d023f1c5a50b191ebe13c849f01311eb642087e2895f04dc257479187361e4228bc6cb0bc21b92234c54b0f5e1eb440688390fd6211423485170e191e460a682de85df20b43c842ed85da13a41774d1d8a42148c1ac43af8aa60eba68cc073013129fe2a78a7e9a1f0dd4086405580aa006a681c28107e933d62538f2899c31eac3dbc83f0f6d3366252840309651ea642087a8982f02c400d4a11882e1fee42087fb09991e363c68a10950302940864a0f908e1fa641687e8941b0c84074478d8f1a28343878a0e94ff12842af429f9dfe0a7a53dc3a114e70dc41f54a6b81ee1ef2505c0b501d11e262558536853f0eb41ac835b053e1e22504c50d0dd213a405a80ec912f126423948958d9a1ba2449c553074a3bb216ac4a705a920d641c87ac8d931b2c364858c816702cc00d476b8a9e1daa261c4a70985209e10d8e7a9033129c26044bd894e12f2300c60b0d0618023fac6b90d7a16323c6c78d14211fce14983548f9b0c8c1f747c185260d623dfc50d01d91e36507877d0f191ef62a983a901a2045a3d2c50d0f491cee286873a80e3033c03847b18a8a04323d3c5090bde1bb23d2c0b501da1e8e06180c700351e8605a810c8f1b1c4c505478b8196006a3c4c1db0b191e0628680c50aa601c4056832901d902b6056801a8efb153c2a28f068ed715142ae47638fe61d0e41f87d48e7b20e43fa43af875e0344776473b819203b239cc80d0ed5156e2a7855a8283009c0a046ef847e18ca2e4c77d10761d2a2e3c5c90b8e13aa373c6150ca11a9e2c986d70bad002609a85c9001118fe2c2857b006e05b2315c6110c53169431841e3826e078a313c6870c55050e09581428c131e043858837104e18fa300c5a50c5116667a5877287b717041ed456d8b5a18c22b2c6dd0cc6175a257c61103c1112628484ea881b1a4431743db807a05c21e3c6910b4a17040d485f885d708cc2e081a91e990b6e41487c085ab150c260426990161f320ffc22d03c1075631485710ca1074e7a3877083a30f9c0d2823105050516095814482270a9c086410587f212c4205400d89fa13aa004c04302dd00160068569106a00140cf8d1d0012340c0898d0f020a07440ff82db1a620b4c78d8d190ec634941e982ea820b00140048d03001a182469f8569106a068c69d819f1a3a04140e98d2505520b0c68c8d410ec61b6c16a83c683a70024681800d0c0e34f42d88603106a04140b981131a1e074c1ed862a83a7002468181131a1e20d4002819f1a3a0f4c0ea8d31066e00342b6812f020a1e543cb87390e761e243d087bf03a60dac380800b1a820a4420641d5800a0024681800d0c1234fc2e286030ad2159441a81a31a76067c68e810502e6044c68782491e5e09a43cc873d0dba20642eb400d906a00140d18d3b001a16e469f81d51a4a180431382b11a621a9c174833305b616620eac00d0ad6158c41a8005034634ec0cf8d1d0012340c097817305520b041618d1919c2350404d86db03aa0b6c1698449051e1e8439c8815105e12bc2ee41d5906a00140cf8d1d034634ec1618d410db60aa468c800d0b7234fc08281d5078f34c41248a7306131b9c26a86ee83ab20d4002819f1a3a0024681812f020a05cc0898d0f078e0c2416a81d5060e3ce43c4400d8e8634941548d19001a0b6c16987638012340c09782c1058633846a0809b0d4628243b1400d8e8634941548d19106a00140d18d3b0012340c097810505820b0c6708d410d46164c3b187390f12203c0eb800d0add1d8e41a8005033e34740d18d3b0db6164c0b98815105e176c257c6b3084612ba3a1c835000a068c69d819f1a3a04140b981131a1e0f4c30082b11a82164c36d86271a620ba416d859906661a9c69f866704d2175c39bc7990d9f20dc40c46a7800a0ba416d8835033e34740d18d3b1a821b6c082813304921714539817100220a8435386e685b700140048d030226343c09982da8c4f002468181131a1e07fc18485988c03044c6878835000a067c68e83d306c200246818d19067216640ff82eb1a61166641a81470226343c002819f1a3a0f4c0d18d3b0012340c097810502e607543c487390f2a09a432c86670ce634fc69e83478c1618aa175c835028e00140d180091a0604140898d0f026607ec10182011a7e33642e2803d02e20bac1a3844914fe1a840828895000a171441a8147034634ec0cf8d1d0266182c2c686dd15021ae43734449800a002468181131a1e080c69f85c503f620d40d18d3b0ce6112479743478742225c78083458202006a16dc203040234fc66c85c5007a3bca002c599054a3464002878d0e7a1e942cc80090226))) (q (ReplayFast.packedGroup 6 0x2e0c3898b789fd716fc2a8860b0d06193a7f4c0e100953f9e2de81569fb33f641dc4f918aa63e427b8c3111ee13f9638c8bf49fc7154430a85c50cad3f862a886150b7e195a7efc30f05e93f6629485271fb13f7627084d11fb71bb437485e10fe93f66149835c946711ec5194fd78e9e1e627eac5d91fa720243c34fd1855e04327e7c5c51e093f362a88553007a020a4d6c395073e26b27e5c5090a1a018a7e4c23d03c13f1e30881fe9f3709140f04bb187563e6a5ccc121024625ba5c8c27507d52e365cc8b9108fe2ec2244c48917193f1623e8481171d2e36241848b17192e6623d84851731039601a80e500c510ee21d882c906f142441b47e189de1f827e1c5a50b5a1b927a0c0d10752046a05bc0b70a8e140425f88190b66104402f8f40845f08bc0f04fc1816e12fa7d9c4230bed33967d9818d030206646724fb39f66064c0bd8cf09f673ecc6744f139e2639246ea81e71ced3c4e78981e903e636b2789cdbf03da38ba2e8c78d0ba23c4c5584fbf85a2027c1504fbd810e02542374fbb85020fc27bec2bd1efa208a7dcc17b030236da4d2c12110c925264a48121134936e66dc8fb91bba07dc6e74fb983e607d47574db99b723a040fc8e709f6f08fc0b54fb5839637c27d9c1871b2d0a462e282909f63150c27d855c9f5f1484291835a9f5b057c2e544fd89fa111a402c1e10c2a184434e44678c7a105c22584670e19145667d80db1aed02ce77e80b2819f3e94067811a889b01cc00d40cf819e006a20cc0711f4a006a017c515089611343fd8805005e1062773cee701313eae02b8efc9f53135c27384449f4f107c03a846e9f2f01847cb4fa581fa032c08b4fa38e26266253cc0fd14f13e862ec804d1f3f1d4c40d4f9d819e1e2a418c4870896105c4184f9b80ee04627ccc4970abd28462a48a10886f152420b84368937140c24d85608fc314f420187e09f2f17cc24f8442969b3e5c5a6871916813e5e387872516853e560f381f503e6392a7c9c1ed03de39e27c8cf911f260e7c1ca89c89f2726dc1cb8abc9f233e3c1c8839d13713e3e1cc838d0736274a79ac07b01311d8e29e844b0ec619bc79a4f1d882e3c72232c4650e193e3629e84b6896b100c25a4f8b8a7e15045dc4f6788063d9a7c4c57303c13e1e0ec879694cf0e741cf8a669f0b14242f7843e9f070c8c1844f818b8205c244ac31911293dfe2778f349efb09ec1f64f7b810211d239fc6110e7d3de62d581a310453dde2da86c09eeb1c4c55c4f7382c6006a7b8c15b03853dbe2d68f6d8c161632283c5070ed53dae2f883089ed316bc20847e189661f8422e4f678a7a3bec3f084b29ecb1bcc4014f63864a03a278cc0b70a023c627b0c4e5088d3d7e02f80e89ebb16cc209483d882e20f27adc50d0be20cbc3764f59823a01f603e801a852300f41484f5780ba03a22f5c5eb0b193d562f9849f04fe110c79f81c89ea714740864f4d89d203c27a5c47b10793d262d484149e7302d479c4f4181d63cf606380ac9e730ca40744a0f817212fa3ecc2bf057204322bec4e50dd910de26687d9086d113e227864708d90a562be86c0819b033414a441b883611ba414c0d31051119e50784669e6b100c25a87f788aa1f863f087f69e5701c479547638a7a100c3b184b49e6702e43604f2f8fba3bea795c0891e531e2c7814f1f8a1217d441bc83708893c763ff88450e193c6e02b801a852b0a540514f198a8e12fc40c8f158b661042779c5450abd33b628285608b333b942cc826e94f3032c051400f801e201244bc5a9082121060ad82f4907f18540f1483d8896119a41dc2af03460bca41cc29305d920de27286ea906318dc233482d8b52104a01cc03909d520ae2d685af0dca139421f4829819a006a412c45508ce1eb43ed4357826e0d5a3c8c6c70f2120762a888968283168c0a04813826e29e2319c1370c65203e0bf8cec901b061c78a4153825a054a148c1351de50a3e098828e851b04c4146428b82620a420ebc1310515055e096815682ab04b40aa412f825e075a204c3f90811102e1fc840a827f04ac09f44b7894a12da259c4a5096504462a681108e1b152c386446b8a9211aa233c54908cd04f6095813c8ffb20343fe474f906e1d3a405c83d10611f1e41e87c68ebf20f43af4773907a1dca3f0c82d0fc11ffe41c87fe900320fc40047dd907e1f72401c84110051f163e2882a90131f1440e47cf8f8a1f3a20cc80b08311fbe40587ee8edf202c3b7475b90161d6a3a9c80b0ea51ed641487b48ec320a43b0456f907615ba1b4c83b06d1201e41d88248eaf20ec3ab456f901e15ba402c8130add146640485189007201428c4801900e1462266c80109991ffe3ff84cc8ffb200c26647d18ffa133220cc7d108313c2e2dd8159825a0562783c0f7018a045a69dc50d1a751cee18e873a87b704d41ed41ff826e07fa782c1351e991bbe09b86ee80e3154c0384f038aa63c1277bc1371e05079609b81e488270fec20946ab89561aaa051c4ad014505be09a816e82e304d40b841dd826e07722afc54f0abd15662a7855882db04d40b6416b826a05aa0b4c13502d1131625384c4897f129c25f445187fe1142207c3fb081d10461fd841088df154423745618a9e15820efc13703bd078609b81e088e31544238446d8aa211b2239c55108e511d62a884748543) (q (ReplayFast.packedGroup 6 0x320c0f6881f18a130f60f881f919063144516c1e3126315cc411492f878621060a283bf196a407c4988cb5079232aa40cc145077e138427183dd196a401480f8a2d0452210211cc1f703d2426a114d01f062228b20a2c1450452041c83942298aa60efc0a28229125e0aa415682ab212a0edc16983b905d2146c2688819187e08e41f18c3c987f0f8c625423983f6008c61f81430ee23d1c64b823902a9325e1f18c62847307ec0a985bd00620f9411c8ca7049a30aa61fc58f0b46168420a8cce981741f40a1492f828a42542718229028a0efc270855307720edc179815b1f9908a60a284e109a2425c11482ad0dd108a61148145077e153c2a983e3195a402464b8261125d26be830809120aa063c0bb8c0a845305141df84e109c60ddc80f82f1055641cc1144145877e051480f8931862608a62a782291262048c1c5898e9263154c498837f127908a62a78553024a047c4e8837f13f905161df854f0aa608a40a283b7062624ba0a2c22905720a8c15b82b518a230fc6548ccd0046026c2d081450eee1d842a78553014e0494116c11f135d08a684c82b518a2427464e82b9077e138426890010dca08a42068cc884530ad4628909d193a0ae466685a1054632a435182b7187e026c01184e30a52028c28d84d11032137c37f81ef0d6a320c258813703c633140ee8583087608b4114909f808a006a84ec1f503ce426e6648a8d190542662a983bf076e0c5484bc3bf200142561e883e3195942462a9822b1e6e4242849c0b5125f424c4978125135d424e08f81231299424680883baa11f0b94846c5c102d50a2e351828aa1172ab43908aba9f9b3f34390872d14c94226445888900a942162d59084a10f08ec1dd50858376208a82ec1af20b941fe293852906ba090c7f1901ca013138427185532011307660e907f1895420e3bc87530095420602580a70ebe1d3283fcc13032632ba83ec7530ef141ee2fd857b0c5941e6601872117e93fb67f6854f16fa2e2c38e8b82a0ef17140b74feba0ba3faa5d9c5510a9e114c5d98bc108fe2e5283ac6371995302683a8c091892063c6084c09832a06246045075992e312c0c58c12a0e7138c26880eca0e32d345a4506f82422172836c57f02ce006a835cc491822064c65050698b8205ba7f9d06907b23fca834cc9b07be32aa833c0370066094a800c54f2002414c396871517f541964ec840313a9407e2a9901f20ca4064809d01313c5419680f855313962c74831c397161d418682f8c97189205dc630505fa0be31040c48c62a0bf05f40ba8c4aa0bb170482dc03702dd4166303812ea0af1c74582501189c2138c17a82f320223f6282acc0903063102829c54f20a64004602872117f1414e2a78b8b16fa1c645c350418aa22b74807cb8b0c7a2db2802c553200a41048079016a0a317140b5504f8a9e2c3457f8719161141362a98b0d138a0e745624c5f96162c1c3978b00984305cc6598191031e33448148c20986b05cc6168c230322063c61a9029180d30a662f8221042a30a262fcc250436317a7efc4e109c63f7a825c03d02d1412615e83f4a0834124802d005208141262a99017139e410e1cf8b38a06340c46308c1102f23122818d03102ea05fc60450319816062c62050178aa62b7c80b87c120853fb62a7904920623fb43968bf6a063153c3959030a0931c4438a8feca08f2c1c822c7130e222bea821d04313760e144db504387160e7455f50418aa64104569838b137141062a9837d06fe271a7f7c5531f22271c7f78ac6a07f1cb481ec715160140ee2a7903b16021c94585503b8e2640e63878afca06f153c81a47c18a52149c3e0503595ae1c4c56f5033989e326c0ba8c64983b30740cd818f18a9307660e8191181140c63948b7ea037170480d4c1f983e3052817c03702d932c66588caaa05b313c3818c58a05700dc0b44c1f8e06307a814c03719ab17040b64cc399aa330c37f8cbe99631c0c6584cd58e061c0466a4a3198ca1c0c6374a2b945628c4620818d18d928c60c0817518a928ae6248ca102f6318250aca150e261c3c52a4a1594c21c6452b49a7805601324cfc99f134e0e64515499f873e0e6c4cf49a1942a26841cf8393146126862a989a7072a2682813ca55204b1c4c5314fdd8a9e295c532889114ba1c647ee8a609fd73fac12b41d383a63fda808c55306920ee27e6c54f14b21c5452b420da04a40441068fcca023404464e50259872332c1058ca6a047168435186b0a03f154c80f902187160e141bf89c8a03f154c80f8b1706fa273280fc55306f20e0c4e9501d8a52149c27084e30aa60d6417983baa03705b400a858c945b154c51685532036268c1cb8a3ca037154c1be837f134d40661ce8391139d405e2a98ac913760e5c56f5015805a3f9a809c38f16713f360fd8223043e30ac7e68c60a02307ec107820918623f34633500f87260e544f1500d806e402e2e2816ca0130ee41db823105e5401e39a871f0e562ff2802c55307120e1c1bd89d2a00700b40ac50018a9e1c6c7ffc7330e4e2ff27fec6671ff716e42ec4ff986920eda7fbc03104423f9a11cc239046e30e277ac5510ca619643818ef49fb3154c7ec83ba9feb00dc00d4ff387aa325a7f8c31f03853fbe1c78ad287d70c7c1f54a158aa628545118397133928b651689a1071628c27f6c54f170a) (ReplayFast.packedGroup 6 0x137c271801b03c607841ac8c6d04820112115c82309c213442d885b50dd2330c829421788c2044c2a8854f0aae2d9a0d2c1a504f2085c0898fec842f09d40d241ff821e278a0d2c5290a4e06940ff837706b6401413d81ff0a52149c0d2837706b640141e3830f1fbe149409a84e109c60bc414b89a91342181c61a821718f631140c7822b0322303c645863f0b4a406a10bc5290a4e0ddc1ad89a1042e1e3c0488c1d108207b460a818f195521062a88c4f18b607c419b8c5915a62b2c3488637159d181e0ff85290a4e06941bb835b200a0f1c18784e109c60bc428d8fd08a4b022c13d89a11e0a0bac2b8882318390f1e2a98f911fde33347c78393162d07fe0ff81a50a4a0f1c7ec8091010e30b427184d1180e03c407080870aa2153c04a82811866194c2ab8c390cd22622292c1ff0a4a0f1e0438c3083ff0694294852703fe0f1c292835b190632d40f68c51036230f2292c1a507ce3f621e3c1ff00ce069427084d11082181c4d8821b185231ec2928c8f135631141e3840d0dd90f1e1e38c8b0b72198c36e81910b2e175c40b87730286007c4d9452580ce06944d88c29026a086c63f8c7b0a4e149430e81f90cba1c0c30d8c45033a1f347ee8c8b033626ce0488c0e8c0f21040ff81a50aa2194c60f822b0c0e320c1408fd88c0f084c4d981f118ca181c62749b3983e31bc62c8607833a181a4d8cc931982084c0f681f118e2316c66989ab833a207a420c841135526b662f89ad15fa1c5c57d49ad8e321c7458149ab9356153c57f9057161926ae2a7904516021ca4583484182260a0481b8adc8f1f154427084d10ca61a2c376903b209d1d162d8827b104507fe0d281130a9e2a140ff83e70e8a29dc53782810e3a29c23a2c0670aa2138426887450f1e086c6148c7b10821bb464586dd153a18f455c48418b8206a43e6816d0f1a311401b818f181d1e3e649821318e21e3c3e681a918b630843c647cd833a3cea3c7ccb30aa213842a984d119a21bb436e8a9d00d226c23a2c5510ca6307c13e868d0d161e343c78745042631ec0c28c8a8f1f21048068c1c8e8b137c2688f23087e181c6378a3118d62ecc63446078aa217143a241ff82262a140d28551190632d40ff8c510c0e086c1098ccb18ce17140ce87459262195a303c55114da29dc1408653135507fe0ff8cc90c0e01940898a850aa204ec2ce87cd14da29dc097878f0e8a0a0477a89aba0ea29c23e6c113150a154410d82131996319c32985c504fa1a2c32b878d0c7e41441878c1c83ff307c0ff821b199507fe60f8ccb0aa229b453b84610c6e331c3498a70834b12bc65881a509c213440ff89a9010e1f346178cbf135a26ac310903b06461bb47f08cc10e160a0458349ad844608746608fe318c91f3604381ff196206944d68c370f9a088c10e8cd31fc631ba3e6c9ab0f9a40ea4d6c087034a07fc4d48cb103f226b44d58cc3205a16d47be49ad935a308c79b8633184a087c61c49ad844608743198c5b1e6e31c24d5c553209a271458687c1072e2b420ffc527034a14a427084d1196a332438181ff03f218cc0438c5103ba332c6188f3706b2319c15882a504421ba482741ff8aa2154c53a8abb153e26cc31e8069199630c430a81fe9353154c4d589a914ee299c1cb87c114d126ae2a98a7d136a26ac3e089ac94fb0e7c1c9839915061f0453e4ccd8aa63fbc7c78f911399331615783589357154c4da89a9073626aa658c1a50a52149c25781dd06b2044c294854f0aa6146c08680b5056632be6618cad96fa27840908976993f18f45b54c1f8aa21a1c32941a5895e0692609c9a3146e04844a041a598263cdc64f902d034a04dc08984e309a23c9c0f08c970c7e0e8417280f1183e32c40c780e11281327e6098fe31e6e069409b81131e4e325c1d082e5208228ec6108c5a942b28545324c13810e304a62ac55307760c5480e4c1383c2160c09b8f27069214a42718091182602c405141a5834a06c413d9090834b154c0d2827b07760c44808492f97e62ffc1f1c7131801069627084d1034a06a437681371e4e07841a485730b020b2479982ca8227044c64f83e2901b14a42938139026e0d72115c22b18fe07bc65f422b83da07e464741458c361632089c14506e6044c497412d825a2032089c113062205141df85290a4e154c28d8373021a08ac15383bb06b1044e0a283bf18aa044c115828282273f340898c55028a09e40488cad07ba0dcc60a8c4f02f23192115c5290a4e146c1b9810d054e0d64115835c995b05142948527056a0a944118f8906b932a614983ba822705141df8113193f0dcc0a241138a52146c0898c6c992f05ac2bd81e098db14a4293855306b20d74172908698c7327c0f98cb698ab05141b9892e98970aec0864c418b6218c240cc1e7189d05162a983bf10320edc0a28315200124be1ee83e5193505162a983bf10320ee4497827102890f8e1ee83e3195505160a28ff2987f32fc64d81f5189d304e26f84e3213d26be294851b021924be7e68553077e20641dc814509c213447f99009046224bc42082b10dd6425a497c8190aa60efc1dc81451fe608c479d89af0122318c625817918252106420892f18aa05dc636492f830a0644620484198c632bc0bd8c4a9033210440c8173028a24bc61e85290a9e154c28d9093021930f661e8cc9151a)))) (q (q (ReplayFast.packedGroup 6 0x2145064c0f80f23c0a604c0710035283605a8a0c980f2a94262405b80be142c02d80ac976704cc1644b91874e2e425c6c41d08810d060e58340962f0c5c13d8a7a95a305840e34acf87060df458b4801a04220044e94acb9dc236442588ed290730eb441c4a9f9b82243c7184a9d9cbe3b240f68dea867b35946a581ed1aa90cde19b8e531d320ce47574337866e392c19a8e36866f0cf419b8e969507135c79e4a7d80e6058c4da4a75853229d253bc5730af617f253ac0c3014529c67398dbb03f23a0a076c4cf09ba03b2537c4d51a7929b613c84991e6929a609c813505e5299e7398e7d0962360a519ceaf1d52114c75543c994660f541e483df1ce128ce5198e6707b23a72519c3cd078639924dac41d008920061be89b48883111c7a4844080a7129429e880080a301440008052946303d47b2487f864a3d5a352c2d105921a9415040c790fe220400d405b818e016c07547a181f60dcc3d04a2b8a8e03ec1b9850381720432248c50309221562507c0d1076635024e2c4970ab2134c26b846f0a66045225ac53d096926d61bc837f139920ae2d2882a867f0cac19f49b3870a40624d8c489171926be2418fc49227032c08a490f83ce3e4a480c5451f3123f62e28fb6845f185411741418256050247bc1371e4d23ce06288928a3713ec28d400d894e0032412c44b1049227607b8bb089eb13d4278890c911f0dd405a80e901220fd2420c0b50e7514062a385008ba71df442085d2911b0ffc2c183fd0afe125c4d7846e8a870fec27d8543141d174e1fd857f0aee3ec477585f7111a174c4938913120223dc2e784031daa188c44e45d38ba61c8c47f45d38c3e174c447872311e9223e20187231221174e1fd8ed50cfa1c8c74188f504f6174c447488d8aee15fc2fb85870d820fec49088fd11e6248c48784030d5e3b5c2ea86dd111a0c7c75246fb8df614da330cedb1d0a198476e49af80f6194423649ab8ca211d24d2c1b3104521062c185770c59203e6728841101e367c0c58cf69007269448a433f84fa17c40e3433b8f52200c16f82dd06760cfc0bc8da6869b0d3429b49a984520fc247cc27d07e923be19583f491db23b423d848511dd23b647c847f11d914062808fc09283250439989a18e4224a24a0c8e30e3223aa420cce51a2236fc0bc8dfa90330fec1fe8f848bcb16342f2880d8e521c744964149836a05223f1c1b51e751f0628684a907fa1b3406484ea8f1f04844394607823e21e22f2c5e50b1917ae1d183f08bcb246c388891e8a9f1cbc38b891e8a53236420188da8a4f07bc0f18e3a8a37150c25f43c78bca17aa11cc6151f3508ae115823918fe07cc622423983d22062115cc9b189207b463a4229895e0e8c54642178ae215ec318420d987e08340f981f91949083662481f718b1044e2a78229034a044c542822b078e08e4406820d0a52149c28d810d016a02c4303801b0f1e021401b809320be40cc42082a7066207cc1ae835918aa308c121821718b51e3e2a781a502262a1411583c7047240c460482a718d9153e0d28113150a08ac1e3820d0a9e28dc2a88a350f1e28cc420478f82260f1c106854f146e154c4d184e309a2024c0908941016a03aa114c1a502262a1411583c7041a154464d8c4903da07e463a8ca5095e07ec114823b0482090c6308c2b194e16f4018878f182240c400f8a3d146a055c31b84610efe28e442087730d1e050c2cb8ca08f1f06940898a850456312464d81ed18ea07e465284af0452090c65382411856085c0498840845306940898a850456312464d81ed18ea07e465284af078e08e40ed880d041a14a4293835913420a6414d82290f1e006c03987c11fd600dc51547c1a06241ac83687e28f1f154c51e89a3073a289226fc5af08290f1e0d28113150a08ac26f8c9b189207b40fc8c75078e329226fc113150a08ac26f8c4f03d207dc62283c718b1137e0d28113150a08ac0f981e7187e31fc1e3c4af151a0eb43e0420d834a044c542822b041a08e62a983b7203e2682106c113041a08e409c8299003626bc05a86068453154c4758873073a22fa106c2290456044c54281a50a52149c2a980570382057401e83bb1342401480b835b0dde083211cc2290456044c54281a50aa60b2426f878f026e0eec11d81c100ba015c3038c16845305cc08985290a360c94303810d054e02c41e38113150a0694294852706b208a411c43c78a52149c2a983b7077620341ae81db0036015c1e342398a52149c65a8c9d06b208e24d0cc51196a07cc64e484198c6314a31fc64b0c921632292c3b902b60bca26fc5270a520d740898a85034a138427185530f1e210417983b6845714a428d8c4b0c7e08ac0998113150a0694294852709be1384271855309a226bc07882af058e02c429281a31076181c3c783bb076e0d74120909e8f1f14a429383590f1d181e2a785530c0d14960d281130a52149c0e38525108212bc546823b06b121060898a85034a14a4293855306ba1e3c7ec815b076d1e3e27084e305e21e3a31fc22b028e04cc0898a85034a14a429384e109c6154c0d081b7210a26bc16380b5055e18fc1ae82f3076e1e3e80f8c9d047232d231fc4e10a4e1aac29484df0a9e154c2928611151a0d6483f85cb0b1a181e46f906f10e514962a78553195d08ae294851b189608aa1e3c5290a4e) (q (ReplayFast.packedGroup 6 0xa2e04d828a99eb104467a84149e6f16ec0ab4f3389ca1b92793c5db1f3e013a77cc5810c612cae25880250d6b026c35186b496531c9c5e7434186c60d023d6c7ad09692c9e02c801a8f5b1fc43d6883c89ef13dc3578f66963f2ca459587130e1e2c7c3be8b269deb0e5431e86f50e19111e28484469dc31c0c3808e5e9dbb04e409a82ec95e31c5c38c8a5295c71c743888a5695c315ac0ac447d88fa121c23c8af088fb2b8c23e8ae0995f392470882131ac5055e0ab8fd30bad2afe03e82411f4927ce65787250e5e2e0a4e4c3271ed526de2018458870702d47b1438187060e044e4837b136d0e061bc838113710e0e1be838293e3168453a45fb826a04dc129438f959226ec1c78abe8bf317e44f9863b140517e631e863913e111262fd85f90d9a11224fccedd13f23aec32d8ebc9dbb3afc76186711d8d3b6e0438114921f3b6c7ca890f1c4d3b6e6db8dd703d6369a76bcb0115fe1c4476b40c39b22030c1504ed785022bea2e3c0b5141a171c1644ea5874a0ea41504e9d831e060c6cd4c938e222bfa205c01d0b2610b4258840b1926176a74cc2090c8138de06482f09c630e84191836f07dd372e2df86510ae617e26dac3a704ee0fca379c6f306ca0d026c9c0c51b2302d43dfc3290f7d362635e85a50611352e06881169a7b07841d181e2995719bc35347cb847a17047824145895212ac295852d02891ade2cf86b6881332ac5bc8b7f0e222df2053c45308561022005c00b014d1ade25881050f961ada359c4b1020a1f2c359448d8cbe118424642e789ae0b9c0044bf396d22f443908bd889d72fcc69e8d4b0e5e1c5c5bf4009801205bc02084ea99c7338c6c48afd0e4e2b5a6c4c72d0e4a2b6a671cb0915fe1ccc56e41d383a6050a53fc98f131a1c3c4c54a618e4a1c644cd443d8dc610f42ff4a518d460a3a0a0c02102820132525c5970285291616b8ce2929705dc0a1448194c229542a28a7f14b629146c4894b14c229547758a4109f224047d88a4b14a2105c29e84030902036c3a14d898a0e2954530d02514c13556326869c88af1f7422b49c5892e271268cc09b014d2fce68c8bf30e3e1cd45fd4bf397e61c846004d4b9a7a2e1438c8b789a7b1c6c398873317ed34666578b7a9a23343c51b8a550e62294a687cd0f0e5e1c9452e4d0f94b633de3948a6099cb3f5c0284141a0fa050203ac49300e9338e7a38765200615ac1474cd38e4a1c3c3918bf688af100c22b4cd181ea03041c78110999f165409684090f8e1dfa662c2c11989333607b85470172343a665c61703c5332628686e8998f00c41038156998736d46e581811b31046607b8118938b01e44e2851f0a4611bc659c4e7022932c62d285fc994f0e6c0a68e1a91f30cac47c4ca1894233b25bbc61903c12b3e65082cc9227244c390872d17e1244e5ba871316ed20ae65987130e5a2d62400cca70e5a32c23b1cacf1001144e284882a896b13bc25a40fd81fa244a017c513005d1206240876299830174844446788f2119a41dc1b910751d0e23c87428afb134c2be4cb58876104c2d986ea986330c44cd492b8e4224aa659cb570e422eb2658cb870e4230120afc15f038d32be5c4871d170132ae6558b8b0e522e12655c71d0e262e0a654c71312ed329e5c48713170d329661889950e52266a618c71d0da31c4c4c9448b85fe1e421f1c48b0e520f8a245cbff0e3a3012241c48318622d4a241c48b09050a7e19183ec82cb0eb40b2829e8b87170c3684b0f87262c3a650cf77059132767648e4f03d639f25d9c139176505960b2825699271f1c40b4c15816230523c4c58d1dfe1e22618c48b1861323e1388d188907120c5a74c8b80ce18d440e8b6694170c4c5054c8389aa3d323f3c7e70fae31ea618c47f16d12af609c813305920b2c0528c308f8b007c2ce814287070e0c55e41018f8a1e1a057c0af02012b3e1c58ace928b05fc80a493f927e01a44a24a7d80b2034c53e4c7f80f6193440e4c7b882e11e421a4c75807a05ba56ac39315bd0e7e1cf8ad498e304844b540338066006a53ac01f028504060808a748cab147c32a493192620782292c52505e12af61c38abc98df1514630483d88f220f2636c49f0d4131ae1ce906298d330dc7d44c6186e63182633c5af082502de28083fb016d31960a68afe8e83121c3a04c638c3a116a228c61908a1318607d810c98bf16bc2d2843e98b70e2c1c18b2498b305740e24c5586ba32a41ad4c5396320e745bf4c5189263be2627cc4f166a0e2c5a14c4f86fa0e5c5bf46fb8b0e160c1ff86fa935715fc1fe858307fe26aa61cc321111d21fe05a887e8b8f06cc18545198ffe146228dcfbf059514461ba83f489f705a40b580410b8d0b5605c82d488bb040c29b42d589f60b5478a851a88b31164288845c986730e46194c4b89aa135c1794c498872225a622c4d509ae0bc261fcd9301b6350a360c5730b021b0261ec0950abd30e606e80e119c530de2d98414980f151c15e8c06986b134429b4c339b12036c68f4a3186ca258a2a6c54d146130c63568f8c985f01847aa407580ea0262616c137144222447b94c2b98560e5c1cf8acc98572d0c1c98b009853151c603ccf5180d30962d686c098470dd47dd4c21883e11d260fc5470a6d3076326807b08e101fe03f801a898b151c2624c1581f20332608c0c51e06) (ReplayFast.packedGroup 6 0x540888121018d044631e839510f2246c48680f500d214fc0888d670ece177c38084b6891702fc31e84c9099602f477a8879108e1fa47a58876817f29ac24580bf0f51122e19187a90d8e3bd4422883509161eac445827b0a211eae2c185870b1615fc2bb83750bca1c4c1fa828112451ea6460871311851d263be843505be181a37dc019002a031e38980c685670cb428686cd0e762a5c15988948c0f239c46f854d8e2623aa21ac4350a9a181c28388688c0f10d4303871510d9181e283854d8c0e1a9448f44558a82129420184ef0a9a1f6c3f884550dfe12ca352c715123519162a984a90a8a03dc37d46438e3e1cac49646078c0e1cb409188808c0f1c842a98435077e0ccc43687c10ad30314783836d86da3c0a21ac1250efa10d4266c4c1121910d62c3858b0aee160c2bf83ab099a1df42f289150a921294278891f08d223c420b88fb089614f423c852708ae1c2431e87d1017e10d2293c40309e21eb441e80db0fcd1336266872d023e1df443c44cd823e2202234c49f103110d609288af141e2302219c1250c0d101e07d83b6880b0c7c41143f781123c0a1d5c9090756241c387890a867715fc00a827506750eae484877d120a1c4c48543a98afe005436680d10752283c17a83f3067709ec0b642df865a223a16ecb0106f62d0a144c37106a90a1e32185690c89053e0a7880117f5073e52f872f14b1053e7ff8b8b0e4a2dfa094c4031efe11543ef87d701b610d2007c3ab001e04a476b814f15fa07361918510829f0eac007812916021c3c0a7412982520ea41d589c5039a073c14380bf05121df458142899942128424d8b0b15e63ec42b08ae515da152c3638af709da0542143cb1f19422b0a142c54902a1073e0e6814f07562a243878b06839b053c1d5877d039a1c4458541cd8e46053e1d58b0d001e0eac0a78afe82a311e420b84a50a7a100c79787d0829f152c09483a9075627147d88eeb158a2bd457c8ae715de02fc36384a509e214f420b840308f21f443fd84cd0bbe1f4c3f484b3086620c436b8ab4825330e41d5895b075630e44ae800f12aa1c3c38889591942255a007c3750252053c1fa827b001d04a60a8814e81c704a40718b0a82a30c7c00741298e3204a20a7c3a907562b1c3898ac482531c9458640e38e262c22017c0c5181d005e675817f1b35003e1d283ab06ee003c1428579109a221445d88a10a961b1c37a8375114e304466688551156105400b832311661c3c45b40178a7a13c425282ff017e04dc0998129002e0b4c55e86a50fe21fe405287a90e920b7416f80e305120544024833b02f200bc2028dc8801f0b4c1d5807102d20d7c2bb888710460dd41d583a51146304442b80190b0e3a9466688ad001e0d9445c400f91520bfc0ee88a310960fec1fb8469050e0a242938d9b1b4e37440a8814f039e07342038405001d149e17f81dd0b0615dc3d585270c623a823d5c5830aee0f9c318890e88d338d46e28e9303ce0f9c730428598222ae469b807107560ddc666837512b6288457c80bf05fe2bbc29e8c1701ee2bbc3638071021a1514795801b15fe3e740518115181e3b6c142806715ea0b74225847b0e3a1eac2348b050fba18d4631869c9a6f0eac5864ab986ea0eac55c87250e261ca45858b0715770c8c6814ab995722c043be8a8916161c8c5834ab98e1e1c4455a8afd1dae2ade19183f4956b1df45448b0295672acc6c380e119bd2ace06e80db1a352ac60388f28955b07047c081c8955709d41f847438a7a1d0a553c1771cd52a8e36685f106361bb2550c327038d0db603b83b486bf0d7c550870f0e2e0db45448ab295430db41af8a89156a1c8c55d44678d8e0e6c233435f86be2ae45508ab10e222ada550ca8906d92a6e09a813303850d7e3be836c81e703cc1af4a99835e40a2159c0c905660bca30dc5210c352a5e06480f11b6a40ba365c6cb0bc21bb2549c3a7205d2a3e3508f6f0d3d0db6547836d15261c4c3948ab495272aec38e8ab286db3dcc1b68a84952302fc2454a8f9ee62a145568aaf0e222aa41b6c36d0bd525462018e6882930524165494f85020fca3e1ce05031a37d23b7ce9d19e517ae1ba8d028ba337dc6ac82131c4d10f6172905086db10f43be836c887b10f47b98a84893b0dc413b443d86460db61b68aaa819f05ac825857f019d09de13b85ea86db3dd47b2836d077e141c198436d9eca15143b5855f151210f47d8876f0a8a12743e185d1150a0dd42af85070aaa1e34207836d129e1c8c4a88a8f1531253e3c6894f152e2a3e0248d368edf1dbc55147c395222a4c3918a8e86db0db454d474388061d0a3b7caa70e2e2a821b6c78d08063ad41b687c30ede34dc02481269a6f100c0498d369eeb3dd41878a849eeb3dd438a871b156d3dd655c872715752aae5558f75155e1c3c5564f758e4a1c6455d4aab95563dd455b4f73a1161cb438a8aae929b08b44a64f659eca0cac5428f7315761c843be8aac9ee71cb438a877d155d3d9e7e186309ecb3d9418f8a850e2a1c9c55c4f65956e0c7c542871b15753d8e015842d009a3e7c2ee4f17842600c478b806b0eb61e12313c60b0c4d3d5e56c8afb0e422c1a7aac23520153d362dd81870bb23f4c78b4f4986660a82667c1870b7610b4010859b199e04b43118fd4820b00940824a458136291279ec2d30541))) (q (ReplayFast.packedGroup 6 0x1c6c38a8bf88a9b2ca45e6454996ae100c5ba45438d9a0eea1a6c34f06990eae0d383aa891b029c21587c90fda1232017c8bd005e22bc38988b8805f014c0178495117a33b445a870f117100be26688af0a86229402981250246215c017886e8a8715fc2c188af00a60ff41ff865108da13cc046854310de048450688568a87014c03c800f02310dae183836b05a63d2229dc0250d6d0b9e27482e6871f0e041c744fd8652282227cc59f1655029e2cd80a680eb016403a433b83d60cea21ec249087904162cf810489eb06b484744f39356014a266c88d00a5132e11e8f050af63f220b2c5fb02c9131629e8f7e897f015c64744b7871631aa232c0b9180d115e2e081af1526417221bc0df009d0eae01b8f54874b137c27e8f6886df092c7e7433b8402019482c42df85be0cec6de81811bc10cee0bd81751d090b7e7108df9031a367214fc2df053e330c0be81851b7d0b7e16f87c3031206446fd42df9b32365c0cb8d9e853f05d40bd8aa6822f154c29b84dd022d089e1138e23041e353a113c209040e35b20f2c17504ce1e643ba8f451dca158c6634151848a0792094c9e113b21abc4ef406987462aaa029c12900d2014c0a88c39096d054619d8a890ba504a60348129053e089a094c0690da62502029c12900a6054416f864511950b7e0a882df067710dc03442df85be135c3b542df825201a414f889311ce1c3c475429f80d21c9c38d892c84ef12f416384be82a301a438c8725125904a6232806980d215140948f0900d3054448f85870b1615dc2c1857f02a201a42f2891480d309dc0a8829f11be014c465837105be21e409483ab0b0615fc00a833b07460e8445780830cae23040b880691aa2053447c888a8677054414f88df00a6232c1b88fba84ef054414f88df00a6232c1b883ab0c6e18f448a8277115d0b7e0a8812900a60eac2c1857f002a0b7c3be88cb11be03fc1d287bd1762247c46088af0cae05c431e8ca7111609ec1958a7285bf04a43be829f82a21a940a88129123e3284321892482a304a40a882df053e04946c9886c853f0cec2aa85830b0e162c2bf8577053e1794492429f91d60e94140829e8677014c46a42df85be014c38988d085bf04a40a883ab06de0b7c1d7833a86df1c4c31e8d3f11710b7e16987130b0e162c2bb85550b0615fc2f280151a7e195c0b888b903be0e94653892311220cac4a74151825205441b7880d0246238409082df10c90dbe43d871d110505460948053075611a447684c502a221c4441863d10de1c8424e887282a30eac029812908d223b41fd81210246132c225853b099a13cc1b7815109ea21742808eed11b614a402384570faa31ea27ac281063229ea0a8c1230242054427c88ea82a311a40908123099a054426544cd8a86235a265c8d905be21820a8c121099a13cc09181210a920fec42e88bf0a020304363815111b5131623484cb07f6048409184f511ae236442e844b0a76131227ac12109ea13e22a1c2df10bd13e616f886c89eb0484266c71305be21a2265c6fb1105131641e85010fca115c46d436f898a216a14fc36f053d13262848444898b0b7c46443f3865a0fca19dc8c30e2623120efc1df0e421cb449641df8a9a239a094c12903be141c48b41df80a6233409481df10fa048c61c88e283bf23cc4d088e282530eac49381290916245a094c86711fe112c77589270a86226c47a8f8b1222189420b847909f204a2029c33b00a6077c48b892709171c4c49441df9512077a19dc48b15120cec21bc91b0e1e247a19dc33b086e12de090872510d1122e0ef833b086e153c40141df8ba6077a21bc43708cb22043878882886f0ea421ac4350e1e1c9448f443592361c6449643f79c8e38b40f98daa875315143b5855f09ae0fda0e7caf1039d0cee61c81df8676077c02983a912421c6c49243a983be014c1d4871f12510ea639881de86772a2419d436d817213121a0c37b06810cee02981df0676250448b433b8e661c6c48f41df80a6238c0ef822791be23ac38b8a8911c1077e0298940818f306c21b4053818e014c3a4877d10da247c49683330b0615dc0f1889f0c620d94481862506ea392c09081cb1106227445e40c780a610d447540538efa10d402988df0e26239a05fc36d1a81014e05f805303be1df42c185870b1615fc2bb80c7044e22742f288b0844f160c2c3858b0afe15dc2f2887a818f006400a80c7001e0c8c4a741df80a602fc3be8879113a22ba029c1df0efa0eac113833b024223ec266844b0d8e02f41cb80f50dea152425284f100a61d9c42187d108ca334219dc77d02422302113c31903be02fc3be8121115e0dd45c841df8e921df443181118e2621a205fc7490756160c2bf81fb0c7a195c05f833b0916019c08883190751044631e83950666161c00c82a110b21b1c77a884705de04442c1833303f6077c1138e39029a0b5c428831f1c81122e2c1833303f6077c2c380190afe00547a082a110b205c40888e391be60b5c1918e40867715fc2c181fb0cae0ccc0ef874907560054427808300d2355c088c1cb10a502fe2bf858303f6195c19983ab0c7a0e543be8015017e020c088858303f6077c2bf801502e20ef46b48e1b04263952088c63d0b060ccc0fd81df0632044406e8d5f1c82084c1008e09067639ba088c48b017e13041ba84f50032) (q (ReplayFast.packedGroup 6 0xd7c0fa8c8d001e05cc0c681750316322462e8c0d026a170482e902f006604f41728254801f129c26f8c8501e21684005800118f2050c3bb876105460adc63b8c3b013612c4054400b98fa07cc1af4001800231740058c7d001e31cc1e981f30312047409587770ee61ed43cb826703f604ec613820b19022a143c68457181a038408b413d895612a42d28f6c8277170463e8c7307a60f6c78282d3035e0c140708c0c8257003c6398189001631f40f9813d027e03c42ce8c8c823b003c6398189001631f40f983d31912165c09f87730f2e0474646867304dd04760078c730312002c63e81f31912165c09f87730f2e0f4c0008c5d04de099c32c866703f632442e28f2481e3129c01384df1909003e0008c5d026a12ac254800f192217141d58c0d003e063c09583bf01e2182c2c6858f0b4a16b40a18c89192a1ddc36d87b501c20c32078c12b077e000462e800f19220eac606818f003e04740058c7d0d6e04f43bb87b5027606a4078908c8277002c0008c5d001e32441d58c0d003e063c0958c7d0d6e04f43bb883305b61ed464683bf095612b4644813b190a050464a86db0e0e408c1b58c768283129c61b413b800231740078c910756303400f818f001631f435b813d0ef209a4646842d014e321c0448c2700560502095c00b18fa0f540008c5d001e32441d58c0d0b8a04d417b84ab0952136426d84cf0256182c2c685a50b5a16bc6448c950dd6321422286db085a2d52095c00b18fa1adc54240f185a60552007c00f0c6a04740008c5d05ee14ac26c84dd099e04ac3858c810276069c0d482eb08ae309c23a8c0d01e2063c070893e834f133c095813b05ee136c64486ed03221b7413d84808257002c63e83d709b60bdc26781a719121bb409586dd1711069e31a800118ba14ac26c81a905d611d40eb412b89b60bdc2678c890dda064436e866314c609f4600400f89b214ac31a812b001e069c0ebc11d0002317417b84db099e075c81785c119121bb40c886dd14c5075e0058c7d07ae0474606818f147a2934511863b0502297a0d3c00118ba05cc0d381a9181a322400f85970b72292c3bd88090ac905560708304801f003c09dc11d001631f40008c5d07ae04ec0aa85c1035240bc606818f142e18f451a415585ee136c2678c890dda1b7464f8ada827718d409d400f8c6a000462e82f70a56136426d84cf001e11d41758c890dda165c0c886dd0b72198c2eb8481102e069c3b98a751819003e3858c81023a000462e82f70a5e136c26e84cf02aa04543de800f007a0bac0b4863d0c723224376827d0dba2f520aac4cf0a3a157408e800b18fa0bdc0aa863d0bf227bc2ab835f190e1a4c35b4155899e14742ae84db1dae155c38c871d190e270c4e086950dd904ee29584d9025711d4047846c823b09d40058c7d000231741188c81078214bc26e8233023a309c11a8c91009f043c38589e28017041c0278c3b004603740488c0d031e021c613802b00961d34095875f001504ae095874b0e9a1dcc0a189f10ace32541b482ad058a31dc04d8c3a809f31cc1ef818905ee129c26c84dd099e013c60680f101c2045c3c681f5191a137c0aa8c85191211142168942822f303400f8c7303120bdc09d81c902aa32343e281f50ef2045c3a98029009505560008c5d0b82007c25384df0b4a32142d181430eee1de43da8753061a01443698423085617dc3478c86822f062417b813b027a1ddc3b987b50f2e0c1413382d303f62ab2027c00118ba04d425484ad1fe9001e2168a408003129c10281170ef21d4c0278c85004e001c16b8c77027200040198c0d005a0552000c001000e0b5c63b84ab05a612b4150834318fa045c0278c85004e309c0eb809118e60f540f9820703c9075e08b804f190a009c61380310ef21d4c606815582ee3fa2003c117009e321401387790ea61dc43b28f4702ee001c606802d02a6075c613820718e602540aa41d7981a32140448155809a10ac6434007812231cc003820703ad001e0aa81530ad6001c018828f184e31dc09c8032809f1dec40487790ea605dc253828d190e0874644843b105a3034211801f005a0384027428d894e31246448c37081e16ec64a84230db6176a10ec4a709be32342dd86710bb2175c21186db1eba325208bc177094e045c25382048003129c00082058b46167464284df19190006000877f0ee605dc2538117929604fc0138023190a30ec26f86b7020e31f2000cc8105b205dc25381170eca1dc40008f0b02b232242b1894b004e007c642843b181900060bb84a7000200b44a58a4b181a168c644843b1909045e64082d902ee045c0aa9003043a30340ebc085184d045e0eb8c7d19020b6426d82f709ba052c17a81770a5e14b4295851d0ad6081463b828f1022001c0a983950726045c4e642058ac6320416c817702720aac61d828d02a6081410e8c73184e022c3228c0c851b00c40168c27006630320ebcc8105b2136c17b84dd02960bd40bb852f0a5a12ac256836106b60a8463b833503ae0a340038ae0806712a425680328d6f07e40f68c8c8d4b133c61a464582f2007c06f908312951236229848c8c8716f47fb81010c8117ee522874a8bcb15c42b986508ba7129c60f414f8da6053c2a787190e1e2df22c5c4ef19b1160e2a98c010e5630122a9c7150e3e2ffa2a7c14f0e42) (ReplayFast.packedGroup 6 0x125627484d7064e17c43754475977a11d45da8713177511d65dd877d17721c8c5448bb6869b11441a64277954a09da236ce3b0426357222bc979195225c2222c91316dd10f651d843b947a1c4c51b443780f21264238881d0a6632ca1fbc4850fc10e06291835c86d7079c72740b787ee02dc0f6836a816f0e046e940ad80be142c05680b71719102e18f881e878336ec6b883c11b8504560c082070f6604521fcc02d0b763e821f4cd0b03da33ea1edcd8303ce35ea1e9ce4d041e354a1e3c0211ec50a361ff828c87831b5c29d43b18e6e09b21c7c34307e9094615c825087030fdc0f48dbc86d7391c0f38e7486d30ff41ff846d00a50d86487836106d207a40fb8dae86d337040f88da286c3243c7ca81f9153d0d0e0dc8f3a86770a6444c42f785ee11b219ac4d31e650bde11c864d16ee11ba16dc53d0b150b166ca8d9703d2366a160c2c11bde079c6fb42c183e607b46f6428d87fa0a3402942b98c9a014c31f427d84fa30ac4df839513f90ad635086990ae215cc24c8656852b081c6f7428f8ae215cc32b428d893211ba13ecc2b13a109be24389b684d709ac06d80dd19f909ae66d80e11af109a60ca8dcc84cb072c1ca8d7c8467112c26242318ae20a5210ec7291861082e3948a64839f073c52d8cf714a9045e4cf81171425081614d86aa83ff0c9c0308f1e83cb09941308a1c83af0e041c781d7071a0e644e741d7961e272a0e8c49519d906d63d3850905721b920d3c1a707120e2c4de41a795d20e1c4f341898096172480a41599736100c5f0415782ae1cc43918adc82af2b6c3958b0882ab07ac100833b1f0e09aa0a7c90f06bd051669686ff1a5104ee09d8cf2828713fc0a186bb0dc9050e2d485a70979050601885bb040e055a09dc13b1c2104fe109821b1c2904f668581871ced04ee0c98d9a8263125c79a412b87623d6208ec23d03b9045e511839d133904165c28b830e1e2e02078c71b0aa5037e0c081148153067c21e403388460412007c2e5048e412a003c1a1205d00060008c43001e42140008c43001e001c1618c95191200cc6428595056a0b041548c79187631dc36d80250d4603c435940338002310c00784a71e8616dc0308822801f001c0008c43001e0ad463c400f801e322460680011886001c17b82c11876037c26784dd01de129c26d82c3192a1bac36d89870962321408e8f42801f00046218c0d022e31cc0ca80071e760b040d182a91876317463b801d01be2914016874b0095001e0008c4301520b1c64a82af18ee1a8c15d8c7918fa045c6398133094e001c0b9813b0256137c642859f06be0d940078033210a06846138c8918ba045436d877f10161ac2007cc0d0002310c05482c7192a0aec63c86d9001e001c09d8c7d06be0d940008c4301520aec63c80b501c2265a007cc7d000e04ec1af83650002310c05482c7192a129c09584df190a167c1fc82af18ee1a8c09882bb026612ac25484db099e1b4c37583c70d62068c0078603105e317464885bd0add04ae63e811718e632340fb835e800f000462180a9057631e41638c7d022e31cc40f8007191a07dc095413b8276000462180a9055e31dc15d8c790a5a14bc1ae84db09ba04f40d1883b18ba0b5c58a413d8002310c05482bb18f20b1c64a84db099e322437586db0002310c05482bb18f214b429782af06ba31dc26d84dd016a25940708c0d0342317417982d7162504ee0008c4301520b1c64a870118f904ae08b8c730002310c842878d032e322208ec4a709b2133c79f8444822f000462181170616024460680011886045c1638c3b003a05cc0ce81b1036a317463c8c89005a16ec08e8c85085a10dc3a58f4702b20b5c1588c76823b00b40008c43058e30ec00e84a71e86108c15884370bf631da08bc0910002310c2538c95022e001c0b9819d036206d462e8c791912164c36d8f3f191216ec606802d0002310c642842d0bb620547a3815905ae0abc63b40078002310c64a8c0d09b2136c2678f230576208c6428c790b56322437584450db6066c00341178002310c08b8c790362047479d8c88823b30ec0008c43022e31e40d88f23190a12c404884dd099e03ac26c84cf012217342228c0d190a10b425380db12f5045e0488c0d187600740008c43094e137426782f701be03bc08b8173033a06d462e8c89005a16ec2c986db081632147a184231e4d045e0488c0d01be000462184a71e46321425889470306066c62e87cd191104562dd8cc681e310a40498c86815314bc7a9409784122512007c5bf0279002e3b98a4a800302a4007800b022e025c0008c8d0dfe025464386750aae2fd204bc6ad099e136c04786e50a2e1a442f48c8d0dfe1a2c0a288e512562462047c14f0a9e20045bd400181e2045c054800b0a5e136c26e84cf09d63f0c3138c91023a025c0478c0d184e04540008c810e160f440ff4001801e1684005800118f2074462e817903a5047664880a90016000463c800f0d5a133c26d811709d61b940de82830a561364643846d0cd22fcc2308c2705d6022c11b8c5d181a32040bc83d10aae28da08bc51d099e1572054c00f0016000463c852f0a5a147426783e707d232041ad855d18fa1c0425584ad061e0c8c1508c77066a41c2007cc95000231e4297851d0fb1002e0008c7918e6002c00782b91929003e639800118f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b02143c0930d3a1704817823b1b720fc43858b84823b0d7c0a78023002e049c08e818b032a371c0808173041a170417384cb04c236e46a48dd702360fc40e9c10f13ae18944f04127824e33ac0cc8dd4824f06340c58d26820308ec27a4017802e062c0ba8cf2804704040118d0b004f39e4049869d024e39d2011c0230d3a1b6c080835f044e047404280271bae374c093c5571de612f2013c14f03ea1ccc75e820f08c2155c1f2826d0f321e543cd879d1e8a201c3b687ef1fee0a1c093848f07da1c2c06a8423006e36e4031823b03560fd456c40238202008c0498d2a80471b6c08080890126335c6758d29041e0f940fa86050b3a20842cc86ff004e008c6968d230976337a08ecceb03ea34a2080c047029e04041af81d306d227e41718e751b6e39e473d8e77085e007c2ce86cb10361d4c1fc804d07da00ac08e8d5885c727e41b48047044e16f46eb8dd51ba618142c885b9085e3ff440a8f47100e025c1f6811d1a92083c2308640823b04dc265811d1f92204c01e81c9068a185c17182e506b116f600f81f51d7a3b0421785970b9a3ff20e9c5bd1b6e39e473d8e77003e16742e685b90d9632ac211842d03a639f22e6c00b102d16f61af8699029e1b6c11385bd1bae37542c880891a92083c1d78dd107ca18fc13683f10f3234f436785730d96108c20845bd86be07d476085970b7202246b2820f075e3adc1f2826d0f321b3c7fe86a708463c5476443af885a1bb20e9cf151ce504060a781d30d3a0ebc1af820d020239d473c8c991cf6197c30285cd1ab216f41ab854508fb155c25e410183a60ebc1af802d0d3a1b6c11380970f0a1d4c30481f50c0a04046e985cd08be11f46a446099d7a375c00f804d0a47108c21588971d6d11f604b8f470f2a08241af814f03ea18146e985bd15d611f41368eeb0a450f2e2298e72875f074c34e814f06be0fb41d7804701310ebe409811d007a08f42658b17075e10244808082844f3b1c0fa8dd883a70f2c1138db71cf239ec00f859d0112074c6ac45bd8b7a07ec12090150c1236e239bc1371dfe332a113c6db0112052c3a48d65044e3b1c39b8ff68e930d7c0fa8dd9012e082439bcf470f2a0f861f2826c820307d46ec860502010f2e1e5835f07c21d2473c8e7b0cba1cdc52147498db60f841af83ed0796290c3b28dd70e6f189452e43e186be0fb462481ad01120f846db87491ab10f8636d87371ba237646a48dc700420f8239bc35f0e6e1cca1f6c3ed1b351b6e33b86d98cd63b1a1e5c14f06be0f2c6db8dd71bb2366c36c84cb1a92083c3b0823b1b721c2c36d47618b8242340b68a190022189461646d9989237440108dd91b6e196404481ad1a92371c1f0c02b07c10f2e1af820d0cb2053c1f687610b82132c39987651cf21b6411d8db907960b9c1f8811b021e0f444d146db94ca189452346d9993242340ee86d91cca0d5c27a86da8ecb0d7c0a784cb0e661704106873705ce1d9411d8db9079e0fc408d810f13451d9677b908d09ea07741718f208ec30d7c32c81ad01121ccc39b87499cf2399436cc02b003e038402586d90e991cde015801f06be07d47508ec707c30f8410787078e0e09b2399cd5903ea35921f6cdf703ea384a1e5c3ed1cca39ec738870b079628f2383c7990e9e3fa20b2c5a5026e12bc01b905d0e0e2a341a281648e0f06bc3e546fb8b6a0ae237bcc0b00991bb601085950dd7269c7cf8ffc8b8f171411f86e68203025c08085c68db70b8c68e46d98ee61f12365c65b1ff51aee2d889a480131b7c004439f93aa0e7c5ac432f96322b5c0a68a3680bb01741978c831eb50a1627782848d6f177c16d46b396b62dbc2018b508d63316c62946378c6e149a355cc1500350e164d78b97090e2eba1bcc38516860de459246a396862c941c68b00815b127c056465793ca100c4fb4645872e0e2c59b461f8a8a30f225ec61f17ea12f45e0461f8c8a2aa430f8a948cab41944eb46458c4218945df463b8c7e18ea2bac5751df1190e32189930c4a2602321c6210c46260a31fc63f0c42188c5b0463f970618945ae463b8c5e363231cc51f08e113ce6858e75085639ca095c05300f20a3427940ff81fe04aa2fdc38906fe26e22a9c3210aa5171e2de8e988a3b09fc28e448d80421232173c4dd05cd102629184088acb0ff42b242058dee0812053c021014d154e1ba85c685bb154c16e40cf826a033a2fcc0651e2d13de23c84f68bb704dc55f45cd88c208843214587853229e22b2c5770b0e15920b0c0d302c20bca2e4c05309320da22d4c7210e5a281a2d3c7f5139116862d089130e2a2f8a2d0c91317c9167e58f8afb029a294a2c5c46f00a515be5a18b0103962aba226c053089915ae38a89fa8acf1b3428286e8870b0e141bf8b108acb0ae41ff8f7b00a5158e2ee8f9f00a115765928a59029a2c02274c4d709d21b922a9c38906fe2b322a7c54f0e2a1c84591454f96621cb4592453193361cb44c7452f955e098452c452d8d9a38da295c65509210ece1d98d4a8a47401c83c872d0e2a2fda28ec5f318d9145e6ac88271c4d142e39a872d1325133e7a3812c898b05d46e944bd8c460d7a254c49918390c7603d8a8704a90bd6298853306b103be286831d0dd603bc54c82f4865b0c743668cc8856734ec2f8832d0a1a1b2c15941e584ba0792253c32d1a05) (q (ReplayFast.packedGroup 6 0xa3a1e9c82b173d0f1e14a81730d4239dc32c86d30a3a024c0448aa51a1635641e38e7285cf0f1c68542778046009c054829504ee009c1734277804e008c3448e751cf202a414a85ef04ee39cc1e5c45309750a560a783d3048616f40a783d3047e37dc1228d590062090c0fd8e791b6e16743698659079639dc1f8829487973ee479b42958d1217bc73a84bb112e0f2a054c027004602a414a84eb1cf2166430385d51ced0a56275814f0b9a0a52302c1791a150a560a78e790dce0a1c2df866f1ced02a60138e79004618ec04780a903f60a547dd8f3b18da092473b86a11bee2a94049864085cf0b9c73c40a9811e18ec0138e79004618147dd83f51e7631b40548e770d422a947398df7012619dc1af8ccf1a1519de31980890ba10b9e1fa85ab05cd1816302814e8c83342c7398ccf06bd18ee786808e8c132e3c5c98725172917de04981c48a5704cc09b814e882716fc327852b1de10e3e1c78175030237521c7cd9b031a38420abc1330df5031e79d882306461af41844027804e031c013802302ae0e3c2fb81330c0e104c07882870ed6151426984d707ea0fc477980a9049a0aec08680f9099a024c84f46078b563d3a2fbc14f0c2a08fc12185f70a8a124420983f101e112462df85ff0922193a2fbc2870cee073c6eb81751c250e3e0ab85f7071e3c3407884130aef16fc2d58576871f0a1c204838f082517de0a78615048616f478680f1082616fc480864e8b7b0fc420445779dd617da0abc5e507a6208c1af8f0d01e2097c0ab44138cee19f476042778b6e104a02ec64b0b4d009e0138ab700b9055609987f480bb009c011815500ba1644350405d8046009c0aa863500ba193432586491512127c04984bb06be2a942bb8277104616d427e85bc8aef014c2bb45bd87ca111422b84f9080616f406d8d228b7b100c3d68eb70c4a2db22bbc1330b4d0176011802700ba055221ec6cd062a1e9a02ec09309320f9402e828f851e208a02eca8900ba115c19389c9058e2aca1e7c1df123e246c38a860682ab053c30a83d30c9a192c121805308a210f467686a1097617a42f7841114660f3c1af81e30e6e08340aa80fb0ba612063598445080620aa21ec3d3029e08fc3448a890126071409383e508790f4e319814e852b17340a741559ba207d475b40278c1215dc31d8f3b18da2a9479d86a107ea008c7dd80a90cb2024c04482bd06be208c15d8573054a16f464e8027091e05541e98d22804f009c36b848083fb0a546a981fd1a9918ee7868576852b080414a46098c12008a30bcd3d07e118260a785770c0b18542de45cd84860fc22decd3d1f75141621689a689ef0d4c35482a088731a2477940238872008c063c77d08120c8c27a40238872031c01184f70b790c0e2838f111cfa412428285cd0dba2e0418189908bab3c448248e7c8b7b39dc73c8e7b0cba3c4473e85bd0dba173615e8e648b7b2f145ff862506bd166678684ea89ef10e427b85990b373bac2ff4599818e3c3421c8e791cf6197407844f7818e10e401185ab1cf213dc173c2bb05ce0af467a8e7285e720a417944f787ea13aa21cc4390b32008a25dc4f70975166634c85918be23cea21cc0230d321a740638e790b22166c21c85988b372a942ccce7305cf0aec1738d828b230fd42bb42e78b36009415e82a51cfa0b9c73045779512023a209c4c1082513fe8238b04823b297408e8a52820b343c52940f1820a03c42c18727180513e64158b5089ef13dc5e18715178113de3968721179d12ee5b08b630e262d6a13bc4ff0a8e09da113c227132d031e06384bb01261a6436d8ef308120fd4191828683cb2c0c57d87251609031e01184bb018d05562c8814503323b12063c6990db604cc1af84f7104615c42b985770b6a055415d8465018e079419183f11a7a3274527848f19fe07ac69441e58db61024775850707ca13e2063c6db0d3205541af81e506460c3c1f88a0d1a7a05ac63a8c9d113a0264527828708ee1dac4808eeb09da16445e3899314022e945f48c0317fe2f5c05e852700921c242ea80c68b23051437f81991d8107961af86db03ca0ca41f28b8312e618ec06d814489f328e45c1897316a601240a241e586be13e42a285070abe31bc198808903c6074c08d81e515b113e6688826109f105560aa83f50612141652e8a390e4e296a27bc4f7038e0c7c27b81c706be1a6436d82bd064e0f9431f8b811d821b5c76444f7833e0fd436d8699033e21fc1af83e509ee18fc4b98309058e30ca27bc3f507ca18fc5c08ec10dba3a8225dc02306863cec25d86db09ea1dac4808eeb1f623c3428283e517022d745c18b6916a613dc5b844f993e62de227ac3f5081112ee34e84a107ea17c4047448f833205fc70843ed828a34b41e9ccdf09f2345a173c4b10dfe1ad2071c0e3160240e457f4287925e334c7f28c02844f3e8c4c542038dfe13e20e9c1630d55065e81a8adc82ab055469381951d3d05560cc81971a3504763898a5e80131704371800882370f4c10182011acd009e7248ec102aa358a011c023023a009a011c11d029e36dc0118d0b02f237dc0c98e77031e399408081731936170417387cb06be35647388e7902360fc41e881d2823b008c1af811d04c2089c36d8173029e024c34e8ef308fa05d4247828707d911f66eb847d1ba5123e0c682e383ea) (ReplayFast.packedGroup 6 0x5e1e3808b002e024c042838f03fa094c10885571cf61a0457d408b850e0f1c13a808b012213e417582118cd2155c57d408b827e084404583e70a550f1e14383c7002e02140fe825307ea0c8c07143c785020a1e14a83c7050e005c0cb808503f90f1e14a828704a6021400b438f9cea13147074213871e37dc7dc8e76802f084c00b8df6850f021c09f8287078e06767ab819d0e6a1c7c58043c78902008c348813a850f09e40d9828708a6024466b41b383660f1c39a871f14b10f1e529872114bd0a1e09d827900460a1c04884f9078e19a417543c789f22fcc23082eb812a024421d42878b4a314483d42779c2a3b0c0bd8dd8840716ac020c0412119046e08d8516824f049c6db8d0b032639da021c24907e101062e08cd50086010204bc223040500e610487b3012d00d601a803883fb07f42e8421d942a409c392870f14b104f609e818102fe349a0bec21d02fe05f468d421d9a16060c7324213802e18146db420b934a42142da830884071c2c583419d95be1c7456b411d833a04720f2ca23143a1c7450d41b3947228dc38e8a3c80bb017414341b1943628843898a2280830104224419d95c6082c52c41058b560c22063c21d131a1c444c7405d80ba0f8c5fd871117f1017638b872f0e462ff2011c02300ba084c3f1859d020a067414180c7012a12441434105842601743f18023020a06cc0d8809504f612442758309058e0e0c55989730a162622082c59d042601743f1802306160a0c7918823018e021c04a80910ae6163c24881e1020a079413b820308da32bc0c28e0e8427017404a805d0046084c29d827505d60d7c13d80910aee11f41e38c97211a02a422283cb0aae064c52943c786be017413d809100460c6408e83ef07420774222818f0b990bae1f6849105d606a41e3412982520f9c0c843c78b7e194c32885e50c26106c7a8421380ba02441af859d0a760174043809504f616841f6822f004e02a422283c70cea155c6eb8e4b02f2084c50d45a180ba14ec13d85a1004616f22e6ce3b1d4207bc6e345bd823a0c8c29545a180ba025429d805d04f615dc2ce83ed0922008c6e5443b887634922cec05d04ea14ea2bbc023050d08567078e47042a3afa29dc023081114ae295876f1c0114ae29581791d3a371a295cceb02ee346a27cce151bb205e4695449189223af43378eba892319d433d8ec087db0fb475f865d1d790fb633486751d8d0da61b484f8843f087c1f68e9f02ee3752229cd4902f2353221dcdd302f2383a110cdd903de3932094c2211d86358c1118eac8047008c140812887a70eac1e94277888610ec7228e0d04323584109827688770eac304849108a6392c6b28e131e9a34a21e9ceb5085e348a1d5c4290856349a094c3ab004604a4345843b046a06741e9830b011e147618a830889233b042298eb48877008c13f843a88db11b4700443b8756008c094822f0d161a34185843b0122021c14a8f2308860864101830919c632bc2488005030e383a248c55708522e7c5ce872716a1080e79182bb054a080a21dc27900450eae0118281004604a413f83aa87970f2c76043ab8d16023c14a843b075608d48288315032110ee14a868b0277024409d4295852a10ec396871514b111166758d2903de33fa1f6c3ed043d02a60548ebc832306446ea8ceb0336371a0c8c445031e06446934481942e288c3908a1a888b3a7c0c98d1a88733b0c724821b1ac5104e7218dcf03de3aba1f6c18502f6371a1e9c16b07a315c441142318b421112094c12900461f8c1184277943e286c3928a20840708641f68277030e3b047628d8b04063a5213bce131c2e35d41018dfe844308840c98d2b19ae088c69042219bb235241118dce827709dc09d414f829e05ec76182211ac5009e0138e12879737540f78e4884ef09dc0bd818719d50f1e1818d6486d320ac1e9871517410c0e6a481ef1aa50a5652b8a650e4228ea147ccff1a56086c66b4197832e40fc57f8721161909de6ea8d2702f2384210cceb51a46061c706421184ee086470a82111c9909de7218eb1042a382a10fce111b3606447004219843e08646f74129804604a4118c0950d2d055624084030b4104a61af827905021a54043815502523b1c75e8e4b1aca155c10d8aff207a2b5a094c0a9011e17bc44b83cb02510556043809104f20a0434a8369026e07845bb81dd1dee2ac42b9847101f6023c2f788970976055475b8ec71d7a3594694842b0aae11845cb415596ee11c41af81550c4a114c75c8d610aae11845e9415596ee0d7c65b85d3082a3acc04785ef0976189424086570b42048c2018b9e829f37641108d48827f04fc70a8def0436353209fc14f027e08546b3414f9c9a08846a941299ba207bc72240a99c8e07bc6e940279b3607bc6f7402380ba1514054802700463c2473c81290aee39dc33780f11e1a0c0a094ce79029e05540948e7682ab19bc78880f11cfa3ec41f8823104861b9a094c6150a8a16fc24886e71e1a090c1228e711ab2104c7d88e7d02320f4408781288153017405484a10d4102a6011843900bb02a455b8409051e008c01380a9052a39e4325864d0c9209dc350805d1cee014c36981551cfa0c2437f80931e460aec6858e731b0610b429d405d8c9a014c324852b00b90a3e0548ab70812008c01380a904ee0a5435083c70932))) (q (ReplayFast.packedGroup 6 0x344a0b1c397072a26ea0aac933073a257a08dc11b20262c7209fc13f1715053e4f0839d163504fe32289e0823712dc08d412781b6360208dc9b31395022e15b82ab05e1010e06883b48047150423a4017823e2812007c00f010e010a007c11b002e022c021813f007a3354007836f0046207c0938195036504fe00780430116008c40f813f052a023c20481270bde0da4347807b1dda12ec7b484f307ca0a1c22b80491a4904fe011808b103e005c021800f007a41a40938294801f005c021808b07ea003c1f8408b827e022c0218017011e02241fa81ad062e0a4434f413f8b32022e193808a809f013c25d408b811617c47b588ef0086005c09a80890d3e1ae42e283cf151d04a61e9819c82370214021408b802e022c021803d09ea0c6c0b88eef0045022e00b80430236021404780170086092c08d808b02520654204408b802e010c125807b00a608f401e8135004606b40cf808b01121a7c059835f09be02dc221808c825301dc03d815b048e092c2fa85f101120bac1e48b1f16f22e144ee8483073a3aaa08dc24707e1013e0aa83688087010c094828100461a1c027809102361034257881f032e0a5410881fc8253008c00b804f0086024408d840d103e0a0c0d7813f039e04a44d6413f8046005c027804302360a0c0d7809501221034257881f029e34ec7a083190322079421c81ab027d053e777816a8237010c13c82750811010e011804f103e084c021814f095e046c0b1869f0126049c0d84163809e053c00b821300461a3c2e0828e829f010c1098023009e207c0a781630d3e024c093821c82c7053c04780230b4a010c0b183a7183209520b1c21300460b9c00b414f8086084c011804f103e058c34f8093024e0a54011804f103e084c021869f0126049c24f8f690da607ec32c83f104520d7c7898277029d058e0218213051a008c0278017026a17bc1738163067e059412a806305ca1e92173c68f20ba0262021c2130046013c00b85c50d0a010c147d02f0131010e00b824900860fc40474043802e084c01186830c16013c40f8043052a049c01b90771f961b347b342138c5e008a108c43903260a3a0fecdd91a92086c6d3413f832204fa0d7c5c50c1608d4328404f809e008c13f862e835708443318ebe809f005c09a80230426196414681fd035e06b434f849f068e3da40d584af151a057411d8d3f09760da402780b302a906ae1af81ab033e06b40b9813502363c4c0a782770da61b5c671815d05ce16b431880b30d810b9e73e836b1bb5013e75c8d611ce63aa41f2804e84ef09dc404879f07c20b9c6ac4347863e06be0fe8213002e06bc011821303fa0d1c34f8477093e0fd4047861d1ed61afc35684bb06d21f8411843478426008c19fc68f01310a1e1c7848508f62d3a0a7cdd1029e39ca13bc5950bba175c21685b91a5506be0d783ca83fb084c00b80230d0a07f40118213002e1714305828d026a0fd42d3808e8087010c00b42139e1a10220fec1ab013104ee26984e51f8502364d88b9b177e11e45e84017811a102400b81fd11de04ea0eac6b113b5005e00b808d0046182c0ea8271027507f609d808d09d63c3404684eb04f604ea0cecebb1a4a10b4759413b811a04ec08e413f9292294a09dc19d027604fc10941c389120e120cec08d0046005c09ec5a5068d04ee0468023002e182c09e819d011a008c40f813b0365067601180170b4a189a09ec27503a902360468023002e1a1c0ce8023002e182c3438683011a084c3188ff10b5a3e0c10e408d811a021400b80230d061a1c09e808f15420a52046c023002e1a1c04681c3032d02360478023011a16c409980170d0a025c305864b0b4e208a0e1c4af03f9023601180170d061a1c04681c3064e023a10fc8e911ba1c4c472421581ee101a0a7c1e71c89025e1fe83ff0b15023601180170d061a1c1098294802f005c04b808d0045025e19f8408802f0cfc10a801700463f1c39f840904f609d408e8287043e09dc0a783e71c2235347058663012d0cfe0118017067e1844620433f8046005c30886310b5a0cfc1d589c9042a070c18f808e8757085419f8213043a2adc14a433f8046005c195c279095d085600b862b004505f613a81e0811b26a400b408b883610ea00bc0170046022c35d83c70119022e10a808d07c605f4045813d023a0cac0e3417d811a0f8c22488ef0892085404683e302fa047210ac023002e02341f1833f103d05f6191817c811b102400b83ab042a0fb404690850d3d0eae204821507c6005c01183ab1542207a1f6c1fd04a6065a09ec13d07da37da1d5c3e30046005c10cc5f1103d085600b80230d761024348869304fe09e47918295032e110c10c821507560da2224c7e3002d10ee73d86631ced106e335867d1d850fb609e848f19e50656044869e82fb05f46798e01032a37da1f1c08f01160f1e0118017033b3c3440f413f903e008a045c0870046005c045813f0e8a008c0ce8271103d022e2d8827f1045005e00b808b078e0f8c477840887c717c42fb869e8797024c34f43c7802e023c0458f0c871f2d4423c8b6685d70bac33486811cf50bae73a866b1d7d022e00b827f04f609c4045819c850f13fc143871d19250a1e58087291619084633d86691d85005e143801704220fd4191821c8423005c143828104ea0794045c087027d) (q (ReplayFast.packedGroup 6 0x18f422582250f260bbc3a3884708d6131c1ca86f50e1a3bd431a843717a502fe04580bf0192281c09180bf01160dd45c540c9817e022c1ba8b8b06e60314092899a817f1c841ba80f1011e022c1b98375019e02fc19f84c116ea14e4194813f13c22cdc37a80b51ebe21045ab8b61076e2c6c06484850a922db424c8246819f0dd405f80f11b26023a065c28105660ef41f940bf8e42022c0788375195a022c1ba80bf067e2394473827900ee0a7a05fc08b06ea0dcc59b897715ba0e541af81cb0242278437a80bf16360ed419f81dd023201e45b08b6d08ce11ec5ab849f1ca102fe045837512ee04844f08c1501160dd447288e71811022e06581df01e2022c19f8373017e033c05a83bf04f221fc52c852f01a22c942b4837905f20edc3938e6706522fea068c73b011d033e05f808b01e2077c065837305ba0efc43f8a59019e2c941da855d05f21c9c5fd83291e7240ac70140cf816a1cec3938bfa817f032c393808b01e2077c5fd808b01e2077c4c780cb123a247c06980bf056e0a8c08f82ab13f902fe06580f10116077c59282fb019e03440ef80f10116032c5578bc30c4a0cfc13c84c117ca0dcc1df891d123e01dc05f8ee70a5e127c7368ba118ce2542069c08b01e2077c4c780cf0196283c068c11f13f9033e04580f103be032c1b983bf0ade0b7408f89fd00e207740678327062a15741da81691be1033e04580f103be032c1b983bf03ba0b742b780cf164a0ed417d8e3c819f022c07881df0196047c4fe8071123a247c35540cb8116077c078837516fd022e078808b06ea023a064c4ef0625022e0ef8375019e03241ba80d10982032c05a80f103be022c194833f1b2229bc273871504621e9c58c89db16a213bc1b78c7f16cd034642080ca8193364c065408b81960dd419980f103be364c1dc808b0a1a0ca405a84c110fe3d7c3df8a6f01da3ce427184fb196a0ccc1dc83970e2a013c1978e1881170324366808b01dd032e1ba81df0196033e38a82e6817f0cfc13c83270be22a6c05f80710aca1e2a065c715067e0ccc067827903be0dd406884c101960edc18e80f112e22dbc4ed8b1916ce13c41b78b510a120cfc2f7849f04f206d4636869f09ca317c324863081970ccc07880bf00e201dc065828d0e2a237400d40cf866603441ba81df067e03c406980cf0be20c9c06a8385045a1c5437880f115ae276c58c82910d8e1eec3db8739108615f4668870d1dea322a06ac33f04fe0c9c2f88a9b076a04ac20c40cf81e2077c1ba80d1070a033c06a83930e2a28dc4ed8b191522338414840cf81e2034c19983b503ba033c38a8a8515ae0cbc7da40d386660e4416e8b1881a30dd40ef80f106e603440698b350636258a069c0e505860cfc069827904e60cfc0ef83750982034407280d30586305418a827901e2079423485ef14fa006c09a828e81a70dd41b980d101ca0ab418a86cd067e0ee462282f105da2a8c06983151dba05b42bf882881cb03441b9837503be03c41c2827d067e077c1ba80d101ca0dcc0ca8346845b08b4542434789820c543668ee903cb03c41a3871516de2d6c5a889db03ca2d9a1cbcc4f06fe276a072c0d106e60dd40ef80f1070a039413ec31b1669039619f81df06ea0dcc06880f104fa0e141dc89c901c9099608f89e881cb0e4c06a83150d9a3ba40ee81cb1c7a037407082651a02039404540d581aa2a121c9c0f115ae047c4df438581e21c544b840d1982a0c5436680d100e229a4607805300350dbe1cb86f10a7e0c4a1a3cc7f14da107c031431381821b1c252854b070a3c720efc1df06261c4c1b7812303be1c4c1ba834686df0dcc4e9431386e61c4c0ef88d311aa0c4c4b387810e4a2d2a189c1250e26077c1ba8b38818b031407b80b50ad203341898a6f01d229a41b7438f80ee2ac20efc35f01e20dd40ef808e84e717c47b841df86ea09cc389832903be1cb447487a4871b171434f42738e260e341ba8393071d065619f827306221b342f881948727049409089e2871f0dd41c6871312f2048c49e41959ee212540ca438d8e2603c41c6837501ee0ccc1d9838f024a23a44758f9d017d0e3e2988978871b1c4c19980f1071e0dd41da872d032e2c740e5838d11d2077c2ab81dd1e5639421c7c375182a1c4c1c7812511d223ac604438f982a1c4c435886d181108de11b824d0d35058e1bf8162863b193418e84a885cf03c417343858182129407a84ef082e1ffc28c876908c63342021cf03008604621b7ca0f025601521b5c72f16950d1e1b98b38867f0dd40788408863703c41b9811f13a1035606a80f1129903be06483290a5a0ab407743199b0a3a0c2588e90862f097c1318a1685d7256c1c9893a85cf0dcc59a429181ea0a42155ca7918110aa6092893a853f3cac773429187261bca147c29f1111084e201853d042509de2018968849713bc3a140f18efa03c2123c40f1d9508f65d58711174506c64ba81b11321084e20b882481e30dd407841e5889611e422a40f181e22a242c181e481e30dd454480f08423036c63d40f181e206ce39881b283fb1c3c38b8bc683cb2e040e7cb890e222e1a0d9c7230e2e2e2a0d8c7310e3e26620d7cb590e2e2d5208dc763023506ae0d5870f0e462f620d5cbd70e2e2f7a011c53f00450676310862513d50656154852483230e2c2fd416581b6) (ReplayFast.packedGroup 6 0x7b471f4159868e003c1af8bf506ca2cf4515862f097a1c040be8bbf1872262476c815900ba0c8c0ff8ea705fe294a0bec35f082a3cfc2b985b3153a37ac0f9817d1d210d1e1af8b7917ea0d9c1a2c043001d0d06021810c867f000419f81e903ce313219fcc9903da311a19dc96506ca265a18ecbf906ca2cfa017c0fb01f200ba18dc29301c90c4e0f88e2885f30c4c17c8e8a862707a40fb8e5a85f307c471742f382121172178cebd1ba607d473a41cb839629fa02dc61501e1005600a805a85df0054604407f802a01fa0e9c01503a50b9e00a8c1685c7005439b42dd802a0bca168c01515610b3e00a85a6859b00547ed42cb802a1b2207fc01501fd0b2600a8f1a858b005459342c3802a176a160c0150f450ade00a8788856700547d54285802a2a0a137c015105108f600a8344816700540594211802a3caa0fec0150fe906ae00a8efc82d3005477f4111802a3c02078c0150b19006e00a801a817b02f43be80f1179a2f3c391802281e302f4011877d0e221c5c5e540bd817a008c1af862301e204443ea81fd0b9e05a420b8a89120206aa0fec023017a0d7c31180f102221f5420184871f623bac207877d151230e40fe899904222f7424b862f1da5084620184ef090e0d7c3118211046507f61af862302221f943be88310e2224045ed41118fba09ba078c0230efa3ec40788bef1f621df43888bec81e3008c7d887170e462fc205ec0231dd602f43918717175902f65448eeb0efa08f45d440239dd61df45448023174e2e8c3878ba480470adc7d880f11dd6103c2a2877d1512008c5e2847917ce0d7c3178bff056618940888a810465008e05e802308ee3bca05ecfb115120ea416082b71872300c5e38a0113261b1405e828480470d7c7d88a8905820adc01186af058607f45e442c388960b6c20186250fed0b065f4870f17d50ade3be8a891de6125c5ec8bd50e1e2f5a159cbff178a2f9c20186251d6d0ab66738d95030636920bbc1f9055a347c0bb8cf8855b063c0bc8e06853f0a7c6f381ed1cb50a7e0fc81f11b59089e1138dd505c639da113c22703e607e474542279bce07dc6df421383d2339a0e7c1f11c55038e071814d039e084a0f2c217196106560b58217032907460f2822680ab005402a416382c62b544f141cd802a10620d3c4db0dd1068e26884e10dd106760d3839e82e328c44c64149850218ba095c19d0255031e65280c68257280431189ec82232ffc1b280fb168901f653c807c81970d841af40c18c620d82029c823029100560298901002a03040658435124d032e00a87250915030600a8435122d00be18782a0803303041ec83df1d4100560178019002a1022060ce7907aa39b2017c1cd00a60ffc1fe8fbc8033133400ac05303a2006400a83fd00a631fc09581a30f1e237a00cc01507fa014c63f812b003221b406588ea803300541fe805318fe04ac00c88630196237a00cc019002a0ff40298c7f005e04ac24c855107f604443e0850101960eec45f88d90a521214765839910e5006600a83fd00a631fc095846911ae23c443a80cb0242217a00ac3fd00a631fc0958469002a23c40918874802b0ff40298c7f0256005448f8123110500561df82b307fa014c63f802f07121c842a583fd00a631fc01785c90c6a04ac24c855107f600642bf801510c621e43e08501055a230414f81710776243447d80c10e1a129420184ef1092386476587fd029a10946608d2e85670ff40298c7f025610ca156c6f112350aae2148d3285470f74007429f91821b1c48f4291852226e4569838b15910a46148838720850a464e98389139d0a3e1be837b138d09f62a380430a05032e25383710195044e0898293062a08fc176425984b209f414641df83be3a14745865f1d19077e0ef86710cca3a3a0efc1df1d0d0a36330866d0cf23b8a13ec6670cfe3b7a139c27f038109ae0f88d4484c32ddc1a886a484bb09ac61981f1156501ee03d844c813f03b404f80e4848f1a8c1c883951581031e0638988844b1a8c1128391159908b63818d42844f2d3459f421384262c82112c39b0d45084e592870f1645080e021833a827304e409980e483cb15545a68b490e262d2a0e7c1cf0e4a073c3898b2e83bf196c744407980f21c741b541cf96621c6459641cb8aaa298411341b58e262c720d2c49f0d39068e0218aba832b41448468698830f06cc0e740c78cb2031a0b6c1a3040500260d6800882d313bc3a041498086146a0a0c479042502360e1808c827f09ec79d411983320eba089c0430fe503d607887b081e7010c16740ef80860b32076c04305a1039602182ca81ab010c16440d380862eca068c0430225033e02181a4812f024c0428097156103260218148818b010c62a40bf830e0fe205dc6f901e502b60218ace81170b0416240818302050203ec08100a601f203ccb470e322d12033c32300b9010e04580f1017e0dd41b9835f067e010c4c6806717fa2df45a0837f12362464062887f04f2295c5e080ad1e321c6c1308b9f17c62fe42018841081e0edc73f406786be2bfc5be80b517fa2d0437a80c510fe27ec52b80f50e360d045fc87b90f7e210441a80bb16460be43c8404381e202fc045837516fa246c48c811f13f60e3c04580f1017e2ff41ba8b7d06e62d041bf835f067e2bfc021825d0396019c03c8bc117a6)))) (q (q (ReplayFast.packedGroup 6 0xcb437484d301ca0c6c14b81dd01e205ec054844f0aae0dac0aac0e10122084a0a7c043029e0514024815512f109de32a86b3024209dc5cc404f809e34d21d3c4570a621c54390898c874b0ae41658fad01e106d62a781b4874713547b0439f9d7e07e46f2439d9b0a360c0fc8d708733081407843958b5215ac4fe4391918e0d9447242ab85560e446984005855600141c8cecb085a3b42155c2ab1a5e10bc76642ab88560aaa1c5c45908b6112c5b28403169d0e2619884bf05cd0dfe0db882286f3043c4ee433d950e0cf211cc2390131064e0c981991b8109a603d8098831f063c0c58268831f39b40c78dc086eb07a472b433983ee07c46bb432986720ca21b8c1e91a090d8e6bf81e91b090d1e73c8ec10cce3b1a194cc9d06523a4219ccc9d03ee07a472f432983e238ca154c2a913f50a361468b9916dd0c4e31289e8847308e434d42f194f20bba12fc02d085a008405f804d04be133c3a5428d851a2762170c2e11ff107d617881f503ee376217fc2430c650bc676381f31bd10b164a98961072a25e20acc15900d20c4c09289dc85870b0c07e41b384f20de20d8c287035f0bfc4eb40178cb213ac0d980170a0e06c200bc1b3002e2d7c00b871f0a99005e32c84eb036606bc38f83a9002d06be32c84eb03662e247d88eeb16e606bc480863716d5061e2aa802303661df42c18186858304cc09b80ca857f0ca405a8d9101a60b02150c1a120b508a6178837503ee07cc6f1422185ce161a03fc07f1842006a10ec389029207c40fc8db0842711140f6c38b03f207b468241e5878a003a0e8c32906fd053e0a78b8a839707f4184419586c60d9c467417b90460dea0a6c509088e13942be82bf0dc905261108388820f147c30d40e7808633aa071c6150c16032a064c5ab019103062c28630805f052401740358886137c1d2841d016500be1c8840b06be00bc08381030212038c1f8822904560cfc79680350c5a16941af8f13012602f405b867b068d00d61af802f020e0e4420583f1045208ac0848103067e3cb407180e701260c3c19180b90162157c2ba86310182169401a85c30d3d00d601a801a821702c403d40e38c5e0d7c01781070722102c1f8822904560424081833f1e5a02f4007808b063e0c3c19180b9054e1f6426f82170c621694789821d101e06640c98c75032a368c6dd8db31b861ebc1d1842d06721c0459d408b870a07cc109402f805e2a341b8862f04523eea017c04306be0e4401785ad039615d431786310182182c191831f184a024c13e80f90d3e0b140f2402f87220c841c8802f0a8e0c7c26f835f0c5e15d410b85450216072c2058085012602dc187832320b60d7c04580f307e2003c07182a107320534008825300c60744300842306ca3c4c0c0817b0781038e071821c829b003c1cc8557073a0d94588814d15990e766328b228733155c1cbca5706ca28ba017c391081615d4021802f0219072e1c8832106460e5c3178a8903950e4e0218392872f010c1c8835f063e207c1c9c399072e0e4c06d8213842633a21ccc399073a036c1ed439d87d2079c67f43999ae6036c675439783e607b428a43939ae207a46b740e3893a0e8407143918bd618ba1c7c04307dd00d602c850f00690e3602180ca848f04ac321812109790896123822516210dfe05a80ec80a7078c2b9858100a50db61b68a4e867b332c29b430389ba1364256837e855b134c26b804484d70e1c2094183867a0c0c0fc826a82ef0dec295817707160ab40c181f11b4102a6054838d03e207e46d5438d9cb207b46f1438b99ce07c4677426b84d60cf2017c02f01e50e2672e8ec703da37a21c3c38703e207b46ee43879b5207e4729437985721a621a9c3d7001d0b4e2c4837884c30d4c13042478666091a112c2d3044902fe01080be846711e41194113875a044a1b7c13506dd016e09b805a819304e406441d3826a074a1c0c521070103062bc81330b0a03021c2c3e919d10006000838503d207c46514385993207ac65d437f808a006a1bec5c107190dee2e6837b1b4a07e471f437b83da07c46e6422d845a311c62b81f7189908b611681f303f2328a116ccbb03ea32620a2c1450e0208b21bcc1fd04090bde5bb835709b20bda1bac3751d0d0dce1bc837b06e633a21bdc1f503ee33aa1bccd1319de07cc694437583f236f21b9c1f91a1507fe2d881fe86df00f400d435d847a0d720afc5e302bd016e2df805a86d726144bf847912f90d860e2880f052906d658d81b516310d464ed871313c50d1e2ab8068862701a4090815885ff31c45ad428d926e04944fa4141907a05043f286ff0d6d0966051801a8497092c12c8e8103d2394a12cc1f70625092e7578e4303d639c2066c587019a0ed20efc1df04b219cc14641ff8b561a6a05fc595085a02fa0becd55100905664ca86d10045035e2aa8023804601a406b877d075227fc4ee871b1405035e06b8b850a0e047c4ca40d78a0e1df43b58eeb1f6224042768159170225cc5ae8b5316d22dc436280d682b31c6c08f81b081af11e4201853d094a092c77d87db0fbe284439e80d70969008e011806980ba01a458f8bf5068e0d7c021800f06ca38c459e406980860d1c5fa835f001e0d9459e806900ba05641a3835f001e12f43178c3913120b4c19186bd07ea09ec529859f10460bfc7038dcd192e) (q (ReplayFast.packedGroup 6 0x1e021800b0536359473c80031d8e083c0e880411d820d1c50e818d030206646eb8e131a520f440034041808639e40208e13008e34a4025817500dd012e02180471a52002c14d8d651cf2000c763820f03a22874336821c808f010c14d8d65001639e40018ec7041e07440bf866b14390106021800b03a232ec65f804102da15cc0f080ca8017010c0018ec71cf219ac028800b008e008e0218dd7006634a400f829b1aca00ac0b98e7900063b1c10781d102723a840d68e1300720a5c0928022808f010c028800b0066032c73c82c1053635940e881c518b208ec757801b01fa053c035400b808601446eb80031d8e39e414d8d6503a2011c760818d00163af42308a4918a211cc2388a3f09a6147c52184850ab201a2005c0431bae165c73c818d00063b1c14d8d6503a232e465e8477012634a4015801f02323adc52184590fb61bac2118431084e069c2078f151d92002c02580db01b236343fd84b90d861b540a18a5a80170634005874c808f010c0288dd70536359400181d1008e00cc694802b003e01946248eb70b4601b42ff84230ded01b6021877d001d01960218ec7053635940e88ebd08c2292462880df147d011e02180511bae39e40c5804680a3010c73c80511c2600c40b981811e763b02018c043053635940188e7900063b1c7fb87850ea6019433683471e76010c75e81b903763a846948c491d6e00847f4406580860a6c6b280031d8e3fdc7a387951cf2083c1368065008608140368343003101b60218d290536359473c80031d8e083c05f4065808639e414d8d6503a23c8c79d88231d82163c2da80811d921b4c1b64051808639e47bc8ec100a2066402340518086000c7bc83471d820a6c6b28e791d8e01440328d2902322a9475b40658086074404981a11d7a28fc79184291d6d014602180031ef20d1c7608ec71cf20a6c6b281d118a201447918a491d6e118408c8ebd012634a2028c0430846000c1a38ec10536359473c8ec7041e0744030819f02b634a47508b1f00a20bf41808ce504d901462b185dd05f60ec2001c0430006384c0288f7900863b04019806480d70f341bc40658086000c70986ef0536359472580651cf20804694802b033201b41248eaf079a043c03587570f2a19f4136406d808639e402881d10006384c3778e4b1a520a6c04c86530086066414d8d6500560194100845f092601b455287591d6e1d3c010850480a3010c0018e1303a2171c06540038086014473c800302fe05d4694806fa10a375a001c0430006011e694803381260982001c04300a216fc14d8d6500620744023809918923adc01080030096038475083430196038c319864f0262003a001c04300a20a6c023809918923adc2df8d651cf2081c01881d10e961d5c00180cb01c618cc1218eaf021e01bc22f864e8007010c14d8d65006239e4103874b1e8e054c3a887b50e9a1f1c023814b03a20d0c79d8ea10032038416b8003061a3a5c6c686d305623c3c0198ec881bf010c2914003808616ac0bf829b1aca081c01881d1058e0abc7648e9705ae054c3bf87830f0a3cc43da875314a20c1c00186d31f66269a028c0430536359473c820700623b0406f87850eb60884725806500da117c0c085bb0bf2032c7a387950ea61dfc0ec81d104c2024c694812d04ce04bc08f860300a2193c2b881a6825b010c0498d291cf23b040c0814b04be3adc2db8f23082a11940e340bf80863b0405f8eb7025a3c8a110c0431d82010c73c82a1079a0882150c0430536359433e811485370224130429782fe00b4104818884c3010c779800e801b2a9479f83a30019088617f8eae843b024c75e421b8086156c00741e580860792102c043036e00620f2c4a1001d04b602180471d8205cc0a585bb017e04b40e38eb70f0e2a944048423057a17642c98ec883a3010c544800e834f010c211842d08223ada0d1c2a103420f420cec32706220c941738389012631620bec0430c2d05ee02182c70b5a085c0c1817b0c6208ac0be4183808612ac19f81370c2203c20bec60d0c1e0bca0bdc6110ad905ae02185570151043602180850c7204320b4c07104420bba0a7c04307d504e61ef8706820b208c15d810481db0bcc1a480f2813f03ec0ee405380a61a2c13c85f11e761a542f78281010e02440218ced013e2ddc2388369052a065c076811716da2df4807847f073e3b7a08bc043054503b60218145009207441d3409f808608740548183001e0a8c2ab8ad716fa086c770405b893205f2029c0430be23cec04f80f301960b04029805b107e1a74108804301960c8c18a82e1023636e202dc0430be23cec04f80f3019617842f4822d041a0b0402986df0bde0d246dc832303a20c5410280f100b6076c34e83570a8a010c16081cd0126045c0ce81e5029d027e02185f11e76032c2f085e905c608b410682c100a61b7c081810905e60cf430c82d301e1014e02181a30be23cec076809f019608b4029810302120c6c19e4053808617c479d809f019617842f482e3045a068c076813900a6039414d80f10c320bca04fc5ef0be23cec07681a3013e17842f482790d2a05ec072816916ee077427b810905e609840d34169808602a467685570086003c076810304f205ac04f8139052e05a41ad8d0305de0eea14bc043072e02440bb417b808609e409c86cd0ace) (ReplayFast.packedGroup 6 0x75600781d4850f003c6094187801e061a0d8c00f0361056600781588507003c16241af801e06ba140c00f06c109ee0078350819b003c0664163801e058a13ac00f0521046e007811a84e7003c14a426d801e0a1a10ac00f0429065e007819684d7003c1974267801e12ea12fc00f0c7d08c6007823084bb003c1d341d7801e075a12cc00f0a85031600780c48497003c46e4249801e0a0a123c00f16b508b6007896c8457003c5b34229801e2cca113c00f12dd08960078b7c8443003c4b5421f801e25d210ec00f12ed084e0078970841f003c4af420d801e2582105c00f1669081e00783b8840b003c49c4201801e0ed20fac00f15ad07c6007895283d7003c4e741e7801e26ea0ecc00f13c1069e0078932832b003c1984181801e0eea0bac00f076d022e0078b7e8063069c04580e703ce00c20a6c5ef0299014e370805282e3003c0ca8390811f003c047416b801e045c10f41678a6e034600780d0827f0d9c00141358886005a072c00f02360edc0a7401781ca04d409f8ba7002e32845d54017826a005c3938bac827f0d7c09a8bad0cb2005c1b386210c5e000a09ac0170e2a045c38f8a891749005e00783690a8a3c2400785450abe12845a9800f002d039600783688047008c17482e501c904a60f1838c823b10840b385ca81db06ac12c40d381f6032a067c2e7068102d6514800f144a02d43958b1e816b02d45448a26816b003c3968a24809f187c0488095010e013c1688135026e033c139817102d62222027c00f01a6187c048809500ce09e413f80b5009e077407640d3812203a4069404f801e02d402780ed82ea05f40b5818101c225c2027c00f021202d451580fb01a2019c13c81e116ee3bdc1ab82f70ae61a9426c84150882013a069c00f01a6187c04382d1022e32b41a2800f0c3e02443818c33074d033e30f80668183187c00780c11b12023a060c095012218bc34880bd006a3da404382d10d0e09fc318860f08e2013e0078117074e023c1b4829503621304024804e817b15e40604067801e102202ec00f195900be29085350681003e05e800f03b209ec13a802f00ba0f9c15289310511017601781d904f6208c2da813f01da02f4184805c805f076413d835f04ea02f40078067071e0e84076802f023a0d140488129192e0d241a78b77026e03540ec80cf0122021c18182f280cf03b405e806683b303b405e80670a2103b605e800f005e0d7c14085eb184612740f5838d033204440ec8b771dee03b20f5c0bd001e12742f58281005e10141a182b481cb05ec07241d981f6078413e83230d81066e11e8258825305d40b881ed211a066c14f4043808604a20e3c043073907160218328806b010c01a4149808605220ddc0430581069e02183848117010c0454199808608b20c6c04303e9038e02180e28317010c790418180860d4a000c043000105f60218212828b010c0a24177808609720bac04306f505c6021817682db010c1b940a9808602a20adc04307010556021835c82a7010c114414f8086092a0a5c043044d050e0218a668273010c17a40b7808602da098c043156504be0218a70825b010c1e44119808608aa088c043041903f60218db881bf010c7d740b3808602ca06cc0431a39032e02181108193010c72240c7808639ca061c0431cf502fe0218dd88103010c6e840798086360a037c04306b101b60218e6080d7010c6fb40698086342a032c0431a910156021835480a3010c72340478086354a018c04319fd003e017804300a2003c018835f008e04cc02a832306420f9c15282bb05e20a04123833700f101560078281001e011c3f1805106be30e4021805d018e082c18482c704b9011e028800f0062011c1af4051801e09d40ee4033808600cc0018d7b03d6360a025c36505d5010602083711a2501060f881f719f500ce19c8362801f010c1fa804306be0c7c191832100ce00cc15e8a2d1e76119402083290d321a84636800f0e0218d424c8ba906762fb45e5852717b500ce0218323063e00cc0654047812a05aa018c043009600c4034835f00a20c8c1fa835f008e00c4034804b00a20c8c02188f707dd011e025803100d20d7c023805500a2019403686b900d6154c42080c280d7010c1af804700aa0194007806b06f501b6021800f06f613f4035c15502e10196021835f006201a40258051008e0154105800f141a05c412e82c7055e03241844055809600c4034835f06460142023c0430096011c1af405197f20c743108002809700c4369805c80630a04021835f0062011e2888323063a003a018c0310a220106021835f063e0af441183430ae605f4194800f0dae0be2013c02703e207a47364031808600c41af85eb063e0c8c01980cb04f20f9c112826a8067010c09b81dd04f2078c2b9857b0b02038c0d981a50bf900c6021830f1a05009e71281f71c7d008e17282e901a90066021837706aa075a005c0af00a9001e02180268007010c001861f001d000e0218e7900063b1c003800b003200cc0e2866b00450066021800702e6002c0188e128017001c023819f0a22010c0038047033e0104005829b1aca39e40018ec7041e074400c8ad8808f010c0198d29000e05cc005829b1aca39e40018ec71bae032c00f80471d8204642cb8eb70dd6108c7c48410808f010401180068083010c73c80030db1))) (q (ReplayFast.packedGroup 6 0x340128e82807f003413e8f3f00ba127c017803b06ce003c74180250e020b1c76c4019800a127c0498089093211dc01f804100ba2a9400b8065014a0aec05c802707aa0384007822d044e00640fb823280cb010401980db04b9014601d836701ed00fe02e8aa5026611440068051145a332c13e806500d600bc07b800f007e363a032c0d105e60b9c0ae830280a3003402e8aa5002e00bc01d83670a8228ac00782891d061f7c39e8025014a12d4146402582660092027c12f03e6377a012c0251b1d00d600c81e903ee395a010c03b06ce06c2002c07704f20d7c13f8a89009e081c0108345012202540ee8035070e3c8c79d8004806b0d7c027827900ee081c010809501222a241a281710d2200d400b8f690555013e1af8a89009e014403280fb00ee09e413f8091012a03142908c610f4209cc047825d029a005c02481ed06160412027c065151209e41af827f012a24c4319804f0d2e014c0474065865609e403b8065030203ec54480c50a421e840608315011d019606f805518c21e8415380c0800b001409a40218042058c13a40518122001a026c02f06bd010e10b80bd0c621844065402183220a3c13a400780e6001c03c87e30085001e03c807300ca001c02182350d1606a4124400780e60194117809d0d1604f4050807300ca08bc04e868b027a05f403c800300fe0084003802d0856029c3e7875508ee01340b9805080ff02040f780c880cb027401e807300ca09e403f827f03c2013c2b9857b00a617f424d834480cb00f4039809500a209c425781bd009d00f6041803c80a309dc1a2403d80ca01cc0a48095000607bc039807902fa0144043803c80cb01e403980e7010202fc0418065014302540544065800612340438064813b01e40218072810701fc3174043812a010a03fc07900e61a4c348804280f301fc03c840e80ff01cc04a821a80e701cc0e8862e80e701cc13040799dd60d12039c1e500f1017602e8073019901e60dd821100f201bc00140798a0e0d12000c0010131017603c897e808f011c0fa403b80760172023c1f10242079a01ec0c9091a011a017c03d005d01e6132824680e7155409281ae80df190c095811f04bd01b6779811680d700341a080770a8a01a601e800300970d9c01dc2a9023e00ea01fc00d037600940b2403d807a047c0928313055100f601d8625019a25fa01dc123131900be0d7862500b900961a080770a8e3cfc2a2800307b2009435682bd056216d40748c33104606bc02e822704261c9410f802f07ee005a017c5f509923ea420e80ec804b000c1ec834100ee15142a3802501de00bc5168383064e017407b820506ca30fc3578228805f0d042a3854500060f6401280ef00ee3cfc290833300de00ec017828510fe03ac076893104760904156402f9e7e06bc017800e807734e476c8e9b01b60074145875d1a3100be1a18fa9088603b4044849f136a056411d819f0521009600180771e7e0a940748c33035e017407b8227034e084c1a4829905262a2c392820f043e00940078029906e17d479d40259d9e043c16c8d6b06de387a006c1bb01f6027c0d581e30ae6208c0068025189212fa012c10301f6078c2b98823001a06e41c1809f037606ac0ae81730b0200a40fd883f01f200bc01d8025007e360401e8078807f00ec00e803f007a37d40c48e6e807f01ac0618fe70efe1d7c68c80ab00da0ac40a1403d87aa03da012cd0d1a2a33c466e80691a123f9c01283d50efe1e0c3af87b51a320c1479e8d06807700ec66e80dd1a1100ee0708126805f03ec0f185731046003401780170be63bac033402f81f6078c2b98823001a06e41c1809f037606ac29980f9107e01fc211802f186612fc01d8187094500ee250825c805f03ec04f81e30ae6208c1c1800d03ee06e40dd81ab097e04c40f28642801b03ec0f185731046027c0dd81ab02ba03e441f800d00f6085412b4019818e073c741400d86222b42000c133000201ec03980f9019e0004006824d048204cc039807b010a022403b85450212041c00c80ed00ce0934099823703fe0a741528f3b02be03c200cc241026601ec13780a102b605d2006c133000201ec07c808900ee0d7c00684d704de027405085610682036407281510d3a019a006c133000201cc059807b01f20214044807706be003407683410a8a012a006c13302160006042808900ee0d7c041803f007600f4000800d020600bc66281dd003100be77b8019829e0abc15d82ed00310036017800d031628ac637804b854a0ac479f812d01d206bc02e8625186608b4113821308f62b2a006c0d103ba00cc0a781d7141602b41a1804b001902b60a7812d02ee0a0a006c00d0087110c0218016809701041e180db00960832000c077010600f410380fb00020d0429085470302081c0998293018a0784498858106220b7412c80ac800301dc10380fb03020d7c041803d011204cc084800102c20d2c15d8c4b05ba158412c808e82c3059c22880c48003136c000893106920c440b0416b83be0562091c1230551033649a8123044101de038816b05a207341778077019905ae1d4816a81ef08741b2820c819b03dc17380cc84ef33b42cd411182220e340cc83568237046c0ba80fc801f003c13b4291801e0c5a146c00f05190676007819c836b003c0da4019801e0062144c00f0715) (q (ReplayFast.packedGroup 6 0x4dc04782cf03fa14740b780930501004e10b80008017000c0008611026e019c047801d043216c400d80070596192c08e80188003000c033808f04f20004009801d0486044c005400380ce023c13c800303760e3400f81470be2272435c81b2803f0e3404783451e46208c2da81c5020a130c0198231096200d2001c067011e000c00f89c9103d007e033827902f6007a001c067011e09e400184c109be008c01086310276144c04984c88043008c0338279011e000c1a28017017a18c410b81fd059e04ec3f5827304ba01240188093016e025c63f80208047019c13c80030c51007e04780670b22019c04786b902ae187400f86bf04621ab413c869f08ee008c30682671e7e00943f08016804b0af42be86b902ae0ac409986bd04f210f426481a320ce094c128815500fa05d2011c08f0d7a18c200fc067011e1ae435e813705723064009c067011e09e40008699003a076c009401d80ce023c00f85910039007e0a38a2c803b019c04781331046006e19389c90afa1ae41d286110365002e0998067011e076c009800b028e0c9c16782cb0afa192c7d6400b80ce023c0ed80130016006441185b10b6a1a64274833511fa09140224013826616ac009401983b60f4409981cb03fa0aec15284e90335002e0ed8133011e208c84285710b6a002c0e584e9020a08f400d82a5014500562d280138bc2001a007c3cb00cd0036033808f068a093c12b81db06be192c3268001000e1a14341851305be099c00b8479090a09b41b38bd28017023c00981fd210a04140e582a501b23182004c27b03b1001e0fe82cb0731000e1af838d0c1a183c07185850af615cc0c1811905e6000c2a2834101f2001c31784a104d1001e83381aa80070e34306860f0ae615ec0c1811905e6001c07185850c5e01dc25480030112021405b803d00a201b400a855704da091a001c077000e000c071817504a9001e1af838d01f6001c2a2808f0c1a15cc2bd81830c1e0464179858501a6038c14c800907263ce412e4009a0ce006a003c38d0c1a183c2bd85730306046429b400381c616141af8003182a01ea001c38d04a6008c12a40018376000c0d582e701ea001c1c681bb00060b9c0d5800d0126054c0008063057e002c094883f14ee043434d808c8003000c0dd80b3012e017c00c804d007604fc00040078376000c00d8c15071a001c0ee82c30235001e0dd8003003605a405780088007007400380710012013401d805900060d9c0288a2b001d007600382bf011d001e0dd801101a20e340cc854506ae01ec77582d5081e005c2838071001a007c003816d01320074250804f085a052c3be85fe803f024c779400d83320e340dd80d110fe01dc006801100ae00242a2835700f60574156876a8013001c026803b06ce0004004400d80ee21fc0dd801b03560b9c1a0800d0a8a0a6402680510005007601784a100dd003643f817300ee06ec06a8311001a007415983410a8a00ba00ec38d000e05b40fb81f91b66071c00e8039005a00ac6cb88131a8d003606a831110fe01dc006801f18de046a00fc00300ee012c004400d800606ec049805700c206fc0a980b3002e103c0a58429009d0026006838d06be06640dd816d0012007c0e48327005231640ce80b301da03cc634800e803f00341af816d001205cc1c681990376034401381ad004a37f47318dc1005a007c01c8d850172042408182e7001e0cf403a85ed0bce0d3409c80bb056d00e606d809b210100a60688b77013e3bdc0f0827d05e61b040794027837603540e0810905ce0574088402586be000c0f98009071a06b46d08025008e18cc104818c804b0d7c00181f3001206b46d08067001205cc1c6835f0cb217cc01c800f031a28ac32481e28013000c1af8287031e064c0a5800903e6098c12d817f02b2011c6d0805303a60652004c1930296063c1c6819901a237040bc8dfd02021bbc26580fd1d1e356c087822303ce074c00481948033024c02c806100360b9c0768c1501e6035426b84e7032a30dc370843e801f000c02e805506bd00361af806906be06ec017800300a228ac00c802518c203640068343001e019c01f8238801f0d0c04981b706fe24c412181ff02d500361af802f000601440dd8a2b00320094630851f1e7e03ec02e80ef0b6a208c0069085010a024c16480610342028c00784e71daa35ac7418ed31c3e11bc0e18114801b3cfc02e835f00ce0034617800e804b0d7c05882bb004a0104173401980a200ec0ad8c61058e1c040e2400180020e3401782b1054a0abc00181c5004e30a40198f3f01ba089c18c84b106e90006000809f04fa00bc0018051069201940148067007e2012000c067005e000c0288293069200bc001805100b601ac0148019000101ae01d80fd03aa0974090827a80cb00bc001805d0c6607842b9841500ca013c00781a500cd0196002806680ab103c007804e805303ec13e8f3f00ba04cc01483410126147c2908203003601647d3800f03623b4a014c0fb04fa04cc05882af05760154020801a804b0b1c05c82bb004a00bc001803b06ce3cfc1098725040a00a4001805d001e1c0476c405180760d941b3805103d6048410540419e7e017409990850592016401b8823001e15cc7518e9b1c3e3b540f081e3030a0b5c41c80b4804b00bc01d80030e0205140708ea6801b) (ReplayFast.packedGroup 4 0x140018000800b19640c3800080072a2406b8001822e003403380050012000c0008197011e0d14112808b0dfa1c0400381b50d8e0e6c005800f0e1a18d434f80110d39003e00381b5001e08c404782bf04ba13c4033800104ce0d1400482250e021c140458197108621142ef883505b612cc548801708023e5c13940118be2178400a908d04d607f41008e1c80170d7c0338005068a0d9410580fb0df2201403b80c4800f019c0068267001208940078231000a000c0478345087a005c005835f06ca082c07d8293000e15cc32380430d39001e3668315059a0a4c625837d039617a4003400f8982023a006c067093e005c1338499011e13041188117001700240008197044a022c115863d0281002600580770011002e0478121057e0972004c3950011000e48c824b0e2a2472000c35f00ce023c001813700021844005801503c5002e00580030002184430e813700ce023c13c8345002607f427483350fd600640088a8d000e03fc2d78267001a1a7c23b800f006e132400b84c1046200ec38087e0801f003c140400d8002000c5468611026e019c0478013059e09cc0058279047e0914121800c8033000c0008611026e019c0478013059e09cc0fe851d001609e40b780190d3e0914121800d03c5006603382790016004c00180010c22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24388 : (runProg 6 (evenMask 217) (s24388,get4 s24388 0) p24388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h72 h78 h90 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1151,(R Z5308 u126 126),Z1151,Z1151⟩,⟨Z1731,(R Z5870 u127 127),Z1731,Z1731⟩,⟨Z2680,Z7522,Z2680,Z2680⟩⟩,⟨⟨Z346,(R Z4248 u126 126),Z346,Z346⟩,⟨(R u72 Z1247 72),(R Z5461 u86 86),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2055,Z6418,Z2055,Z2055⟩,⟨(R u64 Z2860 64),Z7663,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4644 u102 102) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1423,(R Z5580 u127 127),Z1423,Z1423⟩,⟨(R u107 Z2272 107),Z6810,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3171 64)⟩,⟨⟨Z996,(R Z5032 u102 102),Z996,Z996⟩,⟨Z1577,Z5783,Z1577,Z1577⟩,⟨(R u113 Z2515 113),Z7228,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R Z5338 u126 126),Z1167,Z1167⟩,⟨(R u107 Z1830 107),Z6020,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2749,Z7552,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z4378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,(R Z5495 u86 86),Z1306,Z1306⟩,⟨(R u72 Z2095 72),Z6476,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2892 u128 128),Z7737,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4712,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u90 Z1451 90),Z5699,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2316 109),Z6848,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z1018,Z5197,Z1018,Z1018⟩,⟨Z1599,(R Z5810 u127 127),Z1599,Z1599⟩,⟨(R u49 Z2531 49),Z7407,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1188,Z5387,Z1188,Z1188⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨Z2810,Z7594,Z2810,Z2810⟩⟩,⟨⟨(R u43 Z531 43),Z4496,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1350 90),Z5527,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2204,Z6592,Z2204,Z2204⟩,⟨(R Z2993 u126 126),Z7787,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z906,Z4942,Z906,Z906⟩,⟨Z1490,(R Z5745 u126 126),Z1490,Z1490⟩,⟨(R u45 Z2337 45),Z6872,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩,⟨⟨Z1036,Z5231,Z1036,Z1036⟩,⟨Z1626,(R (R Z5830 u102 102) u126 126),Z1626,Z1626⟩,⟨(R u113 Z2605 113),Z7430,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4092 u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1212,(R Z5415 u126 126),Z1212,Z1212⟩,⟨Z2006,Z6356,Z2006,Z2006⟩,⟨Z2844,Z7634,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z582 16),Z4576,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1387,Z5552,Z1387,Z1387⟩,⟨(R u107 Z2236 107),Z6758,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3093,Z7838,Z3093,Z3093⟩⟩,⟨⟨Z970,Z5002,Z970,Z970⟩,⟨Z1519,(R (R Z5766 u102 102) u126 126),Z1519,Z1519⟩,⟨(R (R Z2486 u80 80) u128 128),Z7138,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3417⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z5275 u126 126),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u64 Z1643 64),Z5853,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2659,Z7474,Z2659,Z2659⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1155,(R Z5321 u86 86),Z1155,Z1155⟩,⟨Z1754,Z5972,Z1754,Z1754⟩,⟨(R u49 Z2694 49),Z7528,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z4294,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1267,(R Z5470 u86 86),Z1267,Z1267⟩,⟨Z2063,Z6430,Z2063,Z2063⟩,⟨Z2872,Z7675,Z2872,Z2872⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4668 u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1436 u26 26),(R Z5584 u126 126),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2276 107),Z6819,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3216 64)⟩,⟨⟨Z1000,Z5047,Z1000,Z1000⟩,⟨Z1581,(R Z5787 u127 127),Z1581,Z1581⟩,⟨(R u113 Z2519 113),Z7253,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1175,(R Z5361 u126 126),Z1175,Z1175⟩,⟨Z1849,Z6120,Z1849,Z1849⟩,⟨(R (R Z2781 u102 102) u126 126),Z7570,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4392 u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1338 90),(R Z5499 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6504,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z7769,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z830,(R Z4728 u127 127),Z830,Z830⟩,⟨(R u90 Z1455 90),(R Z5703 u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2321 109),Z6852,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3278 64)⟩,⟨⟨Z1022,(R Z5208 u86 86),Z1022,Z1022⟩,⟨Z1604,(R Z5814 u126 126),Z1604,Z1604⟩,⟨(R u113 Z2551 113),Z7415,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1192,Z5399,Z1192,Z1192⟩,⟨Z1889,Z6304,Z1889,Z1889⟩,⟨Z2817,Z7600,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z548 107),Z4516,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1354 90),Z5532,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2223 43),Z6616,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),Z7792,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4948,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1503,(R Z5750 u126 126),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7073,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3339⟩,⟨⟨Z1041,Z5247,Z1041,Z1041⟩,⟨(R u16 Z1631 16),(R (R Z5834 u102 102) u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2617 113),Z7446,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩,⟨⟨⟨Z320,(R Z4116 u126 126),Z320,Z320⟩,⟨Z1223,(R Z5420 u86 86),Z1223,Z1223⟩,⟨Z2020,Z6376,Z2020,Z2020⟩,⟨(R u64 Z2848 64),Z7645,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4586 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1397,(R Z5558 u127 127),Z1397,Z1397⟩,⟨(R u107 Z2240 107),Z6781,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3101 u128 128)⟩,⟨⟨Z983,Z5012,Z983,Z983⟩,⟨(R (R Z1540 u14 14) u26 26),Z5770,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2495 49),Z7149,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3463⟩,⟨⟨Z1097,(R Z5287 u102 102),Z1097,Z1097⟩,⟨Z1662,(R Z5858 u126 126),Z1662,Z1662⟩,⟨Z2665,Z7483,Z2665,Z2665⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1159,(R (R Z5326 u86 86) u127 127),Z1159,Z1159⟩,⟨(R (R Z1780 u66 66) u102 102),Z5984,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2714 113),Z7534,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R Z4308 u126 126),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1279 u26 26),(R Z5478 u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,Z6438,Z2080,Z2080⟩,⟨Z2879,Z7683,Z2879,Z2879⟩⟩,⟨⟨Z750,Z4684,Z750,Z750⟩,⟨(R u90 Z1441 90),Z5658,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2299 45),Z6824,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3266 64)⟩,⟨⟨Z1004,Z5051,Z1004,Z1004⟩,⟨Z1585,(R Z5792 u102 102),Z1585,Z1585⟩,⟨(R u49 Z2523 49),Z7279,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1179,(R Z5372 u127 127),Z1179,Z1179⟩,⟨Z1857,Z6140,Z1857,Z1857⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7574,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4408,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1342 90),(R Z5503 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,Z6556,Z2175,Z2175⟩,⟨(R Z2968 u26 26),Z7773,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1464,(R (R Z5707 u126 126) u127 127),Z1464,Z1464⟩,⟨(R u109 Z2325 109),Z6857,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3282 64)⟩,⟨⟨Z1026,(R Z5219 u86 86),Z1026,Z1026⟩,⟨Z1612,(R Z5819 u102 102),Z1612,Z1612⟩,⟨(R u113 Z2555 113),Z7420,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3581⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4060,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1196,Z5405,Z1196,Z1196⟩,⟨(R (R Z1939 u69 69) u102 102),Z6320,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R Z2835 u127 127),Z7606,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4548 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1359 90),(R Z5540 u126 126),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2227 107),Z6680,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3047 u127 127),Z7803,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z945,(R Z4963 u86 86),Z945,Z945⟩,⟨Z1509,Z5756,Z1509,Z1509⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7092,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3355⟩,⟨⟨Z1057,Z5263,Z1057,Z1057⟩,⟨(R u64 (R u16 Z1635 16) 64),Z5843,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2646,Z7454,Z2646,Z2646⟩,Z3649⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4212,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1233 72),(R Z5427 u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2046,Z6392,Z2046,Z2046⟩,⟨Z2852,Z7652,Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),Z4604,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,Z5568,Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z6794,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z988,Z5016,Z988,Z988⟩,⟨(R u78 Z1548 78),Z5775,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2506 113),Z7190,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z1104,Z5294,Z1104,Z1104⟩,⟨(R (R Z1675 u80 80) u128 128),(R (R Z5862 u126 126) u127 127),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨Z2672,Z7493,Z2672,Z2672⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R Z5332 u102 102),Z1163,Z1163⟩,⟨Z1807,Z6008,Z1807,Z1807⟩,⟨(R u113 Z2726 113),Z7539,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4355 u86 86),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u90 Z1286 90),(R (R Z5485 u86 86) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u72 Z2085 72),Z6458,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2888 u128 128),Z7708,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4702 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1446,Z5667,Z1446,Z1446⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 Z3270 64)⟩,⟨⟨Z1008,(R Z5055 u127 127),Z1008,Z1008⟩,⟨Z1589,Z5798,Z1589,Z1589⟩,⟨(R u49 Z2527 49),Z7401,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,Z5378,Z1183,Z1183⟩,⟨Z1875,Z6160,Z1875,Z1875⟩,⟨Z2796,Z7585,Z2796,Z2796⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4416 u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1346 90),(R (R Z5507 u86 86) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2199,Z6585,Z2199,Z2199⟩,⟨(R u90 Z2976 90),Z7779,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4934,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1471,(R Z5716 u127 127),Z1471,Z1471⟩,⟨(R u45 Z2330 45),Z6865,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨Z1030,Z5224,Z1030,Z1030⟩,⟨(R Z1622 u127 127),(R Z5825 u102 102),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2576 49),Z7426,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4076,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1201,(R Z5411 u127 127),Z1201,Z1201⟩,⟨(R Z1966 u6 6),Z6336,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2840,Z7619,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z570 16),(R Z4560 u102 102),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1365,Z5547,Z1365,Z1365⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3065 64),Z7828,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z960,Z4976,Z960,Z960⟩,⟨Z1515,(R Z5760 u127 127),Z1515,Z1515⟩,⟨(R Z2482 u128 128),Z7109,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3385⟩,⟨⟨Z1067,Z5271,Z1067,Z1067⟩,⟨(R u16 Z1639 16),(R Z5849 u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2651,Z7458,Z2651,Z2651⟩,Z3656⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4236,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1237 72),(R Z5444 u86 86),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2050,Z6410,Z2050,Z2050⟩,⟨Z2856,Z7656,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4624 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1418,(R Z5575 u126 126),Z1418,Z1418⟩,⟨(R u43 Z2251 43),Z6802,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z992,(R Z5020 u127 127),Z992,Z992⟩,⟨Z1573,Z5779,Z1573,Z1573⟩,⟨(R u113 Z2510 113),Z7217,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨Z1113,Z5304,Z1113,Z1113⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5866 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2676,Z7506,Z2676,Z2676⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1152,(R Z5309 u127 127),Z1152,Z1152⟩,⟨Z1742,(R (R Z5871 u126 126) u127 127),Z1742,Z1742⟩,⟨Z2681,Z7523,Z2681,Z2681⟩⟩,⟨⟨(R Z352 u69 69),(R Z4252 u127 127),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1249 u86 86),(R (R Z5463 u86 86) u127 127),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2057,Z6420,Z2057,Z2057⟩,⟨Z2867,Z7669,Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4648 u102 102) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1430,Z5581,Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z6812,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3173 64)⟩,⟨⟨Z997,(R (R Z5034 u102 102) u126 126),Z997,Z997⟩,⟨Z1578,(R Z5784 u126 126),Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z7229,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,(R Z5339 u127 127),Z1168,Z1168⟩,⟨Z1837,Z6112,Z1837,Z1837⟩,⟨Z2750,Z7561,Z2750,Z2750⟩⟩,⟨⟨Z455,Z4380,Z455,Z455⟩,⟨(R u90 Z1334 90),(R Z5496 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2096 u102 102),Z6478,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u49 Z2902 49),Z7750,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4716 u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u90 Z1452 90),(R Z5700 u126 126),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2317 109),Z6849,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3275 64)⟩,⟨⟨Z1019,Z5198,Z1019,Z1019⟩,⟨Z1600,Z5811,Z1600,Z1600⟩,⟨(R u49 Z2532 49),Z7411,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1189,(R Z5393 u102 102),Z1189,Z1189⟩,⟨Z1886,Z6298,Z1886,Z1886⟩,⟨Z2811,Z7597,Z2811,Z2811⟩⟩,⟨⟨(R u107 Z542 107),(R Z4508 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1351 90),Z5529,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2205,Z6596,Z2205,Z2205⟩,⟨Z2999,Z7788,Z2999,Z2999⟩⟩,⟨⟨(R Z907 u26 26),Z4943,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1493,(R Z5746 u127 127),Z1493,Z1493⟩,⟨(R u109 Z2356 109),Z6879,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3326⟩,⟨⟨Z1037,Z5232,Z1037,Z1037⟩,⟨(R u16 Z1628 16),(R (R Z5831 u102 102) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2612 113),Z7432,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3603⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1214,(R Z5416 u127 127),Z1214,Z1214⟩,⟨Z2012,Z6364,Z2012,Z2012⟩,⟨(R u64 Z2845 64),Z7639,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z589,Z4580,Z589,Z589⟩,⟨Z1388,Z5555,Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z6760,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3098,Z7843,Z3098,Z3098⟩⟩,⟨⟨Z979,Z5007,Z979,Z979⟩,⟨Z1521,(R (R Z5767 u102 102) u127 127),Z1521,Z1521⟩,⟨(R u49 Z2490 49),Z7140,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3418⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5276 u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u64 (R u16 Z1644 16) 64),(R Z5855 u126 126),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2661,Z7475,Z2661,Z2661⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1156,(R Z5322 u86 86),Z1156,Z1156⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z7531,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z385 72),Z4296,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1275 u26 26),(R (R Z5471 u86 86) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2066,Z6432,Z2066,Z2066⟩,⟨Z2873,Z7678,Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4672 u127 127),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1437 u26 26),(R Z5585 u127 127),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2277 107),Z6820,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3220 64)⟩,⟨⟨Z1001,Z5048,Z1001,Z1001⟩,⟨Z1582,(R (R Z5788 u126 126) u127 127),Z1582,Z1582⟩,⟨(R u113 Z2520 113),Z7260,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1176,(R Z5362 u127 127),Z1176,Z1176⟩,⟨Z1850,Z6124,Z1850,Z1850⟩,⟨(R (R Z2782 u86 86) u126 126),Z7571,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4398,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1339 90),(R Z5500 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6536,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z7770,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4730 u126 126) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1457,(R Z5704 u127 127),Z1457,Z1457⟩,⟨(R u109 Z2322 109),Z6853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3279 64)⟩,⟨⟨Z1023,(R Z5210 u86 86),Z1023,Z1023⟩,⟨Z1606,(R Z5815 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z7417,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3918,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,Z5400,Z1193,Z1193⟩,⟨(R u45 Z1892 45),Z6312,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2820,Z7601,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z551 107),Z4536,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1355 90),Z5535,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2224 43),Z6620,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),Z7797,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z936,Z4949,Z936,Z936⟩,⟨Z1505,(R Z5751 u127 127),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7078,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3351⟩,⟨⟨Z1044,Z5248,Z1044,Z1044⟩,⟨(R u64 Z1632 64),(R (R Z5835 u102 102) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2626,Z7448,Z2626,Z2626⟩,Z3637⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4118 u127 127),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),(R Z5421 u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2022,Z6380,Z2022,Z2022⟩,⟨(R u64 Z2849 64),Z7647,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4588 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,(R Z5562 u102 102),Z1404,Z1404⟩,⟨(R u107 Z2241 107),Z6784,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3102⟩,⟨⟨Z984,(R Z5013 u102 102),Z984,Z984⟩,⟨(R Z1541 u26 26),Z5771,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u49 Z2496 49),Z7154,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3465⟩,⟨⟨Z1099,(R Z5288 u102 102),Z1099,Z1099⟩,⟨(R Z1672 u80 80),(R Z5859 u127 127),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2669,Z7484,Z2669,Z2669⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z5328,Z1160,Z1160⟩,⟨(R Z1781 u66 66),Z5992,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2719 113),Z7535,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R Z4324 u86 86),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u90 Z1281 90),(R (R Z5479 u86 86) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u72 Z2082 72),Z6440,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2882,Z7688,Z2882,Z2882⟩⟩,⟨⟨Z767,(R Z4688 u126 126),Z767,Z767⟩,⟨(R u90 Z1442 90),Z5660,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2303 45),Z6825,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z1005,(R Z5052 u126 126),Z1005,Z1005⟩,⟨Z1586,(R Z5793 u102 102),Z1586,Z1586⟩,⟨(R u49 Z2524 49),Z7288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,(R Z5374 u102 102),Z1180,Z1180⟩,⟨Z1858,Z6148,Z1858,Z1858⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z7576,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4410,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1343 90),(R (R Z5504 u86 86) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,Z6560,Z2176,Z2176⟩,⟨(R Z2970 u26 26),Z7776,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1466,Z5711,Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z6858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3283 64)⟩,⟨⟨Z1027,(R (R Z5220 u86 86) u126 126),Z1027,Z1027⟩,⟨Z1615,(R (R Z5821 u102 102) u126 126),Z1615,Z1615⟩,⟨(R u113 Z2556 113),Z7423,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3582⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4064 u86 86),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1197,Z5408,Z1197,Z1197⟩,⟨Z1955,Z6328,Z1955,Z1955⟩,⟨(R Z2837 u127 127),Z7608,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4550 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R Z5541 u127 127),Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z6692,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,Z7819,Z3052,Z3052⟩⟩,⟨⟨Z957,Z4969,Z957,Z957⟩,⟨Z1510,Z5757,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7098,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩,⟨⟨Z1063,(R Z5267 u127 127),Z1063,Z1063⟩,⟨Z1636,(R Z5845 u126 126),Z1636,Z1636⟩,⟨Z2647,Z7455,Z2647,Z2647⟩,Z3652⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4216,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1234,(R Z5428 u86 86),Z1234,Z1234⟩,⟨Z2047,Z6402,Z2047,Z2047⟩,⟨Z2853,Z7653,Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),Z4608,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,Z5569,Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z6797,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z989,Z5017,Z989,Z989⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5776,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u113 Z2507 113),Z7193,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨Z1106,(R Z5297 u127 127),Z1106,Z1106⟩,⟨(R (R Z1676 u80 80) u128 128),Z5863,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨Z2673,Z7498,Z2673,Z2673⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3799,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1164,Z5335,Z1164,Z1164⟩,⟨(R u107 Z1815 107),Z6009,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2731,Z7543,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),(R Z4360 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1287 90),(R (R (R Z5486 u86 86) u102 102) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2092,Z6460,Z2092,Z2092⟩,⟨Z2889,Z7714,Z2889,Z2889⟩⟩,⟨⟨(R Z775 u80 80),(R Z4704 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1448,(R Z5670 u126 126),Z1448,Z1448⟩,⟨(R u109 Z2313 109),Z6839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3271 64)⟩,⟨⟨Z1009,(R (R Z5056 u126 126) u127 127),Z1009,Z1009⟩,⟨Z1590,Z5807,Z1590,Z1590⟩,⟨(R u49 Z2528 49),Z7402,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1185,(R Z5380 u126 126),Z1185,Z1185⟩,⟨Z1879,Z6182,Z1879,Z1879⟩,⟨Z2797,Z7588,Z2797,Z2797⟩⟩,⟨⟨Z512,(R Z4418 u127 127),Z512,Z512⟩,⟨(R u90 Z1347 90),(R (R (R Z5508 u86 86) u126 126) u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2201,Z6586,Z2201,Z2201⟩,⟨Z2986,Z7782,Z2986,Z2986⟩⟩,⟨⟨Z883,(R Z4935 u126 126),Z883,Z883⟩,⟨Z1472,(R Z5723 u126 126),Z1472,Z1472⟩,⟨(R u45 Z2331 45),Z6869,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3320⟩,⟨⟨Z1031,Z5225,Z1031,Z1031⟩,⟨(R Z1623 u127 127),(R (R Z5826 u102 102) u126 126),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2579 49),Z7427,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩⟩,⟨⟨⟨Z176,Z4080,Z176,Z176⟩,⟨Z1202,Z5412,Z1202,Z1202⟩,⟨(R Z1967 u6 6),Z6340,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2841,Z7623,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z576 16),Z4568,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1371,Z5548,Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z6751,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,Z7833,Z3067,Z3067⟩⟩,⟨⟨Z967,(R Z4977 u126 126),Z967,Z967⟩,⟨Z1516,(R Z5763 u102 102),Z1516,Z1516⟩,⟨(R Z2483 u80 80),Z7114,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3388⟩,⟨⟨Z1083,Z5272,Z1083,Z1083⟩,⟨(R u64 Z1640 64),(R Z5850 u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2652,Z7459,Z2652,Z2652⟩,Z3671⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4240,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u72 Z1244 72),(R Z5450 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2051,Z6412,Z2051,Z2051⟩,⟨(R u64 Z2857 64),Z7657,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4632 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,Z5577,Z1419,Z1419⟩,⟨(R u107 Z2269 107),Z6806,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z993,Z5023,Z993,Z993⟩,⟨Z1574,Z5780,Z1574,Z1574⟩,⟨(R u113 Z2511 113),Z7218,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩,⟨⟨Z1148,(R Z5305 u126 126),Z1148,Z1148⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5867 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2677,Z7507,Z2677,Z2677⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1153,(R Z5311 u127 127),Z1153,Z1153⟩,⟨Z1748,(R (R Z5872 u126 126) u127 127),Z1748,Z1748⟩,⟨(R u49 Z2682 49),Z7526,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z4258,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1254,(R Z5468 u86 86),Z1254,Z1254⟩,⟨Z2060,Z6422,Z2060,Z2060⟩,⟨Z2869,Z7673,Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4656,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1434 u26 26),(R Z5582 u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2274 107),Z6814,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3174 64)⟩,⟨⟨Z998,Z5037,Z998,Z998⟩,⟨Z1579,(R Z5785 u127 127),Z1579,Z1579⟩,⟨(R u113 Z2517 113),Z7234,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,Z5353,Z1172,Z1172⟩,⟨Z1844,Z6116,Z1844,Z1844⟩,⟨Z2754,Z7568,Z2754,Z2754⟩⟩,⟨⟨Z459,Z4384,Z459,Z459⟩,⟨(R u90 Z1335 90),(R (R Z5497 u86 86) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6480,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7752,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4720 u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u90 Z1453 90),(R Z5701 u127 127),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2319 109),Z6850,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3276 64)⟩,⟨⟨Z1020,Z5204,Z1020,Z1020⟩,⟨Z1601,(R Z5812 u126 126),Z1601,Z1601⟩,⟨(R u113 Z2549 113),Z7413,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3557⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z1190,(R Z5394 u102 102),Z1190,Z1190⟩,⟨Z1887,Z6300,Z1887,Z1887⟩,⟨Z2812,Z7598,Z2812,Z2812⟩⟩,⟨⟨(R u107 Z545 107),(R Z4512 u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1352 90),(R Z5530 u126 126),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2206,Z6604,Z2206,Z2206⟩,⟨(R u43 Z3005 43),Z7789,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z908 u26 26),Z4945,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1494,Z5747,Z1494,Z1494⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7069,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3328⟩,⟨⟨Z1038,(R Z5233 u126 126),Z1038,Z1038⟩,⟨(R u64 Z1629 64),(R Z5832 u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2614 113),Z7435,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1216,(R (R Z5417 u126 126) u127 127),Z1216,Z1216⟩,⟨Z2015,Z6368,Z2015,Z2015⟩,⟨Z2846,Z7643,Z2846,Z2846⟩⟩,⟨⟨Z593,(R Z4582 u126 126),Z593,Z593⟩,⟨Z1391,Z5556,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z6779,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z980,Z5009,Z980,Z980⟩,⟨Z1528,Z5768,Z1528,Z1528⟩,⟨(R u49 Z2491 49),Z7141,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3439⟩,⟨⟨(R Z1094 u69 69),(R Z5283 u126 126),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z5856 u127 127),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2663,Z7476,Z2663,Z2663⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1157,(R Z5324 u86 86),Z1157,Z1157⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨(R u113 Z2712 113),Z7532,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4300,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1276 u26 26),(R (R Z5472 u86 86) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2072 u8 8),Z6434,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2876,Z7679,Z2876,Z2876⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4676,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1439 u26 26),(R (R Z5586 u126 126) u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2278 107),Z6822,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3237⟩,⟨⟨Z1002,(R Z5049 u126 126),Z1002,Z1002⟩,⟨Z1583,(R Z5789 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z7261,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1177,Z5363,Z1177,Z1177⟩,⟨Z1853,Z6132,Z1853,Z1853⟩,⟨(R (R Z2783 u86 86) u102 102),Z7572,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z486 78),Z4400,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1340 90),(R (R Z5501 u86 86) u126 126),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6540,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z7771,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4732 u126 126) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1458,(R Z5705 u126 126),Z1458,Z1458⟩,⟨(R u109 Z2323 109),Z6854,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z1024,(R Z5211 u86 86),Z1024,Z1024⟩,⟨Z1609,(R (R Z5816 u126 126) u127 127),Z1609,Z1609⟩,⟨(R u113 Z2553 113),Z7418,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3919,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1194,(R Z5402 u127 127),Z1194,Z1194⟩,⟨(R u45 Z1898 45),Z6314,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2823,Z7602,Z2823,Z2823⟩⟩,⟨⟨(R u107 Z554 107),Z4544,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1356 90),Z5537,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2225 43),Z6624,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3035 107),Z7798,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z941,(R Z4961 u86 86),Z941,Z941⟩,⟨Z1506,(R (R Z5752 u126 126) u127 127),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7086,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3352⟩,⟨⟨Z1050,(R Z5257 u127 127),Z1050,Z1050⟩,⟨(R u16 Z1633 16),(R (R Z5836 u102 102) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2628,Z7449,Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4120 u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1226 u8 8),(R Z5424 u86 86),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2043,Z6384,Z2043,Z2043⟩,⟨Z2850,Z7648,Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),(R Z4592 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1407,(R Z5563 u102 102),Z1407,Z1407⟩,⟨Z2242,Z6788,Z2242,Z2242⟩,(R Z3103 u128 128)⟩,⟨⟨Z985,Z5014,Z985,Z985⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5772 u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u49 Z2499 49),Z7167,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3472⟩,⟨⟨Z1100,(R (R Z5290 u102 102) u126 126),Z1100,Z1100⟩,⟨(R Z1673 u128 128),(R Z5860 u126 126),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨Z2670,Z7489,Z2670,Z2670⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z5329,Z1161,Z1161⟩,⟨(R (R Z1782 u66 66) u102 102),Z5996,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2720 113),Z7536,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(R Z4328 u86 86),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1283 90),(R (R Z5483 u86 86) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨Z2885,Z7700,Z2885,Z2885⟩⟩,⟨⟨(R Z772 u80 80),Z4696,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u90 Z1443 90),(R Z5661 u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2306 45),Z6826,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 Z3268 64)⟩,⟨⟨Z1006,(R Z5053 u127 127),Z1006,Z1006⟩,⟨Z1587,(R (R Z5794 u102 102) u126 126),Z1587,Z1587⟩,⟨(R u49 Z2525 49),Z7398,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z5375,Z1181,Z1181⟩,⟨Z1859,Z6152,Z1859,Z1859⟩,⟨Z2787,Z7579,Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4412,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1344 90),(R (R Z5505 u86 86) u127 127),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2177,Z6572,Z2177,Z2177⟩,⟨(R Z2971 u26 26),Z7777,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4929 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1467,Z5712,Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z6863,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z1028,(R (R Z5221 u86 86) u127 127),Z1028,Z1028⟩,⟨(R Z1620 u127 127),(R Z5823 u102 102),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2557 113),Z7424,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4066,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1198,Z5409,Z1198,Z1198⟩,⟨Z1964,Z6332,Z1964,Z1964⟩,⟨(R Z2838 u127 127),Z7609,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z565,(R Z4552 u127 127),Z565,Z565⟩,⟨Z1361,Z5542,Z1361,Z1361⟩,⟨(R u107 Z2229 107),Z6696,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3054,Z7823,Z3054,Z3054⟩⟩,⟨⟨Z958,Z4974,Z958,Z958⟩,⟨Z1513,Z5758,Z1513,Z1513⟩,⟨Z2435,Z7103,Z2435,Z2435⟩,Z3359⟩,⟨⟨Z1064,Z5268,Z1064,Z1064⟩,⟨(R u16 Z1637 16),Z5847,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2648,Z7456,Z2648,Z2648⟩,Z3653⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4220,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1235 72),(R (R Z5429 u86 86) u126 126),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2048,Z6404,Z2048,Z2048⟩,⟨(R u64 Z2854 64),Z7654,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4612,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1411,(R Z5570 u126 126),Z1411,Z1411⟩,⟨(R u43 Z2249 43),Z6800,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z990,Z5018,Z990,Z990⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5777 u126 126),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u113 Z2508 113),Z7206,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨Z1108,Z5298,Z1108,Z1108⟩,⟨(R (R Z1677 u80 80) u128 128),(R Z5864 u126 126),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨Z2674,Z7502,Z2674,Z2674⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,Z5336,Z1165,Z1165⟩,⟨(R u107 Z1819 107),Z6012,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2734,Z7544,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4364 u86 86) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1290 90),(R Z5491 u86 86),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u72 Z2093 72),Z6464,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2890 u128 128),Z7733,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,(R Z4706 u127 127),Z776,Z776⟩,⟨Z1449,(R Z5671 u127 127),Z1449,Z1449⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3272 64)⟩,⟨⟨Z1016,Z5194,Z1016,Z1016⟩,⟨Z1591,Z5808,Z1591,Z1591⟩,⟨(R u49 Z2529 49),Z7405,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z5381 u127 127),Z1186,Z1186⟩,⟨Z1880,Z6196,Z1880,Z1880⟩,⟨Z2807,Z7589,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z519 43),(R Z4420 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1348 90),Z5521,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2202,Z6587,Z2202,Z2202⟩,⟨(R u90 Z2987 90),Z7783,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4936 u127 127),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1477,Z5743,Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6870,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨Z1033,Z5226,Z1033,Z1033⟩,⟨(R Z1624 u127 127),(R (R Z5827 u102 102) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u49 Z2588 49),Z7428,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4084,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1203,(R Z5413 u126 126),Z1203,Z1203⟩,⟨(R Z1969 u6 6),Z6350,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u64 Z2842 64),Z7627,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4570,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1383,(R Z5549 u126 126),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z6752,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3070 64),Z7834,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z968,(R Z4978 u127 127),Z968,Z968⟩,⟨Z1517,(R Z5764 u102 102),Z1517,Z1517⟩,⟨(R (R Z2484 u80 80) u128 128),Z7128,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3412⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5273,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u64 (R u16 Z1641 16) 64),(R Z5851 u127 127),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2653,Z7464,Z2653,Z2653⟩,Z3672⟩⟩,⟨⟨⟨Z343,Z4244,Z343,Z343⟩,⟨Z1245,(R (R Z5453 u86 86) u127 127),Z1245,Z1245⟩,⟨Z2052,Z6414,Z2052,Z2052⟩,⟨(R u64 Z2858 64),Z7658,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4636 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1420,Z5578,Z1420,Z1420⟩,⟨(R u107 Z2270 107),Z6808,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3162 64)⟩,⟨⟨Z994,Z5024,Z994,Z994⟩,⟨Z1575,(R Z5781 u126 126),Z1575,Z1575⟩,⟨(R u113 Z2512 113),Z7219,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨Z1149,(R Z5306 u127 127),Z1149,Z1149⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5868 u126 126) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2678,Z7508,Z2678,Z2678⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1154,(R (R Z5312 u126 126) u127 127),Z1154,Z1154⟩,⟨Z1749,Z5960,Z1749,Z1749⟩,⟨(R u49 Z2688 49),Z7527,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z4260,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1266,(R Z5469 u86 86),Z1266,Z1266⟩,⟨Z2061,Z6426,Z2061,Z2061⟩,⟨Z2870,Z7674,Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4664,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1435 u26 26),(R Z5583 u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2275 107),Z6818,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3176⟩,⟨⟨Z999,Z5044,Z999,Z999⟩,⟨Z1580,(R Z5786 u126 126),Z1580,Z1580⟩,⟨(R u113 Z2518 113),Z7248,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1174,Z5358,Z1174,Z1174⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨Z2756,Z7569,Z2756,Z2756⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4390 u102 102),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),(R (R Z5498 u86 86) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6484,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z7764,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4724 u126 126),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u90 Z1454 90),Z5702,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2320 109),Z6851,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3277 64)⟩,⟨⟨Z1021,(R Z5207 u127 127),Z1021,Z1021⟩,⟨Z1603,(R Z5813 u127 127),Z1603,Z1603⟩,⟨(R u113 Z2550 113),Z7414,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1191,(R (R Z5396 u102 102) u127 127),Z1191,Z1191⟩,⟨Z1888,Z6302,Z1888,Z1888⟩,⟨Z2816,Z7599,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z547 107),Z4514,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1353 90),(R Z5531 u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2222 43),Z6608,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),Z7791,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z924 90),Z4946,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1497,(R Z5749 u127 127),Z1497,Z1497⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7070,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3337⟩,⟨⟨Z1040,(R Z5234 u127 127),Z1040,Z1040⟩,⟨Z1630,(R (R Z5833 u102 102) u126 126),Z1630,Z1630⟩,⟨(R u113 Z2616 113),Z7444,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩,⟨⟨⟨Z300,Z4112,Z300,Z300⟩,⟨(R Z1222 u8 8),(R Z5419 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2017,Z6372,Z2017,Z2017⟩,⟨Z2847,Z7644,Z2847,Z2847⟩⟩,⟨⟨Z605,(R Z4584 u126 126),Z605,Z605⟩,⟨Z1394,(R Z5557 u126 126),Z1394,Z1394⟩,⟨(R u107 Z2239 107),Z6780,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z981,(R Z5011 u127 127),Z981,Z981⟩,⟨Z1534,Z5769,Z1534,Z1534⟩,⟨(R u49 Z2493 49),Z7142,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3462⟩,⟨⟨Z1096,(R Z5284 u127 127),Z1096,Z1096⟩,⟨Z1656,Z5857,Z1656,Z1656⟩,⟨Z2664,Z7479,Z2664,Z2664⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R (R Z5325 u86 86) u126 126),Z1158,Z1158⟩,⟨(R (R Z1779 u66 66) u102 102),Z5980,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2713 113),Z7533,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z389 72),Z4304,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1278 u26 26),(R Z5477 u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2074 u8 8),Z6436,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2878,Z7682,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z732 16),Z4680,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u90 Z1440 90),Z5653,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2294,Z6823,Z2294,Z2294⟩,(R u64 Z3265 64)⟩,⟨⟨Z1003,(R Z5050 u127 127),Z1003,Z1003⟩,⟨Z1584,(R Z5791 u102 102),Z1584,Z1584⟩,⟨Z2522,Z7274,Z2522,Z2522⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1178,Z5368,Z1178,Z1178⟩,⟨Z1856,Z6136,Z1856,Z1856⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z7573,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u90 Z488 90),Z4404,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1341 90),(R (R Z5502 u86 86) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,Z6552,Z2155,Z2155⟩,⟨Z2958,Z7772,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4922 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1459,(R Z5706 u127 127),Z1459,Z1459⟩,⟨(R u109 Z2324 109),Z6856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3281 64)⟩,⟨⟨Z1025,(R Z5217 u86 86),Z1025,Z1025⟩,⟨Z1610,(R Z5818 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2554 113),Z7419,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3578⟩⟩,⟨⟨⟨Z165,Z4056,Z165,Z165⟩,⟨Z1195,Z5404,Z1195,Z1195⟩,⟨(R u109 Z1930 109),Z6316,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2834 u127 127),Z7603,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4546 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1358 90),Z5538,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2226 107),Z6648,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),Z7799,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z944,(R Z4962 u86 86),Z944,Z944⟩,⟨Z1507,Z5754,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7091,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3353⟩,⟨⟨Z1051,Z5258,Z1051,Z1051⟩,⟨(R u64 Z1634 64),(R (R (R Z5837 u102 102) u126 126) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2645,Z7453,Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨(R Z325 u8 8),Z4200,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1227 u8 8),(R Z5426 u86 86),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2044,Z6388,Z2044,Z2044⟩,⟨(R u64 Z2851 64),Z7649,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z615,Z4596,Z615,Z615⟩,⟨Z1408,(R (R Z5564 u102 102) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2244 43),Z6789,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3104 u128 128)⟩,⟨⟨Z986,Z5015,Z986,Z986⟩,⟨(R u90 Z1546 90),Z5774,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u49 Z2505 49),Z7189,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3473⟩,⟨⟨Z1102,Z5293,Z1102,Z1102⟩,⟨(R (R Z1674 u80 80) u128 128),(R Z5861 u127 127),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨Z2671,Z7492,Z2671,Z2671⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,Z5330,Z1162,Z1162⟩,⟨(R u43 Z1789 43),Z6006,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),Z7537,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4332 u86 86),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u90 Z1284 90),(R (R Z5484 u86 86) u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u72 Z2084 72),Z6456,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2887 u128 128),Z7701,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4700,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1444,(R Z5662 u127 127),Z1444,Z1444⟩,⟨(R u45 Z2309 45),Z6830,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 Z3269 64)⟩,⟨⟨Z1007,(R Z5054 u126 126),Z1007,Z1007⟩,⟨Z1588,Z5797,Z1588,Z1588⟩,⟨(R u49 Z2526 49),Z7399,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨Z1862,Z6156,Z1862,Z1862⟩,⟨Z2795,Z7584,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z498 78),(R Z4414 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1345 90),(R (R Z5506 u86 86) u126 126),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2178,Z6580,Z2178,Z2178⟩,⟨(R Z2972 u26 26),Z7778,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4931,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1468,(R Z5715 u126 126),Z1468,Z1468⟩,⟨(R u109 Z2328 109),Z6864,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩,⟨⟨Z1029,Z5223,Z1029,Z1029⟩,⟨(R Z1621 u127 127),(R Z5824 u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2558 113),Z7425,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4068,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1199,(R Z5410 u126 126),Z1199,Z1199⟩,⟨(R Z1965 u6 6),Z6334,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2839 u127 127),Z7614,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z567,Z4556,Z567,Z567⟩,⟨Z1362,Z5546,Z1362,Z1362⟩,⟨(R u107 Z2230 107),Z6739,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3063 64),Z7825,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z959,Z4975,Z959,Z959⟩,⟨Z1514,(R Z5759 u126 126),Z1514,Z1514⟩,⟨(R u64 (R u16 Z2455 16) 64),Z7104,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,Z3382⟩,⟨⟨Z1065,(R Z5269 u102 102),Z1065,Z1065⟩,⟨(R u64 Z1638 64),(R Z5848 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2650,Z7457,Z2650,Z2650⟩,Z3654⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4224 u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1236,(R (R Z5430 u86 86) u127 127),Z1236,Z1236⟩,⟨Z2049,Z6406,Z2049,Z2049⟩,⟨(R u64 Z2855 64),Z7655,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4616 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1413,Z5574,Z1413,Z1413⟩,⟨(R u43 Z2250 43),Z6801,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z991,(R Z5019 u126 126),Z991,Z991⟩,⟨Z1572,(R Z5778 u127 127),Z1572,Z1572⟩,⟨(R u113 Z2509 113),Z7215,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩,⟨⟨Z1110,(R Z5301 u126 126),Z1110,Z1110⟩,⟨Z1678,(R Z5865 u127 127),Z1678,Z1678⟩,⟨Z2675,Z7503,Z2675,Z2675⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,Z5337,Z1166,Z1166⟩,⟨(R u107 Z1828 107),Z6016,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2748,Z7548,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4368 u86 86) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R (R Z5492 u86 86) u126 126),Z1293,Z1293⟩,⟨(R u72 Z2094 72),Z6472,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2891 u128 128),Z7736,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4708 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u90 Z1450 90),Z5698,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2315 109),Z6844,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3273 64)⟩,⟨⟨Z1017,Z5196,Z1017,Z1017⟩,⟨Z1592,(R Z5809 u126 126),Z1592,Z1592⟩,⟨(R u49 Z2530 49),Z7406,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,Z5386,Z1187,Z1187⟩,⟨Z1884,Z6204,Z1884,Z1884⟩,⟨Z2809,Z7593,Z2809,Z2809⟩⟩,⟨⟨(R u43 Z522 43),Z4476,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1349 90),Z5522,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2203,Z6588,Z2203,Z2203⟩,⟨(R u90 Z2988 90),Z7784,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z905 u26 26),Z4938,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1483,Z5744,Z1483,Z1483⟩,⟨(R u45 Z2335 45),Z6871,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324⟩,⟨⟨Z1035,Z5230,Z1035,Z1035⟩,⟨Z1625,(R Z5828 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2602 113),Z7429,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4088,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1205,(R Z5414 u127 127),Z1205,Z1205⟩,⟨Z1996,Z6352,Z1996,Z1996⟩,⟨Z2843,Z7628,Z2843,Z2843⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1385,(R Z5550 u127 127),Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z6755,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3087,Z7837,Z3087,Z3087⟩⟩,⟨⟨Z969,Z4992,Z969,Z969⟩,⟨Z1518,(R Z5765 u102 102),Z1518,Z1518⟩,⟨(R (R Z2485 u80 80) u128 128),Z7134,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3413⟩,⟨⟨(R Z1090 u86 86),Z5274,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u16 Z1642 16),(R (R Z5852 u126 126) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2654,Z7470,Z2654,Z2654⟩,Z3674⟩⟩,⟨⟨⟨Z345,(R Z4246 u126 126),Z345,Z345⟩,⟨(R u72 Z1246 72),(R Z5460 u86 86),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2054,Z6416,Z2054,Z2054⟩,⟨Z2859,Z7660,Z2859,Z2859⟩⟩,⟨⟨(R u109 Z660 109),(R Z4640 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1421,(R Z5579 u126 126),Z1421,Z1421⟩,⟨(R u107 Z2271 107),Z6809,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3169 64)⟩,⟨⟨Z995,(R Z5031 u102 102),Z995,Z995⟩,⟨Z1576,(R Z5782 u127 127),Z1576,Z1576⟩,⟨(R u113 Z2513 113),Z7223,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩,⟨⟨Z1150,Z5307,Z1150,Z1150⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5869 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2679,Z7513,Z2679,Z2679⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24388 ok24388)
