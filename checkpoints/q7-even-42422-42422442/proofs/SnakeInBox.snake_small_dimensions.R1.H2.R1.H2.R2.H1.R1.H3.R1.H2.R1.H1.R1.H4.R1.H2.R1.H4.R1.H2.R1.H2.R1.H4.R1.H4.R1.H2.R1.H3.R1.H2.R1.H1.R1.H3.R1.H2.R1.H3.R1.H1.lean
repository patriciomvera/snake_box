import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s36835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8707610878401625505806) (lf 57349)) (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956079) (lf 6862963501421172195358) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 76971384471564) (lf 1990851) (lf 1990851))) (node (node (lf 40134926082057) (lf 3408207) (lf 8560036937906308562980) (lf 40134926082057)) (node (lf 57727112241161) (lf 6715389541134645952528) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 105564391079976) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 950367284655325222) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370723245044590043146) (lf 3342721) (lf 93462515351594) (lf 81605370723245044590043146)) (node (lf 129753983303844) (lf 6715371531134182948888) (lf 129753983303844) (lf 129753983303844)) (node (lf 1990867) (lf 9150539918246993887276) (lf 1990867) (lf 1990867)) (node (lf 16712114389) (lf 639585917098639368) (lf 16712114389) (lf 16712114389))) (node (node (lf 954846693886673028) (lf 10940039198) (lf 1099008059235991612) (lf 954846693886673028)) (node (lf 34638441930791) (lf 837761893560287260) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007691) (lf 9371810782835944980538) (lf 1007691) (lf 1007691)) (node (lf 1148553160883421374) (lf 738667307924226060) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3359023) (lf 7010564466812788293646) (lf 1597579)) (node (lf 303139) (lf 16644595832) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 7084369466302363254814) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 122605076447246) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001391241) (lf 3318163) (lf 1044925280483147812) (lf 92919001391241)) (node (lf 92919873962120) (lf 6863008529720864587792) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560226109437932765320) (lf 9371954888128416448552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 200118431989804) (lf 1098994318964588586) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 26939175854093) (lf 1116982327450206224) (lf 8707908131370195288106) (lf 26939175854093)) (node (lf 61026049810471) (lf 8264916047727113371672) (lf 61026049810471) (lf 61026049810471)) (node (lf 974937) (lf 1116994970222805038) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 765686706665242632) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 1116985074618228776) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 102258474074140) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 116561118134336) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 7674611223571009454092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 765693303735009300) (lf 10000343173)) (node (lf 125905692598437) (lf 6862873421732043227152) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 116558836432926) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 1062965520469164052) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3342697) (lf 765703200144965670) (lf 11476770955)) (node (lf 129204227498123) (lf 9371810759746200797200) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300559) (lf 7822239236948668891180) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718443) (lf 14965768248) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 1008913529116033048) (lf 129749620326448) (lf 114908697059469)) (node (lf 35737416572945) (lf 9371765728147973521432) (lf 35737416572945) (lf 35737416572945)) (node (lf 1630359) (lf 1008919572671741998) (lf 1630359) (lf 1630359)) (node (lf 136905708437720) (lf 855758700152324104) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269787) (lf 1144021519279570988) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 864793387331960860) (lf 34638710399019) (lf 34638710399019)) (node (lf 2089183) (lf 123159530176596) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 76969840934924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 93469226270762) (lf 9597689991)) (node (lf 127005875298439) (lf 1143993478645252112) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940565910645915652) (lf 927833887449923624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257865) (lf 116009482977316) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652997286160605188) (lf 3342709) (lf 1062940778772791334) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 83565970948120) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502259728) (lf 109962706092076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15839592656) (lf 134154579509308) (lf 15839592656) (lf 15839592656))) (node (node (lf 10403094675) (lf 116559171977244) (lf 114354578489400) (lf 10403094675)) (node (lf 16308986035) (lf 7822347312344609701912) (lf 16308986035) (lf 16308986035)) (node (lf 16711885013) (lf 9150449851752004452406) (lf 16711885013) (lf 16711885013)) (node (lf 16846332141) (lf 6272532573176966791180) (lf 16846332141) (lf 16846332141))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 17046683676) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 950352988990685192) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 9003056020057410568204) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 765690006005432334) (lf 155659)) (node (lf 106113677910161) (lf 1144021520621748288) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216705583) (lf 7600833264370896437278) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315726437) (lf 950367282910494732) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869320014209030) (lf 3211601) (lf 7010528450110397169700) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 94567664025616) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 9371810772940340330536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1098994318696153126) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 734173610343907344) (lf 1098971775351849002) (lf 87420906365063)) (node (lf 26941189349415) (lf 7822176175558769311768) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632900) (lf 9372062976718496792620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 87970057519112) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 1116982328389730334) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 927833887449874460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 123157785346106) (lf 1827037) (lf 1827037)) (node (lf 8523620417) (lf 8707601870102859120652) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1089541) (lf 3244337) (lf 855761998687207438) (lf 1089541)) (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 864796144299327646) (lf 9150404802561591132190) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15906676901) (lf 116009215361044) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 3473761) (lf 90163980468260) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 9150404794865009737744) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663051) (lf 864785690750468140) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 14160461872) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 107212584484888) (lf 1071954575231434800) (lf 44533509398543)) (node (lf 61027123585039) (lf 900803493190025240) (lf 61027123585039) (lf 61027123585039)) (node (lf 103367511432038938879508502) (lf 954868679756480558) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 8560054936911655288840) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 878304193461829676) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136297) (lf 113254932529180) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321749) (lf 8265069192104676802624) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 9002776796880513089548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3326265) (lf 81367887446036) (lf 11074117765)) (node (lf 15369347237) (lf 9150269686876188377104) (lf 15369347237) (lf 15369347237)) (node (lf 11806208975238779568176) (lf 8265069173412979130398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 116009886548010) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3260781) (lf 855775192826642470) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 9371846788543219826704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 7379535393577343860780) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 127557509644344) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417976457) (lf 1144021517937393688) (lf 936856480001851440) (lf 88520417976457)) (node (lf 11215908654132681342992) (lf 9150422813661565763608) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 1144030862041055278) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 1062924286098374664) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 109964249595950) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 1116994970222805020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961569) (lf 139653010145376) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440913) (lf 855760899175579660) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 104464342564912) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 7084261372214724771856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 1144006672784932904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 122606552842276) (lf 16712016101) (lf 16712016101))) (node (node (lf 79174300680324) (lf 3506553) (lf 8781713119864653971494) (lf 79174300680324)) (node (lf 33538393350157) (lf 954846689523630104) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206735) (lf 9150485875051465343020) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 1044951125986181200) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 136350381572124) (lf 134148203708472) (lf 1220629)) (node (lf 12013838485) (lf 9150593950447406153752) (lf 12013838485) (lf 12013838485)) (node (lf 15101272217) (lf 116560447045686) (lf 15101272217) (lf 15101272217)) (node (lf 16779215068) (lf 8781289767206029213708) (lf 16779215068) (lf 16779215068))) (node (node (lf 10551960982613777367054) (lf 878307492936286266) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423172670715281452) (lf 1117015860944044060) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 106994141370981130044981282) (lf 116007604027400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 765699907113009166) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 78069084061710) (lf 1204357)) (node (lf 123705863905425) (lf 13826023502) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672799) (lf 9371720695450234617886) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852630117) (lf 950349690858405902) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3424597) (lf 8707628904894762926116) (lf 92919001325703)) (node (lf 57728186064937) (lf 837748699420803088) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013061) (lf 9371846801737359360040) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 116009885696042) (lf 16040943787) (lf 16040943787))) (node (node (lf 711647915559436422) (lf 89619861717008) (lf 1044928579018129450) (lf 711647915559436422)) (node (lf 34637904994343) (lf 774702701878804504) (lf 34637904994343) (lf 34637904994343)) (node (lf 134705007206597) (lf 927841584031383598) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523817079) (lf 738665109706276872) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 878301994170105896) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 1144006672784883740) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 9150539925943575281722) (lf 1810587) (lf 1810587)) (node (lf 211114286383168) (lf 747674507984289804) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 1062927584633257998) (lf 4630585349)) (node (lf 1351717) (lf 1144037461594194016) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656606) (lf 8264979101420431556638) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9003074085041038983332) (lf 116008409235476) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399558) (lf 3162467) (lf 936838887815741476) (lf 7379454317793767399558)) (node (lf 58827831894059) (lf 8264979093723850162192) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 1008900880973807660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941677) (lf 129756532932656) (lf 1941677) (lf 1941677))) (node (node (lf 44533509398537) (lf 878296495538143256) (lf 114354578456624) (lf 44533509398537)) (node (lf 35737416622125) (lf 1116976278525034520) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023641) (lf 13422362670) (lf 2023641) (lf 2023641)) (node (lf 8121131065) (lf 936823494652854280) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520954912905) (lf 900827139401121836) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023577) (lf 139646432821276) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843421) (lf 116561655005256) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 855760899175481356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3195197) (lf 90170691289124) (lf 13221798021)) (node (lf 30239724199943) (lf 79167924437008) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581216) (lf 9150593953745941037086) (lf 1581216) (lf 1581216)) (node (lf 9076870068535266164902) (lf 14161281080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3211631) (lf 801731997163995174) (lf 1155085)) (node (lf 33538393350187) (lf 136349106503696) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125265038) (lf 9371783753541599313964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960233) (lf 116011630624828) (lf 16040960233) (lf 16040960233))) (node (node (lf 720655664502898824) (lf 100066497314844) (lf 1062963868517138480) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 7822284261949826400280) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288969) (lf 7379535399074901999670) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 8560145008904202862600) (lf 2056435) (lf 2056435))) (node (node (lf 12550627467) (lf 123158389325870) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610987) (lf 1116998268757737500) (lf 138001528610987) (lf 138001528610987)) (node (lf 8302034753247350751392) (lf 9371954912317672259668) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178773) (lf 1062926485121630220) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 127554087092284) (lf 13356032135)) (node (lf 31338833174565) (lf 756683905322778640) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 8264961092519480180776) (lf 13893181639) (lf 13893181639)) (node (lf 16712016073) (lf 1062972118612672548) (lf 16712016073) (lf 16712016073))) (node (node (lf 94567664820356) (lf 3359103) (lf 855777391849898026) (lf 94567664820356)) (node (lf 59927477723173) (lf 6346391613663047041048) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085524113) (lf 123156845821996) (lf 123709085524113) (lf 123709085524113)) (node (lf 1675405039932162148) (lf 1099005866588143720) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10182728842672787832836) (lf 878296495940796446) (lf 1044942872669356092) (lf 10182728842672787832836)) (node (lf 11946721428) (lf 86864505847836) (lf 11946721428) (lf 11946721428)) (node (lf 9150593986187708924056) (lf 8265069186607118663734) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2089087) (lf 666609714691473420) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282391) (lf 1008908582051905594) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244535) (lf 7084306415907579953182) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 122606285062156) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 6272631653468280750094) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1044913185855242254) (lf 1204359)) (node (lf 1008894837821472912) (lf 15033983072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200686117051) (lf 10603577374) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852564517) (lf 950357387439915022) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3473751) (lf 90163980402724) (lf 92918464454789)) (node (lf 92919941079177) (lf 927820693310390288) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 139649252048936) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 950373881993625642) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764486) (lf 864780748316999696) (lf 8781505956480817807402) (lf 927828394321764486)) (node (lf 61027123601455) (lf 7379472332187444281368) (lf 61027123601455) (lf 61027123601455)) (node (lf 9003002018649834406036) (lf 1144014369366392878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130803) (lf 747672308692598792) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 13087604776) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 11543085084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 109964048269376) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 765688906225369100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 6272631656766815633428) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 5829855753602429288464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592317) (lf 7600923336363444011038) (lf 4362592317) (lf 4362592317)) (node (lf 7449927751) (lf 950363984912433172) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 3211625) (lf 1098968476816998436) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 105562780467216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100948774286038799349235726) (lf 7084369473998944649260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538450182190) (lf 950373882530496562) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10035389090457605750792) (lf 10939990040) (lf 104457765879856) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 100065759117336) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728663) (lf 15033172014) (lf 1728663) (lf 1728663)) (node (lf 136905775554793) (lf 7674647250169005228040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711134356) (lf 954870334929666092) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11511308765289750265880) (lf 954863182198259740) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1040479) (lf 9371954905720602493000) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 1062926485121531916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3326269) (lf 91270202982438) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 900799095143366672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 837761893560336424) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 130856044986478) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 3178869) (lf 855775192826740774) (lf 24740957921293)) (node (lf 24741897609229) (lf 9372062961325334003728) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 7822284272944942678060) (lf 44535523123217) (lf 44535523123217)) (node (lf 15973843176) (lf 127558314950716) (lf 15973843176) (lf 15973843176))) (node (node (lf 936836693155217544) (lf 105564055535644) (lf 1099008059235991600) (lf 936836693155217544)) (node (lf 12550856883) (lf 116558433779736) (lf 12550856883) (lf 12550856883)) (node (lf 5973286937) (lf 9371783759039157452854) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 8781587002582412951560) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 900827140072210486) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998013082) (lf 13825064988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 950340894362599432) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 8707745985290935238668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133315338247) (lf 3424585) (lf 6272640672762163413028) (lf 40133315338247)) (node (lf 26940786663433) (lf 8264898028930557345808) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 102265856147496) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 950357389050527782) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 3539327) (lf 1062942977795948586) (lf 43432789811215)) (node (lf 130303739125925) (lf 7822131139562495524888) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 8265069181109560524844) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 630578717843881992) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408787) (lf 878301993499017246) (lf 1062963868517138492) (lf 14295408787)) (node (lf 134152365310100) (lf 1116979577059786780) (lf 134152365310100) (lf 134152365310100)) (node (lf 761883) (lf 9371954895824997842998) (lf 761883) (lf 761883)) (node (lf 140204310388927) (lf 87970325921804) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191075032088930599054) (lf 1144021520219095098) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211759) (lf 9150341752166807830558) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892515) (lf 1004396184787566604) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 747675607227482126) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 8781397854696597929998) (lf 90117)) (node (lf 88521357598865) (lf 1008913531800387648) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823350956063) (lf 7084324430306089467934) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990819) (lf 116007872462860) (lf 1990819) (lf 1990819))) (node (node (lf 79790579942186610048679940) (lf 3440975) (lf 765702099828031524) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 6862963493724590800912) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 7822284270745919422504) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 1044951123167608870) (lf 7181262891) (lf 7181262891))) (node (node (lf 81605370723245044590043142) (lf 878285499884830736) (lf 936842186350592042) (lf 81605370723245044590043142)) (node (lf 1062944631225090188) (lf 6862945483724127797272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 9371900847131911159852) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 639585917903945736) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 13087522846) (lf 7674728344649111994430) (lf 1237015)) (node (lf 65424767508519) (lf 864783491727163420) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 9371846811632964010042) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 738667308729532428) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3457327) (lf 8781451897892126474254) (lf 1335443)) (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 100066161770526) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241445) (lf 950363984509779982) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 3375457) (lf 1062939679261065252) (lf 110511187435657)) (node (lf 127554691580068) (lf 7084369458605781860368) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262138234951729288) (lf 9372062974519473537064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860933164) (lf 116010422517808) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44531361898509) (lf 1116999919636250640) (lf 9003074050948594499626) (lf 44531361898509)) (node (lf 61026049810447) (lf 9150359763266782461976) (lf 61026049810447) (lf 61026049810447)) (node (lf 729111) (lf 1144016568389681198) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 765686707470549000) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 1144006675268616232) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 105557411610652) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056347) (lf 123158187999296) (lf 2056347) (lf 2056347)) (node (lf 3326211) (lf 8560054939110678544396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3227961) (lf 765693304540315668) (lf 11074084997)) (node (lf 11342749829) (lf 7084234350616960499728) (lf 11342749829) (lf 11342749829)) (node (lf 4362575929) (lf 123155906297886) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 1071972719723921428) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3178861) (lf 801731996492890150) (lf 13624254603)) (node (lf 837764100167843978) (lf 109960827043856) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858267791) (lf 8264961094718503436332) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 116011227922488) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417992841) (lf 1116982327987077144) (lf 130849266171952) (lf 88520417992841)) (node (lf 91880723694654925561987088) (lf 7084387477402337886232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2023575) (lf 1117005965339246638) (lf 2023575) (lf 2023575)) (node (lf 1121531563521933528) (lf 882780298319200264) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080612379) (lf 100060054863918) (lf 2080612379) (lf 2080612379)) (node (lf 33539064487979) (lf 12482723868) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826975) (lf 136353669906516) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 1044912086343680012) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 1062942981286101034) (lf 10134560903)) (node (lf 819747502366670982) (lf 6198817656675055681552) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1026937276696404162) (lf 954855485616799784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257833) (lf 122606552743972) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743115) (lf 3252619) (lf 1071947978161750054) (lf 95117487743115)) (node (lf 33538393350181) (lf 837753097467166744) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513262256791027728) (lf 7600959372857044434988) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1990771) (lf 1044951124778221630) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 116561319460892) (lf 127550328635448) (lf 12013707411)) (node (lf 16308920467) (lf 8265096191712208519192) (lf 16308920467) (lf 16308920467)) (node (lf 14564368537) (lf 109963377180726) (lf 14564368537) (lf 14564368537)) (node (lf 16443613405) (lf 639588116121894924) (lf 16443613405) (lf 16443613405))) (node (node (lf 10551960965571011592206) (lf 1144014371850010678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33539064438813) (lf 1008919572671741980) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 116007603929096) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 666610813397794830) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7674611224670521081870) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 13423370312) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705567) (lf 7822194193255813709854) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852597349) (lf 1044951121422778380) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869320014209028) (lf 3342673) (lf 7231889378995314442276) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 7600833256674315042832) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 109962437656616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 116009885630506) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431687) (lf 878288798419763216) (lf 855777391849996330) (lf 113809185431687)) (node (lf 34637904994347) (lf 8264898033328603856920) (lf 34637904994347) (lf 34637904994347)) (node (lf 102762089264516544363790356) (lf 837769590141796398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007269) (lf 6125057697579801018376) (lf 2007269) (lf 2007269))) (node (node (lf 3691241495) (lf 1116999920575774750) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 954855485616750620) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 136351925076026) (lf 1810643) (lf 1810643)) (node (lf 8120967233) (lf 9002749775282748817420) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 872488965) (lf 3260721) (lf 882783596854083598) (lf 872488965)) (node (lf 1368227) (lf 1117009268907638868) (lf 1368227) (lf 1368227)) (node (lf 1144019871287689398) (lf 9371765731446508404766) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16443547845) (lf 950349691261059092) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 1044925280483213348) (lf 7379382255801213173892)) (node (lf 127554691563656) (lf 9371765723749927010320) (lf 127554691563656) (lf 127554691563656)) (node (lf 5302214667) (lf 11543101484) (lf 5302214667) (lf 5302214667)) (node (lf 15906726061) (lf 14965768240) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175837705) (lf 734173610880778264) (lf 4026990640) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 10200924184) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777875) (lf 1008911876090232878) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 74770549178376) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560988168) (lf 864785697394393132) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 116553870065692) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 9371900858127027437632) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 801717702841729036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1062930883168141332) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 9371630615761105649680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953567392) (lf 8265096195010743402526) (lf 12953567392) (lf 12953567392)) (node (lf 16040911015) (lf 122606956314666) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3309933) (lf 1044926379994775590) (lf 11476885643)) (node (lf 1053944578863022218) (lf 113259361976336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297862) (lf 102266124582956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 130856044576824) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697043081) (lf 107212987154460) (lf 1044942872669356080) (lf 114908697043081)) (node (lf 11215908654132681310224) (lf 9371783742546483036184) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973385289) (lf 1117015860944044078) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 1071931485487333384) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579275) (lf 1335342) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 1144016568389681180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890896033) (lf 139654620758136) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457297) (lf 882782497342455820) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 10737909816) (lf 11208351879)) (node (lf 1035927981061849222) (lf 86871082516496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 6863008542915004121128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241481) (lf 950363985986175012) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3187075) (lf 801734195516145706) (lf 774698310208405636)) (node (lf 59927477755949) (lf 1008889885857382424) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085573265) (lf 9371846803936382615596) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 1071972723750453328) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 136352529055772) (lf 1062953972912341052) (lf 46731190509587)) (node (lf 16443138213) (lf 9371954879332323426328) (lf 16443138213) (lf 16443138213)) (node (lf 16711885001) (lf 123157516910646) (lf 16711885001) (lf 16711885001)) (node (lf 16779149532) (lf 6124985642184786214924) (lf 16779149532) (lf 16779149532))) (node (node (lf 86441664369572064459407374) (lf 900827140340645946) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423172670715281436) (lf 1144037459110920220) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1892581) (lf 950363984107126792) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 87970460172302) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 78069352497166) (lf 1335429)) (node (lf 123708011454617) (lf 14228414548) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216607263) (lf 819741997224280094) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693637) (lf 950350790370050062) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3539285) (lf 8781415881189735350308) (lf 110511187370119)) (node (lf 57727649128457) (lf 864770297587679248) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 116559507521576) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 116009885728810) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600770206283894702214) (lf 107212047761424) (lf 1062942977796046890) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 6715389545532692463640) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 954863182198259758) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 8560027915313891016712) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 864783498371137576) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 94561087356956) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 9150593969139103825978) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 8781397853597086302220) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1071934784022216718) (lf 1409392645)) (node (lf 10773096719422698307588) (lf 1144037463741677664) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1144019321196298398) (lf 9150422816960100646942) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892455) (lf 950357387842568212) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 3228003) (lf 1044925280483246116) (lf 7379454317793767399556)) (node (lf 90067113590792198824411146) (lf 9150422809263519252496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1116987273641312300) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 129757338239024) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035244958226898321416) (lf 107212584632344) (lf 127550328602672) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 1143997876691910680) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777815) (lf 954873077803057198) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 1044909887320358920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119307817394325) (lf 11544059948) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279021593) (lf 837769590141796380) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810645) (lf 123158724870216) (lf 1810645) (lf 1810645)) (node (lf 3178765) (lf 882782497342357516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3244349) (lf 90170691387428) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 819734300642738192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 9371954882630858309662) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 14161281084) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3285391) (lf 91263492096038) (lf 15944059559947)) (node (lf 26941055131661) (lf 139647641436176) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 7379562415175108132908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960209) (lf 116012436029500) (lf 16040960209) (lf 16040960209))) (node (node (lf 936828446616682632) (lf 107214597963804) (lf 1062977062656868400) (lf 936828446616682632)) (node (lf 11289920815357227327522) (lf 9150449835259330035736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120967257) (lf 102266795671606) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427))) (node (node (lf 837756402512576650) (lf 136350381572142) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 1144019866924613660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013431976714764448) (lf 950336496316022792) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195157) (lf 1071933684510588940) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 129753110380604) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 6862945479326081286160) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 9150404808059149271080) (lf 15503794375) (lf 15503794375)) (node (lf 16712016041) (lf 1071972720797663268) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3383707) (lf 882798990016774186) (lf 1171471)) (node (lf 59926403915789) (lf 6715326495137909162008) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 136350985551916) (lf 14027399313) (lf 14027399313)) (node (lf 1675403390463279188) (lf 5239505895649074839560) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10182981044251920580612) (lf 89620801241118) (lf 1062957271447273532) (lf 10182981044251920580612)) (node (lf 16376021156) (lf 819741997224149020) (lf 16376021156) (lf 16376021156)) (node (lf 761939) (lf 8265096208204882935862) (lf 761939) (lf 761939)) (node (lf 8523735103) (lf 738678309214519308) (lf 8523735103) (lf 8523735103))) (node (node (lf 105014166282383) (lf 1008913531397734458) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244527) (lf 92369580261406) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925351) (lf 950349690724188172) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 738668407435853838) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1062927584633159694) (lf 1597575)) (node (lf 1008911880453079192) (lf 16643981347) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 1008893184392413214) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 116008006647822) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3539287) (lf 855774093315014692) (lf 110510650499205)) (node (lf 128104447402149) (lf 1008885487811018768) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 8265069178910537269288) (lf 128107668906121) (lf 128107668906121)) (node (lf 200118431989860) (lf 1044951123436044330) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 927828394254614662) (lf 878307490117713936) (lf 7674728333653995716650) (lf 927828394254614662)) (node (lf 61026184060943) (lf 94568200896536) (lf 61026184060943) (lf 61026184060943)) (node (lf 9002984002601856041108) (lf 864793387331960878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 747672308961034248) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546503) (lf 1008898686447255592) (lf 10671546503) (lf 10671546503)) (node (lf 1107986125593821334) (lf 1008900880973791260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 7822320312737077985344) (lf 2056403) (lf 2056403)) (node (lf 3252619) (lf 765688906493804556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 738671706776043540) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 6198790635077291409424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356228145) (lf 9150449838557864919070) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927719) (lf 950367283447365652) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3228009) (lf 8707800041680603316260) (lf 2885804043)) (node (lf 90068884532267569981440010) (lf 7600923328666862616592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929465358) (lf 7379517379178834346028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503516619794991923246) (lf 1044951123972915250) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10035389090457605734408) (lf 13087473688) (lf 107756703416368) (lf 10035389090457605734408)) (node (lf 35737416605737) (lf 7600878297068635340824) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827015) (lf 16643981358) (lf 1827015) (lf 1827015)) (node (lf 136905641238745) (lf 74770817679368) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972861642219094152) (lf 1008900885470511148) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308769138242289688) (lf 1008906378532012060) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778271) (lf 116562057658446) (lf 778271) (lf 778271)) (node (lf 3326221) (lf 1071933684510490636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 91270203015206) (lf 2617368583)) (node (lf 100616656707719) (lf 9663905808) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 864783491727212584) (lf 1613893) (lf 1613893)) (node (lf 13282196222757367775272) (lf 950350791846445092) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 80999653353768227677749252) (lf 3195253) (lf 882796790993616934) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 711652306021744664) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 8265006130714777223212) (lf 53331750412305) (lf 53331750412305)) (node (lf 130857723298000) (lf 129756532932668) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1204243) (lf 107215269134364) (lf 1062947375842558002) (lf 1204243)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 105565330604086) (lf 8120901657) (lf 8120901657)) (node (lf 17114816699) (lf 9002947931467330224136) (lf 17114816699) (lf 17114816699))) (node (node (lf 10478164998020038606868) (lf 13087719478) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126002723126591642) (lf 14227767324) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 116009215262728) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 8560226075896518934540) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 747687701318516772) (lf 22541666230281)) (node (lf 57727649128487) (lf 9150341744470226436112) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 116009617260582) (lf 1925227) (lf 1925227))) (node (node (lf 43433863553039) (lf 3211649) (lf 1071950177184907306) (lf 43433863553039)) (node (lf 130303739125901) (lf 9150296712871999160344) (lf 130303739125901) (lf 130303739125901)) (node (lf 679955) (lf 9150512896649229615148) (lf 679955) (lf 679955)) (node (lf 16443662549) (lf 630578718649188360) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876933) (lf 837759151492251678) (lf 1062977062656868412) (lf 10268876933)) (node (lf 16375906452) (lf 1144001175226662940) (lf 16375906452) (lf 16375906452)) (node (lf 680011) (lf 105565599039546) (lf 680011) (lf 680011)) (node (lf 1148555360443678942) (lf 87970325954572) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140627843104918) (lf 12886237248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 9371702681051725103134) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 116007872364556) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 747675607495917582) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 765690005200125966) (lf 90119)) (node (lf 106113677910169) (lf 1116998271643877440) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576148511) (lf 7379472335485979164702) (lf 34638576148511) (lf 34638576148511)) (node (lf 1597603) (lf 76972189777932) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 765702100364902436) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 7084324422609508073488) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 8265006128515753967656) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1062965521677123622) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 89619861569552) (lf 1044928579018096682) (lf 87420906365067)) (node (lf 129753983303820) (lf 7084306412609045069848) (lf 129753983303820) (lf 129753983303820)) (node (lf 1744981) (lf 9150593961442522431532) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 7674485120582419595272) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 1008895937332641822) (lf 8560172060188781084734) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 900812289282998300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007643) (lf 113262180548666) (lf 1007643) (lf 1007643)) (node (lf 8523817057) (lf 7010501415318493364236) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597587) (lf 3178801) (lf 78069352562702) (lf 1597587)) (node (lf 352291) (lf 17047249022) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 7822239229252087496734) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443613413) (lf 1044951121556996110) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 3408225) (lf 1071946878650023972) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 100065222246416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 819749693805674540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 200118431940652) (lf 14160429104) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 26939175854089) (lf 1144003925214478352) (lf 97860561813552) (lf 26939175854089)) (node (lf 61027123585063) (lf 9371720692151699734552) (lf 61027123585063) (lf 61027123585063)) (node (lf 581655) (lf 12885426222) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 7231889363602151653384) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330428896601853558792) (lf 94568939110444) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 109955994992668) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956932425629850) (lf 136352327729216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 8707628891700623392780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 81367618945044) (lf 13221568645)) (node (lf 15369314469) (lf 83572547584016) (lf 15369314469) (lf 15369314469)) (node (lf 4362575921) (lf 136350046027806) (lf 4362575921) (lf 4362575921)) (node (lf 15638257831) (lf 1098994317488193556) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403045515) (lf 3195245) (lf 91263223595046) (lf 10403045515)) (node (lf 1053944578930204834) (lf 8265042144118633463824) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405666967695) (lf 9150404810258172526636) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 116011630624824) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 1116999920173121560) (lf 134148203708464) (lf 114908697059465)) (node (lf 11215908654132681343016) (lf 7379535382582227583000) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798002143725928598) (lf 1008922871206674478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708339416) (lf 936823494652952584) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3959660571) (lf 107214866432046) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 927843783054671900) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 139652204838996) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 1062926485121597452) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 10737877040) (lf 11208302727)) (node (lf 1035927981128999074) (lf 711647909048991760) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 954873085387358340) (lf 1008898681950552104) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 116009483042852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743109) (lf 3424633) (lf 1098969576328626214) (lf 95117487743109)) (node (lf 26941055082509) (lf 10200776728) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 7822320301741961707564) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 1071972722542493758) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 123156241842204) (lf 129749620326456) (lf 12013723795)) (node (lf 133603213631667) (lf 9150539907251877609496) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272265) (lf 9371846809433940754486) (lf 15101272265) (lf 15101272265)) (node (lf 137455329968348) (lf 639588116927201292) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10551960982613777399830) (lf 1144021519950659638) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738221912093) (lf 1117005965339246620) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 950357387037261832) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 666610814203101198) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 8560054940210190172174) (lf 1106053)) (node (lf 123708011454623) (lf 1144024269602144328) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638307647519) (lf 8264916051025648255006) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258181) (lf 950340894765252622) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 3375445) (lf 7674611236765148987428) (lf 84122371432583)) (node (lf 57727112224777) (lf 9150359758868735950864) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 7600959370658021179432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 122606955397162) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 774708755769425936) (lf 882798990016872490) (lf 113810124972175)) (node (lf 26941189349391) (lf 9150341748868272947224) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726248130400632852) (lf 900819985864507438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007253) (lf 6272631650169745866760) (lf 2007253) (lf 2007253))) (node (node (lf 3691175943) (lf 1144003926154002462) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841239) (lf 1008898681950502940) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810635) (lf 139650460008506) (lf 1810635) (lf 1810635)) (node (lf 211114689232960) (lf 6272640659568023879692) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 936826793187835918) (lf 1409359877)) (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 9371810785588751548574) (lf 7084387480700872769566) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16443547813) (lf 950350790772703252) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 855774093315112996) (lf 7379454313395251101828)) (node (lf 1400875) (lf 7084387473004291375120) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 927836086473179180) (lf 15772278987) (lf 15772278987)) (node (lf 1941733) (lf 127557509644336) (lf 1941733) (lf 1941733))) (node (node (lf 44531361882121) (lf 878288798956634136) (lf 104457765847088) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 927825091356901400) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827033) (lf 1116998268757737518) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 74770817613832) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560971784) (lf 878307491996762156) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 123151745138716) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 9150593972437638709312) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 76969572433932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 8781505944386189901844) (lf 11074183301)) (node (lf 1368103) (lf 756683904920027152) (lf 1368103) (lf 1368103)) (node (lf 1581246) (lf 9150539910550412492830) (lf 1581246) (lf 1581246)) (node (lf 16577781927) (lf 14966587440) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3342701) (lf 1062940778772693030) (lf 13624500363)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 8264979109117012951084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 134154579509304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114909770817677) (lf 107213926793244) (lf 1062957271447273520) (lf 114909770817677)) (node (lf 11215908654132547092496) (lf 7379562404179991855128) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8120901717) (lf 1144037459110920238) (lf 8120901717) (lf 8120901717)) (node (lf 8255332411) (lf 7231979435594699227144) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550660251) (lf 1597486) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 12885426204) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622460577) (lf 9371954909019137376334) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522833) (lf 936825693676208140) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 104464342564920) (lf 13355835527)) (node (lf 1384489) (lf 8264852992934283558928) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7084369471799921393704) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1044951123033391140) (lf 15638241449) (lf 15638241449))) (node (node (lf 94567664820362) (lf 3219847) (lf 93462246850602) (lf 94567664820362)) (node (lf 59926672416781) (lf 1116976278524887064) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448465) (lf 113261241024556) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 1098994321514725456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 139651063988252) (lf 1071961172301299772) (lf 46731190542357)) (node (lf 16443138197) (lf 9372062965723380514840) (lf 16443138197) (lf 16443138197)) (node (lf 14564270233) (lf 136351656640566) (lf 14564270233) (lf 14564270233)) (node (lf 137455329968348) (lf 6272559594774731063308) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88521357615247) (lf 12483584058) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423172670715166748) (lf 756691601904173086) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1925349) (lf 1044951121154342920) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 936836692953399310) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 855761998687109134) (lf 1597573)) (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405495) (lf 837756396002197534) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315693605) (lf 950352989393338382) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3359063) (lf 801730896981262372) (lf 110512261111943)) (node (lf 57728185999369) (lf 900799095143514128) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 123156577386536) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 122606955495466) (lf 15772246187) (lf 15772246187))) (node (node (lf 927820697673220230) (lf 819744752043212816) (lf 1071950177185005610) (lf 927820697673220230)) (node (lf 61026184060967) (lf 6862963498122637312024) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406084) (lf 1008906378532012078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 8707601867903835865096) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 878307491728326696) (lf 12282175639) (lf 12282175639)) (node (lf 855784546461073558) (lf 819749693805658140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 9371954898024021098554) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 765688905688498188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 8781505941087655018510) (lf 2483134469)) (node (lf 10773348923201055662114) (lf 1144050657881211000) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581121) (lf 9371783745845017919518) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 116008409301012) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3342691) (lf 1062939679261163556) (lf 1138699)) (node (lf 90068884532267570048622626) (lf 9371783738148436525072) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028331806735) (lf 1144008871808188460) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 116010422566962) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 819744752580083736) (lf 129749620293680) (lf 10035389073414974177288)) (node (lf 35737416622121) (lf 6863008534118911098904) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728711) (lf 13825065006) (lf 1728711) (lf 1728711)) (node (lf 8121032761) (lf 1062924286098276360) (lf 8121032761) (lf 8121032761))) (node (node (lf 119307817394313) (lf 13087637548) (lf 119307817394313) (lf 119307817394313)) (node (lf 11511056563710617518104) (lf 864791188308672540) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 794719) (lf 136352864600136) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 936825693676109836) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 1062939682751217700) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 837748699420655632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 9372062969021915398174) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 14966587452) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 15944059559941) (lf 3342703) (lf 855775192826708006) (lf 15944059559941)) (node (lf 59926672416811) (lf 9150593946049359642640) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 105564659515436) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 122609505796156) (lf 16040927441) (lf 16040927441))) (node (node (lf 936836693155233932) (lf 102265520603164) (lf 1099005860212703280) (lf 936836693155233932)) (node (lf 11289920813158002606098) (lf 109961363914776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288921) (lf 8264979114614571089974) (lf 6510288921) (lf 6510288921)) (node (lf 2056379) (lf 8560226073697495678984) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 139648916504622) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998078634) (lf 13422362652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013431976714698912) (lf 1004379691844468744) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227925) (lf 1098955282677465100) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3375433) (lf 130852622024764) (lf 1122313)) (node (lf 57727112241189) (lf 7084306408210998558736) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 9371765736944066543656) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 950352991003951142) (lf 15638012073) (lf 15638012073))) (node (node (lf 43431850270727) (lf 3473791) (lf 936842186350526506) (lf 43431850270727)) (node (lf 59927477723149) (lf 7084261376612771282968) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206673) (lf 139649520484396) (lf 15101206673) (lf 15101206673)) (node (lf 1675405039932047444) (lf 5460866824533992112136) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10182981046451145187332) (lf 107212987285534) (lf 1071964470836232252) (lf 10182981046451145187332)) (node (lf 16376021140) (lf 10603446300) (lf 16376021140) (lf 16376021140)) (node (lf 761931) (lf 9150539923744552026166) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 765699906978791436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014032031887) (lf 1116999922454822970) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244511) (lf 7600815249972386922526) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 1004392886252634124) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 738668408241160206) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 1071934784022118414) (lf 1204363)) (node (lf 1008911880453079184) (lf 16644333688) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117047) (lf 1116979577059917854) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906709733) (lf 122605076414478) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3359067) (lf 882795691481890852) (lf 92919001325701)) (node (lf 128104447402121) (lf 1116971880478523408) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9150512894450206359592) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639370194860933164) (lf 1062965521945559082) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1187857) (lf 13087408144) (lf 8560172049193664806954) (lf 1187857)) (node (lf 34637770743847) (lf 7600833261072361553944) (lf 34637770743847) (lf 34637770743847)) (node (lf 9003002017000365523092) (lf 12482723886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 7674593206973476683784) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 1008913530189774888) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 1116987273641295900) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 9150485886046581620800) (lf 1728667) (lf 1728667)) (node (lf 3285391) (lf 7010528436916257636364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 747678905225494548) (lf 4630814725)) (node (lf 11611218085) (lf 6346364587667236257808) (lf 11611218085) (lf 11611218085)) (node (lf 4362592313) (lf 9371810767442782191646) (lf 4362592313) (lf 4362592313)) (node (lf 6912794663) (lf 950373880517230612) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3260777) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 102815948431499) (lf 8265006115321614434320) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 100067101294636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538449985582) (lf 1071972721737187378) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 79724190736521) (lf 954870333587488792) (lf 114354578489392) (lf 79724190736521)) (node (lf 26941055115281) (lf 8264961083723387158552) (lf 26941055115281) (lf 26941055115281)) (node (lf 1826967) (lf 17046683694) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933528) (lf 936823494652919816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134344) (lf 1008913530458210348) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1531963) (lf 1116992771199516700) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 136353267253326) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 1098955282677366796) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 855775199403425830) (lf 2617434119)) (node (lf 127005875314855) (lf 1008885487810871312) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940559313576148996) (lf 900812289283047464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757233557544) (lf 950352990869733412) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9887580933094851559428) (lf 3228021) (lf 936839987327369254) (lf 9887580933094851559428)) (node (lf 33538124898317) (lf 756688302966538264) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750363153) (lf 9150449846254446313516) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843152) (lf 129757338239036) (lf 15973843152) (lf 15973843152))) (node (node (lf 3422724115) (lf 1335324) (lf 104457765879864) (lf 3422724115)) (node (lf 16308953267) (lf 136349643374616) (lf 16308953267) (lf 16308953267)) (node (lf 15101272277) (lf 7822284278442500816950) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 720654015100207116) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020038606860) (lf 954870335600754742) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227823600260169882) (lf 15033171996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 950349690455752712) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 8707800028486463782924) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 747687701855387684) (lf 40133852274697)) (node (lf 31338833174537) (lf 9371702673355143708688) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9150422822457658785832) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 116009617293350) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 3244417) (lf 1098971775351783466) (lf 43433863667727)) (node (lf 130303739076749) (lf 9371657641756916432920) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 9371873825534146887724) (lf 1745107) (lf 1745107)) (node (lf 2007283) (lf 7674476113383164837896) (lf 2007283) (lf 2007283))) (node (node (lf 14295441557) (lf 878304192522305566) (lf 1099005860212703292) (lf 14295441557)) (node (lf 1499191) (lf 92362064068636) (lf 1499191) (lf 1499191)) (node (lf 1007699) (lf 8265006138411358617658) (lf 1007699) (lf 1007699)) (node (lf 1148555360443547838) (lf 1062937482385784844) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140627843104910) (lf 13087801408) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 774706000413687838) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 122604942131212) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 7010510423617259749390) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 765690005736996878) (lf 155655)) (node (lf 123705863954585) (lf 1116999922857476160) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576082975) (lf 94568603549726) (lf 34638576082975) (lf 34638576082975)) (node (lf 8929278100447367282850) (lf 122604942229516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 765702100633337892) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 7379472327789397770256) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 9150449844055423057960) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 1071972720931880998) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 107212047613968) (lf 1062942977796014122) (lf 113809185431691)) (node (lf 129753983254668) (lf 92369177608216) (lf 129753983254668) (lf 129753983254668)) (node (lf 64327135043605) (lf 9371954890327439704108) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 7674512142180183867400) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 8560226103384309628990) (lf 2080579607)) (node (lf 93696104703966975552176150) (lf 11274616860) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 116560715481146) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523817025) (lf 7674584201973245181964) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 855761998687174670) (lf 7158066364012550996100)) (node (lf 417827) (lf 1008922875703066708) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 8264961087021922041886) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676933) (lf 1071972719321268238) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 3440993) (lf 1098968476816900132) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 8264961079325340647440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 837764092583591980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941739) (lf 14965735472) (lf 1941739) (lf 1941739))) (node (node (lf 44531361898505) (lf 1144021517400522768) (lf 855781789896425520) (lf 44531361898505)) (node (lf 61026049777679) (lf 819738698689396760) (lf 61026049777679) (lf 61026049777679)) (node (lf 974871) (lf 927847081589604398) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 7674611221371986198536) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573011789929414664) (lf 107213926809644) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 376860) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 139650862661696) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8781415867995595816972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3309881) (lf 81367887380500) (lf 10000375941)) (node (lf 11611185285) (lf 8264825971336519286800) (lf 11611185285) (lf 11611185285)) (node (lf 4362543153) (lf 139648580960286) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 116009618112550) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3244397) (lf 91263492030502) (lf 11476787339)) (node (lf 1053936882281627786) (lf 9150485859658302554128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 9371765739143089799212) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 116012436029496) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817679) (lf 1144003925751349272) (lf 1071961172301299760) (lf 114909770817679)) (node (lf 11215841098488869093392) (lf 102264782405656) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1117009263874179118) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 1044909887320457224) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3959676955) (lf 105564055535662) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 1008908577555300380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600517712) (lf 136354475212896) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 1098955282677432332) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 10737909808) (lf 13355786375)) (node (lf 1035920284480454790) (lf 6862900443329807499280) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 1116985074618056744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915945) (lf 116009483075620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774698310208405636) (lf 3449251) (lf 8781505954281794551846) (lf 774698310208405636)) (node (lf 59926672416805) (lf 927825091356753944) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 8265042159511796252716) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 1098994320306765886) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 123158389325852) (lf 130849266171960) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 9371900836136794882072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950553) (lf 113261912113206) (lf 16711950553) (lf 16711950553)) (node (lf 16779215084) (lf 7674485122781442850828) (lf 16779215084) (lf 16779215084))) (node (node (lf 10551960982613777399822) (lf 864793393975787578) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11658630518499585654812) (lf 1008922871206674460) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 942115) (lf 116007603994632) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 747685508603494414) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 8781415869095107444750) (lf 1138821)) (node (lf 106113677861009) (lf 13825761358) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823216672815) (lf 9150359766565317345310) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258149) (lf 122606285078542) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454791) (lf 3391829) (lf 8560054952304818077732) (lf 92918464454791)) (node (lf 31339370061833) (lf 9371720687753653223440) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 8265042157312772997160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 950357389318963242) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 878296495001272336) (lf 936842186350624810) (lf 113810124955787)) (node (lf 61026184060971) (lf 9371702677753190219800) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704738771141) (lf 12214255662) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 738665108900970504) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 1144021518340046878) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 1116985074618007580) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056413) (lf 8265096210403906191418) (lf 2056413) (lf 2056413)) (node (lf 211114689036352) (lf 747674507178983436) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 1044913185855340558) (lf 2483101701)) (node (lf 1466531) (lf 1117015865977405536) (lf 1466531) (lf 1466531)) (node (lf 1144019871287689374) (lf 102265185058846) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15369543845) (lf 950352989795991572) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3539297) (lf 882795691481989156) (lf 7379454317793297612932)) (node (lf 32438747504683) (lf 102264245534736) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893197963) (lf 954857684640055340) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 127558314950704) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398541) (lf 774708756306296856) (lf 107756703383600) (lf 44533509398541)) (node (lf 26941189365801) (lf 954846689523777560) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777863) (lf 1144019866924613678) (lf 1777863) (lf 1777863)) (node (lf 8121131113) (lf 882780298319101960) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520954929289) (lf 900814494413422636) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023593) (lf 136347495284764) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 9371954901322555981888) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 76969840869388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 765702107344224292) (lf 13221666949)) (node (lf 30239724216359) (lf 774698303697944592) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953567392) (lf 9371900839435329765406) (lf 12953567392) (lf 12953567392)) (node (lf 15503777959) (lf 10738098232) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 1071947978161651750) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 123154966773776) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 9150422824656682041388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 116011227922492) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817673) (lf 10939121692) (lf 1044949469739221040) (lf 114909770817673)) (node (lf 1466419) (lf 105563317338136) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 1144050653250650158) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 7674701293364533772296) (lf 2089211) (lf 2089211))) (node (node (lf 12550627475) (lf 123156241842222) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1008911876090232860) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714764496) (lf 9150593983432754987092) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391763) (lf 1044912086343712780) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 104464342564924) (lf 11208417415)) (node (lf 26940786663461) (lf 9150296708473952649232) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 100066832859176) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 1062965521542905892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 94567463469188) (lf 3416479) (lf 93462515286058) (lf 94567463469188)) (node (lf 33538124849165) (lf 1143997876691763224) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206729) (lf 116559775957036) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 1071984268823871592) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 774708756708950046) (lf 936856480001851452) (lf 46731190509573)) (node (lf 16443023509) (lf 756691601501437980) (lf 16443023509) (lf 16443023509)) (node (lf 16711884953) (lf 139650191573046) (lf 16711884953) (lf 16711884953)) (node (lf 16376496348) (lf 666609713886167052) (lf 16376496348) (lf 16376496348))) (node (node (lf 105014166282395) (lf 13087752250) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 6862945487022662680606) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1071972718918615048) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1071944681774759950) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 936826793187737614) (lf 1138823)) (node (lf 864779649745617040) (lf 15033172003) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405471) (lf 864777994169073694) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564549) (lf 78070896001038) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3424599) (lf 90163711967268) (lf 84122371432581)) (node (lf 89462576903014139050622984) (lf 9664053264) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595131529) (lf 136350717116456) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 950367284923760682) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394321764490) (lf 878301992559493136) (lf 1098971775351881770) (lf 927828394321764490)) (node (lf 34637904994319) (lf 7084324427007554584600) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117540287063797563540) (lf 1116992771199516718) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 747672308155727880) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 837764092583575580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 9372062984415078187066) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 6567806579146423091212) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8781713106670514438158) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 684626310076760080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260913) (lf 105563719991326) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047274535) (lf 116008409333780) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3178857) (lf 1071946878650122276) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 7379562399781945344016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197523471) (lf 6863008545114027376684) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 116010422599730) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10035389090457605750796) (lf 878301993096364056) (lf 134148203675696) (lf 10035389090457605750796)) (node (lf 26941189333009) (lf 7084369463003828371480) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023635) (lf 14227767342) (lf 2023635) (lf 2023635)) (node (lf 113643491687329514818043960) (lf 801715504489578504) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 720660063086346376) (lf 954857689941966892) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308769138242404392) (lf 12214255644) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778319) (lf 139651399532616) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1044912086343614476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3309885) (lf 91270202916902) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 864770297587531792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 94569274638376) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 129757338665068) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 24740152582149) (lf 3482023) (lf 1044926379994841126) (lf 24740152582149)) (node (lf 33538124898341) (lf 9371954874934276915216) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 7600923344060025405484) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709713) (lf 127557509644348) (lf 15906709713) (lf 15906709713))) (node (node (lf 936836693155233928) (lf 107214866432028) (lf 1071986461069115440) (lf 936836693155233928)) (node (lf 11289920815357025861650) (lf 7822320290746845429784) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901705) (lf 9150422830154240180278) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 8707800026287440527368) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478020865789331144716) (lf 878307492667850806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004372998078618) (lf 1117002666804314140) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976446263456) (lf 950337595827666952) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 7674728317161321299980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3408201) (lf 1071961175657136190) (lf 13745036271623)) (node (lf 31339370061863) (lf 92368640737296) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503843527) (lf 7379535391378320605224) (lf 15503843527) (lf 15503843527)) (node (lf 136904835670185) (lf 116009617195046) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25840603766799) (lf 3506559) (lf 1044928579018031146) (lf 25840603766799)) (node (lf 95119232770189) (lf 86871619387416) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 7822347323339725979692) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712114419) (lf 6272523563778688778248) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876947) (lf 819744752982736926) (lf 1044949469739221052) (lf 10268876947)) (node (lf 134152365310100) (lf 1008893184392282140) (lf 134152365310100) (lf 134152365310100)) (node (lf 1007709) (lf 9371900852629469298742) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 87970325856268) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014031999119) (lf 1144016570873266234) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956091) (lf 8264898036627138740254) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 950352989259120652) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 747675606690611214) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 801718803024461838) (lf 1335435)) (node (lf 1008911880453030032) (lf 16643981379) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200686117023) (lf 6863008537417445982238) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443580645) (lf 116008006680590) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3391835) (lf 936838887815643172) (lf 110511187370117)) (node (lf 128104447385737) (lf 1143993478645399568) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 9150593959243499175976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639370194860933164) (lf 1071972721200316458) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 8560226092389193351210) (lf 9346855575561)) (node (lf 25841409253391) (lf 7822194189957278826520) (lf 25841409253391) (lf 25841409253391)) (node (lf 729159) (lf 1008908577555300398) (lf 729159) (lf 729159)) (node (lf 16712130743) (lf 8560036922513145774088) (lf 16712130743) (lf 16712130743))) (node (node (lf 6715326495144419672198) (lf 1116985077504344104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1144008871808172060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 113262583201856) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 7231889365801174908940) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 747678906030800916) (lf 9463472261)) (node (lf 95119098552453) (lf 684626311284719632) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592305) (lf 8265042151815214858270) (lf 4362592305) (lf 4362592305)) (node (lf 16040927463) (lf 1044951121959649300) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3309929) (lf 765703199339659302) (lf 10403029131)) (node (lf 129205167038635) (lf 9150449830861283524624) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644899552838074382) (lf 7600878308063751618604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584176538181550126) (lf 14160461880) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88520417992845) (lf 1008895936929988632) (lf 127550328635440) (lf 88520417992845)) (node (lf 35737416605713) (lf 9150404799263056248856) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023623) (lf 954876376337989678) (lf 2023623) (lf 2023623)) (node (lf 136905708437736) (lf 1044909887320424456) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972865490711117960) (lf 1144008874291871788) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638710399027) (lf 1144014369366392860) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827023) (lf 139651802185806) (lf 1827023) (lf 1827023)) (node (lf 3244303) (lf 801717703512834060) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 93469226172458) (lf 4765048839)) (node (lf 127004935774343) (lf 1116971880478375952) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115941660810297348) (lf 11274666024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 1004396186398179364) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887652990688889487364) (lf 3277173) (lf 1044926379994873894) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 774702701744455704) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513262256791076936) (lf 9371810775139363586092) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15973810384) (lf 130856044576828) (lf 15973810384) (lf 15973810384))) (node (node (lf 82814444134824463330082835) (lf 1597468) (lf 107756703416376) (lf 82814444134824463330082835)) (node (lf 12550824083) (lf 139648178307096) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 8265006136212335362102) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 6124958620587021942796) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020038557708) (lf 1008906383028650038) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738222026797) (lf 16643981340) (lf 35738222026797) (lf 35738222026797)) (node (lf 827427) (lf 950350789967396872) (lf 827427) (lf 827427)) (node (lf 3408153) (lf 8707908114877520871436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 747687702123823140) (lf 40134926016521)) (node (lf 57728185999399) (lf 774698303832293392) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 7379562412976084877352) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 122606687060006) (lf 7315742763) (lf 7315742763))) (node (node (lf 81605370723237347941498886) (lf 3277185) (lf 801734196187250730) (lf 81605370723237347941498886)) (node (lf 95119165653132) (lf 756688303369289752) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 8707493781512778776584) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408773) (lf 878307491057238046) (lf 1071986461069115452) (lf 14295408773)) (node (lf 31339772796967) (lf 819747494782369820) (lf 31339772796967) (lf 31339772796967)) (node (lf 679963) (lf 9150449853951027707962) (lf 679963) (lf 679963)) (node (lf 1148555359906676926) (lf 6272631652368769122316) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140627843072142) (lf 954870336271843392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356146207) (lf 6715389548831227346974) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 116007872430092) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 8560036925811680657422) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p36835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc406080c71dfa3c1418b922b82420d0a914c319068922d645a921b847a00221a9c22306fe0d4a90ac80911d620941a1520991c6214a7a9c2cd1e6208a47a282e905a20bac77e8f271eae03048ff48b584520b1a418c6350cad1e9e47188c68f3b48341a5446188a6185c28384608ecf157c28c40099e6208a400482cd0ece092c0248efd05d23d123b3c009059a3cc43148f5705da0b5477e8f270092030407746f391d620c22efc7a70fc900260048f3c86af1d9c2c7876e80133d141ab8f5b1e6211040048efd0f3a1bcc2ed85df0c2e3d4c8f082f91e4e485405c82b7102e1e5442788b51e0e0da490448b59dfa3d140ea83ec8de71e7431480091dfa3cc47a2844106ae3d6c9049229116a0be41b48f27242a3c1c11280b903aa0fb442788530f2a1e6c40b88dd056e179490d86f2a453002477e8f311e8a11041ab8f5b00a201347a98f0703aa141c1f688530f36237439886f4a4130d5c79c9209116a01341ba5209844e1e747988f4508820be479392152411232603885448f3b3cc47a2844106ae3d6c7ab861100123bf44648f3906d23c1c0ea83ed0f3a2152464c3571eb63d5c30886e51192231c3cd88dd244d23261ab8f5b1eae1844352479d8f3a232435252278e621bc2912c86d0f36231c352522190de237e46988de80133cc47a28441009222d417b8f27242a08940048f0706d23ce4904c3c3241247de8fb83e88013012445a83571eb60924004921b8a0a141c7a9846b88aa11aa004cf311e8a110402488b505fa0d5c7ad8f570c220bdc793867f044a485490d869d1186231c3ca879b102e1f5446e82b70dea000c00483b302e5486e1ab8f5b1eae184433f8f31242f1a741a291fda43a231245ac2290496188c31486e086af3d148fe921705ee3bf41ab88b51e620dbc1b58f071e7a3ce40ea80330882089c0ae83e7109e214442987950f2e1e6c41888270faa0d441a283a702e122d61de835723fa485c17b8f3104524884063919f05963d642f992231e3a088c31d836b1e7a3ce42208277243622d2911c06b04cd488677e8f311e0a048405b836f1e0e3cf40ea80330882036c1a4921f8f6a4876476882686af47f4798822906ae0ef490f8f1d243a099c00b806b233e3c1418d8f58a43f3cc4114831506263d6478280c7233d487679882290be6192c1658f59018e0c6c782521b86fa0dfc78e921984c6099400b85f305950d5e8fe921705ee3bf4798822906de0dac7838f3d1e7207540198441044e05741f3884f10a2214c3ca87970f3620c445c87d506a20d5c0b8837d06fe17742f183a707563c7432b82650c8a3d5290bd1fd0c5a3cc4114824b06de0dac00780491e0e3cf479c8efd03aa1104113921707ce213c3ca920310623c741bf8350a42f08a41de82c2a3fb18b479882291e4e089490a91fd04960dbc1b580491e0e3cf479c8f451dfa11041e191f8a3fb485479382251e6208a490b8f45060a47f40249209102e206c1b7836b0f2a1e6c7838f3d1e72209441a844106920d441a2811d06fa0dfc1488f1d1eaa1914074801704d147f68fe8f26a42f3c9c7a2921723fb0f0c8fe521785fa3bf47a292151e4e0894798836f1e0e3cf422091f8a42b3c9c79891bd061a48540358f04a42b3c9c7988229237a0c3c133864b1eb123363d288cc916b22d41a2521391d6202245ac82904aa20363cd880c899317a43d288b480db115c03684c90c9211ea343c6870d121692904c2cd24123cc2908cf271e6246f4185838b1e9d483e1a2920d901223ac412520b904a0d1a904d209056a3bf433f82fd1ead482605c82d30565481e405920591da2062901c00d001e099c2f982c6a4030f047a251ff8d160b1a1a8c15d06a147f61b58f38a3f70b1c3488f58a3f3075405c82dd07ce0acc8fbd1ef109d47d68f787b2a3e71154028862f08cd47c622a80510c5e11a23ecc45500a218bc23547a18f421f628f7c8eb102d47b64768832894f089c13f837f094e001e0038354a3d7005c16351e98ada12923dcc8a10f71479e2d98518a3cb1edc8f1c8e310d9478611480510c5e092a8efc04901d547761bf8f3ca3b7231c8ecc8e31001475e34a80cd059122ce3cd88b30bd1475606391d38d220b1a8e8c5af0aba17428e7c22500b60c7c12b51cd8f8a472e47987f0823314a43fa88e7112d045e08b801702312c061d783a507622c0259bc3a907662cda8e4c0570c6e095a8e3c6c70c0d4716063868b0595470e32586850d9d47062de85cd0ef6167c26551bf85a20f0c653487b91ae21ea8decf1d1e620c247934f1384f609bc78951bb8b7a159c2e951b98bf60b128dbc693058d46d61ed875f8ebe1d7430351b38396009a8d8c47308ea09aa8d7c4410769129e31b82588943129c29784a08d1f1a3c34685a4a35b15b40dd465d91de223a32dc65d0bb2196a8d5c89111ce1faa8d4c5ab03b2171c8d3c7e911de22928d2c4af09a50a9e114822b054d468e3ad877ea3433c5c795827f1e65467e34882caa33b16ec2ad8187076207a48cdc1ab23331fc447987dc911315bc0de41bf8ff222b447b41b7837e14cc0db43d590d623b444443d387aa168c1e951978cfe1a728cad195178e0f7c5cd519587c20f9466646b38b76070c8c746ab8d561acc3035193839a07ea8c8c0a70945463e1fd918d831607928c5c0bf018616928c4c221046d) (ReplayFast.packedGroup 6 0x7141f081daa533076c94bc7e90fbd49060e181872482079294ad199035111d60c39262816711d42a240b18162003405952938e9e4a462d88768a4ab19a492a52878e36170437b86ff0e9e4a1a947c16d24af13e492b528d8e364a2e2e0874f0ef94a261ac83d6a50f1dec942c6c10d8a181a941c56f03714a0647988a2a4ff170c20d927d833a07ea93dc5c3040e492293cc1cb020a07e2930c54f09f2498293bc8ab24eb22b443252738e3e49c62b586710e8923c647988f0a4df047c0ec526d8e3e0674935c359073149a6210819d2325499e2119232a4b316f492c526588e21292931c5bb07ea071c0f2489191ce2242930c50d0352223e44788ef0fbd497e3ad871b24bb170420c877ca4b7223c47787f2a4b3159c92452578a1a224447387eb03b5495638d85c10cbe181c3ac86c10ef5494e0ca81b8a4a317043a7871b249f1dec36286c10e82493637b86ff0c0d492e45687f88fd323bc3f452498b62174a923c7f111e62172922c1950e4e0e62921c1c30d6649060ed923f8fe223cc3f3523d8322464a8e8c5bd23a148ee2d985610a3148e638d87070ac21d0291bc5550b8d08de01e8236a3a703048e94809810a202447587a8a46b193c3268544a4671d6c918c7270ef948be305872f0cad17fe2ff85f300ca099a916c04701dd486e45687e2a42303040735209801a03a2900c68b01820bec16451f7a43a1ffa7a9c3810c763d4a3cbc6450f2d1e963d28818a3d71cd432b431781961692078c22f062d03b6076800f01e120069048800a3bb15bc0dd51c18c961a448f5826aa37f1a2c16246a39002238c46386a2a37b14bc29891c090ab234c42a51b98e9e1da27adc2210c1e1cd411a83b70ffe23b44204f5981760c7c15b4f558b5e14627a9c22104e20c9412a4f3d818e0b1a78ec5b30ed13c1e8c580ee9e0b47bc3fe49a9801a0442438c8a110e1238690987fc917711cc25248358c82181a22fc4530a0e117a40bc22f0be617ec135801906cd1e9690e83448e8f07540044317802e007413585f506cd0ac633e869c801302dc09080da800f002411e87471e7a0c5c7938f31000e0ac418588171e9e48447a284411069001e0038f448f371e9447040079e623cf422080070e8e17842ed800905363d5479e8f5304da3cc41a288290f361cd445d86568e8f0024003829b1eaa3d6c31a8f591e8a3c14783836b1e9e3c741c583bd102e26a239fc73f0a621d1a7adcf450012001c14d8f551e7a3d4c1368f3108823c141b58f5b0c161ccc7838f4f0716205c1a286571eaf20a479cc8e311753c76003838b102e002479e829b1eaa3d6c3998f530452192c659826b00320d9c375873e902f001c18b8f271e6208a440b4f07862e3c9c798830b240226a2782cf311e7a110418b8f271e720f0c4d4830b106a3d3a4d4cf3123ee3cf241ac009048a090c003829b062e3c9c7a98f3104520c3c1868f591e0a192c035826b072620d43708f531352001c3258009048a0a6c7aa8f3d04521a143038735199e1be439f4835882a26b48da883383a2073c0134817861e0c347ac8f050c961e5e035826a8f2b08941e0843723f1001e18b91bd1e3a3c9c1128f53001209b479e80070f2a3ce41bf825510161e5c40c88331e8a0f0c1a985e505691e5679e8f312372486c00391bf062e46f478e8f271ea600241368f311e8a090c1b48f07106a3d5c33f88170f2a20944278343245a0fb241ac00905521b447ac8f31062e46f479e8009106a3d4c1368f271e3a001c34091dd102f0894404881704ae001415b4835888e3cc23dac8ed0f69001e004823d0012090c7a2883500123c742f08f3d062e46f479382251ea609b47988441000e0adc002920f04a547763ca88250689001e7988f3d088220d40048f1d062e46f4793822504da205c40c87950f2e20fc40583b704a600140038f3906d61cc47ad4835862e46f479e85e11e8a3cc422091bf1e4e08947a988350f2a205c15b80b901763bf47828ca908a204fc07548359e623cf40048f1d1e8a11048ee8f07237e0c5c8de8f5304da20944278343106a48b608e81d501ce3bf28fbc441062e3c9c1128f5323ee0ad241acf3108823d4c1f64007862e46f478e8f27044a3d4c004826d0bc2178c15b881910361e5c3cd8f3d101620d41bf800704a547ee40d880d239d46fe004823d016a0c5c8de8f27044a3d4c79891bf077a0acc40b8795109e3cf47a2844107d147761b491dd1e7146fe0048317237a0aa47a28f3d062e3c9c7a980091e6246fc79c836b1eb61cc43398cb28f271e4c00543179e623cf418b91b988823d1218bd21b1ea63cc411483171e9e46e478e91fb002e03040638efd02a63c140908a7f150a0c6c7ac86910c960b1420a826aa3f746e478e80090536486c11482c70d161a4436d51b9862e3d3c90d8f3d045247ec1bf8f39079a0b0c18b8f4f1e7a47ec1bf8f39079a0df490d8229003a46e41b351fba4363d4c79891fb0182031c77e81531e0a04841898a7ea3f70c5c7a7921b1ea63cc411482c3058e1a447ac83151952105465248b580d60b1c2f9826a862f486c7a98f31116a03040638efd02a63c14090831714fd22d68fd8795101222d479e800904da3cc434586911eb21b6c18c829b1e3a088c1c0863b04a947ee90d8f53001209b47988229104a48b41a2831923f548b67a9800904da)) (q (ReplayFast.packedGroup 6 0x1f26984813910f2239c3e45323950a4c862d892df19c1499e67e9267197d4c5643a930919d9385e2dd81e118ae2a3c5458a8724ce11bc540930b14fe045c8c78713031603f470b8118a60333543c38cf2a5f30d0407c929fa53e112282bc46f0919330643f87c4950b33c498a9301150a15242aa92f9163d2a169808cd5150a33643c489bf0e060d641b98375009a092c3148356950b315c0d6930119aa4c540f0821b0eaa1c0c3c48a852642170438d877b260a15846578cc1136e415a990cd0325f316cc3444a85835a335498a878903864c0462b870303c2086c2dd87552642170438d8a850ef60fbc982856b25f20e848c7818b0fe223cc3ee92d9125e2c4482bc335049e415a97cc5bb19762c4c04083ad030e4be40d55321838616ec5928cc7075a061c0b69295231d4c56980856f262a26ec4de931f8e064bfa92bc5ad24ad4c762b78740a62b4c0498a8cd4a6371c7c98cc7030e814c5e1148372a62b15bc38187890e821c6c4e089bf25fd4c1638d874099730dcc65c8374a603315c0d681c319aa4abc68283af0b761e1c68385c124ce32c466183ff049e463c389818b23ab1fd495d83888f3f002c450879e8847108c8ea52afa55e33ca28cc70d0a314abe3c58cd4a51318743035233830e06a28ffc3ff1949464e368835699bf01ec0d54cdd8b7610448c64cd98b82499a669c4f902d2143265cc04d049532a62dd840d23190e1e23892ae835b0e1c0d68c068f9b219c3e641ad8b621a240d64b17a56e1f2243fc8f310fd1f9665c912c8d131d543818768835b06b40e68c570d120ebc1d08cc50842335a344d3130d1206b43f2820b195216c458b8cd299af1d549444cd38b7a2a349198cd2962f315c1a08b1699a71e1c5474ca98b62315c985912d162e32a265cd30508020fe46634ca995020fe453f47e58b6216f48c985330ba51a2662b81ad26261a2410581f326161f948084b17a5be26b662b80b11e5626ae03d807f163120de8c592e68fcb16c462b92df016203b47958fad023e1f8e543808114791a262d885bd18ae175427a930b20c912a611691fe835b16f42548cdd0b62159c4d589ad039a1d5438186890ec906960d6852303491a263a0873f0a6e1c7438c861d0b4a1a2430344a9839a16c42de875518ae4c4c58b855b076620dc3f18cdf0efa1dfc91985310a8614dc35a8cb90b9e08042d2818909aa131407984a919b2335c3f285b70976219c44348e9881e4bea3f1c83726262c5c1d9855b039a1d541eb8ca911d222b43f18cd903124c02654c7110b621da437792df0e6e19546694837a6262c5c1d9855b07de10942108cdf197232a43888189049e0e2441b88f30fba3362989c5b125c716f410392e2a6230624987c24f260e0e24972885ca61b16142bb81daa6170d0419a8a7ea3cf13f48f345218a4614841c453098caa155c03f846f09b21232983c33507f21122982cca507fa32d2927c7871a0d49163c5923d8f1234227fbc5330a861d0266dc71d0cbe1cf2601d0bf1fee0c8c8674387a60a17041c38c03181a336c10d926717fe300c62b896f0b821d545fe8335049e1e2c607871b0ef6415e362826520ad47561ac924499b725c44b785c10eaa1e2c607871b0ade493a1c3c755084a07341eb83d9045e47541c3923d18ae330c1d085c119b632c291ec3870eaa10940e683d7045e47541ec878b18ae1d545428cc5074217046598cdb87f2093c86a91c123450e1e3aa8425150a336c1c38cdc950b170438d877c870f1d540e6842507ae08bc8ea8cb9069e315c2a98a8507521c4c58b818919b21f744798837070e093c6544cd9835206ac0b4816d01023364669876789fa16cc3868766a3ab1c9c8ea92a4950b10942e0923d04061d540e683d90322080406383d7045e315c65c88b507522a1462b8ca9066e093c862530599ea4c1466a51e78e02479a982c78919e14c0e2a792d88a3313f42d98518a5fb06442e1820303f206f40dc810525f94c061ac8cb8a343432c14a91a0a5ff0d5c3a086ad0d4e4ad291dc70324754bf60bb808ca5f7093c1c4482391ae208a97cd19903c94bde0b681daa3ab1d6c21181cd25ea47541ec417982fe05e401352f58b8606740e68200872f05ec0134395872a150c1cb52f38b5a05b4978c18724c14876393928a9033206490e8342a5df163c2c883d6a4d3170c93452ed8b7a4b8a975c4c5022d49f62c8858924f949ae211926a812f16f496a408d812e023401352e98b821d3c393841d0ef920e61c283c910722136477884ca5cf00fc07552e591e620da971c5690ba5225647988950a514b8639087250c0d4b7e2de84ef0aca173a96ec8f5110b235c44252db80fa06aa78ec70d1e394b660b681a8a5af16f492452d589ea1752969c6ad25a31c2c3b252cf8b8610948c9451982fa1462966c35906e94b2e28085a4a59313b426852c78e3e1d02962c6690c0e4b0e35387530ec94afe2e192bea583154426e85c6a57f105c8c9523b89fa48ea7aac4fd1ea91fee43387faa57b1fd41c292bb91ce20ea95cc8a7256f239c3f052b58e3a1c6430352b38b624ac63aa876891bb238c46e52af8d92132a940d2810fe14ab63ac87570c0d4aae00e80eea55314043ab86eca54f0c8c8a152a58b821d6c2128782a54713f428c52a18316498a94fc8652496079a28ac4fd0a294a7645688aaa537) (q (ReplayFast.packedGroup 6 0x2c6a0d6c0a3039615bc2b08cd50ace315c0d6856b0ff214646658c570a8e15842b5856f0e9e14c4296877b0b560f8436086c5038a1f94455886490f3239c43c450b89f205b494d91ab0a1522ae377924d136e4a3c4974865a3261cfa3fccce7199a33fc59087e381020eb460745198a320eb43c48b248a3314643c48cfa8397028c3f181ca8fcb24c44dc8cbf13611f8e38d93188fc31ab495041cb83964ccc05141cb814633540d68c5703961f943f187f919ea33541fb8cf1150a335462b80a30fca26b498d83e115120d044d5844910c2239c3f08cbd163633840c4855903551fe60d68cca8fc71f8c28c47e587420eb498d8b128fc716ac3c48ceb164a33ec04091e702d22c520e5c0a319aa315c0e583a1263632f20e5ccf518ae06b466a80a30396332c1f083f70fc61f923f8c7f924ea11223f2cc57085e4c6c3f885bd0b62173c27a930b0fc91fc66068cb119861c5c0c5930e8fc7335462b81ad0146072c989931b18ae32c419a842b0fc9072e0e583a10f121f8a0e5c51907c207142da81cb0f12304498d8cb5198e463c92393068fc74c6c66341cb83960fdc1f98cb483974cec1f085ab0b6a15443c489c1137e32d419a844910ca22b445592c10b8e2a3c26b81cb19f914663c48cd0814733540d68c57014614b429887f10e9e1df41f787e30aca15b42af932b0a324cac2d5878b1646333c6808cb307c205b419a929b10cf499c22447e398ae06b466a80a30fe21d3c298852d0ef61b243be83ef231a219c9958ca70aba332c0e283e10fc633a46718081181e32bc6804ce399ca338c60285ad02da16dc9204caf981e302c6578cf701fa4672674cb11163a2bc419a85b7253d1f8e62b932b135a1f8a653d32b19d2465468281c5194e33e470b8c0c90cf15a467847f18fe2159441d47ef90ce1fba674cccf0f1633323f8c7f1248a4d0c9a0855d265633ec3c38b2319d232fc6804cfb964a33ac6818cbf8102303e2d6816d162b069494b929a8fe315a441d40a399aa06b462b80a326561fc45438cbf0e9e2c5428ccccd232a34140e285191c2e329a58accbf0e9e4cac2da878b1646333c2aa81c507c22c549938c0f07ea493a58ac3e10e9e385c662933f0312218447387e125b23c7468047f198ae3354051932b035a1fc458a918d150a339c6668c0d164215640408187035646649314b15a48a4d04542c5b1265d1fc662b8cd501464cac0d687f10e9e385c5428b1507c21f8c4d68ca71a0926b62d892d48fc7315c058930b135a1f8c7954ca7964232c466183f30e264c4258acc57162a33246668ca7010216c496a833501623caa3f8ccd519e61f263c38cf4814733540d68c570f9232fc91e80a3150e33348ca81c50a320ebc6824519950e333460683f50e9e170467c92f281471d3c2da85ab0f16333c6079327038a0f841fa8cfb249e0e8466281950a3234042a493450fe223cc3f388a32536171c0b484db0376028c54652a18d4e181a927d34519661fc419a88f310ba112291ed313255e33c28ffc78b19e532fe41d8a878b624b7a41dc83b247a341241dc78b249d1f2666a81ad18ae4ce49a385c10f92339c6748cc90b6249242e79313075e07141f0821109d230145438ce30b760fd497c47c9a68e170466a81ad18ae4d242d892490b9e4c4c10884e9180e33cc0e185bb09aa0ebc32a855726961c3c39391ff10761f248c787f111e6217498a844907c22a0a3e4ccbf0f922a0241dc34115062a2c540846f2542062c3f887f511e6239c43a883b091a09e41c451ff87f647fa9a5c74f0b821dec36a930b22654d2662b81ad19aa4ce46784cf98b761b246588cf9066a4a7e07e929ea68f315c0d68cd526724d1c674878719d54d1e62b8cd5268216f42d885cf2626135427a84e9180e33cc3c38a8f19fa0d043e4c0f90f914d0e667878719a14d069278d04a67349148c6c74f150b2a143c58ce8950b1e2c99c81c507c24d1c39385b5198a0fc45428c0f231a1fc447988a3264e4d0a542c5ab0b6a4d0443288ad11564b049a18a8515194d1e2e085b50efa1dec1f786c92686228c45588f3115a1fc443293411c2e1e2c9a2cc0f196633ec07e81e6a68715442d585b50f16171c26b8cfaa6831e2c99fccb3198a4cf61d09306a6771e2467553398f16333a99bc71b266b15bc98c52518ade4942999c67126514cc638f8744a6531c0c39f41cb840606442e1810d03f207240e5808d11114b562de820b25a91f2603f87c8a64f170436492f38ef61dfc3938428a463158c28c4e178b86109c9184a858b861b24086877b0a7e4b224d3c137051e04d24d2c4f90a1506b654285b10d12315c66a8e17265606b454285b10b7a07843aa92df265e14c42ae9329134a1da43b586ef0dfa1c2c99392f30ef61b448998655136226bc94249a5a6561d5419a87690dde1bf438592f30ef626944d39284a5e72c949798d02a6532a140d681e10b62385c9978c5719aa4cac994532f8b7a174c2e7932d89ea085a995c3af075a2c8a994ca850aba16c470b81ad19aa1d543b486ef0f0e4c9e59192f31a014c962d6932382da498270bca850b621a2470b530180fe04ea933c7e910bd385e6798e170aae4c8a70bca850ad216c42de85cf0ba6084498084d5150a13a46798a850b624b7c0d68cd50b7a070c62b8e1719c20d0403f931511e61fc4359926701f2) (ReplayFast.packedGroup 6 0x2c8458f855519fd2c862a7854916411b3643988068d971b343658606a73b1dec3be86b507de4e7425e53a3838633729d0c1c303c94e7e23d8544a73b221c3fd81e6a6c74d8c0f1539ba396079a9ccc6ad08cd4e5e29f84a4a72b11c42655393835a1d929c8c6ad13714e3e38c86eca71b012c232538b8ce64ca29c4c0f903cd4e1e2b793858ce61d129c1c10b004d4e06035826aa6ff1d543b652f38906194c24392f2a6fb4a042e3537b814206da9bcc74f26ef1c6c3bd5375814206f29b9c3650dd94dc62978541037519be3378606a6df19d427984a10556013c317846aa6db029c8d6536b8a8606f29b4c88511514d9e0c881bca6cb143432e88a50b8d4d8e29284b8a6c310140e3923ca6bf160c0f1535d8b624d229adc7e903b14d663aa876aa6af06241d59302a6ab109c0fd5353881614629a8c04b08cd4d3e0c380f9034e2cde95b8b36a69b02f4075534b8cba1432985c4e72615493e339873e891b11bc07c848d166d21e6927850c891b21e424653498aca174a9a3c25d0e5219429a2c04501554d0e39384270f05490692081a4a6830184055533f884a4cee3ad877ca6731df43bd83ef0d6a07a425d80b3910a1fda034c0690165334e3778cd2a663011c073435d8e460d74376487b8a5221ec246532b895a1b0c2655327839a080298ac04101554b060cc92c0966f1fd44418b36a6234b843bd530f807e03ac00b80aa898f1a3c26384b0a61711c4266530799b64be60d68768a5eb06241d581aaa5e7001c15552d9817a03ba96ac5670b9d4b2629785cea47f48fc0f151c18aba4b5a8dfd1c10e0216cc8df51c18e024702962c1f9039a10aa960c35b02cd4ae63158466a31b197443c92b70a1a069c377852523191e6e3cd8848a55f16c42ea52a98ace175a950d18923ee0d3294fc58309714a3e0cb8166a4fb192c13552798a3a47cc1bd52758e9e1dfa931c5650b9d49563108466a49f223c0d352498b5e15742e752418e62143291bc6c924331d3c3bd5203981e1dea8fcc36905360e6a8e4c5ab246d46fe2b0873f0a2a4a8c33791bea38f1454951817f08cd470633b873ea37f013c233518da31a12328d4c62108c53d6e122824308d51e663cc87b69eb3240436f4f1388e21272667c3a7199d338e0338544966f16dc67149018d0a471a47fc5bb248123ce2d6928e91df0a2c7ad48ed844a47e2474c5b523511e5638b88e886170c2c3ca438789ce0e1a475c5bf2591239e2da92c0846f186c11b48e5845a486245ac22d1169238e11691be91b7088c7ac48d7845a470246ac3af166d234e13c8f1286a3089c1a848cf85024722462c22d2405079e2dd81e684a7088c1294355844e0d5212bc22304ad09561118254856f089415b42b3844a0aca15cc22505710ad611282b48577089415d445d88a6117211ac221046908ee110823a897316dc25c450d89f21432284c4f90a1107ae2dd81ea83c716ec0f141e98b7607a23bac5b90ee912fe2db84be897b16dc25e44bb8b6e12ea11cc221047108ce11082328f33238c3cc47d591c61f523d6c8e30f59210e4718842918323b446d486b91da21aa428c8ed10a11f4e47687d28fff23b43ff48b191da23123e5c8d70f951e8e47387a2902b239c40a48a191ce239244bc8ef112d057e477815e8b0f23cc2c3484b91e6212a410c8f31041216e42d8900913f216c46a489d90b62302445c85b111521ce42d88728f8322843e047af91421eba44dc8d311fd211646988448faf234c3eb45e991d617a23c9c8eb0f25226647588ce8f7b23ac3de45e9916217a22c3c89d0b0d225e44f85868a53226429447cf913614a23d1c8970a51057e3e7815e80171e8c00547998f32002a922c63704b3088c12c523d831607962dd81e4a46f15542e3c5b50b8d488e2b79330a403085404b51e78b824922230c03b08c11e5e11587969e7b08b479e51d78456488a8e9c22d23a5471611691c4a36308ac8d851b7845a46da8d1c5c1234546962df91a4a33f08b48cf446388aa118a234c45508d11bb628086ec82cf140c0b3424b8452092a134c22b04d109ae115826a858708b416145d58b7a17522e9c5bd0ba517462de85d08b9f16f42e742678456099a132c22b04c9098e11582628a3b13f428e451789fa145a28dc4fd0a3512c622c84b088cb1154232446788aa119a266c5bf0999175e2de85d688f7115c23d42cb845a0b2a162c22d05890b2611682c8858f08b416344cf8b7e133a265c5bf099513462df84d089a716fc26947838b821e0a3bdc5c10ef51dfe2e0877e86cf08bc1b341ff8b8607fa0fcc5c303f107ee2e181fa83fb170c0fe477d8b821df23c0c5c10f0146ae21092f4a33b1c849545193845a48028c7c22d23ad4636329873e9a031d0439f8cdb0e324b1267dc7590eae1b1492a8cf9a49a1cfa100c5c3040133a61f7851899cf11cc2a24ce383c6160c25c4ccf831215542da81ab257248da666c56b197f19c439e4caf829e02c2653c42724f9303e38486fb25092c563a78e1693731a9c97049b78c8219e23b7c6ad0e161dba4d5cefb1f220a047e74931909a1fca497c5c324f122b6210819d073121b61d3818924c11e9e3d3886c915706540dd4105820a042401347f983224b3a3f2c20724d114662dd818703c9072e2d6816d253506b63a987510c0d028e66a8c570146072c2b781ad075a)))) (q (q (ReplayFast.packedGroup 6 0x6b43b552038e9e4e4490151b3a2f6121c8b94105820a50640ff81fd033646caa19d2e10f0150c604c808f004d50be05e8114a85b139c36486dea4bb1d6c92e542b8cb250a644e8806a84f082420b844ea84b19d436f5423882e07341eb5421839a07f2a0fc5330a82128aa0ec47902161332a01c0a52805506e49883c8a83307240cb81fa8d9b1b3422e528f83924a3a06ac41703f9002e06a800aa82f196404294158f5e22faa09c0c1282300fc074540f8eaa5036358876a999306246644b578a9a155c5ab4b738312061c5b9540b883e1df243dc5b708de21ea991c5ad03124c8aa04c1c30a31501e3588356823311bc08c53e9a7d207aa9a7c46f269d500e33a84f309414ff63588306a7ef347c3c28d22a7e343f439790f6a7df4fbc9f993f121de0bbc7ca53f3859e0b941718f9aa7e30b5c16c8faea7df4f2c84c8f8105ba420a9e5d3cb1efe0ba484353db859e0b9c1719112a7ab0b5c16d9140a7970b4c1688f82a78745147de82dd21f94bc62d492f096c7154c5b153b78d620c0294ac187252a14629a7c07d269d2d8e2a6855b16c5190632186410a894e4e5b285551b9d49860d688018c3e4fc21f6c23510020fb28dcc6b101d546362e185c1086534260c481a89a0b10442098d1299ff1c443898d7699b71c443898d7899a3003c1634cc9830e30a2661c4e90ba90bee17d84a899770afc3034b21861e485a541d205104d2a0623884e709490a9e1538cee936319c4938873f0a7e1c1425293cb09390a9e1538b1a92df13a458e42a799aa0a9c1068215173225bc4d88c06937f1ad436c49b1950e16c42a789bf27ee4ff40c3854f02da1bbc95889c11506332403e89b09383061c9a987f50e624adc98149bf830e4ba42a7816d151e33ac937807d0dde069c95887dd23964f6a4b7c20d042a25bc4df8c070b62061c54086ef256233cc39893030fba472c9a993a3196d26fe1068c070b624b544b7821515021bbc39f86d706ad25be2d8820d042a25bc603818727e649bc37789bf19a246e466349bfa37234224b7c5b1041a1cb42b392d512de4edc93786ef19b61cfc98286690dae26fc4e09392950305b42d6854f0a1a22348e5926f27462a02153c2a7163526be32f873e91f74a049df42a796422e6466a88fb135e0a9a4ddc3b300f606924d7ccf116424f544d7818727ca301a4d7d3e502da26bc37793fd180d26be39f867318ae19a432f871f24e20d5c22686a7082a26bc04089b1834e1f748e589ba935f26c44d781ad06ba181a4ddcc0726a6332a153ccf119aa4f544dd8209054e2ff60c48cbc854f05b42d68bfd231a32ec377850d10f2197403a807b114a315c2e3867309aa0a9c36f86e10552192c34289b5249932ee39f867119c12ff63818a810e7e19cc62b83a717f926ee10c811d19fe1c0c39f867318ae26ec1d38cbc93774c0c3ee89bb19792ff698187dd25ca2a043ca8a7e93774b948e593a30f2a2ff247dcb991642335447d89bb25d24f5c68349bb82da16b465d89bd1376330c6828d0703120eac38993570e9e49843ee86ef25ca0d5c356939125161dec1f79285070a0d3c8ce4cbba78632ea9eec41f08994f0e226841f27ad32ee10c811d19fe301c0e193fd27863314398930319761f729e1c1c3089a0fbc0f287f5256e4d5c6794cbba3964f0a47dccd517322c840b685ad0e5a4f7465d92e90e3e49c4675918d151e08244b7818727fa1e3437788fb0e7e1ed4339940728054f764de89bb27ba341a65dccd517322c840b685ad197608249f78a8f231a4ccc6754cbb99aa2e64590872d02da086408e8cff12de4ff43c686ef11f61cfc3da86730ce2315ca0381a7260602041d38cbaa80f070c2d687dd0fbe472c3f4865d03c607644d29405816e00dc06f496f982225bc4b893dca807500c62b518d80fa239c26e918ca80702040d354018ad619c424e4cfb8e361df467d8780a7ff191413553fd838605b42d6850d111a472c674cce908994fee00780aaa7f3159c98d53f7a7f249bc37793f719e54fe60e1854f02da16b454693f70dde143444691cb0a32104c53f53f78ace4b1a937c1870386153c0b685ad10f21434446889323961fbc93781e28b0f161c3f34cd1830e05b42d683ab26ae49843ee86ef23964ac49b091b919a14fce0b685ad27e62a3c930874f27ed46662d89198a7ef1bbc3b453b78b620854486890f151a2a3c8ccc567276d034e8cc93a28017034c22e887300154fd60638026916b031c45a53f395020eac54653f18c3a0d5a9f7c41f25194fb634882c6a7d7105422653e9816612f29f3c58d0b9d4f9620d844ca7c74e4436e53e1a5161dfc3909391250a4f7e3858356a7bb1d3c943871b10ca1dea9edd2e919a2071c28c840719694f6695b81a6a31b22948c688a699bf0ecc66f53d799ea4f563c28cf2a7a7030416353d1a5ca1f729e7d391279b4a143bd53cb808a11aa9e4c4590b494f1e07e81e2a78b227400553c383ca4f061f7844ca77f16a42e353bd8d92132a9ddd1cb1146239a9dcc6ef25614ede3a7871b0ef64c143a2876b0dfe1bdc31f93aaa76b18fc30f8606a767103407b81e8a763101c0f34cd7839a335a9d7d1cb26a54eb631293ab8d0a181a9d4d1e508b94d7e07c935f097519de33b8744a74f03e40f153a5883a4ab43be5353838e4d4a67fc189030e2a041048bfe9643) (ReplayFast.packedGroup 6 0x432aa00c45508ae5002aaac5a9234e4efaa75c9e5288f15bc98d53ed838a23ca941c56f09fe115c38f8f13832a151247dc1912505079647d81e49d671154a584e71833a0e72734c23d055519de2b586769cc706041ba4e5f8ade4c1272bc3b1288d0e561ca825b04ba20cc3af83d68cdf08f41b9451789ce3c4a289c5af0a2d0f1e2898468878b0f1c2c283c48ccf199c33748f38a9e23ca656c63f0d1a181a545c56923cd29fe53f8cad01ee2a2a53fc0fd01f229fa72ac0c727d939367268e551d2a0b8c72f4e5585a255aa726ceab1cc60b5c7464e4b801a005c0754df180963606313846a8a7b549c7538cd50a7a37d46c08eab1cc60b5c1788e8d05f63aca6c0d5271d4e335429e8df51b0239a416882eb1cbe0bec7384d81aa4e3a9c66a853d1bea0b8c167956905f63a5229ecd811be253acaaa853c9be3549c7538cd51c9a39546f882d105d6392c17d8e569b03549c7538cd51b02092c024804d008614f46f8ce4d1caa0ba46f84d818b2a1624314862d0ed935fe6c08d7d0f0a35faabcc00d001e046a6a0c0f91a81559e16182c5001e559a17dc0c105f555de117822d07b555d634b8606a987016ca6148cf8446233aab9c359086155c603280a8aadf17cc1635429a852195aab6c22d059217f4013556b859e39a2ab4cedd1d560b9c7345477809251daab3c5ed0495553eaa78238aacb030416155638c465586024824aaabf0a8462b555d8c8a09926fad55b1bfa381c1718df4aab7556c73182e91cd1556e17282ef1d5555663c48c9eaaaf071c28c55558b7a170c10e80a1043553a631195548a7b16f429e85c30a5a53a2aaac29f2aa7010c1255551810a553e3d78804a9970b4ca65474780661d1aaa6c4990159552e37e8606aa932f745ef95478f0a2f82aa2ca5f14c2550e3c28a5caa1f2f3c5e8878517a53a9e753950e9c1f03e470755418bba0d52a9fc06504d154f633f82b69a5b34ac69787851a5954ee3258264aa731ee442b52c182ee4b02a9bc06b04c554d62098d809a4f349c07c8a92aa2300cc0ea9510aa671914a89553180ca099aa97c06504c554b65418348aa570194a94c64504cd53ae1b794eaaa4f16542c4940caa4b04841a655238dae054aa90c14f0dbd547e3c28b8c837f06fc3ba551d98ca31a43c28c6697eb03ec07b8bf4aa370dac3b4551986fe2dfaa8bc8e129f9545620183fd07ee307a753c443088a3a9aa89c2670036181aa88c7b901b50986130839aaa1f3b042238eaaaa1b2e343c48b90aa17015ca7c55098c96099aa83c38104a954163ff8827068d540e02b8258aa031a0415b542b8c1e18d4a158234a9ff18d432c54fd80b60c9ca7c54fb80ca009aa7cc63b04ad53de34094c8a9eb17642f09216a9e71a4432586cea9e3052415054ef818e467aa76c1c30b560762a75c5950b121da2a74c1bb0435539e45193bea9cb197c92653bf8a924efaa71c89d1025538605d94df861a5326a648342a9bb192c8eb54db806a08caa6cc0c700d6046aa6bc56f0e8953561b9851306e1037601b845d23ca0372a69c02f23115346038806b0999532e05c94caa99f47cc23380450555533624a91f2a9971a04187834729932a0c15b54c580b65312a63d21f01bd531631b94c386260d1c9068256a98317642f0869ea97f00b42428461297b0214a5dc8730f6152e605c8309056d52de50a8a13004d52d62a1877b0efa192c1c8826aa96700fc09e9450a96315842d987010a2952be3638477099552b624b8621008a11a2a55c161018a009aa54c06b0f05529e28f85250b8e4a040f254a58e26195439b54a39f5e42641799140a9430b1416580c1060d527e0228621092e119aa4ec4cb0236054aa4dc2f729330124077549793c225044b39323145152562ad85ad02da143444985df0fde4d5c0ec80d9122d524e2d9846a803f004c00f80eea92308b41148013003e03a417f545d8026007c0734f178c4e18ac1ab4f0b9e2e0a1c13d82931e153c5ea2e828d04ea3c5aa2ed45d1e1d523e85382ef1f7926a64d480e8a11f423c88890b3059e44fa847d48f05a20b8c847548fa1420b5c87b548d8d9213dc370548b8e424a2c9c893de9f0f3e1c85882d91f993e1e16e82d71f0d52268878fa105de4232a43c37b290b058c1b3546783020dea390d28b0e421d3c942877e85b75214a338f9b05b63e0aa33c2e128cd52167e890b505b2444aa41d48305ba0bbc84854839f4a0b5c7c45481801e00740c04019801a00640c0547f84ea09ec84c547d83da0314088547b804200540775479836202a2a3bc62904954d962a49364a8eb1cd47e054738e6a4402a38c7cd115d51be10281fa91f7152447d546d84264b5aa35cbc328d30364557546785e6421aa32c121025e518e9be81e2a8c305b482251a7a34e0772a2fc091004d5176140907aa8b716ac47f53818d220b120efc64b2701075e0eb857903bd51662d986ad0e121d92a2bc4bb28ab15d42e34a818cea2a02a29c04b28a302f4074544f818203a2a26c4f728971b8426286d8a893013428e478384d61c943258782a4071dac90187688af71fdc44287f50b7603e423787a30af612e29add35b0fe5511e2ad81a8a88b1aac3b55443839a0862a20c4f30cea1292a1fc825069550f691a826aa87712bc01354398b420802a1bc55f09495066023804b0a2d0416a0c8104a86b)) (q (ReplayFast.packedGroup 6 0x5a1603d9684999f02046675685874e06aab41c01b0042115c08884ccad0319a439f567f90fe472c07c929f83d2079c292929eacfb061c0f4485190a21eaab38c0a70cea507a335c66b2ce159ee0249614a83f15b4a0f81baacf30ffc0f45677905e0d1ab3accf5047a3262b39c337027159c63308606a79313fc9e4566f83620aa2b36d181222e0b548a255bd845e56f2b35c093235959a60c38e56966b0ec459a5667867e0d0462b56658cea1272b31d0ed05ba3eb29afc0f926be149425e53b1838e4ec2a2ac7f723962214451945509714da62df94af259515e60f3832d10461fda25dc77b0efa1ad41f7945703ce15e42c185c726d212ea965c6070ebe4b2ab30c5790b8d1e06393841d0f014d8e07c9362a8af1fdc8e588851146515a9d8c0f72761597e0a686e0acbb11dc475565b87660eac6375659a33a4a129b5c53126d5595e1f18cd4acab05b4286565383be0aa2b28c7a3114d3226951851d0abe47ca642cc850f0a32221e3c04f078d58a61fd9628ac9f14bc266564d868e4834129564b913e204a468c8b111a156ae0bb95aa873f08bc115839eaa67100ca99564985c650aa04bc5b1012d3d563868f54ac8f479c298928aac8b09e4a855643845e08b41e952798b6649e2b20c06b04d158fe3bd959d25094bee0c5840d25f558f631386250a2958ee0c5840d1952093c8ea5639808e0602b1bc4071a5d3d6e05286751eb6500a498c931079558d60308026a4cf499c0ee55ab839e56aab19c57503b958c604e817b036d58be2f488d8a39b47340f3562d867204e2b15c4dd027558a61ff8d0aac4f183c11d54d5845e535256fcadf047a2b72b12c0d903b9588e0358110ac4346f436484e90b1a163c265961f8a7e1deab0ec3b12529586e05e8158a7374e6c42e561989e61b82540c0a71501339e3948ce6ac2f0ebc1d28c70ac2b0bdc90844638c4e118ab09c74f08521df29b6c19526d92cb607b8b2caa971c2caa54b2d81f22cb2b08c4e92491583e34a84b09eab15747aa560d8aca11c4272849e99fb13a467e51cda39a04da8dec6c909d2330c8de85ceac171c9c3bd55e3847a578ab04c40307f635e2b03c8cf00ae2022b02c23d27f9580e632833118ad580620183ff1a9955ce1ed957307b157fe1ff83fb1a2920463cf8810abfb1d3ca0655cb8d92572aafdc26b08ee192c26955f98c960aa2afbc5f70c021cacad855f585421e5c15555f380c20442a6ac22929a9124e24a84931eb557c6232846323e6011431082aaabdf1b4c3bd4f179e2e118a58bcb17027157b605282a8a90f521c1b955eb817a0442af4c26304ca01bc91a55e7819a0b2aaf2c68b0591578e047825b05415786114822d05fd577eaef840b080a35e2aefcd950822355293cc70d24f1577629885330735576e11e8306a4ab124c92a44c189821692a16c5330a620e6cad4942cabb3018405455d787160d9aaeac187274d0e3e1c7838d0a89574e2098d14aba31c9c3c055cf8a5a16929b7c0a526dd4e0e0839382ab9b573420584131a3d57366ca84071a99572e27684cea6231b2498855c98e9e1daaae3c3010ea65282a16c25b004d4c4611b942d0b3e12b43359310a91b10648d15121a91a1b62883d1072241571607b8333026d570e364874f0ef64e443b555c188321132adfc065015949e6951855f24f156f61148370ab770abc1e5553387f60fd46ac5515aa2a54cc61a55b9801a003c08852658aca139493255b78cc619b495655b5a1464f2c87c55b3847a0a82883d1070e66448aad8c45709fe1512ad7c0e301ca009a7adcf5b055556ae1af95aa9f7b3ef42838f6eab5b17b42f98678ab57063c0b34f6b8a5614e40dc4ef59ed63bd413c8f6eab5308bc115839aab4f44ec8a28507208d54ce1fa9532ab2f129424f862108d53876030803f0159258e70e8e1b0a8925864b08963004d022e4a98951004d0226044800101154dd60ca937492f30dec1b886e906cd25de4bb8979004d174627585d10a5e14cc26685a103f154ce1f883f71855544e1159512a98b08aca99542b850e50aaa52c3a9294952e613d94c4999751ac6654cdf8ab6337a263c58d098d51e62ad9596a7e70b4ca5c53d5808251e29b2c5a926c94f2e16793d4a7272d8c9c953b3a7e64f2a97ac18b276513ee2ad92f482bf13ec0af55958b8256521e3c62b078d51be0c8946ea96b01bca5a549b8182526a5abc55b16ad569606382c2a6ab159c9824cd7833a4d521c3c42119ad08de2e083868443088411b55a3911a472c28c559b8322566a289c55d0a2551b62b4946cab4316c496a559f8eaa3c72acec361233950ee26884cf08f250ea1cac359048a090c1ca559b840a4afaaccc5a5098f0324263526b8e4e49aaacbc71307561cda0dec203032206f4497808cab2b13fc22b856f0e361512ac9c70306ad56462ae85af0a2955a62d1876aa91325143c289489e1715c42a248d39e1655a44699081050a3c7a7c3cf872911563e33982a8a75f4ebc446558d81ee3d8aac5c23105b60bc4a415589879e1692ac3d4a1060146462b6845508ae19d48c85585a7d609aaac1c5c109fe115c789c7271e2556063aa85a4a713102c9c4557fa27640ac186910caafb1354a00957b9422135c5054a3589da4ef2503ca070f161e2451a4a07940e55ae3c28a08a77b116422b93bcaad33c2c79990a104e6) (q (ReplayFast.packedGroup 6 0x13a42778dbf1b6e03ec03e962c9caf5cd45af8be106721e2c6e4973b10c24adc72b8189070e35baaddd5bb03495ceeb9a8b5f07622f843c58dc90b625ca4224973999ea0f84b9bd40f1b195cd698997338f163722b98c7b901bd5cbeb978db6ae5b0f84b96572f89ae36fab96c3871b19395e1d893031cae5c96b928dc4ab7701f45438db6aab30f7cadd44e58aca13949f39394a53f22043f9929ea8935564651534380a2512266bccd70b46385a46fccd70b464d0a437c21f043a064499347f18b5a05b41fa83e111fd1e4e1fa83a50fe24d820f5c18b0e2e10440f545e788de136425e415f88a6185c22e886910de237c37885e70dca057c3c94ea3817a46e214bc24f052d39de7528ea306fe39dab95c75106b95ca61f28331089126960b689a4a6ab1c0c9aa57198b5a5952951c5670b5e492438392a30a2a05fcb8c57278e1a5642b92c1691ea94afe10692bf0a665c72b91c01701d15c862d6816d03b15c7e37792b2ae3b083496b45878b7216b427c81c503961d2c2c3571b8b661692b8cd2550e7d5c5e1089258a6030cf4980571581ee5c4e20981e6a633150c98c57118b161512b87c2ed1e915c3605081baac5701f4b15570b88121adcb84c74b0ee933a60e18ce8ae0f07343ad842507b15ad631d868106425ad2b82d21323de473c2f088daa237095ca7186569e4f446c2438f26ae0710949465701a31e1a2c18b82c8adff1c342d98f552b220d5c0bf862725be119ab14d38b0145307e1fd83f51aad15ee117822d07b907ae2bd81ea982758a4b7f8c1f07e6304ab7fc3f107f23052789c5c11e25338e0c98ce2ac530fd4b1456fda0a2417c16c8f76adf706540c88428898307d426056f98b62173a936c42124d95bde27c81cb0fde1f3a976c5b125d95bd666c969127021dea9e5d6f527b64f2c87756f5a13242d416a9086ade715842d99306a33701ec2a7919b2aad5bc601f91b8a2fb1cd48be56ef851209f483f517d8e6245f29efc6ad27bd5bb63619394a7d311bc26c80f927d14e3ea6b861f1cbd1fe610187f88df31be41b0938eadd7211445e53cf862a1aea06ac20d01a921ee237855b10f61f3c39a85df25b51dbe3a785b125261dac3b786fd279d5ba616383daadcf16c43a795ef0ed55b962b396e38b625b52b70c56f263d4cee212933b0efe150c29b9599264d5b7e2d88688adbb01c413356db83120eac0d456d9a5c24862b6bc6b12b255b563818d00ada714e429581ba8e0b1c1430e873eacaf0f84b2b51fba3f6236ab68c64523ad55d627f85010b32166caba52218c2e4882b67c48508b94886283845f24421bd2b66c37d06a15b2e8ed823aad63125cb585517aa2e08e254cc129096a2a62962d2c508615b2600b800f01595b1e17c94e8a907419c137905a95f71e1457d4f7f802e003c05442db85b6520c17a82df1efd5b1689d90af04de436ab61c6e70dd60de2b60c6e506a95afe30c803904715af607f87c110395aee3078238a9770dfca5d56b984e208e2b5bc813103e5ad612b8005056d5ace20188fe9a130e8c68456b18c4219e2931c4f124c55abe10892eca5b7156496d56ad80c250ba0e4c1c903f1149e10992ec89d713ac29356ab8326080c08481f8ad5305740b840eb8042005407556a78c564d42b52c4ad09a553b62d485ab17b5254e114822b054110164ab8953080a252a91fc1c3247e53b2b51c0c70595518e0e185530b56518ab50c20f08a15a7ea388136ac070aac151806504d532c6b018335067632c2a81c425039a4cec8d185431caa0802a5dd2130de6540c2f1835481131834243808929761172a54c2b3240e0952778cec90e623bc29d7d2dd09793e2630688cf08ba21ac4054f819f123e023c1c20b26b9066e3c194a9033608024e0c54f0b5a27049d79654872b10541ca550784ee541ab4ec69305915a6e022862b0e0211aab40c71d0e32181c9269680ad331b249bc44798996133c23c8110ad2f005c13356958066075406d5693816e037aa51c05b0626095a855c065053202ba80bd097215609ec83e4f899f12405c17182e51fa1405e7c48fb905de528a7c4c2f105e60b9c7d74f819f12405c7c082f52945405e17590169f13428c7c482e921694e7e91a939ead231a4c162536390fe472c9b152fb8b661d3c3b245d18e260ea497d454199b21c9c16586930ef5149e08685d1041616342c884cd0a8207e2292c61d0cf107a60f481e70a4a149c2c18585097e4b743ba566189b65a2c28f94579146515aaf3c75b0ef554ce0158609090e117297ec3cd233d4aa627a92a8837b4bf40e481bcaa2b1c6c9c346958d2a0b1a94ac16d2529529e0b688fea94b071c1fa81e6a8af07a40f385232cc14d7e43f91cb26bd147e3fb9457110a147c25e5455aa6654522e8c20b0ba14e962ab94a4898f168426353738e464dca70ec13d1c39205e34a95e681e30e2c1e680f1102e0b2a1cac229072926c62b589b08af713642bd53898e4e4e9243cc54f10f11cf620581c701f2136c9c446658cca1cf29c4d389294e5152b46c55109ba03e4b46568f8ac21c049634d4381f203dc6a154e789b65a2ca7353398eb64dda25dc77d07de03e426d84bb0a46147c99c858327d15a362379454ad17136cb3f568981fa12eab43c0ab0551405e1768f829ecf3d9c0959016ac5f58bc378567981fa59e23cac3a70f29) (ReplayFast.packedGroup 6 0x155c43b90570e6a1cbc0d2888f2ca921de43b887d0cba177c9204a7f84164aa24d9ccf308da159c4da89b32dc5243e27a95a0921b13a4ad048838b5a05b420196b308864a52440c0f909b211bc0c38b3725b512fe23684bf19aa51b42c1846d0b6212fc66a946d0aea4b5c29896e68b075bfc153457588da492415385d48abb0624ba044bf973211b425f931316361dc46788cf308da12fc4d68b150aba16c48de8a87076233846768cab09b20ce407d8bfd162d1576236890f121a1dba25fc46d0ee233c467985830aba12fc2ba8883180e22041ff8caa91072a1c21a874f0b62110c3b58f1701da220c10b932f0baa14c4af748838e9e16c43b585691516173c36b91331f5a44bc24381d51e5606c482248818386157467985830aea12fc23685b1237a10d43a785bd11022bc4ba48a7f0e4e220a53fc5b10ad2173c3a79219251657bcb0986c10d8a5bec3b295a92a9522060e1846d0b6246f43a78217265e22042ea853108de135453f939c8abb11b421a855c963308ac11482a295e33364441ca7f197a0e949cd4575a64211b225fc46d150e16c421a96af265a4cbc298928b07de12fc6028b1919ca0ec494a44bf88da10d42d896af265e14c490c932d09ea2a1c3a784bf08861dac78b91310da244bc2419132897f11b421a85b12d5e4cbc2988cab25160fbc99691bd110215d425f458388da16c421a843f088a5d54b5791bd265a12fc4408cab0aeb03f4603455d8aba5cfa25fc46d0b62498cb578435237a4cb49978b570a62486435a8881163a15d423785830386071425f8c0b15e23004441816d19b24adc6848bfe963b301458c94a719c9220658e8c09294e33da2bac88108de15d2440c881110e1fa43fd81e718162bc42d692f68aeb12fc2ba97590fce472c0f38c06aeb3076c677816d16355d56544833919555cfe2d885cf23ce1c3497d92311eaa05fc28a821709e24e62b4dd2950886529a678ccf119e95a360f98116a96b52d49cfc8c9273d4f5e12783a1218933c69aa846c9077070c479471d8ade49c4338853f0e7e1274b4d84a488db11b438e93d719e11c7641d87032b264c74382871d0e321a9c4da86072d1708bc98b5671853a54aab14c19506da0e6aa2bc0f92d1a5a2ca2b54858e3a197c3a24b9ba70e493c339871d06de580a3cac1890f2920ee236948519aa20ecb389629173559c6a428cd508da1e2441d9629173d521621a8451054e567c21a8451054e3c743a8870d19e259c41be846d27be49e4a42817f06e6092c92793d6ace333c465e967108da4f5ab38c4352d1e0a9c22851ff8b6615843808d0088db47fcbaa850508da47a6153845119a911b68ff8cd525d232f48ff8cd527ba33c4baa8cab08da1bbc60396a1266e11341f785a90a922e6465481c3247a1fcc3fa865d25761434284816908b62a2426e8cf319c21744b388c5688db11b45cc4a4f841e293a236c9b523fe335422683ef19e25d5499b8cab2eb2070c91e87f52576152465484d503160d5c27c85b519e626cc38985d127221e8c62b9219246e11b4368973f014e47a2bacd3dd180d47fe678878b19e61c0c4328cf126f247fababc3ab264532a62d581c326fa32a2baad75319dd5d461d19750aea71d3c78e5751831257460e592972605540e3608696a5f71c3497d5389aa065c1a20ec41d2ba21b149c4574fa1ae0a1c86245238a46171aba6c449248e1acaba5d0c720260c7c87750c3a17e431c1e190c2ae7f5cfc6764465809e11922d7d35d25be16bc15352958386153c94a56858aaa587e0c49684ab9720f490d930291d71b24ae588eb0b3e587aa05c2652a761c9490c41fd83fe07f42a185a328155d26010802503a64f229cac4e727295d1e3779292ae8b17d433c539ba7361122a53c5ad294d4cb68e0932d24912c5e03e8b1725b55d0e2249277277d480e2d9874f24055d0603e92db067203ec58b573f99c2135c678573d89d233b2b9dc56715095ce626a86dcae6f14c499741f580aa121c04294150cb503160fa80c508f2045ab9ac4cd0d9d5cce0258f06ad7b18849a842bb81760c8c25a96bd05755cb631b827f00b60c7c88d4087834600b404354e38c6e1964a7191ce9183230491357258e664882b16d62d05aa0b7c83352218076488222fc03b08bd52ee0ae94baaceb484c46c563386de0d5ab16d05f05d64182b0ec37d06cd56ee31b911aa94b04b456153638e5e4a7a984ca4501b22b9294fcad101b22f7a431c84d253e218a7bad3091eea0b3c7b9530985ca0b4c827529f91120ba472bc2d320c122267bd82d11ee9218e426905f1eee0b74833484d859a03b23e3cf3910351606050888889732f844318c470386395c5af878b1b9216c42b496af0b9e2a1cadd8ad309aa13a46db8dbf01f211bc09b8cf50d624d646c683f5294a59fc94f87f710ea1f9c4268885261212e42c085750796077415680d12cea0c0a09bc0f90386036419f81370f8a1f1c9b187e92c6556ee1f297389caf218c62381c30ab6395cb0e83ff1a79395e72b973290c75ccc43189ad15a5218eb928cf52e6a2d7c5f08e5710c658b41d880d903ae1fac95b95baae4b34f42d8886307e65cdab16d72d1ade0fe469e486390c62b4c3c589ad1b91218e4318d3c9caf05b4b924863ae6a2d7c5f083390f163724b9d885f10c61fa43e58e571b1a072c6e2924909aa))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c894492d8bfa008416585f7003609ac219903521ce0c7c88c491f923e24b4485491f80ee247c25589030812071c0c38986925b12ac3b885f70bfa1b3c50886b7081224b42e18903002a00940ce841b19da241c566818102da4132496c077123e12ac4818a11122e1c5cb8588f7253a339c48344ab925a12aa4b0c6b10db124b61de80250c020df41b385f12dae4e2c381896e85b7562c16d42d985b2426c84482d31f0923ee09594ca8b5307ac4fe44ab895615bc03b81eb1422008400d85a91236275c9418ce112fe044c10e8e0e8b5312ac03b85a9125a23ec38f938691f7278448b8a1109b60fbc00a80250042006c8c889d928ae25dc1028b9b11f524b62d484ab00ee284400a80250042006ca2389e1122e136ca8a9191112e27944ec89770816515a44bc021003608140c8811503fd16a625589db0ade00542fb801b032a1c7c93992c7015a099cb1481ba8a974df49d044ab83d65a844fe447588ea259c2d68cfe88eb16ac2d4896080ef07ac4fe946d00ee07ac4fe85672e3a260a03bc1eb24b201dc1fac9fd042a247203bd5a109aa16c422a94b1038e07842de872d077a28442db8015004a008400d893b296e061c27c854f274e5d244af87f30fea1d242d6926f02da197495b8897134a4d3c0d384ab006201da0f5c47507ea159c0f5854b263624da2a5c1eb07ea16f494189da83d7284423a892d13060fd449d85bd038e0ef422a8015004a008400d94b10b625d243a7899701f2220ca5b8a251416152c0f54cfd8b625d221fac3f5143124b61fa8475127624b450c4997ae2e24722c0c2030b0124b6103925887eb265c49683bd07ea15bc21a84ff08ae1e244c7871b1e26584a1fac997125a0fd40e387892afa340c67e8a2c9a0707940c1818b2b2a53aa67ec45709fe15bc789871b086a0ef4b09492d88ea265c4968a1108aa55f4a588789127a25242a4871b0e9e5a2449949978f12265c512499dadae116a4cbc475127626460c8959488eb11d46818a1908ea340c4c8818919fa060c3c4899703961fa4452957d277d265e2e18a2d0e3656c42b08b1513b926464c88015004a008400d8eb3296d264623a8d030a9e26441be8ce10ad633f41f081c511e6072c0b685ad2ba21bbc3f587e90a160eb495b88a50e7e069c339899d132e12149df4cfd92ce1e2467e896c9323257c1f081c511e6574437783a3075a493c4c84d0399e2159c670895f19cb276c0c483a3002a0094010801b2ba252da441c4ef280111d644183bd130611d42de85b12e921d3c51687f112d911d623a8cff0fe2259a23ac4752396228c672896119cf55f48e44ce5838e0fd4673498788aa52c46728acc9107068421a878911065cec4c34883834210d4b9d878912ce220c67f49bd89e650021bcc379137a08f44ce4a2d88aa52c45164cff88aa52c4514496188aa00540128021003652c44b04cfd802a0094010801b011633de213928c99e70e8cae84cf188aa1c1cac845638eaa158a676c5610e3e56c228dc7070a35158e2e181cd2791146e2b1851a99d71154b934ce7830e3396abe81e499c31c7c2e1819d2b6132f62d8940c9973166c2ca854498bb16242c58640982319f430a869d23b6534a16ccc1105ca0b648784c119f620b3c7ce4c0b8d163cf2604d69f0b8d301e1f1962497ff1644ab446bf8eaa2ffa35ec6bd0bc21afa602d2610ed530068068735200d2ffe977876a8a2b16cc961851508aa181a5fed1330e6245525cfc0d915a52cde7e387351fc12ca60a680ec963b1cd489b4b1b889a11440a18b1783e657ca0afc12f069901de03b815e90f702f4904942e907320e4a368839041a47049ae88810836107c92c85b11986175426a8a9716562e9c58b8d131a92351c67f8d331a7e06242dc83ab00fa393c43d4b179a6201f469d81a51a692bfe58b8aff00fa317258bc07b00fe2ca241ccd3908a2105c20f8d1d10722a2669e87851a7520e61028b2b0836343c5d3883913665354a584839840a107c1f78d3d086a1c5c3a581c503121c0cb6b93df249e0a9c4b78c5f07c60d3c1d3883893673acc8ff409b8136092a4b7d3171971220610484508993088c31d84c890ff3c4413c907e90ef0a849ff82aa8b0306442c0487599ce1b3a3e4c6730dc116be1d183a51645160e13891328aeb1bf4b954557ae32269430b962e897f1c7c25f451b82fa146a25fc567270912f60c8842b03f5123647094d288db011c955818088b711b44d9848d0f0e3354a36845b0b5e3382246c46d08b612fc5438cea88b726cc25f87c908da116c0d085830979116e22d89b3097e11b42d88557164a12343c385748aaf26cc25f846d0ad2149c2e78cd50f0e33f225ec46d0b6211b422d973d0ba912364b7846c891701f42ab8187091a1cd4440445b88de26cc2ab84bf08b621dc54484d900fa122c43a887f195603ec25e86b719e92a2625f8b17151e2e7c43b845b1366155c23684f52492340c2d6816d134a224c2ef8a892cd226b46084b1793661e1c544c877034211b42d8857509ea2a22578c5b1240121f62d896ae90ef21f458d445b88da116cb93887d10ee2e6243ec46d136612fc43e8213111e335243ed2ed08d921de58d8cef10ee01f443e82a708da025c544487d936612fc4474877936612fc43b84d510fa0a9c447c787097121f6957846c90ef26cc0d2c16d0b5a) (ReplayFast.packedGroup 6 0x400249dc315062640da48fc2ed123b247418a83131ed124767c9831b1ebd246e7c78fbb064e3d8a481d0cd22ae0c9c80d4897a0f642941938ff28a4f0d14906825487eb0a4432b4379a0b6419c18a907481ab4b3c2a192a480ef01dc1bc89e501aa28644fe95c1112d01de1bc85b100ee044e90089fc80ef01dc0f089e506f2035450880210036044c4af888328f6116c543891f0a4e03e47ae89fd14160fd4a36848b1275149e441845b138a07042d8891b28da4ac467589030dde2b349f5949486f3279403b81e1142210d41bc895f0a4e21bc26a888308b604dc48e491f81b22472437c5b10ff31754b7c8569042d149e06a888f06f213d4b7c85310b625abc06a89e512be1d544e28cd92516149c1e7940d08b651ec1f2912b1f82127e169910086f3247c06a41eb8a62486203bc07713de07ac24f87f9130603544378a03070e259c4a083b10b6e28a40b68015004a06042ad89e1292e1c4c0c496db0dde1f7495b92e510c227441fc8389070a5ca4127834f06f121be06a81eb093e1fe44a089830b6e259c514816d070e27841d58189039a1d5420b83d7069e4f7451987110ab65b6c3ee92e5070a103c4e847f992c2260a3f2c543267d149e1d883a5126d127e4c185c301aa1cb40c8849f0a4e1fe42b487e52bed1fe62938983093e566c0f580d5131e280a293c983093e0644010801b084a1fe408a9326893f260c0f5807713e615a410391e700ee27e406a849f0f0e27a224fc5c30ad2081c396849f0b22149a0f5c1eb130516de2d98562895721bca1041eb81aa1e2c4fe80d50f0a4f7451240d581aa01dc0f584ab12f907ae0f585b10b6d0fd61fa84d9141516de2db89fd144207ac6788a1512be07ac51091bb0b6e0fd40f5852713ca24ec9dc926e8b6f28840f593f90b6d27162de845909fe16c4ac045b78b6e276a4dec1c303cd26d622d88838b62503a09bc3e5026d16de0f58a2100ee16dcb6f89c48b6f006c2fb826b0042035408d83fb086a2844300802501fa12ac1b3842920423ff41bf9026895707acb6f8a20837f104438b81bf274507ae0f58a1881ab07ac50c80d5144201dc50884ab0b6e01dc512970313dd16de103893b12be159c67089db19e2220c50a818907461c5c2db84f90a9e4c0c3ee889508de27ac4b0c5b10ac512ae92c8a2081ab12ac4b089fd00ee27bc010801b022a03524b0c1eb00ee27cc5018551882e1132255ca2103d612ac1058a188957496450c41eb944212ac0f5807713de1544b818a248aa301dc4f78a110bfa17dc3b8878913fa1b3c4e686b70412105c9349077139a103c4ed41eb8956288403b8a11137a55ec4b089ef130626d42a88ce503d526d64de9339141a07a44e4496180ee27bc4c189bd14161544abd8a110bfa17dc0f587710d9d07ae512871b0eb607aa255ca211736006c0108113123a171403b8a1108aa115c67384f70ad619c425180750956260c22a94b109b628549df88a3115e257c9af87cd0d6a04d406c89611369339e26d898301f23fb44f785c5043a497c5128ce583d227325cdca210042006c4f281cd1736105c08a82010a664c625cdc9fd14422e6c3c48a2497375c0c4f2c07713dd07a607e86b70826147c0f444ab81f212aa4e0c3ef274116a607e971283fb05b468441a5830e070c9e340d5839a035203bc077034a28640fe85a9077a257c49d88970b824f7422692e90e9e0fbcba485b31382555c3fa92b713b64d5c50a49c1a7ba260a499c70d280d07f60fe96a10b5107f60d28a190b52284448e81fd2782136c2a9895f0b56171c451967f1305225e3c28a2483fb24742d4820503fa225c2d48205077a28442fe80210bee006c41c841b01f609ac16581150d9e3f9c7f483211fdd225e44b85a883fb008400d81fc893f127c20f946e83fb107c08a81fc834b16a4a3681a4893f49fc49941a58b522bc449d849f138216a4508895f1306282c48e820d00fa13648e081a5142927062de83bd03c233ac67e874f1276257c51289c1142927660c3919a934b093c19790be932f445487d82e3212525d688790f505c64232255c0fb12e9127e22a801508ae006c2b284ab09de127a4c7c787146501de03b8a20930f157c28ac6010c0a17dc2f8851492670644afb45a993fa01dc499895f12e216f41de84550b621d3c2d4974912762c54b938ce492e325c451049778d62116a4b8c787144924ce03b8a2113fa247e3c58a188a2b1c3428a449f8152127a289c51306de56422d4c5c10b621d3c98997488957115422b856509de599223ac0fb2ce507aeb4489cc80ef11d408e84ab03d60ef4508807709b6247c2d4492d838a16ac8e480d907c6469a48fc455002a17f401085f12962564c38196d72372493c39f84510592092c36b8f87054d01de03b8a1888eb12ac03b8a1108ea16a448f8949124e28cc4b6892d2392228c8e5888119d2263a496c4d7137a283248fc5a924724ba42558015004a06041de80250c020d9c3818374922717dc00d826a88eb07ac4fe8475123e244c440897488eb24b448f93532396228c03b847513a21554abe85c6925b247c2558932923f247c3b885f70bfa1b3c1de80210596284435b84090036220408d892d12e240d48079033203a0f0c18490230716400a4b8c5fd077a008416580fd129625dc88a83e32dae25c24bbc31f061a451c867838b2286)) (q (ReplayFast.packedGroup 6 0x3a745a2435190e2397411e826d1d2210d47498e8b06a21bcc41f83b7235e1cd40d18e9b29d237825cac8711cba083c2cd858b19ce1daa107cb95041e3a2c7488cc51bee09dca958e749bef083c27e8cc5295a3a5c7488b951bee3a4c4388e5d0a6e14e480b8e2f03aa2e2c2838ea106d63a7c747501790e239741078043202d3a7eb388e7507365462662c8711cba083c02184fd0a0640d47458e911d360a445ca8df71d2614dc2958e2f03aa1d1439a8b8e972b083c7458e931bee0ba44388e5d0a6e14ac11e8299053e3a4474d8cc51c5e07545ca836b1d421d0c3998b9c972b39d474885370a723a3c1cd837f1729331674d8e751d2221c472e85370a7214ac1b783691d421d0c747839b0e660dfc662420f9d163a4c6fb82e910e239741078adf847a116a107cdf71bc23a2c095907d086a3a4c17488711cba13f428185370a56423418282471d220a3c56f836f1d423a7c74d87430e66392453d820f03013a7e745828f1d3d2b7e6f08e8b1d220a3c7498df705d221c472e85390a5638bc0dd81d503462b7a840d21320393a7e74588711cba08a436890811d3e39d480e83152429420628084ff210142367458c57051e3a42844c1432bb141f67498df720fa38bc0ea8e8b05d221c472e82290a0213fc748844119aa0c1411e8b83052209dc74d8e7521031914355507d90e2397483bc59b06de162c3b4505789fa14d429587d9094541362cd858b0ed9409e31b94a2a047183c13a86370cb1407618a9644a00318fc80e4e9d89fa409a74cc50719dd351e2438d4690e33a441f6c23107da39d41158e931d161104171828310e2191474e88030ffe21144138e990686400470a831b1d3e413480ec50109fe18749d550018c8a3a4c745844109fa1e5c8eb837d053a0ed46f081a1034638bc724900105fe0a9a74cce8b1d3238540358e930882407274cc11d024204940948df71bc23a6401f8065053a553280ec64504ce09ac14e837d1bc20ed409581a1034640746fb4e9d9d160a0c74982e3046608d481186151d3921c67458e9305c608c4438904d8602116a438c8711c91408e27e803d006a3a5c6f88df690e3408c6f084fd10e201146c04871a04637847458e9305c63a6c1188e9710e2401e17f845a90e30fb473a80651d160a0c74982e30c1e08d44018845007e05248038e2f10e211f405581a1200521c674582831d260b8c3078235100a21c41f68e750456140427f964908be3a7c750864b2759408e74d8e8b05063a4c171823109fa01d41558c5720460bfc2438df11d2d41162cd90378b161daa813c47d090e4e3474b5023805e0a0c11988050f5e0fb473a942b20423a7ca6e8e14a04301540928084a03707ccadc43038606116a801c735088e0eea1f6c27109fa406c40287af07da186c30a86190c1e3a5c74e8ea11d3637c4a568df71bc200d402b9021010a020c23e81a3078e38ba4d4c1f313510fb680d83ed06fe3a3c280837d0a060d9c74983bd10062154745844105c60fa21f6ce9307da37dc80d8803108a1ff4909827108860ed40d090011c5e56f40d18de1201e385402d825306263a2a1f6ce49204608c41f6850306f6010427e900287db08c413890231d260bbc8138e8f06da38bc0ea844307d9409e126859d0b3613f428185370a720d3c1cd83db204e38bc0209035830206c472450278a0605a44bc502384e2093406882311d260bbc17f955ea04304ac745501da00238ba80dd01b04e213f430d86151d2e3a746f88df729b60bbc749501bad7200a401780391bc238bc80bd0071c91403e01f84ff0a06403605e9634a00f13f4281900383620602800c4fd0a0658e27fece39034637aa7f7ce37034637a27f6cddf034638b2718ce310346378a7f4c52b2b9d3f9e31d94fd1f8f592c35d4fbd890a29dc33a8ac29f270b447e842e19f260b847ca82df1f5d0b8617a82e121dd3e4e7dc90f905ba45027c4c24906e53e1e77887351d993e1600d802102213dd694093b08a7f14fc3bc84ca9ed316342654f5d890a529279fc86f04393c7e214960b085d263e110898f22e53c6634083212a16481c15b4f1387a25622759c02b025a021241ac7231069393e0b181809c1f3ef47d94d499eea5bf2365c6cb26f12436486807695330c6c54c4d4780623e22044c03101111b3601e86cc9a7f156cb6d4d33818e2c5a698c7592a05344e39396f49a1f184cb674d038e364e3a67ec0f92cc1260e16a898299e30504a294ced8a9e5c62256c4ad2dd9117e30b845e99d7010c8554ce98b62330a508c4591421131e2cc84c699cf0bf4a3b4ce5819a583a34ac0cd0d2933869de8076946b28d403b4b9b86720ccc66a4a29a3ae17cc79e4a198eb658fa005c4530015124e24995f094235a0c03b4a0d814a51024fcd2dd0bcd23268c6826b00de23222a5c5ab0a9527be1f2962493d700fc9a649e58eba4dca4f0cf8113a30c1c22d49c9887e48a2366c61b0d9a08824e2c42b107210ca40cc04b1be250dc9cc42b58d020c3c40c82b4931f18548c44983861a02eca9e497d92fa260c8d08291051e3c7a4c1c97d1e32431414990d692fb25f44c1827904f63cfa4c1c97d1e560a04899497d84ee09fc13e8f328b0725f42c1901704ee09fc850497d92fa5d3c141828b219525f683e907b052242022c1c26f04ea160a4b0c61529a524ee49d90e90636) (q (ReplayFast.packedGroup 6 0x3af4aeb8ee48783075416980b9055a03441a88ebd0f4220743dc9695025637945c9887305fd0d4618582d301721404281836707163b0c77287a1103620748f791d90f7220943b6969508be39ac0958ee306d637ac1a88ee6856b089416980b90a02140c7198e43061e1e848f788250d320d9c15a838b078238e234cc2251c660b4c1ac826b04ca01ac136922b1c190ad605c82d31c861e848f788251036476418782251c660ab427e8e350eda117c7158e3f06d60a6c72282b5041e52b471d422585a602e4156859d0b360d3c11283c307b60acc71a837108821a64721830f0f42206c8f7880d104a211c22f8e2d1c7e191414d887305691a6611283c30b3a03442cd82ad069e0f6c1598e352b7a0dd416980b90d3218cc31f864b1c7e38b4148830906fe52a234cc5e50c4b0c1422d42b385a602e415680d103aa2e5c17f823d17020acc19b83352d2a54e41f342b385a602e415988ed103a0d04a884225844a08c41a783708bcb140427f93ac844b089473344c98d321a1431242259d7e0d3c16982ad01a2140427f85390a5608a411284c90bca0dd476f862d0c96181c439868503763fbc1828b1090e70a64a9845e585a60c3427e85350a563b7c70f94dd04da0a6c11e82991dae5b4c6f48fef0256022451e8ed1141a47c2264c4c9061239f2264cebf069e14dc29c839b044a39f4264837f05a60ab40688305194913261bf82290a0213fc3148edf0d0a181c31984c9101647b490293f30bca0d540ae8e36844b3afc16980b9061e1e8440d880d044a211c73e48718fb23a02423c27706fe1e7e31d8254899309dc1bf8254844b02e416987a1103a1ad442388710492091c11286450991089611480b9055a089427e95751b0238dc768803302ba114c3cf805304cd21c642382d318ae0a441478ed729d237a2423c26d053223ec6f448418fb23b1241fc27b1cd9189628084ff0456192c1338607048a0ddc3128e6e903f192c30347b385221ccc32b476d806a0a0c11944c985a60c3c05c87a123de20942238ed708bf0a441a242b5888214e429581bb056a37bc6ec830f11d90ad6169812b051e2c0c15a81a31c85083e1a8862302e213f4169820f08be13243b6824b19de01342838dd88edb034418244c981a205c4169830509fa092c62b804d051e3a6471a445f82e208f415bc2d308b5083e0b882d306a2185c22980b9045213f429c852b20020adc136829b047a117c10781690a0e06ec58f81a31fda37bc6ed83090c761e84153881b0746203412a420f853609b40b882d30172083c34087a1103e1db46ec8ddf06d213243728de48edb0b4c05c812b0ed9083e11e829b02e216742cd85370a72390c76f8e8723f20da41ed8ebd0786083a3b6cf190fb6110473e445f9bce3b2c78c8e7a856f08a4800817105a60d4430b84530172188c112850109fe117c15b8e351d9601341b486810f42092c3b68eb4856f0d440b882d30452400422f80b90f661f4c09582b706d238dc72184410fb50ade1a88229200205c422f82d30f661f4c0958c570c2e114c05c859d0b360f6c41f8441056d20fe31182290a0213fc29b85390fb63b7c75e83c30dca20fc33d86070c8a0e6c743837f18d520fe3ed822505725324a6f881b0612389c4598e870c66475a3edc30f29ed1f4e0b8859d0b3637bc6ec8de9061e0da41ed8de5078631623d9c2290c46140427f828f04ee37646ef804d0c8a1aac125445f8dde141c295853902d206ec16980b909fa0dd422f81d506162e2c57487b31bce3b2c09587a123ea5a523d9c4fd051e3ff413b83a71bbe0e2c5dc445f8a5614e40dd84fd1d7e37a47f7828f161105d6283803702e202e427e81d50fa621cc22f847d0fb65a543db87b30faa47bc0ba87a103423bac6578e588fb72e2c19b8baa8fa702e43dd87db103e00240ba87a11cb2389c3e8c1a121111e86187950086a30d4435894e8856f08a480082cd0c2e114c112850109fe38dc7548edf06d20c3c3408eb7056e1db6372881b116618cc35543518dde41320b8c8711cba41dc0b8420f86fe32da0b8c59b0b161dac10788711cba339c17e80011d263a2c29b85391d2211041a8836b1d1e05c4a7482991d3639d41cd837f0e061cd46b041719c5e21c472e835106d63a3c0ae859b0b3a0f6c000820f05fa3a4c7458e910882335427e8df11d2e00ec673826d0a7214ac6f081bb03462d0c1f1870302e22d4c3e8873529763a6c14d8e7486a33a4c7458e910882083c27e8df11d2e21c472e8ce705fa000471785390a563a841a885070c2e2d443b681ba800321c472e859b0b16546c000476d84da083c74588711cba08a480794e90532385474d8e750e66409cb3a86f486a33a44107859b09fa162c1a88e971be21db21a8cea10b36162c3b688711cba083c0d18de11c9205240d082fd29d24c3c74d847d2e4900067178e8f172a00041368e91086a083c74588711cba08a40d18de1201e0a6414f8e151cea3a6c1bf9027101e211439a83b680032e5413683511c5e3a3c0ae8e91086a1e8473a837f076a20fc42092130de61f4c1aa96a90bc6000412c47a1972a09b41a88e8f1c5e3a4474588711cba0a6414d8de11d3600b4b5487a1108e400a1a8cb9510e2397411e8e2f1d26166c2ce83db1d1e3a4410785390a56116c1f1835106fe39d414c829b1bc206ec74d90570346) (ReplayFast.packedGroup 6 0x13fc11e82490c0e192c73d827b06222df20bac0b902e208b4348839d01123b2471a850109fe140c75f82e903aa05d417c823d0492091c303864b1cf609ec5be83131c36031c01380611bce04ac5268e51028e1b820bac691045a140427f8e5527022e4c70d83cd06260dd473d862d103d022605c81710d2208b429b853902ea08c404482cd05d20bb472a839d04b24e0416383cd002e02d471b8edb1c3e3b5c75b84c900660a44113815d1cfa0e6c189805b204e0dfc4e1881084b302e40b8817501120b342ce859b04b20dac1eb9380873b140427f863f0c46181a12cc5370a7202e40b88089059a0ba412c824d073a14ac22387411dc23b3c2268731070235821a1c7351de109661ba8e7d27020d6446b408982ea02e40b88691045a140427f80890c96181c12282490c5a54ec9669380811305d405c81710d2208b428084ff0112181c12282490c461d1c62b408982ea02e40b8822d09fe140c31f874706860ef40448e7d1c5a1a6422081d50066215c42a87b91056002470980c71caa091c0138061069a04ac6ef4089868618fc319817508b61d1c05c8171045a13fc28182f9047a091c15e802700a61894030876d011238dc71f8e411bb21104304812b00560d344148f39101a1eb432b82590756020a044c4fd03aa3b5c6f48fef025602241e0476d8a5614e40dd853716fa2b741888ffd079a0e6c5bf837f1c66068c6f24625877a1f1c3e9862503aa214c42b8b7d101a1ee41888259093a0df41e687b2868718fc3a38175017205c429b853929de4e0411e876d0f8e1f4c0ea8b7d062638941a1836b07361eca3e9ce1f07ea3b5a3e3ce0d07ea38fa3d9cb7f16fa0dfc1898e188edb1d1c73e8e2d1c26110401981d50012487ca92474784ee0a44741449d9d9e38e43a38e2282eb02e40b88691045a034418582cd06f60c1c0ba85e50c66192c1518583093a0dc405c8171077a0d641e687b30eda399c7158e5b1cd607541c08b7e8f671ff4401921310aa1a643a18ecf0c4a38e23a1c3112a0d1a6673e8e2d0c4b1104252c1d507cd127605c8171045a1a441bd81750616034418385e50c96160c1518633059a0ad428194ef12f20df424e876d0ffa201490987b9094a528c0048e7d03aa38b2252ce1f1c4a1104477449d9cce38ac7088e5b03aa0c4c5be445f802e467a1fac12129710c2e05c81710d2208b41b8837b27020d6446b817506a20ade17282e91ccd05d628084ff276902e606880b902ea0ab418582b686a30a8c2c18c56868714ac29b874305222e3c3998f8686171b4c18242b5806a00cc71542b389fa14d429582b484ab0a447324225ae62201205cc22502ea02e412a82d3055a034415942b59b02118c02284a4856738f411790011c7e13f429a852b08b60bfc11e87d91c6a38ec24e82910906322a12ac0d105a60ab431240b985a60ab406880b90c49036e1c5927c81730894117817505a60ab429b852b200202e47698ee903aa0c2c1b58ec70e863bb41488733173a08f45c740b9844a05d406882d3055a04bc05c81d5200e08bc8008ed70d0a140427f862906a2181c75f860b0e6618cc32582910cae39f444e83092ced02e6097822f20021a1401982d30172140427f80db0f6e476479c82551dae589c733862906a2181c75f860b0e6618cc1fa4255817200cc09782d301b61ee441680d108b608bc8008685055a140427f82ff0492181c32582551d923a0c220827706120d0a12ac25504f60a4473d4255888a0d32112c175044a0b4c05c82ad01a2140427f8e331d6e075412a8eb9025e5a543dc882d05661a1422d82ff049208a430390010c963aec73c830904f60d1a159c0d1060a2e6212ac17505a60ab406886d30c49083e27e87d882eb0acc11282d3017205d475e8eb71cf20c3c3d091ef104a3ad42208277068905d634c82b305a602e415684fd06d60adc11e8247056a083c71a8ecb1cf63b343d0881b103a20343dc901d2d2a379c09781751081083e1598699056a0adc11e820f1c863a1c0ea830904ee2df2107c2b30d320ad4220836b05a602e415684fd061e1e848f7882508be09547448e83041e21c212ac2d305661a6415a8441061e02e43d091ef104a117c40d880d056e091c11e82ad0a02140c31d8277203a09543ed94f906fa0474097805306ce0ef44768e3f0fa6553471e42b586d60b4c05c82ad09fa39f476f8ee11d7e09dc15a8f191dae37a410794ad1da11a6616982ad0617034480342b3844a0acc75b830b06a20b4c05c8edf1d7e399c3d08f050ed90d461b58ee086170acc15684fd06160d4476b820f07831f6476843518dde0dea185c2d301720ad63058edf1d7e1e843e382b4857318d430587b2856b18d43d942b3844a0acc2208e351d6a110476581d508820b4c05c82ad01a213f418787a1103a1ee4b4a812f02560ad41b587d91bce3b347628299008605d215ac2ff17250ace11282d301720ad432282b31c8638fc18787a123de209422f8e3485670b4c05c830b05660ef415c830f0f420d448f78ebb104a117c75a42b98a02140c34c42b383aa00cc16980b9055a16742cd83e7056623b4429884f10ae0f6c1ac830f061a47648f787b91c4e0ae4b4a95370bb604ac11d8def053239ca15ac59d044a0ab42cd82b507820ef41ed835911da0c3c186826b00d6389a1e0c30b0a02140c1e0830f0d33)))) (q (q (ReplayFast.packedGroup 6 0x4b5a415c3b32529207e0c385550a95207646f94dd03fd206e91a9530902307341ec4193832659aa3bbc59f0eee134a3e2c3610dd91ece06c93008a474a1c3d941e38f8a1f2c8e588a90a46078a402d26708911f6e43389ee8fab307c61483f118651f4e72783728fa30b1c34a82c503a216923e3d5c105891ee65bf83af17791ede884872f22091ece2b5871b197d199e333873e8f3f0184262814502291e66309803708b91db61c0837f224d045606381148eb31d645828b0116191d663ac8c6d0756321a3acc3a3160231ca3abc73503e91d06307828d23110a0614083210e811d1e37b86ec8e8300acb03473b86ae1dac39c86998e765c42312c2d5024a0c344c18a83068d17969c98b630a92153c5b445af8eae1d6494294328a731bbc47945039eea1292264c45700ee28d47c286c909a512962d588e6893b016c31b831322351186322839a8897498c10b4441863e0c8c8714437a18e0c9c8a142b785fe0ad69f7845a84ab0c049e5845a8477212c42e42319e5a0a0489f420f8ade4b1a044c6152d961a7a019c1f3028e0872004c033047603444e880890b3614dc3bd820f00660ad411d800904661ffc41387fd0de602e40b88231086a111421f8e371dbe3b3c729825507ce387a12ad1c503e60ef41e684312d9a3ada118c20f00660ad411d800904661ffc4138089017205c41188e4313920d34a928e39023a04ac7068dd91a6638a2118c20f00660ad411d800904661ffc413880310aa022405c817104620ef4a9284a51dbe387c4e4834d1d9e04740958de91a66394a118c0b902e2083c11d8033056a002411987ff104e4714a928033056a083c11d8009046620143dc87ff104e022405c81711c4e27241a2849d046210da112c3150f3d002611d803308b6022473982551c560ad410780b902e203441838e6703aa002470882b7044a031c58d8e68856f111415b8b831cb654dc9f591c4844b399c1b882a31cca03c422082251cd50f9e090839d86360d1a004c12100110956019823b04aa0e721ebc44717050e7606889d084ab00cc0448e2b041e02e40b881750c8a396c73381d504aa0ade739831516f90956331817484770adc019c089017205c429a85370a5609541ce8033047a112c17483e71dbe08ec3288c0b05320f5c70f96d31fde0c6ca428b3088972b7c019c089041e09541ce80b902e200cc62b82f90db100ce29a8537059a0ba41f391e11c6e3b5c314823b1da200cc1258651008628a46f48e1f025607d21cec255011202e40b885350a6e0e7422582cd07ce18a411d824b118a1942225c0b902e2083c1ce8c5705f241121cec23d073a0f9c22d4437862a0c6c70940098636002490f834687cf0ba41768eda87af38d47658ebf1c360754174831b17250e7611e8255011202e40b885350a6e14e4295823b0ca24d1c14c81bb073a0f5c75f439d89fa0e7417487351dad0e7639691e9076216bc589430b862a211a12ac58b04aa166c3b54255841e02e40b8822d0a0213fc345823b05f25b1c331866b0dae315c8f082e91bd23b4476984851915083e10782770112095471a8ecb03aa096618a8ba684ab083c13b8ebe841f083c12a82e91cf9095612a84fd0fb2083c12c8e8504aa38b401980891d0e09b474086130562231c46591e30faa1ee42308e7d1d1207541b5800901c22e6473c8e130256091cb548ddf0fa2391a12cc255017205c417c845a84ab083c72d82831cf5089e309869e82eb08b428084ff02e9083e10782270c8a096412a8e6c84b30a0c1438ec8844f083c1369531044d08c60788370844f089c6ee828f1cc9089e14182851bcd089618c8ba2841f08c4439820f1bd2083c1478ebe841f02e40b88231044a09b4044822d03aa083cb4b82271bde379c1488ded2da2375c18d8ba6844f13fc281804329f5083e11d826d051e0a4c82681d505d200cc1b58eb51d92089c0ae96d1041e386c76280b700aa00242298798847708b428084ff0d1618a430342318c8a08c414782931d9108c632282311bda0a446f34231817205c402184ff0a0608b40328027018e19141188e250522386a118c26d017205c42f58043049613fc281822d00ca009c15e88e505f2191411280890a5604841188eef1dae0c6c0ea8a510db6053c279925319d508c6090826d017205c42f5804304960be4322822501120a447658ebf0636075452886db029e13cc7b58cea844b08943228e3f052238d2112c22510e637641478e34844b09b427e82b51c560b9414382851c7e3764b6894ad1c1a38ec05b81210c36089411d41758d164a22044c175011238d20bac0891d7e08c40ea844502ea02e40b8822d1caa0344a7783072002022415a82cd077a0c2c12c843707ce0e74429443784de20fa12cc2591cb608cc4018855088a0f9a185c64b0bca0dea12cc26d29ba112a118c23103aa096421b8175017205c406884c9060e0c2a264c22d20020dec2f2864b0897396c1438e82886f0ba40ba82b50112386c00487b7073b4764a6d8e6484b302240ba82b505d202e40b8822d04b20e721ebc2e908b50e7617480d11c2200243db880d073a39b41e0c27b204d0e7680089d084b3386c137812106265414119423181123afa0bac0891d7e02240ba8ec31c6a02e40b884fd05d2075421b82311caa335470d844b0242293c1534231845a1a441ce8ec90a02) (q (ReplayFast.packedGroup 6 0x2cea49ec9f516ce2cbc57c893d0f0a2d94a7286e109aa13b40f48b6093eb15244fa8b3315fa252465484d5138527d64fa959315f527d63c2818b038610440f284d51756564c4a2954a91df1bbc04d87d311de2d6a4e1cbab2a9523be37788ef1896309c5bb93230756564c62848ef8dde2f740c388ef0fe619746768dc091df070c66e95d327411f4e6bc8d4d18a637445b58beb03861034ad18cec83a7026c2288209089a1ac41ab822d086628d494381d30c5a1f4c9709219112f1b14aa547d38d620d5c31686c10dba1b6490c823d09e626da0e9c6b127fa52840a686c10db9026e04d87d30b664fac0e983510d6217e6ae3940c86a3238cb48876a83a7026c9db81d3003e0ad20e9c5f90d4e1ab4228809b276e270c1048b990fa61bec9f5968f0b6613f49748607112e1b448e183510546160c0e98709211e1d841b9834f18f21cd45c78bf9194623bc58648978bf21a9c356845101364edc4e1821517321f4c37d968f25d2225c36f814d0569225e30386d70cd6198c322845b27de052409f93510e122ee444b899712ea2f2417189f521e64014138803d0c36545a5e4cb951e1a422c7f8848504fa12d4646489797720b5c1688b95112e3c3c13e951c97732f248438997218240241938bb897932f2485b8b951e220c84b77951c97930b3cba590c7177309c4a8e47098e1242a488082cf22551c2638490ed05c64212384c2d705a2425a2fcc45101364edc4e18b990fa61bec2d992e906ae1dac38487530bf2181c46f82b486a318fc325835097571b7431f86e091bf0534b2f863f0db917e62fc845b0d9e237c7c049c38fa6270c5cec70d06ad2e66a3d82b4938711443e986fb27d6026c35689c28df716cc3a886fb0ed1270e4e1845a972b41e483d82d120fd2a0e4fa90c1059e431a4fac2e305ae42fa4a0c681057521c625884ed1202133a258c457150601da0e9c6a70d5a1ac40e993ef1c9a4f242d2801f231627d425847d38136114421a87d3054e1ac49fe830101c6053436e93eb233d1f4e43887d291df0f8c47748718aea564c4d78b93172a01dc3f047d3859a250404d845104124ba422693eb07de262c377835706f6238c3e9804727dd165e62787851899074e16685910b3a165c2d18bff2e024fbc05f887103a52e5604d8451086a4f7c2ba93eb17262e5435889c3054d2e4e0098023030256f24e1c6a711c64fbc09f947b003e2404b2e860692834fac04d845104120854974843513861ac41538b5b17ba1ac447193ef01a225046e08c432812070c3f987e92e41270e228821525d208244a083570dde2e5a4a0c9c32b9a306c2048c52813711444a0809b17260d5c377844d07de082410a8b9796b62f746e08ced111a472ca048c42972b13b437086dd0c7e1b0c303802108ae11641658a83027e0c1417082a6972711444a0809b2b260d5c377844d07de4fac10492e913171edc5b4878517c22d7c4c58dc496ff4a044de498b99da22348e59557188d1ede5ae8dc317be1edc622438d9b222f246768b4881372504228844d07de4fac2ba93df0452082410a92e9086a1ac435382a71316181c4d7809b0dde0e345bf8d8b17be0f8c0e28b5d11e6370a5bfcb690f0a2f841f181c516be23cc6e24b698f0a36321c6cb5b071a363c5e38c310f6f33b492d9408871b1edc1c68be68f6f2f741c7c3e327d90e361f181c511e637020ccc3b32649026e114857508a24f7c3538215041211344a0898b0c0e26bc39486b10332026c33586430ae20e320ccc72912de0dd4121825d030206641cd409b845211449ef85750d620854104844d1282262c4fa86a70c0e26bc39487d9086a0a9c9f592e907160e3c36f8649071a15c47ad809b09410e3e0a6814f05521eda1c6c38d19721da42c4858b071d1ede4718b8b0496010c4be951d2af2054c26a87b7193a327c5fc81e9194527d62768f58935f1c0c4d7498b8d6215d422b802508b2005403b947b0302092c2df8a8316fe3d6c0a182a907260e441c595b106ea1c0c2b8494188a211341f793eb0aea4f7c1148209042a4ba42d9968f0e1a0d5ca0393431912238c125816916d2097414d87e128f6116c5c589410f6e262c51747b78e621cbc89987b705a2458a4c5c9f5131625ac1f1945a928352244a04b8ba7862e047ea82d3222d2e0617482d11f512da62d9870d19120da49ef94072686092c1ab8f1d0b3e15d4114820916d22dfcaf695dd238d2dfe11494e90dae1b4433187e10036008422b949c96d30524a3d82a916c7198c0d64b518d221b54afc86ce9687054ca7786dc96633e647d08fa91dee3db447d8f9e963f0b4c1688fc11ee23f547e68efb1f9623ee39888fa9627167ca5781ac96232c247558dfd05ba3a32584cb091d2a0ba46fc4b0985a60b4470342e185c22c2458882d31f252c46584911305d23e92584c2eb05da0b547cd4b0586264302580cb0f0f0a2c32574c4fd2e352a0e27684cc949f15bca42924d2d024c7251ed40b1349270eae68c3092f300fc0774931ac5a418a161d49f0e7d07e616195a5019607e228ec5b30a390e660ca81bb0a620e6247dc485244123be3a581c70816506c9a948ed8f0a2d22472c6410cf1237e0a686dc9167007400880e691530074438c01101dd215e0e3893126c121563c28bac909f1e145bc484795621e1455a4841826204947b3483f83d6) (ReplayFast.packedGroup 6 0xc6c1a588290f5a021423e848526a244321f6c3511c9a1af416b83ed05c6265c8028f2100aa00bc144889f002e23bc30c861b21fa43cc3b087632e6523bea8b93ff217d227e144802f245a03bc820804b034643cc041861b2a9d1efe3df87c323b2227c11c86bb8bb2176c35d46bd803e21c40019083214a3fcc787868101760c8c25a8055057603fc1e187bf0f86425446e889f0d7a1aec3c286330bb2178c30386f10dd2429a001c2d121263c347f8828f00aa0c6c25a834b105220943d687bd01fe02d4001922d0106068c81c487192ea0b4484f483da21e0b3c89e47d387c631ea3e7d05320c20b3c83346bf88ae1164265807683a7074c2f2c14d08a1161622d8351a7960d442c282d105d642422c2d0a305be420a1a8d3cb27b60bc4ada41d38dae01640d4c2e108b501660e981a908a20854104835700b257049ac85b311dd01661a881a908a2016459491d30db90d462288059086a0d4415381a906ae1bbc104821503a6026c2be8b5b129a564c49e457d8afa16147d682eb1f89161617a82e9226915f68958fc105da45920d4c45100b2238cacf86a700b20b1c00e80c7001e0bec3568929045a060449b81a90dae198c0a986072d8e1afa0d4c6a700b21134163800f1b0224dca01801d03020f343aa82090136005c0cf80cd018e032c1f782150f8e1ab449481d3045a0dd437787630e061bf4aa587d31fd2179443881a9055201d40a786df0d6a2d6c4a6893d0e2e16e40c481ab0fba177c8e588f10eea16142be85190f9e31242378c3e8353179422683ef049a193c3268b5b129a1c5c49e81890712258c41e921b249606a44bc8bad16ee03f45f1497982da4e8c625494d977635cc39d8c26927b0eac6e78be90e76314249bc6a700b21134163801d001e06041e686ad04960dc2494c45708b201dc27683ce90f35a743b543518b6601641a847ef8dbe053c15441d38fde5704494959303a621e2436c78516b91fbe2e2886d0b6624a4ac985e50fde074c02c809b27021b7426a84510b5608242e388a323962d1c57b9361167124a602c88e3125221b43b186a70b66016422682c7079a007473149298d4e0164668486d90da1dac02c86a70f8e1da40e9870310f32d743c28b5e90db0164428c7552d211fbe0e98ae48b6b03044bc44b781820b221e7c52d0995074e0e9809b176e016425b86a70f8e074caa383ce8a5b395434a84cc879f074c11687ef079e2f7c4d989b0879f1fbc02c84b70d4e1f1c35684510412074c116809b0a5a257c5ef8bd916264ad438189af079e1f143f0452d96e615542da8bdf17aa2f844d984d70a591fbe02c84b70d4e1f1c04d845103a608245b985550b6a08b426a84f309da2f645ef8bd517c226cc296c46f0e2e53b45ed85c709f2594225bc45103a6155402c809b06ae1bbc25b84d509da05340a7845b00ee3e0429686d90ca61bf43f787530ed6169c2e388a711422edca3c959317bd1fbe1ab862d045a181c331859799a2092a296c6910f8e0d5c31682c7001e2d4412544b780b208b421a86dd0dc22eac3488e551002474c0a994e91f020a9c4a6844f8df6181a0e9c44f00b2074c47143cf80b257940638021001e005c8c986a70d5a08b495a9271079e1b5c33980af02a50f3e3a2873f0a5614b43b087632e01074e22786a70d5a08b43aa81d309da1b5c03b8ce5096e4ad422687450e7e0f3c3b18fe8896f113c35381d32b3e15542d584d50b8e229432e88a3284e01643e391cb089a0fbc16383cd2812003c00e818106ea1bbc676859683a7567c02c844f0d4e026c25b844d058e003c00e8181058e031c1e694270b560dd43778c2303a6310225bc44f05f612da35fc75506c21bf4b6186ec896f11340c38059089e1a9c2aa83ef058e0f34a04800f003a031c3fa818102a64adc03a81a702da0dd435387c70e0612066e187851b89113e02c822d09022e743f7935906ae163422786dd17561a4472a84b12a95113e1ab843509aa207c1f786bf089e0dac0a684b68fdf120402c93810dba13549e0881e896f3e041534481973a0d5c2d5855501361bbc24086910dba1b6426a86530b8e2294453865d114233b44408c2528f2564c626448180b21204162942718811206377816d26ca135436e80591caa16ac04d81d30f8e08b42288209126d074e0b6818910f201d49e9815280b308b404d8435059a1ac41ab86ef03a60ef43aa9427110657049ac82bf0b1a169c2d988ef0b6a24a42aa84b7126e062449e8c4102da33b4991886d26ca21e44468893075613543f7844d0dba0fbc35a805917f61f2462a405991e205b427c81890e2e1dd444a8585261a0164240972107d22144759493d8d620d5c377873b1b8a1e14208881f09aa2eacb6b8a2b2a9524de1ab86ef126e35dc39d8c2a926f308c1ab86ef0e7634144ee881f0f0a13546ba94e50dc11cee0c38ced111a11348e589c0896f026c25b8bbf0f0a5b5c5de44b78d620d5c4948be10d62549c3c284b72dae2de225bc3570f0a026c5b984b70dba1b845d586cf283a552c22b802512d6067c39d44b788221e1438b85550b6a135427685c700ee228c8e588f119ba59f42bf8585112a1dd435a84b70db253945f24929926e2b84577892915b61e1457694e50dc2135427681e915cd24de04d893d164e2d0449b8af313ea1b84a728785167d27d626a84ed03d2))) (q (ReplayFast.packedGroup 6 0x1e246a748719a9a1e1c6a5483d8f0a36923e0cc85190d1efe3c5878719411cae541826f04e60a9a16bc2d70e560b8c1728fd48e57523c8a242d7a172429c1748f8a85035964b6c427592ea09d416b883c84eb21c485842698ef2026e373872a80075a8400140598bde5d12001c05900021ac418293b706ae08a4377862d0006114410a8209029a237c09f86dd057611340d683ef281a16ccb6b954b0d82262c5cb400380020164358835717fe4edc3aa836b07b5000604d8001000609a402493df049611440a6814900921b7c07782a9002e49f2134c2750f7e026c00080030502227c47786df0f8209a446948ef829a414244fc0030bca1efc13a800100060a0404d845b00b2420c36f9051027e3fcc62f831f2a762e523e0c14920a11efe13a800100b2026c001828108b6423c21a811d0f821efc0a5813d0dbe3fc4a9d8b950f8709ec35ec3130d791efe3e080590002000c22d908f04ea10d408e8f0d0f861efc1898ff1027e413a3dfc2930f7d1f0e00080590136000c140845b04ea2e542f287c28f830164000800301360a0422d908f04ea10d408e82d105c23c443e08b950f861fbe0a690528f8754ec36f47c185260c243dfc79d119d1af63ce902684eb0164000800308b60d44356908f04ea0b8c16786bd08fa4d448868483090e25d40a58f228d7b026c00080030502116c13a82cf05c6016484786bd09e61b7c3df953b15051efe143860f023a408c45b9213204e402409e8f23005e12c235ec00100b2026c001828108b6423c13a8287059e0b8c30783510d5a04749a8910d007a1af436f953b150612c48118f23116e04f4909902720111af60a6906084eb000c2f2805901360004001828108b60b84153802f211e09d430783510d5a047436f86bd09622a0c134c64b04d21bae006801701dd1af623e8489090e4d448a444b180ae18dca0b42e18292114213ac275051a2a0ca9782a79e5a0b5c79042818002026c14084508007016400182b485030a8c155806524fa54820b2d115063640220b0cf6f1df2068c7d6400382c218b404d836b000608a40008059086a1134121870d0dfa1144153820905c21a9c3b0876302ca0aa43f78143011e0a048c684332e924a12140c3db0b4212c441941659226181c326864b04be4864219883307b50586001800101360d5c0b08051273213cc05294252ca6054a0b0c0030452000402c809b05020da4026844d08a208240b287ef02c2567c78e874f086505861ab86ad030200940b086192cb210ca30cc75507b505961ab828108a2082410a80010e7e000c22694030452026c489861902c907d601881f482cb026c93e826b02ca19342b892192b3e10ca30cc25f00321bec3f042818006500c1ab82290002026c28e8451089a1cfc10a82090ae20a04489816504be1f841ba850106c21bac464416580b2026c93e826b0dbe1934276921908661d5495885890b1616449cf83db02ca067a1b1c5f704d50a0622880030452000415487ef02860dd414082bb88b212c2140c4510286082422683570d5a016404d828128620aec3b492b10ea20d9a15dc58d0b22033a140c35f06c64a142194003a3c24f7c125800d001e0054021804d00060a041148059023a0b8435386d302b2054c10494dd0d7a552c30c82bb17151d5e87b8fb705ba44fa384d13b1f660b7487946bd8d8e046a001d3df0496003404d826300050fb67ab834a850310d42289279054d000e00093df0496010c01491e108b61b7c02c811d08a225f40a3800305020b4c17491111e464434804947303e90a0648e8c5e800725f414083ed0d7a000c7d98ef90eae3d8a35ecf2121e61d5c80243ed9f5a43b4001c00305ba44ea140d0f71f6e000c8a541d385a60ba4888400385ba3cb48a190c7227e121c140400183a6000c22882090452200402c809b089a00041b7836906ae25bc36886630d7e06b43f08769233a16441ed843281ff3c8c88a901d218102e677d8fd3203a3e42000c44d0006114410482291002016404d80012ac60124a3d866301de02fc06180b906ae0dd436887e106c21bac90c8432817308a40d6836b2a960f6c3538d31086500060e9800308a2085422d820929d208a44008059013604740a982e10d4e1b4493c86bf0fb203fc1f68b090c325394aa586630cc2092c2b8800d0022067c320800101720b44701461997162c7c59882e922023c8c886904311f6443a07fc29b01fd0fb617092790fb21b4435f86a729d208a440082bb171653941b5954b0cc215c435e866304960034008819f07da186432046bd9cee3a947188b388c333aac16e8dfc87db05c4746864085770aec1f682dd21ea3c8485f90f321da410413e8057297d0fb67da8f6f1f5a3ecc47d8ef8857744ac7969047227a23ec89d400380b2000c15a40ff8c8a5902001c1d300b2026c21a811d08a2085409f814908b651ec400870906a21a9c368801f0d7a0fb400182d705c6265c4ba90051e4212d402a802f0512227c00b800f003a23bca1d8619193643f4331954a800721c40019083214a3fcc787868101760c8c25a8055057603fc1f187c317762bac42d83ab0f211af635e9099216e421c8588f111fea0c3c1478055017612d41a580ff0f8220b235ec83d0d7a0b3c8a18f2d20260154017828901760c8c25a87bf01fd1af64cb90ef1e4640241418055005e) (q (ReplayFast.packedGroup 6 0xfbcb4d898918520e8c99186ef27be0d5c4dc8a18973310d410d8b9d17312bbe5778b6097b7501c22d4b61965e2d72577cb2f16c20fbc212842715de0e8c6b64aef965e2f246ab8d17038a0f840e588f30fd21bbc42f940715dd2d8658a8b6117b6110c223843d22712f6e5978d6d17932cbc0c48bbfaba2362a5b0c75b039a2d842bd86c900ee2ef63ad93e0977306749354b9d888e10f48344b99a0ca10fc8364b9780c204525bcc3f307e2345a5b3c727084e39c23bbc7770ef52d9680992a721dd2d8621291a2886f10dc8094b59813221da34bc58d0d2d2d467f19041063e40f21eec425039a0f725a3c03f2d9203a259fc60d09392cf65ff957685b708b411480a3003e0b6a59dcb3b20d51616180858486070b6c1814b3b888e419a58fcb1f1679132622c84c896631b2403b4b2f8e0621949bc4b1f87422c2a1bbc18106ed2c2699c86c900ee1d6c38d87030d124f7c2c8957714312bf6a50825495f70e842244af990c6116a579cbf7183630c41f984350852309c1d0824f1d8657a486a4aefae52116a573d21925c20afc6984ae1abfa116a09cc07d09b204e256dc5b12e6e584a542c0fb0bcd01ce10193750a5e4dec0508195125e58c40bb8105285a009c1c5810900e528ae0e283e103b912ae21284aa942b0f9422d444b88964d224eec7550b622772509c56f0e06564c99495bd10ca4bfc36b86be83c7571407b81e293f308f4aed89f5a89e0c024e0d61b02ad26c6a57954a932f21dc4c5c00d2e4525d63fb89318f9604d2496c58d0b3e1da244ad61f27a21e523f2c23d2bb60c043efc0c101d2003401f88768fbb5c2c35b80fb13f108ee11d95588f670ef422d81f9055e24c238ec1c5180d16be21385af1c2d1b2e20f82188b1f4eecb8a457f813a0a8228fc4d300ed120626e87b28413061c1ff93a083d34ad42c6858f295e49343e2860681a703640eb40018a3e034c6e0857f188211441028b5904122b345ed81e91b0e000424087030e7e19c4b6b8db119de1374496457f8afe00040698dc1142a284cb7084808aff034c0f08573800613ee10c845083d300046e280d31b8213ec22881e90a3f36840008dc501a628aa0f4d3eb01a637046b48d3717b6262c6d081e90aa231020f4c0d31b822f6c4c58da10006034c6e08bdb000237143c28dc32746472c45181e1159a08642528db10e3a135427381e91b7513ee3c48da0800313ec62089c11b420004ae08d868003147c5ac8001266e370a000c4fb188227046d08d37038e4ba46b4844d07de48f43fa92bb0ba2324c0698dc10aa600041de8bdb19520f8c26a8cef047a1ac49db95870d221b7228fc00109f631040e389c11b424ba46b4844d07de48f43fa92bb256e062c69b851f1b861c4c69f85d1075605a46498385069e0dc411e8cef07c62f6a28fc0d31b8213ec62081c7138236849748d69089a0fbc28f923c800313ec62081c7138236849748d69089a0fbc91e80d31b82000428f8dc2800315cc5ac84fb1882071c4e08da125d235a422683ef247a1fd495d92b7031634dc06987131a7e17441d5816919260e141a7906b06e208f400082188ae713ec62089c11b4215cc0018acc8ae713ec62089c11b4211341f780d31b82285450985731b864de472f8d030d6a1bdc36589968ae713ec62089c11b4234dc07b81c725d235a422683ef247a1fd495d87f30fd2062c0698dc10aa617446498bdb29da140c0ee946328ca36c409680a71e5913ee0698dc10ae6370c9ee84fa8ae715cc9ee8da08ae7034c6e08cf71ad2262c5ed44fb8f163682237c7e5259d034e50a8a1301a65b946e140d388de31044d88da100062b345438db113ea2d640698dbb0917136424540d3950a37144fa8b5908de31044d88da100062b345438db100fa2f6c0698d69030e285450984e92df214bc99584fb0fea4adc66f8c930aea4f7c30386630d8e4d1a27dc1c32e2a34da069c0d309f511be5428dc515b6370c2b3971d1b4225d46b4871713ea2d640c483a314fe2b345ed95a10b722a1c2748db11b76156496d846f0fba1f7c44a87e92dae15fc2b989ef19dd2b6e5428dc515b61e1c6d04adb950e36c44d68acd150a371438885b1041a4afc9578cc31b0e13546dd846f1a6e5c2c35b80fb275d27d6989946d188227d46d04a85942628543b749dd839a170c99d498b8b8a262c6e18adb1b0e0fc454289dc95b737044ee89f52e063102542cd371b821e2c6e185ab142a284c99b8b590746155429196992dae36c46dd8cef09ae5ca493b85c694571e246e049f5936237044e089dd8f1237124e0c9b11b8227043c58dc2938327045ac8a151426494228fca1514264de4b4c85230d6a36ec6d88d3701fa135c28f49c19362370450a8a130f16370c2918db1136237043c58dc3030e4de4b4c86b51b7634dc07e84d70a3e59e24d8c9c11362370c2b381e1086a2a124e0c9b11b865c5c5ed8acd038627046e2840312ea35a40c595a1150e13a46d88dbb27d21adc69b49c19362370c50a8a13233126c650a8a130f0e1dbc6e2499799fa36ea4c5c78b1b8125e665e845a92eb1e1c9fc8dc292c7081c65392e2929b3394789439187220e4c9cf493d8d6203ba49bd3ef05fe315a489c6b10dd523ee363965c91df49341ab48dfa49a340244fc89f20220c7c862489f86120c347fc47bf8f7e5122438c8710f16) (ReplayFast.packedGroup 6 0x9c394826092c71c2c7c44943abc608f4ad793fc924310042018c1c91ff1a243c481e91b8d22ce27686b1280e1b745d588b283b705b40ed48df8ada2a02459c6c32a951a260398dcb03d322cc21a868903d1205606c8fae8d1315bca4287032dae4ca49c588de83d322cca2388ff0d1207a4039843528aa24849c596d7014620543c48d6a902b0f9435991cb10ba20543c48c94924307a447f88b30d124e2c753856f0f122bca47fc66911651a2603981e9116619a42b7931b28aa1a2246fd5a10b6213a436b92c300ee0b6c46f4689886a4e2cb6b80a32636311c1f28d6f11fe3262334c7550e064cd499486890cd221941ab85910d4e1b5cabb86bf256923fe3599247102922ce0f484352e76086c21a96d72716028c1f28b3a8cdf1c0cb6b835927be25ba19dc16d0cdd07a6039833b03d1229e4a18d5907e63462433c0d90edb03b47d6433b8ade5214433811d262610d4b6b933526524c6c9c588ff2cce028c38c867107ca0364215826506761db420083fd07ee342a3b6c0ed1f610cee08e84350856599c2d6833b1242250c45390c91f621db4459836692870fe41f88d2292470ff41fb8d54924335646b281c509ba5552453c5ad100a5d0c0e284dd1b050cee6508d791b2a0fc41d0833a85e70bcc7bd4867914e10d49c596d701460f949898867119523fe99487030eaa073443283572aee1b5c35f96e091971e2456748a7886a4e2cb6b80a307ca15bc98d93292aba219c53e8aab153e1be49eb486784062cea3f1c34106723192180c301079a12ea37cc6f906720cfc65a46f9951e0cc454f45179af232841278d4c83d307a428b95a109d201dc2b385b112725b5228bc1e914fe5b7c9fc8517150e5b5c9c586f91aa6358c3f18c6e8a2f2a94ba88aae8677071440242098ce2145a0fec16d19ea2e7c0eb88cb0fd507a603981e904121e240fe8b5a84132d7c0fec1fd0f12082438f8703249e33346c68c990fc636da104cd8d2ea235ba0fec20903fa1c7c381924f199a36246d987e3192907f621a87032dae493c8ca80a303fa355463883f703960eb419d886683fb07f4ba883fd256e229c63d42099b2a07141f0975111e635e4377871f041107a603981e911fe1e245ad48ff80e607a421a87032dae0e1c92780a30f120f946b58c9503fa0ff495b88a790c220520f4c1cd0eaa0e1cabb8b5f0b5a153c6e488a70b8e135438183570d4e4f7c3448a25256a07a4666972e914f229c465d2b703fa35ba40ed73111950826666924f04111f5600b826a852f0a5c1cd46f982da07f494b80d28cdf5a6c21c81db838616b40ed87eb256e153c47f843d246515e63aa86f8834f069c0969720897708f4337838d99a60dc214bc545246a5b72069ca1501a6116a104cd9516d636e43f18ca083fb153c0fe40898cea5862039c209086a02240ca87272b5201cc2b4958312c615d454582111e7e07fe3a7877b0b624f3436992d080e702243938b2f00e61d3c90c8e170d6a0a5c6e384bb246e36f2039cb2f15a202243a78209032a1c9cad48423165e01cc90c877d0d6a0fbc6c581c5052e28d491b86c10d8a552ca03845b1a760abc198857901fa36f2039c1950e4e56a42138b67040607fc40e810d00ee01ca044c089071a0cac50a438d811208245458211165e0cac22d838d0faa03640768fae8fab2484491876e86571d3c65e4089965e10d4044832b0bce10a43a784c9143a4f822f3c1f90e9e1324afe86b127be163459e928515cd0cae5978d6d086a2cbc104808908b60f941958c4503861f542d686b324861fcc8e581690fd221744f7881515a2325c2f39612902b0cec57d45e78a62150cb86432b965e35b422d83e506562cbc04485ad052e070c359818b24860fec3f981e502d21fa426a89ef03f256f49ef8ad1146a4a149f195e6852f2cbc62241f98dfa5672044c209165e07e4166832b13722bbc358940727be1bbc37e85e71662502c04483e11b15022659789430a9216b469d8d8b038a495c0b78ad1143a35b45108c97250a0e84127933d21c65d0c40290e110c219f4096881501120a5a598c6b11661179e35885e7166308f49db93fd2b0e030407485f3001a09ac2bf4aef84062cec2228a8d888641924dcc4252c8626265de8945966249d2410c8b10d390cae5978dc683f32cbc2d6845b07ca371c9c4894303f20e344a281c51a760abc94f8a2b2aaa20143f384d51042212c1e28ad109b613746da8dbd1ada11c4364837f09a203cc1954945965e362a0fcc45b04122cbc6c58d3b0662116c15793890322080c0fc905e92872de46ab83f91a411fc67d88fbb064a3e3a2f3c5e706720d0463345e7953a0cd453d438d871a0ce419f8cb2871b2a741988a8c84132cbc1048943128a26e439389890e9e16c42ba92d3279904e62f38cc1027108264dc8b2f15de1fc490e83ef0412529c622420993122cbc28283e1252630cc377820924b60e323f8ccd9137108263f882091a4126e65b08989173a2f245978cc90faa2e64a5389b897932e744c48b2f179230a468b82090fe6197494986ef19d92f261d1971f26452e765978b9d1ada2efe0c483a3177d2e764ee898897332cbc1f08d5707462866ba39322937330a46798c3293132cbc5ae8aef165e2624393928b07de5a6c622498995de2cbc4c487d52d3630a41d18bc893132bbc59784c91732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6a09bc13b03c210d443784d50586116c50a833f026e0cac2748d66865701cc1d283ca85870cac25c41ff8fe607549a541fd83fe07f42b487550b6216f444196f90ed6116c07684e90da62b4c03b921924ea1dbc29b894d04524fba0ffc88308b6285407682c283fb10d409d81e1042e1d542d892d70baa1dac29888832bde07f437c87408277034c09d85b1086a13d44d696f90a6207fc1de84b90e9e28d490c96130d8a1b042ba89810e2b552c3f0876483ff04ec27a96f90a6226b425c8a3524321b143608c2f25662604aa5413b89721ecc3a785b10b7a04ec98997490ad25be438a8727032a15d4ad481fe8e2b04ec98984352c261c942b4874f0b6216f4ba496f908521dfc36086d305b71b543b295fd2a962c6416d413b8f8a04ec0e283e12dfe000421a871482771f1409d96ff00022914ba88aa48f8b04ecb7f80010e9e01cc5208a670762385c50c8aa08e3b0cfc3ed413badfe000421a87c507c2071409d8715ac4201dc3a785b1162a582c43786c50d821b4c3b286ef11e624acaa5413b838a0f84b108a872dfe00042d685b100e657f422d833f01b21c743f687cb02761c543ed413b87e20fcc6868d1102762c9a3e2c4350f8a588403b8727162a21bc4bd857503fd1f162d880732bfa116c19f80d90eda0e9459a47b38f8a220c3d947c58f8a4c4c25c88832c42132450a81170ede08ac116974b12e51f1644181fd0e83285421a8387042e419a0fec88308b616c421a81fd13ba085cb2391e70a5616f4b10894d10c507f63a08883142a07f45af47b388b61be4198833f14ca24443a3c42513111d06b7f8000897312e4039471b99760f6238ac3a507622ce20afc2ed02bd1c1e31d93ce8e031afca1d46a9840626c2344c755167909a6323826887bb1d6c1ee4683805e1d02332c75d0f8918e638c87468b7304f44f545b7828634ca2c9c0311a1d161e0259254895b139c25644c78b26131a2bdc78b00e5013e396804e89831b1436086c900ee181a225d3790d821b14b4c8077249910ae38096f287fb031c58d43a38b7e13020bfc27d297503162d080c4827312d41938fe681a71e1c039c42b07fa01cc027959f150e15ec22592310e1a3d54ac8940702d205fc9cc845b01a64bec19f87e910be35b409c844907462d722c0c18b257a1aca225c3fd249213d40278ad085ff0c1c17f86a9059504ee03e84d9027504e61f88a811b2d01ce03980010b0204e491883fd009e10d46e5870d2b223d540bf85b125f6112c9cc45818272013c58a8dca827310d41fe9231265a48c41fe89ad009e04e4568457b9266285209cc3fd2c222a1c0278d3b009e36f419c804f0d6e03ec5ae81391b69155e35b8a848a9f0ce4438451b8e4e56a428d451f8eb610942bd8988885b1ad436e423b838a08ecb9443fd885a0ff43c4804f1b95146e39392190e9e5164607835d2509142eacf8000885b01ccba9800087fb013c6e3410588ae116428f404f80e604140274185835a32f2027c04f0856158498d842d030a16aca588455247605a421a96d727160ff405183e524861e242a7442d830a48e44d9878913190616918850b086a086c8df959f07fa0614aef842d20d9142ea588455130a47fa215c07300010ff638d8b092c250fee07b8d1487970fecba642d980ee13b435f417d8e0e05f20c2c185163d05f67fb817c83af4934927404f80e6013c082d2a30001013e027807303ae04143c482d92462000216cccff086a087c16c83cb2d1e277c8ff43cb8e0633fc6c78a271ad206742ba8d450e7e197cb6b87e10f650b6621a821f19fe1dc41be83fd00020b641f0842b20dd0b662d985610e0627c46804105820a075a161c33f1029075e03981d7000248c416192392962115428542c3a47237220bec70702f9075e03983c9000105f60be851b05864772027ca7f009e01cc00081d70f1248c4a588455127e47fa0ebc073009e0f2c0eb87892dae46520ebc789000248eca5881690e0216cc3b884352d1e248c8df81850856501c961845b19624784162844910be1fa40eb80d105b10f2e02781058f1204121e4c5b707950416039800119fe0f2a027ca7f00e60f245168dc9000213f42b08701247652c402783cb020a142e91d81690ac216ac98d850b25361fac95b854f16be1554684454f8e0216cc2b089e31a01142e38085b30ac227dc68043cb8eaa0734abb85c30b66073427e923b2962013c38085610af24dfc9cc86872c7a4ad43328606879301cc91c800083d334e46b5824f1929072e2668076830b0e8c1d68c70820b1604101820f0b8610d421588a72bd2041482e89e313aa093c4d14073830a23fc0f48073086a072c43e886f09d2045c1e4842f0d122b444908c451a76350c19c9014879323fc21a818503d2072c43e886f0ad24b5c4418a1508b62ca494f8a8a839707a45ae818503d20cec622418591fe072c344931303d22d740f48bbf03d2362c50d8a1f0309072e47f9313039623fc0f4888308b64a7c5ae88ff110628540b681d70fd62244b8f8cec839726b447f41858b0e0fdc3a581c507c2072c3f3884b07961a0c47983c90dca1fac44888f10b5a153c28586170b721bc42ab88d90e2a1bcc3ba96c10c720614b7b4a8b9f5e111c7e04a8187fa0fdc6ab49ef8d62571c65e49b181424d9a1c6c4e7095a26c215ec38d06e5098615f82bd0c0e) (ReplayFast.packedGroup 6 0x304c214906c8677002c084833b0a150426084807302321e2c621410980e604643c5878702122c546e4410980e61e2c08c83591a72034c22d80730f16046418e835b02120fcc6aa435b801601cc1d881192e52217443092e5256e35ac3a7800b00e6156c1d8871303124d5c6848385000205a41a785b328b21c343b3851d25861154233801305010d660699389063b223c03940d38af6002c069833b0639034e069857506b2046403989850f0e314c130d3df0e9e09821acc57b01a60e1c58a800b023201cc3c394071b2a1bbc38683e1038a23cc0004339aa62054a130c4c12c15034e039878b0016098406981c507c2046419c8d790d624beca03853900010ce600582612ea20c76499800085b708f41524261801601cc1d881190f161e1c130874f1e3a000419d94070dde4c8c6aa82db184d098603987870f16002c1d881191b2a35e4a03940f0dde16cc0c6d3230001002e2bd80730f0e002a051cf2d227a121489d404f85361b6a005c261009e0f8418e818d0232028c005842307162ac2005c261009e0f84005811906b6013c13083e500160cae2f3845a8147098402783e1031a0464051874f084615d44f8832b2c15028e130804f07ca0f840058119086a028c26485e727be10a44f8872084c301cc08c804f031a0f846ca95ab07ca341c18e8ad7146628c419c81c3001658041308ca1014256cc1268943023201cc6bc8cdb074a062c8ea86b284c33534ad58755146628c421a83af066a1ac41c4819506b215d44b188b317fe3734ab980fd04c255e480843899af2336cb1d4339809e0f941f0800b0232314c19c8c30809f013c1c484b8871706340ca87272b52002c264851b071657c4128c74f2c161b0436285752a9613043f0825087174dbc9b643898e4e1d3c0c681952c1615d4ad4832ba7be13020fec9430d622ffc960404f863a0e2c0fe804e84a30914336863083fb06340fe800b04a2028408c95ff065604646b5432b823201cc38983a503161acc19587f525760e2412695b307e1094608c95ff038601cc21a961707f209441e543f9ac2e57fc68a8c71066a4e6c07980fd11d635c2128c1190656179c65841fd823257fc9188073154e2b3438983a50d660cac2c0854d0b5a1fcc12881fd069e197425d845a87e3116c1988d38809f0e2c18e818d023201cc0278ad71af2336cb0483a503161acc19587f525760e2412688710a2e0cc405095b31a0d0e2e005811918a601cc0058119184e0e9421a8c1b07f20e2c1e5c42922b90e2e60d912b06620ce62f38c0c863b0ce418e83e109f10d6e4f989f1086a10a4a454339863a0f940058119067235342f38caa8673002c18e8119086a047410e833915190c760058119086a047410e8b3a801701cc3c3800a821b01dc08682ba827708f43588307276e030409d425b82ee0d6c947413b847a04ec1c5825b072e0dc20f4cf2d023e404a005c57b0015066e34080570c760c840a8c2572c961ae2084c3f107f2347a005c18d0972002c1018cd704060424101811900e6585ca0581e920b1002e25c800b031a066c58a815085871ccc89f423ba8ea3f3a0a8c11903fa0f94039831d02a22a6c5538ab105860e940e2823b0aee20120a8c151023201cc1d28d6a82a348c40a883e50232345468f8d4507e207142d6871c82a30f9427c81c507e6054218ec11903b5066e25c842517721d6c0e6819b086a0464255800b03fa0b3403983cb089203642848fad1f623e3c1d28d150fe20c7472a8f948a1316e405e91df0541112655383a508910f2e2128bb907951126161912c879704640399617059a07f4896886705872a6c1fc8aa683fb0cc419f8a9a83b703645674151847615dc38e4109a6f605dc354852b01424dacb188191125e170c51a8953004e5aac08485910b4605440ab8f07047a0aac36a877a801715ec005413b847a0b0cad9400b80162c5425c400b831a2bbc1e5818d023235ac22d8119166248c4a038d390232002c1f08d88801704640ed83f900e60e94224885d10be218497287e90cba22845678073074a0fe4389813b0dde07f408c84f914564a6c0f48a17192a0004290816b001513e608c8d88801716b438993a50a121cdc306800a88ff552c1ab43cb839a147c25c42db9af2277c3a342c38afe517a128c7e31536076e19c833514f104ee128813a831b0464039878b16b504ee0c68388823301cc3c396ff0276000419d81db0b620464b5782c3142a116c2d88119086a04ecb5781e1265e14c416d8575079612e216dc073086a04ec2d881192d5e078456d82db16961e4c1988b32879716c43a78a3524321b1436089390e290b6e56d8b40858716c427a95fd197a1ac4a038949128e1d4c4e141db80e61e1c2d881192d5e220c50a81db24c64acc37782c30972336451a89350edd0b0e0ed96ff00e604ec2d881192d5e00042d6854d09f216ec38983a50d66062c3f987f50cba22843d185090e6e11fc5aa41dbadfe04ec0ed8000823301cc3c3811883fb16b4000413789d221ba08cc1fd027607842d885bd026e0b6c3a7974902321c9cb05813b03c210d4437874f0b620b0a08cc13b03c210d4b7f8acd150e5884b09870f159601cc2a684f90b762a9456186b30316046216dcad3026f07f409b84b90276078421a886f0b6216f43a797492c161c9c3a785b1086a0b0eaf786c50d82)) (q (ReplayFast.packedGroup 6 0x4ac7c88fc11ef609e4223968d0e421f023bdc44714e90f5e0958f911f8209e41eb43898e421dec1e595e70711224678d8f3b111f09dc2238c8090ff3bec097800684b301cc14d862300f208a436e86750cc6096427485b100ee50d212cc4f714b612cc25c8f4b04b23c6a25cc12b1fa63f4425c8f9090cf1fbc77d81211e050c162238bcc83530c140d44863ae1e3bea3f7c12502563d9203cc0790db11d1692692b50e8a14bc328407980f21fbc0a586dc8fdf01e4039829f168e126436e47db815a02c42b78ce28eef3c8c16a8f4880f301e4039949b0dba05340a0816508a22cec5d1407980e60124b0a87db01da03a416680bd02ca294436c885d16fa19d45d287ef100a0d140928079105240cc7fd880d0eed2186149827921bd217642e8f1b10bf09dc79d485d84f2208614790d29037139c03b866a900b3c8c7a58f1b06120d144148825101a47bcb5a47f19e963cec78d830b1e6d1fbe223916722ca434c880867d062a18ecb5b88cd0d411f6e03980490fb603a400b87e304da54a23f6c1251e111f8e3f18f47051e458a3f1c29305223cea3edc0730092585407480bd02ca2df4039829b0db11f467918f4913063c0a3b2cbed14e2319463094e718c516ee79d902522ca1894880416582ca0c3c1869032851344447a3917b0c4a40ba0c7c18f103501ce039876513c21a8c4f085bb00e71d9484c80731e5a0a2489547c585ce45ea3d3c27721511d963d3825513c203043b286dc8f671ecc788829321651ece14382851e8d1e9e03987a71e220a3c85447a780e60a141418f3a8e8321fc142826f1e351a8e0a4906680e71b744f080730d463cb401f825501821d023d1c1f32c451a8e35186dc8f2f27842ddc03f0b751e4e4e490d88eff45ac3bec5b720e51dde18a94f88d4701cc12a89e101821a8c7a58765807e1d060a580e88d4701cc4f086a3029a052c78446a380e609544f080c10e820b340748029007e012c7888f49131e19f430a86a28e83116c908803f0e4b3c441738f488e3b0c5418d8ffa8e3718d431d90de8e2b161c2908f431e06088418d87ff104e0d142238f3a8e2719f4351451b890e146a37cc47d090e5a9c89d40738db2278403986dc8d6745e485a8131005e021423e84852d7a45ca354c131024a40b22e1c13f20b510fe2c383110b8501ce039843f0b8618f2318c63b1f8e542a2e1c6a908b60b9c38944b98cfa12e221fc0570b0e095416683112132450c017898f0ffa484ca7e94f920260c9489c858120cd0c46166843f062218c481990b70626170c01791f7131d18c680e880b24261ffc4128961073a3fd221fd17f216a407401788e1131d0c461668311215e42dc309867d203a20844054311859a0954017898f0ffa1ffc9098827203a0c448b6858120e90c4621f83110689168e12a80c10b4642bc85b8ff5215200c437c45a388b618c42d142bf857e41fa039c0730d661c4e3f780ec8df30154092831b088e0d2c41487ad0106068c916903a8d6701cc31e845b05ce1aa60768693829a41ca31ecb2920cd18c6017845b024a0b9c8b2917f22e6111c18d861b069620a48ec82388b47404c1739030857f431c17390e080e70b3403985a3057e431c83f90e121c63fec4b085e7a3ee0e722e1c125068d0cee8159013206640a411091f713910afe15f9099216e3fd418d8b7c857f0b3432282670b0e0afc19d800d0b77513c12a45a3859a0954b6890c720fe438487189610ffe209c4e490d920b616060a080c1135101ce03a82a10cc60b342c38255018201cc21ec421213242bc85b90a91fea0494018839d00aa20a43d68083034640ec8298047029a03a2210c2cd057e108419dc11d029a3fac19d906688430b341108807119a186c12a8421087a19ec34e9141024a0cea21ec357018208b407480152a9510868198c1120610afe017917322be44ec8158615088e0afa19dc2210ffe209c30d802f073a4a842239166857f049495040f1a256450c89c8773065210f469740738cda19cc33182cd04aa03040a0806b0f2e50bc088854109d201cc15f93e501d2011c1b8833b01e245ac8b68c11215901ce11694a1084201cc2268607140e259a2bfc8e30eaa1f422bdc7a708b915de01d845c8ab70a74b68444980c2112229cc1290626530c1a391fd29811486032829d0a2d147e78e87d8889f18a4114844e875f2f7c1d78bcc8a3700c43069021282a53fa28bc03f02965532285c031297a164a27cc3090c6e196444e96b689770504a2644b9a03a592c383439d824a0e7206ec0b701b912ae01b812f2752038206ec12301b911260a280ac8847010c030944b053e02b206ec4830c1a03721fcc62726a10fce5d38bd901fa2dd21f8ca4d15ba01f45c243e594b62e1c03f8bd480bf18f402f825687c3484c90543cb8d921dda19dc33b07630ec41f9840117950ec65d083f717610e2e2d895c887131a4cb514387952a02045384385870a349c07b80fd15750e165348c3901f6305a1adc0a709ed0d6607b80f917510c5e3458817062e0b2a19dcba3178210245e9431d8c1256ea179d07305e6414a08cc00b01b22ae2084c75f0e35034e006823f16b101ce39183651159002e2bd800b0212061c06980730762046419d831d0e9e1c9c22d877d07de4e848e5885d2e5234e219dc33b0232002c0d084350212078410d80730762) (q (ReplayFast.packedGroup 6 0x13d42748077135218b40d686330c96431c50c8923143528660d494ef1431286e024949b01da03a487782cd017a19fc8fd901292bf01cc1f985b10ed61d44284880112be32b250ccbd9174e296c07d9012924744ac13f8295218e248c7964a178436419a1f9d59307e519de33b84e700ee4ad250ad013218e5d2c02d95ba93ef51fcadd427384e63cb20f4c1e91f5d277689f827f225521ce89590c70a9f0dfc89243f38a9e0d0403995490d92000c9ee811707e6404a346c78517b9153e284807308a61b0436486c513ba0d5a211c12720250d062a784230dc213d4543887300e616c43b5874f09d20d04a3680b10eaa1a344d486cf0c96113422887e32d1a2df4526898d10cd21ce2a784230dc213a427a85b10ed61d3c03989f710e606a40248a0793f203b2439c5b110e527de12a89e129e60304a0882a48a9f0d5c381854e93e354345c149eb93c2278e0a582a493bf25b43c4895a8a9f0d5c28480730a9e1b0436486c513bb01dcaa5454f88a6000caa2897b0a9e0cdc456454f88a6153c00181a90d1e09524e4c2890e6a16ea438c02101d1153e22980032a8a108c039854f127e21c432586470c9221cc2c4858b089a11441549605035e4e044e1c417043121ce3b59359047a5a420d7c1b5035e1512438c073127e1a4421186e10d9e13144338873174e2444812902f0e6a2f7a284c229045a0952211c50900e6108cac98003100218fc1ab8679150e261443886c1146a262419a89592a9526265c78b830f162e32438c8ad066a543a211c509000619cc438874f0ed616c42114985975e2e8c3c58bac90e319cc2848003100201cc31f898504aa06a4114829b10e216c404b876b131227340d64871aa1e21c44c48b3a930b01cc36a8509130a0a7c49f89b182a608f472a498580e61424339800313c226a48e98755197a114e229950e8d1f08f4076450980e618fc1ab86d50a121a3c36095c119c226a4114954a8d1f2004039863f06ae1a3c3818679150e5514456833712f72ebc42ac855176122b65c7869baa3e2e42347c509100201cc31f8673115a08b434789070d365512456c0730daa09540d4829b053e0124a2889848d1f1b542a7829f127e21fa2a7c9e113520304074800d007e113420a88768a1301cc36a83410ce61424360874f0d9233843b585b1115a153c12a81a9053e0124a2887ec8a9f200411692e112561fb414f941313c114261a080730c7e2ffc4bd854f0b7a5be42d8852b0a5e1dac347859f0eaa1b3c57e8817099a0a6c0d4823d0a11153e2a7950e935309543488afc859724fc1658b431347005c00780ae8d975454365498fa7ca488c10c498d809224fc07480bd1241262649f813f124121fe475887e930b24843f68a509303095434895c115f925ee52f8a610f0e295a4b9c2a9089a2c5c2284287850e09bc13d90b2850f41fc14390de92c721c46964953859a0b124a6d07120b652e47f549498d2254ecb4b93eb0595251e8b8902b2972436a4a1cfcb024240aa49fc2f723a524e639a8da4926b344c46b49338d9201dc36286c10b82130497092ad0a0252d2495c117267e53ba491c64b10e5248647f900906123fea488c12106263e4247fc30d160923ae098812b1f99215e31f86230cf1205ea778691102e5cd23f6c6a91e8a04a478147818546192cb01474d8fda3faa1d7c0432ae101ceac9807286b34dc410c4079864e2dc41ac8a5080e70ebc03c8073225611445c38bdf07660ea45728bb704264ba42f4d54717b9114e1e58bde875f01cc03c912b075e2e1a039c0730db2188c36e80792282450c33e822904da198c33a829f053647cc79690c72276088c31d84530c2623ac228844d07de23fc0d482ad17be257c2f48bdd0d3716c4a1a45e98f0a2f8434d8781291a4f744618bb717862dd42f4874d10ad23fe0a680b491d701e403986d90536431c14f8f2d2256198c13686230dba450c114842309ea13a403b80b503522f7c5e683a50f0e2edc5f081851a2502d6024949b01da03a487782cd016a3c62211cbdf179a0f2e3c58bdc83371b6431182290e421dc436e91430cf226dc27b86430c8a0e241e590c721de108c796827d033523465038a3314061e1c51741518c76054242ec83903e6059203cc0790db11e8e06387a28f7700ac04240e19fa60c547c840a9818e588a031c063015206bc228407980e60384a749527053e010c31182290dba01e4182814f08a10c1624c8449020a02b4058845100ce018c0da821309ee5a94269859919c64ad4472407980e601e4070829f0dba010ca748623060a053c27a959300e60a7c36e84990c4626dc90c8b3b2a1d0c1624c84492a4e02b403380632b260c121a0ca5b179a0d045c34305893202c433c83050ad2239462e8e030ba606c4004430589ee134c12cc58d0b3e1daa070c25900060382158c0091c05038603982590dba13cc8f9811d00f20c147e0857d1e76459c8b2915f0056038430987bb119a0ac238ec71d21c60c4c8194707959e2b4425cc78515a50f5e25c8f491e96218c7a18f1b0cfa184c38388d1056109661eb825900f211342288a5b10ce5b4442e48b394f629f43c28a7890bb219cb4684b3097221747a58f1b062a317a448d0e521b6141c81f43d784b201e445988672da20f5c44848b3957229dc19a8a96915b297c52b878b14b9229e43396d100ee) (ReplayFast.packedGroup 6 0x2712192d563059a0bdc40240b5833602d2188c00305971efc1ab81b58dfa13020cdc03b036905460018c80816b3cb40bf803b016a1b5489e81511f5e04b453b41518daa44f479680492ac60bdca2890132e96049c53840b5a256015c8a0914302a244e40be8451016a3ebc2848a77192a325c4cc811f0f0a404c64c968d2622066a13fc9e1087e1b72118d1410c2a450c36e814101de404c166848d29f9054633e8773064a05420bfc03b02fe06d6001817c82ff00ec0bf81b51e9209fc22689e104aa0304076944f0462011c97e837084ff278412a80c100e6002c53a813101d203b48bc86d5046106d601d817f02fa06d4226402980523c44392861523121ffc41383450626406c78141b5807605f412a89e10006513c01481b501da08c436a86912942106420b88b32b721aa2118c6dd13c2012c18841b59e221c9430a9189100e2334352417f84aa27842848f2d225605f4226845106ae450484c8615005e015c06080730016187c0bf944f023a04fc0a682bb17561b7433c869125fa11f433594a1224a021437183bd0f521bcc1a9417f805e00440239047034608e43fe880302fe211489283b50dd20f34b0e417d950a01ca06fc14920e5019e118827b04f23d1a01dc03b00ce05f406f86e1029e416a06fc17d0076019c0da94e9059a010c863811d00e6002c1388f9104fe564c7c890e1175606a4a7482cd0c462614b58867907fa436c23e8ffb006e1e6405b80de84ff04740a286d524aa3fec38e90db016e0d2401b94c684e3052482d41b593c241fc0a4948282fb019c0b3d0c710423c6a033c85f007601cc005827100ce09ec13b916321524594a74817d0006059a0bec2cd023a0bdc09e910112424094a96898282cf26140a7906a80cf09c408e850922824264895827f227e188ca7482cd00ce1144b5081430292053c15d901303523ebc5d586dd016e1a4430381670ce24ad492686650595059eb588679227611f401b879901bf479406f40678d4626140a7906680771e9c0da84971e36010c73f8e7d218e438428490d30522437c31194e9059a00ec3968671016202b43ed817d00361ce495a94ad21ca19ec308869d118e237491386f50dca22441b490d080770d5c3d381b5092e3c6c86990c70522437c01d804300c60dbc81f836b29d20b3486390e10a1201cc5ff870d02ce0004a56816f21b6184c03381a91f220ff47fd86a5016e048440e4067859a010c17b88712182465c46191ef130640347fd403b807658cc81f403ba9d20b3431190e100ce0bdc1f990c1175619fcb58867921b611f401d40678c46010c73f8e7d130a126405880ad136e416c03381ae892f06d441090c6836b1e9c2bb81b510be125c13d82770086114475f8ec122c619c405887db02fa06c439c8001295a15ee82491690a0e457a24bcea91d56217c0218451225609fc89f867101621f6c0be81b10e720004a5695a6836b15dc3d3885f0af6236c13d827722c606a402180630c4653a4166952700e6002c22684511f82459475f83fd204a0c4c09088390692086441481b523c6239423e84970f32457a46dcfaf13ba1a7e8a0862329d22bfc1668bab2d6219e489d847d0c2648943cc457b8aee217c3d388db04f609dc8b1804300c6558c31182cd05ee549c226845122ca3afc88083090cfe20e410c81b50362190447290492d6211f48af803b8c2600ec2bd869e91b727748a0956305ee43bc33f82cd0c46010c228912b15f62eacb588679227611f4309869f1186231c8f791e311b61174809803b2bb206c48234577ab261e9c42f8577130a2c1413d827722c6010c31194e90932549c05880ad136e019c75f81af20d52c1642f898513ba2bfe7548eab0086188c24c80b1015a26dc0338afd835e419a4c2c1a90a1201cc0058bab0dba1a444fe847e8aef1e9c42f857715fa09ec13b916307e7558c17b83f313092bf62bb885f22562bee021827f227e29fc074457790be2eac36e86e12d62215cab1847d059a0bdc57d8277220245948af867f0c2641ac34f821f0362231c82491e30aed2bee370956305ee0b3423e9141227643bc309867f0d3e231c8f1845d007658cc8234af380e6002c796913d1f5e04b455c485f95e609e442f4af39e5a09f489547a78f4e431c83f828321a51e9e13887a7213109c6138826f225509ce3a0827321311eee02b87ba87e7010c36a849908920fca577c27d22c92b9e7c88fc104fa3bea56dc7851a792a2e860910104fa3c8a4c4c22906ae2a2c22589889597114c561c00b107b369c41e8da295771b1c4774a8d957e2b043c28abc930b0d5c1148a8d08962614550c00b1a492a361ab870312c52a2eac987be93132624542c00b19012a0690c8801136d29fe24c96c894fb3fbc75f4a6780d60452518ca77191601f45834a2f8e6a5cb21c3caff070e28fa516ca2d22e212247a14a2d890612147a34a2ba4e2293c0584a2790022d8a4eacc5b18d21e2463247c193aa273c3c489c68f7f1efc3e04a1fa3ae56e42f5824a84cb099413185eb001a092a50dcfd31f220c847cd4a19a16e3fd419490ac92bf134c27b492384c6099400b956e8c67183c14694290d05110670e84e72d590fce1f990e321820c8c7fd43f387e61104190903287e74454193900886831d444008cac80e70fcc2d8876b0eaa0d5c1a091410a1201cc4af913f0dc2)))) (q (q (ReplayFast.packedGroup 6 0x26c436e40e3818600a4071822704fd0ed60058abd14862b340b69364844f278413683b5249e18b436c81a90d2201cc0058509044e27f495a4227a4e2089a1dac6d903521b843cf83b4887f3f3c7e88f6528ea182424e43b593c201cc00594cd05122ae44a18325024240bc49c9024864b3f3c7b29475167d0a268958939227d09fe071843e844f06a436c86910dc201cc005850909ee27f455d40e3818600a44f0823d0052030c4f0829f0cea01cc136845b01c61b5408c84f71f5e3f4477d8fd3096603840bec67d0c61038e4f0829f00e6002c579887f1571030e039800b005209b41da811d0112030c16680e305ee47cc0be86e10976052c01d80b505120c94a5c8f0282fb00a41da80890186038c8f982f7059a0474039800b04da0a7c0be86d504fe04fc833834d1052209c40691e31162089c8398057091a0c241a9448da21a164c8874353a9ea095a113cf491e463d0c33f822684ff0ed406180e305ee00a40be86d5053e02248f982cd023a01cc005826d00760d5c1b582310b760d344148825101a47bc3e8805704ae094c2ec85e106fe485c8ad4231a2823cb480990ef227a44ecb8288690b2505f6039800b0dba050401d8d2481c70ed40148497076a030c166802901120474039800b04da5af4071813d028209fc1a6882923b2478c3d6817d00ae1acc4b090b10b2642ba071c3b5018600a412a80e501c60b3428482bb0462052c36e86910cc611fa118c0892d7a0474039800b04da08c436a827f069a20a48ec87ad02fa015c35989611fea14e4858417d82fa3c4213fd0991e5a44f489d84850d9908c636e823104fe3d241a98f10846342641188f2c81870ed406186e1029610fa061c48d2936123402480ef005219cc3318509004202f4061803b12c634c423f448d876a00a4246849793d61b82246c3b504aa24a40608509005222a48e9943108b609b418e827f0c7a1b720cdc03b03360d144148825101a47bc2469705206240bca9e8637000a095a246d11107824022192c325051110fe154802888471ddc79643f3854600a21dac3b50d1e00a21dac79707010e26211913c87030a8401443538c2a1b542c38f4b1e861c4c11043498e9a419a18ec7251e590c1632b88b911621a92165c3272b75088e549800b14a105f61108f4282df0b343e3416b824a538205bc313241e0f0201dc9212e9500a6ac9817d0db200a436486c10d8a01dc165402982fa1b64014803b00e61efc1ab8003116611343cb836f08a21c3418880012a3a0c1449f80b7122240bc7f28ffb2062409431b860902da1cd432b96eb200502de8a090c7227e44ac82390131f5e088c31b86090e6a05bc0b5805b016e195c4d093c4860b24840cdd141218e44fc895901321de1824517417d82fa066c36a8ce10d8218fc165c50908fd066e014817d0c7e00ec28487bf00060d5c40086790f2e1bf4226819b069206a434889990cd5066e3cb869f1f5e24fca59974b18bd05f601486dd09322a0401486dd007614243df8003100229fc0be804329d2549c182417d800650444f041519d563aa457e4029ab2600a205ad1411e5a44fc89d80878c12121c01884b0805300ec039800b02a20d5c0be80b50076142403982cb00523c6c86f808714f61cd48694087a18e049482d8ffb28965a34226402980e6142401d817d06ae0b2c0cd8029007602d40be808700e614241ab82cb11660d4c02b812508a211341c0831d062240c21c0c31110cd0c761ab862d2ac20bdc18882891392248418e435386ae021c039850905963d247a3860908a2113479d8735093a3c0c188d44b2d1900a60398509007605f41ab82cb130201cc284803b02fa0d5c16589e101da0b3405a8087116600a40928310864b483c46743118dc211344d4841725d640bc7fa90250c6e1cd431940299e9209544f080c100e6002c228844d005203a2043c0730a120d5c16591411e5a44fc3048311010e066e36093dd0d8a1324aa5408786de411c459863700ae114489587350346327c32b95bb19462c342d588bf040a1ebc5fc819b010d0c461ab89e1213203b41668683100e227437c90228597002c4ca87bf0d82225a0bec6d9016b564c01d80b51e36431c0be86d521ba04c42848801062229da0bed59302fa000c05a90e30dba43848638f1b007601cc005835705960dbc869903f03460c944598a3b24322a042a191ac864b19f4092812b1ff63e44678956321b60b3417b861316424302165d0e1057e304483f417d807605f205ad5930169066e0e1858e816b066c05a417fa4321efa05ac0b502fe00ec19286d5059621fc53b42cb864a02d40bf862300761424165844d06930fbc024863f007614241ab870d10e2552c4c686c310721d92192c325016a05fc311803b0a1201cc00586dd069206a41a9844d08a20e040f9968d1f0a56e425984e7098649541eb89b7071222ca1c0c7ef0e3a29c21a9c9950f7e29d45409311114d0d2605a817f0076558c17b8989089a114442e821907de012401d83570e1a0dbc9b880e9017a46944908764864b02d40bf803b00e6002c7a48f3b064a1b54003834910c621fc53a88b30a72113422886c92d1a3c0a1a4c07300160124ab182cd05ee3c8c1848345104a47bca2887d0864b3d247a583150c7619f419281a910c60d14293882506fa0e041bf88991e823cdc35c83cd0ee2) (ReplayFast.packedGroup 6 0x4ab4b05955c808f057cb3d80c1055a00a436c86dd0a42034426a864500e6002c1158801051219cc33a80ed11a20d5c5ff9527180a03a4377858b0b1a169c2d984f7008e0a2c05495f50986258c0fd821f0b0222ac1cc8547069e1ba40848d7f038a07743f387e9109622941e285c7081236ba0fdc19d03f606dc1c98f0a8517134c9b8821f06920ed2144c6d9006e00a20afc0290db21b74322822b04aa0a6c311828905b213cc0af867885131b6412a8271809200a414d97232a51095e10d907282d7002c55c415f980a06b434b88ee82731c9ca0540b585164592043c98b04d5016e325898b04cd00de4c59528806711f49a04029805209b4039800b006e4384863805b0e5a00cc09c90df0552021c0d48f9107fa0bb47fd816b2a49021e15182a908a209b405a403380b61cb401b90e1218e01cc005802904da021c0d48f9105da04e486f816b02be54941a690dd1ff604ac78d905b0f3e00cc3c990e282d7182415f4087806e4384039800b005209b409c8087054605aca59825682d709c4b3d413980b619cc014405b806e43848638073001600a4136816b027206a47c882ed00b6437c304828921a60ff439a8ffb2a4a0afe41488271e7222c4a608656851300dc01481390552016e87090c71f220bb44f08073001609b414f8f1b0256016a09cc16b006e4384039800b005209b41448139057e114405ac1492cf602d412b42bf87e604e6144816b027200a2144c03702d64384039800b005209b41508451051204fca4d825685130124870967b28a2095e86390c105aa3fec01d87a5130505ae01b8073001600a4043816b13c20a7c86f893921a505ae068808700ea00dc87090c700e6002c014826d02d6437c370860909aa052c1f9949b21a6430439a82d50cfe2afc6d6905b043e029c6ce84a5115e1f3409a88ff242d05ae043803f006e43848638073001600a4136829f0cda19d483f82bf0c2a05ac08e92a108ce00f486d416b8052021c14f8796810f00dc78d90e1218e01cc005802904da021c7c8812b05da016e1a688271162016a043c029006e3c6c1508049010e02f42e180e8810f00dc87090c7005209b47fd86252936430202dc6a10bb61a9201bc037000600a42848037010e06a40b5825713c2010c14f844d07fa016c39f862d08a2263c1fe844d0d961b8436c86910cee0a2410c8433270e0f3495a89cd0626409480f837f13b50a26102841708be02aa12bc0292b1e05aa02dc26d228244ac89f901304ae1cd4304805b0596450a12bc1a904da4504895913f202618dc39a860900b6195c45b9213248a0dfc89283cd2bb64e020cdc83914c905ae04381a902d61b64370802903361e7c154419b82d6021c01b8073005209b4154819b087e095c09080d9205e40c481286370e6a18241824257889a11441188313107207a410c80a7224108c681790250e6a2b420f4ca9d15361e1454f419b84da4504895913f1f5e18dc39a8609253e0c120bec86703d105ae043816b006e27840148451089a07ccb4684b301e619d41f7829f00e647cc0cd823102fa1b24383417d80e61b7426a817c846321fc36a83d6833719d44f091f3053e3cb47d7913b1eba05f406c95db08b505f65688acf14d6154c2d58b7f0b8d05ae0148675010e278414f8073001609b48f9816b10ce05f41a6882923c6066c38e83130daa40c4781902b0b2640b20cdc0870052278414f8867152d05f64338a97062640c41768f6482d745047968faf2026015c08f819b0daa13dc8a184b3064e05f205ac0bd12e5021e043803700e6002c014826d027205ac17080b482d700a401b8087054604e614f825508a20304071c1492821021e01482a9010e00dc2f28087006e00a41c08451027e188c024811d00e6002c284826d293600ec1ab80e3059a05ac8a0913d21de08c4809867f08aa11ac09c8289228505ae1a68829104a20348f787d100ae095c1a985e1222605ac81840e388b6108c071870d00ae1f640cd42898b660d043b54253862a1e7480e40e388b6108c02b834b0b7620a440688dd04ae094c2ec85e306fe038c1b592272cd9089e0d1904a8337450489e913b0146142a071d01f22b6189487f40c38b4a3c4c065919e816b03b4a4d94b3059a066a043c0292b6603b201bc073005209b406181a913c2038c08e8089044e1cb433987c90db247cc01b814f028a419c21f808722f640c459f9172810f0bb44a64037823a002c05a8087006e051c72a82cd069a20a479c91e30f5a0a243dd91b306f245c431b86090cad0de6a99907085133d1c7a1863704ff183432b422781c6047406189e100e6002c014826d044e0a7c370814f028a0a2421f894d001615f4176893922f5089e0148227055100de043800b04fe251c1a680371052209c3d687b506f21eec2439693205d0de67a383f51e0509fe43182ed22f640c48b983131a8d021e7e78fd11df6021c7e542278186278401480e3023a01cc005826d044e1b5416c827f0962051c2468497069a20a440683790939125e176849722fe484c18a943e891b03843ce848c896300a406180e313c2089c36a82d904fe0474039800b04da1c741a58829101a125c24ec26d06ae0dac3f88057203a0d4c8bf4497891a218c176901d22fd123677d901d1fa509fe4f0807300161424895883d06ae289cb05836b0a9e356a113c9e10352)) (q (ReplayFast.packedGroup 6 0x4b9a107ce671d520b94701405f80521ac4019805f041e00a436b868b05620bec79e8152856300a436b867301da0a861438a76851719cc139405f8542017a143c287051644f44758f44851704b40978f2c80bf00a410786d700be000c35888b308b607f445680d9050f3ebc4758efa83fb000c13841358d160bec16380c702f9017e10782a10f7d00ce01481fd0066017c02180fe80bf0a1c0018033265200a40fe82870066563c67386d706521afc21a82290d4e26cc35880ff29ca1f64566845b009a569c05c805f05a604d207fc6290d624e2c125406780ce03fc863428780664ca40199379005207f433986b129d20174139427f85623aa20b3c2a919cd03fe03380fe826b430413b910081ff218478d4033805207f4114828b0066035e9ee84c905c100ce1458003006502e67b88fcb0a0e3f5202fc287069620a440680b905a603fa02ec85f02cd00ce145831d03fa0d340218075064e1b7c26a826d060a10d401486b1299a116c143834f06f203cc13f88b7117222f444e921310d6211444d882f0696017416980d7221a4444880860d200611740d0803280bb38147e98f911c0204d47e78fc129f2017c11287cb28ea400c02e83830f221554294427f84fe0b4c88a910d2222440438d860d23d509fe7e98fcb1f9e1c6ca3a827e86f30a1c0f4894306a60484169900886a70c947c8434f9f5e44fc8958735253d0d3619382a906390c9e18e826d060a0a2c21a802903fa0a7c33a86d706521ac48f9845b050e0c9c1a58829101a551405c8349973e4a7c3c281da864f3cb489e8fbd22750c7618e802903fa0c1431486b108b6092c14380432a3a019c4d5832721810ca643f8f2d1f5e04b489e431d80521b5c0fe83050d62116ca74831d116622b443f8814863b0ca422d4305805207f417ec2fd01d90a2e01481fd04522b2c14582d905c10a2e01481fd15960a2c18282290d62486422d9391050e2732145cacb020a0a2a143c28714360b4c18e43419f5e12347c8433b8d62012496c432990be2a2c573832785a6431a182c0491d450afe546800b08a507f60fe82b7057e0c1433989e30dbd0c160fe8305056e0afca7884508643052c36f431da1820c5488a4305857e0adc16c8305051604fc01483118d621f3c22d428b805200ec1454305857e0adc01486b108b60c1409f87ce860b00ec4b141fd857e000c0fe42e1a7224862165c6b100510afe014828d84e20ada144d48320a507f60fe8937051a0b6401486a70d5a05949bc827282cb0a240b2899284e709cc640428d80521a9c35886ad01d6116ca2e828926f227541438b9b066229d2144c7bf25c205fa0fec02904621b5c35f820f0d4e1ac40fe845b00764fbc1449379051748649c889cf138e1e2c4e94289807e1afc3e089630ce21bac52780ae850f431c8778321228509ce00589f084e31ac407642418cbe539497c4231850e431ca3f913e841f09cc3a090c683fb1ac422d93ef017a07f409e92e683fb09cc395907e82cb266c3c5899e80b704fc02d4087aa7601ce0b28b6480b701ac0f995ea808f1f8c89f912b052a3cb201bc7b321323cb4146913e8053011c001808700b600a40238037089a083c0d48255048207f4370864b045601cc22a94cf0926124427384fd29e6106420e8779119101ce0148047006e021c02d844d041e06a412a82cd053207f4228831102fa09b4039800b038a0d3441387b504623bec78194051e8508c6039800b00b609b40438029053207f4023844d006e1144188820f02fa06a412a82cd038a0d3441487ad0c9609c4118826b002e014c8cf8083082e068410c423184e211449f2898f043206840418055046109c6018802b1f95095646b84152701083e0438049140e016e01480370c96011c02d89490351016e014805b006d07f60438029006e192c023829b129206a41388087805200dc02389e11352192c2268415010d00de023800300521b6436e803701e2011c311829b0c8a1144a94955d00de4f9410c81fd0cf2083c1b791dc83fb58cc0c941dd954e2b5c9d18a6c806f1b7402389e10bca09540238029006e114422687a30db209b412a89e101821b742c3864503ba03b201bc6d9005200dc4f041f5865244e20e2c1f51e59011e0148047038a1b2403b86c10c9608ac23f41f5a02644ac89d913f0e6a07d20fdd2b529ad0716ac98ac300e5057e02480e882131fb41c48f2c808f00a436c86dd0c8a011c4f0829b0c4604240af84f32b2619e20afc02913c20a6cb688073001603c40be9593151903c614d8499008656fa023c0290db2191436e822b0b0e14840af80c1008e0b640a0949b01e2071413695b72c1621dc37581dd859a10f42908f2d1e221c547a540f182be1b74023949b0282053427984ed05b2030401486d90a42161c322822b038a19cc5ff8c050b12162c2d9896303ba03c40fd839103fa15c20fdc87700de4b12078c2cd0db209b436e85210b0e191450c833b084203c418d8f4a83bb1bac91681dd04d611ec0fd41dd84da116c916831d26f6168c50b41c58db2200436e804709e60b640148645045619e4a94955d00e201bc375871f06ae549c34c8c04808f057c06080290db21b74290967b008e07140ee85412be9077601486d9038a057cb3d86dd0a42011c11581052b6e582c4cb41c5808e00a436c880102135b4408286450456) (q (ReplayFast.packedGroup 6 0xec0478a7118ca318426d913d205a45dc858827521ba03d430780b70f1627da047c06700660c1401440678052017403682fc80bb01b400480330d92019c02e82b7172e00a4019805d0da208c4369805f0546030a02ec009045200a401986d319c218a4390805d00da1b24b46868525c224ac1658af880bb00a431480670086023c01480330da6017c004806d00ba1ac411181c90075017613686d300be08a467086290d0a4b84368843524ba1ac422d938100b9019e01480330da61b441438067014e0a94061c06d14ed029e01480330da60a1c036800919c21b2434282290c524b8439080a71256045cb46841f0186088a053c0290c5200cc36880670da60a1c036868502ce29c401d82f90b2d01b6014806d014e056467382fb02920c420acc009005200cc0ac82b70596072634282c5045a1b4c67086c503f21f820acc0a700da00a4314811b8086023a053c06d0052029c67382fb0236054609f8310823700cc01480a705f61b44033806d0076317a053c029006601b400486d319c21b240a98159014e0adc3588e54814f08a4314872103e655e4047c6b1049501b60198029000601b40a8813d05f600ec5508ba680db002401986c900521b44053806d054a0adc047814329de031c237811a80db029c0018009005200cc3698ce10d8a1a14114862925c21c842608167014a028403681d70a02170490181f90aea15c4b0981f70a89059e014803302a31b4415440a7805200cc36882a3001200cc36486c500521b4c0a980a5011e11ec001868519c218a411486070a021c8497081530132028405281550b82480c05393990ae209440fc854503e2584a09ac1c912c9030e82d906706124182053c229035e054c926829f0e7d018e8bb8f45090e45ba004c0290d62002202fc05f00c60a2202ec05d014e431c809913f21de44ac31b91cf0e6a203c50a88450c160edc8a2836b10e5029e15082d321821af4804405d9f5e3e4409a8fce80130174014803303f618a40b3844d08a208a436980030012395403081f32d1a51f450889010aea10cc1b08618801300a40fd8167008603fc02e800305ae00cc314824b08a211341368229086a1b4c3688685035e029c1638093019a0b143aa8417079a147c12082192cde0dd43b1954b04d219240a88009018639fc76a8ed91c4204bc35e40a7805200cc36981af03f6059c02180ff00ba000c16b862904961144226826d08b61b44342803b10720c94324864703d208644bd80a72462054406c8f1706a6250a192c44d007620e4228826d005208a4227954b0fb2086400082412cde569c169929f063b45f488041fb805200cc22d82d727de1b44118816700ba0a8c00180290d5a1b4c72a822d08b61b44342831d03f612a218ec8b3115a036402f43058da20a8a172c2d31f990a8688882d31f9d059e150802900661b4c368805d02ce0ca403382a900064ca445942a1806600a436882a500ce0174369800305420b5e02e800301d9017601486b1005200cc02e8e5505ca0b5c15b80bd027a5bc2172c03300521b4403382a904e50a2e63f8c910f12323a02ec02900ba0a2c16bc043056303fc565428b805200cc36986d12652258c01d82fb02fa054c15f405d805200cc36882a300b907260058a00832f065c0e441cb859e44320d7c45708b2072a02fc05f1ec9017601980290da206ba019c029006605d402e4289a026048c89e4175845a0b84358802109510386345857e80bf3ebc0948fcc80bb00a401980e105f20a2402e80031595017602e80e100be0a2c019802905f218a4345822d058e00840ba803300520be4154826d2cf61b7ca668451089a16dc120845b0562270c47142b180521a2c22682c700420aa422885b7045a029cb37923109ee000494f91a508ee552c8be857a851700cc01480e105f22b2c144c0ff001e12a2120cfaf1f220c947e5405f805200cc07082f90c52017a100c01727f5038602e82a301c104d635e8f6481c3017411880290d621ab4019868b045a080400180e1026a0b1c0fdc02103f63dfa09ac02900061ac409a8a7681c300a4358805d0402000c0fe845b046222cc45680d91f5e0384a8e420180ba06be118827282eb1d1439f405f8d16165a02ec0330052017cb6382f90dae0174a4d8c0b02a50176014805f00660be4b63817500ba0ac20bac0290066017c17c86d70d7e59ec0ba84352d8e0a1c22d81af04da0d041a49544835f01744594175ad8e1b5c14381750ce60afa0bac2f90c3a1a2c116824b001e5794565865f0af2181a02fc0290d62017a031c12f024240b202fc0290dae1afc100805f00661a2c11680630cc619d41fe82c7002e003c00e870108f6000c014868b058e003c00b845b05f637d4116861d0c0e05d422880ab03625b0c0d7421b889a024e20a82c480c700a436b86bf0402017c019868b045a086c527802908b61a2c00182e5041e37d4a4f822d0482123c24d866b013e024c37d80630a8a1b9c16b8289000222b445980d901724f547bd4289ad8a0c1494f80010e62141c14481b12091090600196c9058d086e001868b1efe0b1a100cacb00be00cc14580290d1608b430e86d70d7e4ad432f86070ce219cc120924d035a18e42c8831d00521ac4345822d149e3fdc1448143043608041e689a305910c76014868b045a28aa182cfaf1f2209bc7c142e58182) (ReplayFast.packedGroup 6 0x521c114930684832ad41f18a8e84630f8c00441fb8016368a0fbc00b0f162f7a0fac00b17c1027e2b6809e83d32ae42528d9883af1d3c78f92748397259c0058a02839329045a281c928e2239a0e4cb03148212045a240a787ee029a0e2c22f045a0f744f341b38abe0294506867523620b6a0d5c427073e16ba0bfcdbd262236d20bacced0001059e006804324fa0aa20b2c7b907420e945c7409f832a05ec04f81ba82a349240004139874e02043ca93d1035501ee0d0807b07e1046e0058bde8167155c05985a8812720ec398809281ff1c443ee40f59ab60e9c64040db93f6002c4ae40d7955a002c52a40c3834223541d38d60814f102c2048c1681333954a104093830e070c2d6816d25324c0a036c129025e3bca033c12d1ec5017646a8758808f2f5c0408aec806f01544a0403389125544341402980523e840938f608053047c096900a801300a4004803300ba00dc023806b2a52537436f86b1028a28a422082b6808f475c2f5811a806f002402e803323ae1934035952900ce5374115802901ea011c67382fb006e05fc35889b30dbe116c6f8814100da50bc273828a808f002402e803329ba03d48eb85f700d654a4014804701260ada023c06700ba00a4358804680cf0174019800900521ac40018a292a6e03b415b93e5143d017600480330052019c14c809300ba0a32033c0330052019c04c80930519026601980670052024c0a882b681271ac46054067806600a419d938b001200cc035822b0052019c049809915961d3c170960b06c5026636981df050e0afc3648b15022d024e014800900664e2c033822b01260b6404c4093805218a401980090456077c04985750981024e019800900524e2c03386a70c52234404991c280cf1a9c3588067053618a4035822b08a21134001947d2d1a07cc0888f850192024c06b939523e6029c12e85750fc1029e001845b08661d54acf83db06d60da40008b8b2b4e02e49b182a0812708ac32581df120206b4aa5835c80c728b4031406785f2302a02ec13d05320ada019c00900ba00cc01480ff00ce54c432580f50d622b2ca9885eb2aa617fc07682b701861132033c0ff001208ac0148067020a0b84565800900ba0a7403386df00521a9c3588033089a1144138829900ca0adc47180930d2a105cafd835b0431019e01486a70d621ab402e800905320a7407f80330456192c3c086d3035e1f840d68067159624d414640678e46140422d8065089a036c04986ed056e39343b1883680bb017401486a70d621ab407f80330012029c0338ce701d6392ca948267006e192c0b24067814e017401486a70d5a03fc019800902fa019c07a82be814f017401486b101fe00cc00480a705f6339c725952904ce098c01b864b25d201cca8e40a780ba00a4358845b0d4e1ab407f8033001205f403380f5116607a419780732026450c06181f480bb00a4358803301da03fc0198009045600a40be8139057e029c0be80ff006604e415f874f04da00a4358845b00121b44369893527de088c28f805d09420714abf833125e62ada09cc17d00521ac407f8033001208ac09c80d703d201cc47184a90d2a005c0ba86df27d609acafd864f09ee1d5422684510556105c28f8167094505d63229584827305f413680290d62116c35386ad01fe00cc004822b0c961b4436981af0fc206b437d8acd089a114415582550a3e12840e282a102ea24cc2b881b32a9604e45c5417583d255fc9798ac515921e1456341678ada086202ec05d227d03fe01980290d6203b49c58029001203fca94932881ff1ac4006801701fe12a415b415990721b440394139a6c602e2053c10505c101b6053908f090e01b2053c08f1e5900ce0148033014e339c004822b057604e417d807302b21b7c0a5803705c2000c4ea415980660024a948017001a00a449e80a6827300a401980a70012192c4898266815f000c3df40a7814e0414004822b00520b840538029001200cc09c86df09e6000c1658159056e248c46284a9002e09cc01b80af24462b2a0acc105008f002411580290c52092c02180470f7e26bc3538cf88273191436b833881eb04e490c40c38126248a053c033001200a432586d30671019e325953b0aea544a019c0330012019c053829d0641029e033802905f600a415d803300ce029c15586df0092053422880ff00e60024115802905c2258a053c033057619cc0018009045600a404cc2e11595023e79182cf1e2101b685781cb2275019e165800900ce0a6405080990052116c9f7868b1bea083c16380e1003a16cc3b1946680cf00a401982cb0006116c136811d02a61b5c27982ab23e6019c3458175058e003c1584067838a01cc150806700da1cd422383ed0c1a196c32b84870c6a3d2a033c0671f9501b68b38fc129964402033d17529964432019c029001200cc033405da05e0c3488840338d92170436986d10c961a1415d822b0d5a1ac490187e119f21c8422d89350a0200cc02e8df10f020aaca018391014215c2033c0090052470c2df864b057608ac35887e10a02019c46b80e127021d8c4f240678456192c15d87e10d62116c36886d3006601742ba878080bb192ca4c85750fa900ce9f7829902a5002600480330d920174033802900da50bc05e800d2371019e01980290da2019c118800900ba0bec03686c90da6))))) (q (q (q (ReplayFast.packedGroup 6 0x69c91f87cb16ba05a409988df0ada064c03a8c9704c6565c12795b91ebd080e0bf95c102ee2a220bfc25b038606f400093df0406116ca0386b10dfa05fc22683ef29ce0a4c07b81e72396228c9df84d50dba13043648a0e852700040de825b02fe11341f794e7011a1324974820308b6501c377926f02ee047435893df1a6a2cac4e592370d924c4459889b70db105fe0de825b0002080c22d94070dfa1ac40bf878505263634203850329ce36dc5118a25053a36fa149cadb02fd080e0bf825b038606f4000808d0b56171406c823116d2113426483ef29ce27b468e8d8503c6570c91b84d50b1a14fa0bfc25b02ee06f4000808d05264ba422684c907de539c6c5820309ba28740bf429384b605dc0de80010526116ca0386b10dfa372c2a485ab1a7628745108d8b0a061cf46da8dbd053b12b4273866b0dc10a4e0bb85c50462362a12dc2932b82023412d8785188d0a4e0468c2f053a0a4c12d81bd023a02342e2823108b61ac459882510542308c1468bf28543023460c429d837a02342e2811d09f50a4e12d8785011a4ba4623425b811a05dc62242038a924efc2a588a30316472c1014177811a17140bb86690ae509060e18549030e14640d3881e84074ec468b41a782da1fcc3fa87e9256e069a0dec1bd0006080c3c295c115a5080e12081bd000202342e2925f0006080c493892504b5080e04682930a9216ac2e28267053a062c9d184110a961fcc26a865d1422080c12d429d8b8a245448b825a85271714485890904b75b842b94203845e08a415e41bd837a000c55741bd800215242d585c50406000c9ef81bd25d211341f7823108b6501c35886ef0dfa2a949b0818b0fe6152c32e84d50a1a1b740b495bd098106f60de8003097209060018ad0840702340018a6a839b1bbc5ed4177839a03d65098703288e564c99a96d7271605dc38c836701e9073604681c98b8a15ca0dec5c501ab08c44ce408d811a056400581bd01aa07143a340d58016056406a8da6837b02340ac800b1af503560de815900161e146d2866901a906f63b8808d02b203542e2800b13ce27a4b708d7e821b1ac411e8300811b05642e2810d011a08a411693b6836f1c0cb4541ab80ee33841d18104811b0354918808c832315bc0c4c44b26090436b2b8008811b0ef40ac80d50b8a0024b2b810d011a04749ef94070dde1bf40c48191162a57f42608b310b1a4e5400085530b8a00240ac85ab001634946408d9f09b606ac0db41918e5a05640e4418982b217140049657021a0234a0386fd27be1ac408e872d077a03540c48b1509822cc490c89b7224106260ac85c5021a1cb4565408d8b8a03540ac80092cae0434a0386fd0d622ffc9ef800b011a130490c8531157228d40de408d8e5a0ef40c885c52ad60afc0c48203125e5aac046825b072d06de26d80fb066e30220d5c1d526c904360ac85c50012595c00581592dae3692046c191040624bc12d810d036e56f4046419d93ea0c1a0c4c2030979056606a820508a103d6a43862912dd03562e280d501ea062410f819d19ae5b5c3a794071e3a1bbc0008159048106762e296d71595062607a80d5048206240e68a35033a1d3ca038f1d0dde00040accced1126177c0ac419d833a33643938249035507360c480d5039317145654189adae03d607a9389039103d606a85c51596072406a82410aaa49b40e6800b27161d541e4957701ea36ac69489ff1aba320c98f8189027215ac6cd40f5a4da4e2c0058d5b1b4e06240058c8101ea3494ae587948483002c06a8b4e8393002c06a8cd50b8a00241f18d7a82b3002c6ad93571b49021e043803a81ab03540ac823d00064ff49db93e50fbd056606a93dd0b8a000c9c593e5089a105c41c815903920904149845b01b20ccc1188d9707561db2149ccc704623562120c5c5048200220e4d38b03921e146c541c98b8a08c422d41598b8a05640e48b2482b323b42e2878504622c8a06ac15901aa4f7400196d7280e4f94377870d00020a4c0b68ced1b96224c2ef935718ea26ec55542938d620944b6b8003161e292c5998b6d16820a3619b824f07524312124c5ed04921abcac340d58aa20564a03870d00021bbc9f296d70d62220422683ef051a05b4676878526ca223444984d511e2177c36e80d50d6a1d2c3ba87171ad90a360ac96d710d90946a9d955d0db105662a8845b0b8a05643c293dd046236320e4c2311695056622d844d0392094420f85c5053a20e420f8003265205640768b9f0ce20ccc7d7828d07c6360a128c41f10722c945b68b4b08a2564c381886507c607cc47180728393116c0e48555089a106c41c85c504a2047406c8333051a114400481f307c60a4c994959301da19c4aae86d111c63eec7b18d5118ee0c8c4d24251839211342e2800302b208c4559415988a207cc9ef800308364ca4ac9870304a203b4338955d11c605644b7800101624fbc1f1816d06d229cc6658ef48393116c2d585c5000600241f18b492666072214ec00907c6365a149cc7d112a355a146c4a528e258aa06acab31aae5a1463e409981aa0264b83407b823a01ea05bc27b016d0a2e44189ee806f049c01b40c3875a030a144c00b076109ce149851a84d30a641d7412d825a3ef2133d38b0cdd09765418b9482cb002c0b24255a7de57947c042518e061bec2d985610a2a) (ReplayFast.packedGroup 6 0x6bca0081f30156563c1258d4883d31b4c0d441e5882e027c00a802101ce116c045807708b217c400d93950156563c125802104a9022e0f2808b08a10796045925908aa15bc03b85bf2506072c0f28207001625fc4eb825114124e8c8e588a3041207a2128d69900ed081e0459259039601dc4ad87892d3225b20f2c08b24b2072c4c881e48117022c4c88207040a072c0f2c08d13bd022e33482510426027c22d808b12ce062e11889f281171154a5880010ade01dc2df9283002a0094010801b02d2241c045894b12ae10140c581c703ca13741048a0a851711140044251843a01dc2748a10848f091c60a8d230806346a123c24707fe54d2123cc35080230b211ed23102d107fe17582d5063907c66d1800b17b907760058bd883332fc40058b6e81eb0664918816925d24fac07a954703b9078eaee88aa81db027c07641d583aa0bc41778f7c83ab3dcc17a9054839303b47c041bb85a23db42838f9e834f0ba416e90410a0e43ca0ccd3e50391065616e90f083073e04ab2835082f7031c34a91b70b4905667c0921106a1027e001809e821b070c9ad9408813f5b5c04f810d28da114410694070dde1c3422683ef0f6d0436a03870d013e04340b48dc6821b027c5ef40ad94be05a456a409f821a549c3588451089a4f7ca0386ef0e1a1bf404f946d0b6232f4543820d17265724000815905160aac1b5817b015a04ec0c18b8916de2b742458b8483072fcc9378b0682f713a45088b12815b2a1c14580b116ae32f42cd85b107de1ac403b811705262eac39484d50b9a0e4414b897d0306194c0bd8193015a066457b40ad8b5a20ac59693a116be1fcc388865d015a143406881d502f9064e0588ae500f60ecc7958337034d05ee52283b3264a296a0acc09f0d6216c4ae48451041a113408684328277298c526873b147502b63fa87f711421f2c4d38736813f1ac4086809f27ca02b411e95db276e561c1608246815b027c9f294070e1a00040bd86ef08a202b434d808d03c65d5c63840ad813e4f94358825108a211340f881f3040a20e4a03870d000252440bd80ad0dde4f7ca93813b02b2064c9858571016257dc4be829d206e23920c9c08d066e064c1d99323202203ec6b84193811a2d6a0acc44d013e20e422894070dde1c340bd93e502760814000854d2a8e2fac5dd889515d504ee10281e1000209040ac81bd04c61e149918a5c813f52440bd86b117fe1134228810d043210cc960809f027600544fc409f82f6501c386809f0d3605a464a40ad8b1a167ca06409fa80e1c340bd809f054605a4621409fa92204340bd844d0866114410c86b1057a501c38680010a9a1bf41f793df0bd205a40dd858b0b1a064c37086d925d6027c27b86c70d86544c303897d00360054056409f8dc2135436c9527013e139c162819d08d60b2c348836f283e26f40d480750fee03444984193a922501c38680010a9a114410c82bd021a05ec2f481bb0b1a162c0b4844d0866065437e83ef27be1ac4a9381ff06de0dac15f85f30bfa56b42b691ad071a0a5c03a8499091e1c3c36e88170d6a06a406882cb137a1fdc3fd87cb11f204cc19b81932e124fda165c0f71a8107fe358810d2b0e067404f95ac8377501c3868169021a05ec2268433032a1ac400486fd0dde0fbc9ef9527281a0aac2cd859f0ea60dac15f86e10db2135497582c509ee06ec4e689f3066e07fa162c1950ada4c2c43a42bfa98a0e6c41a89b71036284215ec17b280e1c341208785159d06eea0386fd27be1ac414982ab0d8e1ca41b584610db105eea0386fd27be1144358810d27ba4ba410c94911662130490c86d90dba14c42a189b7093206ec0bd836f03390aee5fe872f16390ac68958735227d07fe0e185ad01ee4ec40ff91cc855704342fc428d81ee0a3439a8e251ffe406418b830918010a3670d889f062e3002086c2cd086a0ef43aa959f021a32f400483e910b2216c3c881dd82d22f7a086d59f27d61d54ae083bd059a10d43588cbd0aa200241f4885910b60434158825103ba0a8c0b48bf718360a3461341dd886a07743c782ab1ad50ac635893eb0fc90aae12882ab27461fd495d8c950ba234e2155cbad051a22b20eec1692a8d0436acf80010a9a503c2d38551089a1d5465e93eb2b8255140b48a9b14da2a9c0ee87f30fea197495d810d0ba229e2151cb7b109e2dda150c96d02d228ca14ec59b0b2a19040d6428b847a0a2a149c1ad2889098e529808d154d05d6377870d02e9096e52f808d15a9091e4c582f7282221da0acca39148e056451b424194c205a456b420386f6058c1b941e3840a05645854139946e29845298a5916e6156409c8a50837b0ecc1d38aa88327064c56b41a794a22dc44ec8ba083270cdc6a6417f801e091c07282fe82ef0bb489e41698b8a05fc00495c1077a096c0e18177037a00042d5800b27d605a416694070d62503c1f486890b1a216442d820303261e142a48a251ade103465494e709ba36fc1c68db683271e342c7841329ce28846de838d1b6905a60bf93eb2b82096c0e181bd000216ac22d80d90406078c26e84db02d21e146b78dbf1b6e103497a82410fea2d7c95d88df0ba232620b4c1bd0b56116c06c825b0386080c0f184db09ba135419980f7023a05fc07693eb2b8205dc0008549011a372c6b68dbd1b6a5c540c584710fee)) (q (ReplayFast.packedGroup 6 0x1bec0dd41bd813e116c5cf8be08377027c22d819305de0ba401480d127de3e0434587c7212e0b1c0638ff302460cda0d3c09f08b6064c177802905d241ec04f845b03260bbc174802901a23e049f7868b0006425c163827d2d923c3a0cdc09f08b6064c177802905d241eca368af1150e02c4787827d212d064e068809f08b600a49f78f810012083caad85b101c104e6578946d150e02c2088c1111f560b447cb411185d20b74875407b80f6021e0d382e905a23bda03dc08705d20b7403d408782c20b447cc81a31ed900a609c81bb010e04e404f83250c5a092c00785b10052011eaf28878805316c496f81390052000c04f83250e1a18b4125800f001a5584aa9870306de1bbc0d48761008d01ee87681a32081011e0d48451042616f40008111008e1b44a84828c808f1134000804702fa01cc51f819b0e762942023c44d07de000404f845b008e04ec19382e92612036403d81a6808f011c1f1946903260cf41978a908327069c7dd8f951ec60c8c1c3404784c6069c0de804703262952131c33d065e29420dec1a7070e011c157819321da0ecc51b41bb813e0c9431695610dfa08a42609567002a06a2043c09f064a00a400184510432002409c87030376559c001809f064a18b4ab095530e1a1c0c1b586fd06de08a40d486a7010e0b6a0ddc09f08b606ec3e988ac810f027c22d80870c8a06f40d381e3052a598a0f1cfb705ba43da0dec2e905a23e641488fa2810f027c22d897d056a078c043833d013e116c0de83e5034f069c77c41bd813e116c0b483e303b6364c6aa83a91f59021e04f845b015a55141f188468053000c09c8451089a027c192862d2ac2554c381836f08b64f7420d8839041a08140f982652ace021c0d481bd16a20c344be86d10dae300c014824f04c50c36192870d00021c0c1b788ad02da0c72146c97d013e116c2288213042a04ec088817d061a0f8c5be8b6f051a2e3a186cc5918fa0a345f741a785ba3c8209cc09f064a18b4aa9813926b216c400495610352092c007870d0e060dac5ff81a70d22163422d857d27d6113413284172b820fbc006822900061b6408895ad061a0cdc18f82e9123a0cf4a8e4337815a55140b48a7907522a9a18fc31f253e03642f4431f9df23e3c7b1827d17ea1d9209cc09f064a0dbc9f5844d04ca105cae084510c5a092c007800d2ac2554c386870306d61bbc8f0845b0ec612a430c85a10006044409c800928864dc40de831f00521b5c369941f12bd0c7e04f845b015a0904aa2878503b62a6c7ca8f8f063e3d8a0dec2e905a23bdc7cc8f611f1a09f40928320827311341f784510002027c22d821325be0cc44be86d702720cbc19e819b147e29444158a9c8273027c22d8029027229140de9460805305f401482dd1f6a3be40938f62805300a479043318002027c22d813b02fa0c9c17482dd253e4c24b2d90ec864f0c9c19982d1070e3bda193c161160d0c9604f91e108b60d5c3148ce7049625bc007804d0a3a113400080b9079a5792161cbdd07c6362211ed1650e6645ea0ddc219047a22b20d3c755013e5ba205ccb8b034e569c05c82d32086141c88641a7834e06ec70740af95e202ba089c11327e20b7cb3682c322550c8605788b2863b2c2c0b4923b2ea62c02188d17921620b9c89e42e1aaa208e200ac01505c1061600a8184861b00541c64307802a2c4a140c01505010c1600a8a4e8603005495a42ff802a199a17cc0150a450bce00a948a85b700543f042d9802a50c216bc01527050b2e00a954a858b0054b7242c1802a1dba15fc01508550af600a8394856b005433542ab802a4b2a150c01526d10a7600a8cac852f0054a554293802a20ca135c01519f506b600a81ac84ab005497f4251802a49320bcc01502f1082600a875e840f00548da41e9802a1aaa0f2c0150c0d009e00a802683ab0b448834113a2a6044c89a41cb839642cc3e2913e8397072c17182f122a5072e85e82eb214106be1688f0c8357454c89f82f51f6d060e04f818308b5062e61b800b16e9029e05396371879041609794ca81f3075417940eb811a2562045d3b708b501de11682292bc20ad2012c0f912ea5752010c015045a4fd200dc01506ae1c142d88567260d005603b808b0c0213fc30285f10b6600540f4874f098225140d584c8802b022c2d98015004217c400d809f08b6000c0758025020a1b4c36881af1422158c12a824b24624f944c381df2d0d04160828003011648c4228844d03e60862012c09f000603ac04585b3002a0094010801b26b255b40d441138e664562045c0770226062c0e5808b001627f2045c08b12d61e2c4ad418ba7ba1322089c077011607a4150811312d61e144b3411380ee07a404f947b000617f4010816902261d540c582c703c9062e04f85fd00420b1c20b88108227027c0c5845a80ef01dcb1085b119d2081c089820d13f9044e03b84e902262842103c08b12e107a604588d083cb01dc22c845703c9022e045807709da56840f4808b000627f20f4c43503d21e240e541e98016022c51a896c8117022c0f4890d039507a60f4808b00ee5a64504800b12d907a6045878913f9039e2418f508117027c00a802101ce01dc22c85fd08ae0b1c04581e594223e140f484d2811711342fe809f00420b1c00a80e708b6022c2fb85f10036106c13581e503d2) (q (ReplayFast.packedGroup 6 0xb8c6f9412d813e105c18640cfa21e0b9489e40c582120b8c0d78f0e81370ba41688f9c80f318a4026819a80e74ac418640718b620eba006c00d08a101be0378fe10e623f0a037c72f166d01b632a8f32803b3e647d682d11f81003609c844d041a085404f800d003a01b4672834d061a032c1e880378b623fa4b7c401d801a05449248139042a027c426820d04260adc3ec80190da20b2401b806f261201c489e912b22760074796407185a64404886910f1e460a3c096406f856e027c00c82c906523f047d78fcb1fa63e6c7e68efb0e620a3c242830f027619d454a4037842a027c42682b700320b2409c86d1001a49243ec8629089a0834109808700de00dc1688f991f421cc40988b8106de01ec5224037856e0b2404387d900ee3e543848fad1f763ed4242873117160dac0b08111078600dc7b1968d018a56e4b06819b168a198c103406f85d20b7498490f321ea43b400ec3b30259006600c801d05d20b740f1873521d90066158823b05a651cc888400d8272113410a809f109a083410985cb09de13a436b86d32d1a05ec15b91f30a26000400680190dde0dbc0378073047651ac03881c7183101be426801d00de4c24675807a80330ed415d82e90039003610a809f109a084c22681390b9613bc27486d702f60adc006859b0b3a05c41ed82cd06d60d0a006c44d04261cb410a809f109a04e42e584ef09d21b5c0bd82b723e6144c000968d0da61734106800d008633ac055801901721bbc1b58619038201bc039823b00e34c244798ba680df213400e82e905ba4c2485f9041200a43ec0b68078803b00747d682d11f3100761e2873500230b447db400d8b7a027c42682b70c52113420a801d2b8247cc289800100de0034008804d033e02e4a1e86ef055225f4198406f856e18a40cd82a900de0d7c0e7861880df0adc28980770b7a009c0c0807100de097c05c809b0a89007600b800f003a0744100819f0336033c1548599287905ee42685bd19ca0d3418682011e2613f4a40817b079237fc39a8e0a87930ba49848e311d4905ee4268e0314fa4c2209cc215013e21340d481390db21b8434885cb26b2254a09cc215013e21344f08623041a06a40368ce500ee16f41e485cb02f6188c04f813912a60d2c065866305550f2604f86dd17561a4415f95c10d9d0f1639a8fa2876b45f48b1872f22d10ec63458138875f0d8c3b543ad89d25be20bdc5f302f50a863b482a106ad05ee2fd817a8753110c0044255ad1609520b7c16f013d04e609c809e874f08bc37481e486c309ec27c43398f0e0a9c08e800b17be1c0c4ce801b109a01da153c00b054e159c19c89050b62006c37b86ff290a05ea19cc90f054f1e1c08d42a18ea20b6a0bdc2db035a1daa0b2c3750d9d04261538f0e80bf047402f83610211030e0b880c305a20b7c75840c39d520b5476d405d8eb2059402e80c316a504de0bd806c82471634b27406789d2019a036c4e9026e019e04f831d067214bcb7c400780ce001c036812285270a4c150412382463c021d1c21b13a10bc640b833b136905ee27496f919d214ac297932b02f613342cf831d12f105ee2d885bd03da05ec4da96a2823f0bc48a84067823e019a1d0c3a3074e0e8478743a785ce0bac78843a39e6a3c541718f4887330e641ea859285e30bc484f43a185e23cb21cfcfdd05d63ed21cdc4d1099e14bc9f34399890a137a1cbc057101240721cac29307b501b60368841000d0e4e5e8808d1b590e466e98dd50b490e367568eaf0b4901b6420806c82c30dbc16481608133109404c43899abe02345da4387957a023452b4155852a0552123c4830c1a12aa091c12902463be208fc127023d019e7b3813100cd029e0538246865b1adc07d832c823f21047b3811f1f690e0e6be800b178d0e06024804302a50de632881e486eb198cafc4373a2723f24169910a859b3afc1688ea4808f0b340234367859a12da1b1c2cd10a105ee166817a83930b340e440d381a6116a0acc2cd02b105fe0bf845a833b067422d409f813e116a124c24908b50266166809886c30b3498741b38366116a1aec2cd0b69038616680e086b70b34ab04353859a248a1a8c2cd26610d3e166846c830b061422d434d859a12a21a5c2cd0b2d0d261668f06803f0b3400f4341859a1baa19dc2cd0a590ce616683ce866f0b342dc432f859a22a2193c2cd2e010c961668b2886470b346054321859a4e2218fc2cd2b490c761668694861b0b3447142f7859a4842164c2cd29d10b1e1669562857f0b349c04295859a3952146c2cd269909f616688b484cb0b348e94263859a4782125c2cd231d08fe16691b683d307a422d421b847e116a0ddc2f708b5069e166919483370b3412540ef859a03ba0c9c2cd059104e616682c681cb039422d40d185d63f7a057c1a70336027c22d819305de0ba401480d127de3e0434587c7043602bc0dd8a87027228c4787421b834e066c04f845b005203449f78f810d161f1ca3681bb915a036419041a781a201dc014809f08b63e049f7868b0e0a0c0499a8029013e116c0688f810e0a01dc15f93ef0d160b1c00e800f03021c0c1bd419b813e116c01480d127de3e04345821b0052066c2c1809f08b600a4068892327dd066eaae809f08b6064c177802905d203449f78f810d1601dc0cd81a700061b5c33882b5213e) (ReplayFast.packedGroup 6 0x2427a9179090a0b820a0c9e10b0a05040f1404f827e051c02789e0831b04fc839418781be27820b6d0e1062a0f8480e416b824e095a08fc043023e0a642f5819a824f027c0048af1001a21347e880ad253d03e642680770581026609380990642213410e81f927be05ac26081eb01f105ae114822d1a9103e69ef821d109a130400a921901f20d5c2a1836f0371049e04c85690b625be4ae4884d0da601dc00a40998132049c0f082170b6221bc41f86d32b91049e04c935500161d6c66c929106421bbc10b8af5187630848e083ab03190266005821f013230dc0058b4f03f6061c0e1816b01b216ac2aa816d03b248fc47487eb024e4f620b6c16d0eb63c74000416b82d6570452b820d8016296a103c53d15d108163c58382804f00fc05e8026806700bc01941ff8a624e5a0fec04b05ed078e14a86dc82b30564a0c89e083b716c40b341d589e2119a0e9d16122620b4488141038cca079204ac0950481040630f829c81cf039c7a79183090e461a073c0e71e9a12248c240e7890a039a002c101000a040a0e6c1cd123e10dc17a891a839b24ec48141c785d23bfa0e0c2eb05ea3be20dec1c10379044e2c281a906b60b1c3168113038207fc0ea823c837b59b40de9158838359b417582d1224506f616f90fc836f43d416e8fb4802300440e9875680cf019c0db82e905ba417a0dbce5720cd019e4448f76803b0dcc00e806682ab055436d41af8a6a14041bc418992aa0622072c0e50745067e1538a60832b046c6d2417b818e02f4181416f845208b42c2411f853254fa086c311023e0bac17190ba815f0544057838714ae4d5455f9313021902be0578ac1070e1c34949410d81ea2b340b685ad12320bcc16083ef070e024c534832b02320432049c0f5155a295c48c8abd070e29a43c28ac102de2b3404983e302f60eac551857504c105ee0b681cd25e105be55e87852ea62b0202fc05f02dd046608c8bcc82eb0124146417189ae36120b3c23f0ed50586870911320625cb48bd40f9843a03e20a8c0af158104ee27a86e082730304077412d8b62006cae4407380e6083c17482ef1cc1044600580af14c103d607a80af14961d3c0888a470b62006c3b54111815e292cba98169146d03d6521800b146d009e0308026815f03d446580ae81eb0a9c057cab90137006c04d40ad836e0b1204dc095013e564c1ab86ef0e1a2b3404d80ad0b624d640068a49071e2aca056c70d02d22b3404f8a4715aa08c40ba8ab111264fac2ef9357154d026e52f9543001a297a04ad23128da02543b8817a812b006cac940918122009a03dc17100f6380c1688dfa80f70b741698ea880e704e4107405f8e120b4c174910c8077076c5ee4025877e044200ec09b0329006e00e80af04da07f400d82b70c5201dc228809f0d4e000c9c5844d253e003400c80090dae0b24331867505d20b740f291f30e1243b437d80ac803b006c0fe809f0d5a009411480730d0a1b4c3688011003a01ec01d836f06d22e2c140892d0c16017c372922711b2484c37984a7025a49f4a6891c280bf04447df403b813e01cc342802500521b440fe84510036113403d81672716007413680190022000c369822924f200043ec80b906d60b2c3b086c506ea192c363812d2d1a00ec04a809101ea017c56840f582220dfc6b6403b813e04b41ca8433138a0834102825b007602ac199816f08fa3e547b1860d29c501ee039809f003607f40128029003a09b43688019086a0df407a879111fa210c1db4073813e07f400d807308a2009409d801d04da10d4226815102c2067c36b8019002218d403d8087299a0a640a7816f025a183432b88b7117a484c42294fd0776068410c883903e60c547b1407b813e007421a8075035e04440de8b8b06de01ec1dd8849113a196c23e848723e605ba0dec60b245e1b9446088b8835f027c21a836b171648bc45e884506d201ec1dd419f804a04ec11486df0cc6067c37d82da825b04b47c6419f813e07f400d844d02a20094228813b284a47cc0b786df0cc60b243398161003a09b4056c09f04521a9c00182db0dc6067c5c586170e6210d4056800703e608640d086f10f360eea0cfc22905950586012813b0452058436f86630d4e16c40c0c2cb0541058600685c502a207f400d809f00e604ec1368025086a1b5c277801123e618d40b0816f8e120b447cf41618c1a0582039c0731f4d05860b0865682a307f400d809f08a204ec1368025086a3f4c00485c5042a00340a886d709de00448f98fcb0c1a20c40b0c8bd11361e420a8c00d013e1b7c33982c906522b42008cfa300223f3a09dc029004904b67c782d11f2101ce7dd82d11fa5019e1b9809b1f6100960fe82b70037006c096844c803704ec0068451042a027c012929f0ace1a2c00d402582761a2c0128567003708b400d948504a1009609d800d0276027c2d8807308a204ec1098215150e019c5ef86ef004a29bc0a88a48804b31140e18b5d1b6a36f403e84d90049054639d870d000104ee228800304321a2c11681fd013e05bc18292310762031c09d817b02c206040b482a302a22eba0c0cc5102a2352a0bdd54502d22b3a0b0c4510006086404f868b246205bc116830502760ec406381fd02c205a462181511a710586151885502a30cccac6413b813e4a7c0de868d013e05a40ed41399bf6)))) (q (q (ReplayFast.packedGroup 6 0x6a40198027008600ac76d8edd053209a4adf856d031d00ce0109113000a010c8a0802f005640c405d803321c20a6413495bf01e2068423e849522f645948b9860d29fe22dc45e91ef108a1e8408f811306fa0ee2019d0312282444c340802f000a093431d94a323f6202c40982c923da22748bd9165057246041b7836b2096456c1bf815d06aa177439a8160804300c4010803321c1008600281bb1fa2010c8a0802f00563b6c76e829900ca09a4adf80f10ada11f424a917b22e61834a7f889d105e0f9c818818f004100ce002803103763f448a0802f0c7600cc8188121298500ce0188033242620948a0831522ca00bc3be916b08760d12019d1410c764594017874329fa45ac3be90308063001416489be805f4504136802f1e924594148827722f654ac870402f810a4502002c02b216a0014017803100663d240308041006a0c0a020c26d0a2e02d48bd4033850a4502018c03121c241cc00289e1005e00e41928032807352cc7a44031800a00ac2c2802f0062299a019c9e1228200bc85a901d11c200ca01ac115006313a4004402fa16a45940178283228100be0178f4922ca42d40158035209600e42c28041008a5afc01882392302186c8b994ad0a22143c0ac4045805e3d24002855b21c242d43fe92131ea61dfa020c585216a00d48258039000a00bc7a4806122f200ac8bd860f0c6a5aec401880706f61f5c44e865908fa120c8b980450c5611a49a280210a0a06840ad8172806b4594027917b00a61ff42c2802f1e92010400280610ab60084870815b02c6456c1bf9141044a202c01a91ed2a81014e027917b005e3d2400292130ab643840209165000a014c1b6915b06164502029c0612d16080c029404f800a00bc7a49179216a194c3078635006a201c44e86570cb208f40279180806b42d411a8239006a0cdc7e840538042009c181404f88fa120c1e39172806308cc85a402fa2821ad436d8031000a05ec4f0858500ea1ad4015802f21c202a4533831f04fa0c7426592690a5e0d444558127026e087a017c9e1216a0a148bc8131005e0e5c23e848522e61884025803d08d100c64f090b5050a45e4098800502da45e40988031063245ac02d90728063027c0158222800b42d481889e12282161418d80311e9200bc142804f22f212d4002839d105220948ec88990d76534a002d141206203040299179096a049402a831b0d6a00ac04187a90f7a00140f08a99063a11e2027d031228200c47a48125216a0a14017805513c21614015804f0342020c3d587ff006607f48b9861b0471013e818914100623d2409290b513c21614060802b01ea013c029d1650056068c1a8904a809f450414285e700671a0c110917b0b0e45ca018c9e10b0a0304071402d80162f52015c14b005a00ac01995292a121b6a016c14b005601ac8188053005a3d240279173006200cc08e9179090a45040a981570012171410a820b0682015c042c28f22c9015e04281990f621ebc445882d09c203f41a3404f80ae1b84349804e80af052c027804b0c420282027c02d005600cc0a5804f00ae45ea050c03d08d5015eb688152809f194c0158033009e40c4a6e86da809f00b40798152805b00b40a79072805b00b40158065006654a436d402d805601940199508805743840158f4901be43840158f49005a45cca4f917b228209ec31b8033023a278413194c3028100b6870802d22f600ac7a48033228209ec0279031027a050c0a28fd1035205548bc8247013e2a12027c27b0c1a18dc1e08813113a196424180a4805b43840158f49023a00b485a91410b0a2784137813d20620d741899505044100b6870802b1e9200cc8a082c9013e223c8b2402b95de00cc08e802b009e11f4016917300ae45ec24480a480af052c01e91a8805b1214052402b80ae00c4017802d005645cc85a904b1fa2098c1b4949b22ca456c889914106fe0c24b26404f823a015c04287b11116052c8bc80090b8a138a01ed249001100ce08e826d009e42d44f0803322f619b433a814b26a245e48b9861b007a02847a4848520e604fc818805505c1028602781868067013c4f080df014240c402789e10b0a03048a08f49006609948bf827322e6012c0774033814240c402a804f216a09b408e8033014b052c8bc40a1809e06344f0404f8142013c8bd40a1814a3d2456f80a103523f448a0826d023a19d414d91f321c245cc0a5917902a6121414a87bb22fe42043d4404f814a2b7c05081a90ca60aa4027814b02a5013e14a827d063e013c36d926909da5362052cadf014206a47e89141023a029414c829f23e643848bd917301ba1f0c8188295028a1b6a06ec00b20e6050c0a7903101ba45e20a0d031028641ca050d1410282051c05041418282052e27a8008828305043704147888e45920a0d14122ca111c33a96bd22e6459414d90e105923d248a0826d023a094c8bf86d522f20024197848515e221f42898b4d2c72089a050cadf0141038e0719072814345040b7826d023a42d42c289e10182051c8bd860f02824a8401e802f007245cc7a4904b0296028405282d9027a038c232819723a205aa0a0c14722f616144f080c122820d7407781411e92012c818826522e609cc8bf41478b0a278485a914104da0474336867526a245cc30d803d25420d747a481412062015401e861b023a) (q (ReplayFast.packedGroup 6 0xc4fd40a980062ab2053c003157102960018da8812b000c5a7409180062f02047c0031af902160018bce80cb000c5e640618006295a02dc0031a4901360018428806b13a400e85cf0a5e0964266402f89d24b5496f802f006a12bc026800d00b60a7c0af800680b7188c33c88570c861342026c02f006a167c2cc92df0c4613a496a82290b7a23ec33c829f0702054c1a48184806b13a496484cc805f4b7c31184e925aa08a400e80290d86215c26385d5005e042c09f81a9052a53bc0728292805f13a401485cf0ad2175436386c30c4600742de8003098e08a410b810f03da0aaca77815f035100a6274801d0db9009614d802880430424062808e803b000c27480210da200d41cd801d03e6588421789770eaa5be4191852f09961684ab9401d8b6213a401086d1006a13941cd861d0b9e14bc2b4932b003a01840a180b1262a198c14f837b074e0dc200ec0210da213a42e7852f099616842cf852b003a02441ec401d8006008436884e90b9e14bc265859f0a5600d41cd96210b7a0c5c01284eb027e00bc00e8976804b16f427480210b9e14ac368852f0996167c18b84e5005a4924231800d004a028c4bb884d06524eca012c00312ee24b442682b7003a10e46bd836b004900d62eb85d50a5e3da2010c5b10006021404a804d09d21b7c932924908c658842e7852b0a5e019401a809100b610bc218802106ca577202dc03509d21754026808509d607cc00682fd000d008600184e90dbe4b5402a85cf0a5e175404a96210eba00843fc80a50b42073c26682d700b6537400c821a80431d74b1084e909d607cc0f7800d0042001a01ac4e9010a499492484630dbe173c297803512ed008605291ab09d6008201ac33b0069025611582290141019636386850129013627486df0d8e1a1404292652492118c01680e7009a16c42e7852f00ca590c04ac1e903ca0cec314803480cb000cb10828913f60b6a026c5b109d21b7c2ea85cf0a5e14cc026806528721332032c5010c0617bc36385bd098e07b40d685a4809b000c27485cf0a5e175428086030bde0214932924908c600b407386df0d8e58842de87f9005e000410480a70b42073c26682d7027e025415b83d306d601341b280b903be034c03240a7ab320f6417d8152814b000c1ed83d906ca10c2050c8d3054a013a04fc087090e017a042c08512ee13a4356809f056e01cc048409f84521b7c34286c703ca026e11487510b620b2c3b440958a0202462de89770b620382042c4e904e204f40a485d702461752041c01900a901d60438efb1e5a3c8c0828f4a80e3000c075813480cb25f40274059836a2f6a01ac035094200b202ac00303290106543802c8063000c06d82c0805356b402c86450c460792009c013135a0152009c003162a1d3c03283bd00e200a41c9801300820e249bb8031057e0abc9c58a3d009d01c6035878b004501ae00181f080cb000c0358065064226d40f8406580ca1e2c014406b80060194014802d00d6035c102800b00e22f1426c8b150b622ecc97183a515c615745d0407180061e2cb10838280d7000c0328029135a0812032c003038a1d1c029c0031af500ae03f804e8053002c0158bdf00064d54b818029070500ae005802b17be002c016970312aa064402992392d324e2c5718bb329da05c4667804e805700ac08d4053884e09aa016c02d00a5015e1ef800880ab16c407c8ae080a7000c6cc404f80062a145c340458aca13c4b7c4041800634ac0468ba2806b09d48478489018a018a019c9e106ce1612018c97708960d5a015c5c5005300241ef899c8047000c5e6808d03e1006e01a80330009004e001874f045e004c011822900564cdc3818f1d06ed000e001801b0052072404f402981da006c014809f00e206a2014c01b005200c422882bd0486091413680410eaa508cae083bd013e10d49ac857d2926002402283eb0006214c10c8843034217a41dd40458062567c04f844d07de1144ae081690006086401d80951886070c02281e7247a0fea022c7f70f96208c6e48d3903520ab419980f72b8a0cb47dc8fb3073204ca020c36b00360d5a01fc2e905da001201cc1c11e6900d601a81771f9900d617a839e806745441748fdc806300c4014801b030500c6226801b06ae027c0018451109a07240d4836f04960afc18f86d90dba0a7c14d867509ee0734269883906b100be14480a6805728140058968801b0034018838b14b6002c057802f0da621ba006c00d005500c60a8800b033d00be017800d02a2246400a838a805f00ac0a89355157d00ae09680ad01362b62013d5ab012100864c5927c800b0024002802b024e009c0a89621000a00ac0578117070a40c2002c00900424504002917f005600bc7a48125025640c47e884c510f500be017803f00424504002917f00561b54277917b109a52cc5a3819d20620a648709165088e02da017c021228200148bf8fd1035204843cf9030804345048bc812f1fa204a481881310071001621680211e924504017812b1fa2049481880bd000a012401580e8805f049c8a0802f005645943bd80211e92450401780050d6a009c36c829b04a64382013d165088e4502010c005004200c456f4021804e4384019806122820084889868103520014021802b0892145c23e849522f645cc306817506c1009e00282290042) (ReplayFast.packedGroup 6 0xe6002803505a2128401682fb223e44742428f28806b12840168035007200f47984039890612247974035894200d40164015803600540178060802b0004022802d000200e400284f501b247cc00a8010807300042de801b00ae00bc0a795a10b9e015429580e10031005600a848300bd00d68a78f33090a452a011c02f0069006e0178035009227841ab862d0352015c017802d23e6008c00d803b009a00e40cd800f008d01360179358807300bc3b589e10c5a05bc33181ac8037120c243801b029e00e40024049805e013402b814d005e1614061804901ae0d243a9875102de1b8402cc62300fa0b1a02bc097000101360608166802b0014026801505ba3c9a026d1771fb60b7488f403f8006136400e81dd016d00de01b8000806b498c0004023804600d401f913a807706ac01f80d11f9d00e601c81c1038d00d6011803f05ea4532017c5b10001008e7d98fd905d63f2a00acfd71dfa3f6c25080728027155c016400986720006004870300020954004400180121c0c9c580130d5a25dc2b5856f002a01dc000938b0d5a1a9c4bb895306960d34133807513460d4c05040018012004c4bb86ad27161c0c00a856b0ac2118c15b80790172000200ac5610ade0d3c1ad837a8027564c004c0df0012336402a8013005e008c0358553006a02c405a80e700ca016c00a9739195100d60098cd9005e00d2011c02300a9004e4dc80c500260ea43c5832b007621347bc40139372023403240098026002402a82c30f1601341f18052809b0024161878b00c9008e00583ca8027015406f874f00260134011800b05160ea43c58bad27be0bcc02c80632c16038c017800301f64044b4690648047037c02b802301c5015e02b804d845208b4045401392ee096491b86c9046e1c9c93a8013009901d630e865f04a20c040814027813a009a034ce0b090e3822028c0051bc60ba41c8403da292121c8a74025835a0d22002c025000a01446f8803d004a0014028807507f1018e052800b17c501460348005004a002427a801f00c601440248ce701de198c05f89c12df216f429585c90d0e026c16d4051804a002403484f5000a02bc01682fb0146008413a8051090a0b3c857407589de0022002c00500d32134012400582961b74012800504ca1612002c00502960094034808904c501a60319403058d00160a58005004a00b4034804923e6028c16a813900a23c8a034c02d004a0e84086806909125af40e540698742001404780a280a34434242910e804b002401284f5014d0096064802d00a2009400280950036028c24282ed1f95014601289e1014e0144317806903aa0022034c069004a278413180a702a619d404c4069804a47cc4f0402581520adc01291f3004a00b405480690022021406a848700e9009601280a709e20022034c6d7004b01a405482b70c5201dc03d802501d206b4330802c81d3033c05180d5090a01d677d82d31e45009603486d10152033c03d80c9005a028c012826d00ea121406acfcb05a64432012c07b019200b4051806901520adc0538077001221f4ad092912df2013c012836b00ba127c57340c9814e03542d8800880f701a405482b704c619d48f94069814e054c05482b70c5201ec588807700c601448f987d903fe157c45d8069035a1d9c14b8179019203b2072c0d7064d02a605480a7029603660a982950dbd03569318008815f2a1c00440a9814e0c8ca9140a7800605f405381a9018e076c00440a7800605f40538323056d029e00180a9014e0a1c36b8011001213bc01691f3010a121c0958fca8153000c191817c814f3cb477d833f01b20192042cf2d010a44fa04acf2d05da3bea049d39925720d5a048c00301b203ac19c8be080bb159caee805c811f04341738485215d0216243913a80c71284031802c80fb198c0f24073890e00b2030c2b71bea01cc070400d8092339c0cd85ed0e164dfc1b381bc80070034001811101d1000e1068061010a000c03e832a810b018404280a90126035402a4085810a029a046c00306550216005890514ba06440fb407d815e002c52e890500260be40fb4071814e01f404a4057a7be0162017c02f002500d619593df03f2130400f8076805f1e0c0178425006a015c048808d011d015e01a878300ae021403884f327be00241f180e480af00d40468064806b00bc212803500162ecc3c180570016254407a4035801600bc212803501e203cc4aa80f481e703cc07a804f045e08ac1168335049e430a07ac24909e60392079c24902fe500c0d9846a81e30924279894f01cb25dc02c86dc806b1094005803501ca1e2c02a856b031103963c18056806b1e0c0d38008805f00bc3c180e505e500be017878b251a0152017c5c500e20bca014cae50016025200ec0290d8e0074b1084e9075a14bc178402b801a00ac016401d805e00742c2402f8b6200bc114801d09d20d5c4bc862d060d00be01a80f1020e00bc02480ee805f00d4017801d09d20262078c035005e0074274817501331b6c14a81a88007000c04c40ed8006081a075c003023102be00180ae81d3000c0a840938006024a02ec00300b9039e001818a81cb000c09a40e38006075a06dc00301b5037e0018aca81bb000c99640d7800614f2069c003265d0316001821c817b000c10f40bb8006369a05bc0031b3d02d60018d5a8163))) (q (ReplayFast.packedGroup 5 0x39c00880010016004c05d86b7001e06fa009c00b01690046000800b003a02da006c00b0002007405b80290002003400580b501761c5c207800f0d6e1dd447a88f7110a492c0d2800701cd003e3a4800512f100360188000800f26b454380130005001600a884d0036000400a8005001a00443458193001e005c0038a870155001e0178015001a00442de8021000e02b402a8019003e008c3a78761012201ba011c68b0326032c1258327071a0ba47054019805e0054002800d00221a2c0c980190ba602b402a81b10b7a008400383b50ec209fc193401f80220034010802f0e6a008c1748ea5003e0aea011c00700220034010802f00de37fc00fc76101c900662b28569040100460088007004200bc3b480190e060152008c007056e18a400280430336008403b87530ea21d8417f8082801b00840038077000a00bc3aa80110086007c006801700460e541b592b08047074406b86290086066c14c80770d1603342d285370da606ba006c005000e01dc00886290086066c013834d0042001c00a800d2dbe020a00fc02b000e0054011801f000100ae3aa834d0196033401b4023819e06dc17482d11f41007e543801e8043001c002802f0069007e01f802c801b02f40334005805e00140b7801f0ed657241ab87530eaa1d44377803300b2000400686d9003a059200fc005003700bc1d781a8800b0014008c02f00c2001e00a884c800b00544268007000a006c1218001150e00b4049801f013e004200fc01b048600540038229005e00045438093005a0b0400e80d719ca0d3406580e106c6014404880688037006c543800080371ab40cd800f000e0054001802d003e1c0c0278055067a01fc036400784521a9c00a8003005e1b5c0108ce7000e006c15a8323000a021c0158000803f001400a8003005e1da411f804f00fe021a00dc5f50dfa0a8200ac02f0036005400f80770042005400d801f005e008c01ac2c900c1008e00d8001150e015c10880150dae00b402786a7003e054c01a80c70046064a01ac005010e02040144023800a005400d86d7005e000496a8a870a4a191402b821104160374231802d01a6007c9598023056e017c043836b090a01740e940238036000401780570422082c069852b0b7a038200fc02f0036005400f822919ce008635386630301007e00d801500ae053401183f9005a052400f86450cc6013c17d827500420974395848504f2427200fc01f003600bc3538180804b007400040158036015c00a814d029200d41fc804b0c4e2064159853b08e6007c0178024806b015c00a8149000a053400d84a1005a00d4168803905f63c9c24184891e49) (q (ReplayFast.packedGroup 2 0x192002c00512ed001e0fa80ba8007002c0018025016d000e00080db000e000c27a800512ee25e409d83570dba1d440804007801a002c08e80310176003c00289b5150e001c9898053005a221c03880ff09b21f3423a8055097e013a007c00b006202ec07381c301660102006c00100620034000856924f6) (ReplayFast.packedGroup 0 0x6000400480050716001a001c05b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36835 : (runProg 6 (evenMask 217) (s36835,get4 s36835 0) p36835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7091,(R u1 Z3 1)⟩,⟨Z776,Z4570,Z776,Z776⟩,⟨Z1581,Z5211,Z1581,Z1581⟩,⟨(R u113 Z2518 113),(R Z6065 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z161,Z3682,Z7406,Z161⟩,⟨Z999,Z4801,Z999,Z999⟩,⟨Z1844,(R (R Z5374 u38 38) u102 102),Z1844,Z1844⟩,⟨(R u49 Z2694 49),Z6374,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z324,Z3892,(R (R Z7588 u92 92) u94 94),Z324⟩,⟨(R (R Z1143 u88 88) u94 94),Z4940,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5496,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2984 126),(R Z6736 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4222 u38 38) u102 102),(R Z7792 u94 94),(R Z507 u78 78)⟩,⟨Z1365,(R Z5077 u78 78),Z1365,Z1365⟩,⟨(R u45 Z2309 45),Z5716,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3262 u128 128),(R Z6934 u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7120,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4640 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,Z5248,Z1610,Z1610⟩,⟨(R u113 Z2551 113),(R Z6136 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z184,Z3756,(R Z7429 u88 88),Z184⟩,⟨(R (R Z1036 u88 88) u92 92),Z4838,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1886,Z5411,Z1886,Z1886⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z6442,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z356,Z4038,Z7623,Z356⟩,⟨Z1161,Z4961,Z1161,Z1161⟩,⟨(R u43 Z2213 43),(R Z5539 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z6806 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z565,Z4303,Z565,Z565⟩,⟨Z1418,(R (R Z5104 u78 78) u87 87),Z1418,Z1418⟩,⟨(R u109 Z2326 109),(R (R Z5762 u38 38) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R Z7215 u88 88),(R u65 Z63 65)⟩,⟨Z922,Z4740,Z922,Z922⟩,⟨Z1636,(R (R Z5286 u38 38) u102 102),Z1636,Z1636⟩,⟨(R u113 Z2603 113),Z6218,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R Z7492 u94 94),(R u65 Z226 65)⟩,⟨Z1078,Z4867,Z1078,Z1078⟩,⟨Z2026,Z5448,Z2026,Z2026⟩,⟨(R u120 Z2815 120),(R (R Z6536 u92 92) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z383,Z4104,(R (R Z7656 u88 88) u94 94),Z383⟩,⟨Z1218,Z5001,Z1218,Z1218⟩,⟨(R u107 Z2239 107),(R Z5567 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6848 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z618,Z4368,Z618,Z618⟩,⟨Z1468,(R Z5138 u78 78),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5823 u38 38) u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,(R (R Z6992 u92 92) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7323 u16 16) u94 94),(R u65 Z115 65)⟩,⟨Z982,(R Z4767 u78 78),Z982,Z982⟩,⟨(R Z1756 u38 38),(R Z5333 u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u120 Z2660 120),(R Z6302 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z273 u38 38),Z3849,(R Z7535 u94 94),(R Z273 u38 38)⟩,⟨Z1105,(R (R Z4907 u78 78) u87 87),Z1105,Z1105⟩,⟨(R Z2074 u56 56),(R (R Z5473 u38 38) u102 102),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6594 u94 94),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4166 u78 78),(R (R Z7735 u92 92) u94 94),(R u65 Z437 65)⟩,⟨(R u90 Z1287 90),Z5036,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2271 107),Z5669,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3189 126),Z6888,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨Z1522,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1522,Z1522⟩,⟨(R u49 Z2495 49),Z5978,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,Z7029,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7098 u94 94),(R u1 Z12 1)⟩,⟨Z811,Z4588,Z811,Z811⟩,⟨Z1587,Z5215,Z1587,Z1587⟩,⟨(R u49 Z2523 49),Z6074,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z166,Z3690,Z7415,Z166⟩,⟨Z1003,(R (R Z4805 u38 38) u102 102),Z1003,Z1003⟩,⟨Z1856,Z5381,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6394,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,Z3982,(R Z7595 u92 92),Z331⟩,⟨Z1149,Z4946,Z1149,Z1149⟩,⟨Z2176,Z5507,Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R (R Z6770 u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4242,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R Z5081 u78 78),Z1385,Z1385⟩,⟨(R u109 Z2313 109),(R (R Z5727 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3274 64),Z6942,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7137 u94 94),Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1619 u87 87),Z5255,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2555 113),(R Z6170 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z188,Z3761,(R (R Z7444 u92 92) u94 94),Z188⟩,⟨(R (R Z1040 u88 88) u92 92),Z4846,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1890,(R Z5421 u87 87),Z1890,Z1890⟩,⟨(R u120 Z2764 120),(R (R Z6458 u88 88) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,(R Z4052 u78 78),(R Z7640 u88 88),Z363⟩,⟨Z1168,(R Z4970 u87 87),Z1168,Z1168⟩,⟨(R u43 Z2225 43),(R Z5545 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z6813,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4328,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1422,(R (R Z5108 u78 78) u87 87),Z1422,Z1422⟩,⟨(R u45 Z2330 45),Z5769,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3587,(R (R Z7248 u92 92) u94 94),(R u65 Z67 65)⟩,⟨(R u90 Z927 90),Z4748,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1646 u16 16),Z5293,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2613 113),(R Z6242 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R Z7504 u88 88),(R u65 Z233 65)⟩,⟨Z1093,Z4875,Z1093,Z1093⟩,⟨Z2041,Z5455,Z2041,Z2041⟩,⟨(R u120 Z2821 120),(R Z6550 u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,Z4120,(R Z7667 u88 88),Z390⟩,⟨(R Z1225 u56 56),Z5009,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2243 43),(R Z5576 u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R Z6852 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R Z4388 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1489,(R Z5145 u78 78),Z1489,Z1489⟩,⟨Z2474,(R (R Z5831 u38 38) u102 102),Z2474,Z2474⟩,⟨Z3394,(R Z7001 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R (R Z7335 u16 16) u88 88),(R u65 Z125 65)⟩,⟨Z986,Z4774,Z986,Z986⟩,⟨Z1781,(R Z5339 u87 87),Z1781,Z1781⟩,⟨(R u120 Z2665 120),(R Z6316 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3863,Z7561,(R (R Z295 u78 78) u102 102)⟩,⟨Z1109,(R Z4915 u78 78),Z1109,Z1109⟩,⟨(R u120 Z2083 120),Z5478,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2928 113),Z6654,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R Z4178 u78 78),(R (R Z7739 u92 92) u94 94),Z459⟩,⟨(R u90 Z1341 90),Z5048,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2275 107),(R (R Z5681 u38 38) u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6898,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4516,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5184 u78 78),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2505 49),(R Z5994 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R Z7055 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7108 u88 88) u92 92),(R u65 Z21 65)⟩,⟨Z821,(R (R Z4624 u38 38) u102 102),Z821,Z821⟩,⟨Z1591,Z5221,Z1591,Z1591⟩,⟨(R u49 Z2527 49),Z6110,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3710,Z7419,Z175⟩,⟨Z1007,(R Z4815 u87 87),Z1007,Z1007⟩,⟨Z1874,Z5389,Z1874,Z1874⟩,⟨(R u113 Z2720 113),(R Z6410 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z3994 u87 87),(R Z7600 u94 94),(R Z347 u87 87)⟩,⟨Z1153,(R Z4952 u87 87),Z1153,Z1153⟩,⟨Z2198,(R Z5525 u87 87),Z2198,Z2198⟩,⟨(R u43 Z3005 43),(R Z6784 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4268,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,(R Z5087 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z5740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z6950 u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R Z7141 u94 94),(R u1 Z39 1)⟩,⟨Z883,Z4706,Z883,Z883⟩,⟨(R Z1623 u87 87),Z5263,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2574,(R Z6186 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z192,Z3765,(R Z7455 u94 94),Z192⟩,⟨Z1057,Z4854,Z1057,Z1057⟩,⟨(R Z1939 u102 102),(R Z5426 u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6478 u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z372,Z4064,(R (R Z7646 u88 88) u92 92),Z372⟩,⟨Z1203,(R Z4976 u87 87),Z1203,Z1203⟩,⟨(R u107 Z2229 107),(R (R (R Z5551 u38 38) u87 87) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3065 64),(R Z6823 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z602,Z4336,Z602,Z602⟩,⟨Z1432,(R (R Z5114 u78 78) u87 87),Z1432,Z1432⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5790 u38 38) u102 102),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3359,(R Z6974 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,(R (R Z7295 u16 16) u88 88),(R u65 Z71 65)⟩,⟨Z953,(R (R Z4754 u78 78) u87 87),Z953,Z953⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),Z5304,(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2626,(R (R Z6254 u16 16) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z247,Z3820,(R Z7513 u94 94),Z247⟩,⟨Z1097,(R (R Z4880 u38 38) u102 102),Z1097,Z1097⟩,⟨Z2047,Z5463,Z2047,Z2047⟩,⟨(R u120 Z2867 120),(R Z6574 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4142 u78 78),(R Z7674 u88 88),(R Z400 u88 88)⟩,⟨(R Z1275 u26 26),Z5015,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2247 43),Z5654,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6858,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4404 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1507,(R Z5154 u78 78),Z1507,Z1507⟩,⟨Z2483,Z5856,Z2483,Z2483⟩,⟨Z3412,(R Z7005 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7365 u16 16) u94 94),(R u65 Z130 65)⟩,⟨Z991,(R Z4785 u87 87),Z991,Z991⟩,⟨(R u107 Z1815 107),Z5358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2671 120),Z6336,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3880,(R Z7570 u88 88),(R (R Z299 u78 78) u102 102)⟩,⟨Z1113,Z4922,Z1113,Z1113⟩,⟨Z2093,(R (R Z5483 u38 38) u102 102),Z2093,Z2093⟩,⟨(R (R Z2968 u26 26) u62 62),Z6682,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),Z4196,(R Z7777 u94 94),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z5059 u78 78) u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2294,Z5688,Z2294,Z2294⟩,⟨Z3211,(R Z6908 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z756,Z4534,Z756,Z756⟩,⟨Z1573,Z5198,Z1573,Z1573⟩,⟨(R u113 Z2509 113),(R Z6040 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,Z7069,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R Z7113 u88 88),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),(R (R Z4632 u38 38) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1602,(R (R (R Z5227 u38 38) u87 87) u102 102),Z1602,Z1602⟩,⟨(R u49 Z2531 49),Z6126,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3721,(R (R Z7425 u88 88) u94 94),Z179⟩,⟨Z1018,(R Z4819 u87 87),Z1018,Z1018⟩,⟨Z1882,(R (R Z5396 u38 38) u102 102),Z1882,Z1882⟩,⟨Z2734,Z6426,Z2734,Z2734⟩⟩,⟨⟨(R Z351 u87 87),Z4010,Z7609,(R Z351 u87 87)⟩,⟨Z1157,Z4957,Z1157,Z1157⟩,⟨Z2204,(R Z5531 u87 87),Z2204,Z2204⟩,⟨(R u107 Z3028 107),(R Z6796 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4284 u38 38) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),(R (R (R Z5094 u38 38) u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5753 u38 38) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,(R Z6961 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,Z7189,(R u1 Z43 1)⟩,⟨(R Z907 u26 26),Z4734,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1629 64),Z5270,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2587 49),Z6202,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7459 u94 94),(R u1 Z200 1)⟩,⟨Z1067,(R (R Z4860 u38 38) u102 102),Z1067,Z1067⟩,⟨Z2018,Z5444,Z2018,Z2018⟩,⟨(R Z2809 u56 56),Z6510,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4090 u38 38) u102 102),(R (R Z7652 u88 88) u94 94),(R Z378 u16 16)⟩,⟨Z1209,(R (R Z4994 u38 38) u102 102),Z1209,Z1209⟩,⟨(R u107 Z2234 107),(R (R (R Z5561 u38 38) u87 87) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3080,Z6833,Z3080,Z3080⟩⟩,⟨⟨(R Z614 u92 92),Z4348,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1437 u26 26),(R Z5132 u78 78),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5810,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3378,(R Z6978 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3604,(R (R Z7310 u16 16) u92 92),(R u1 Z92 1)⟩,⟨Z960,(R Z4759 u78 78),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5329 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2651 u56 56),(R Z6282 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z261,Z3842,(R Z7531 u94 94),Z261⟩,⟨Z1101,Z4902,Z1101,Z1101⟩,⟨Z2056,Z5467,Z2056,Z2056⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6584 u94 94),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4150 u78 78),(R Z7683 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1281 90),(R (R Z5030 u38 38) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2251 43),Z5662,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),Z6871,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4480,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (R Z5165 u38 38) u78 78) u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2490 49),Z5962,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,Z7018,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z148,Z3654,Z7398,Z148⟩,⟨Z995,Z4794,Z995,Z995⟩,⟨(R u107 Z1828 107),(R (R Z5365 u38 38) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,Z6358,Z2678,Z2678⟩⟩,⟨⟨Z309,Z3886,(R Z7574 u88 88),Z309⟩,⟨Z1128,Z4931,Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5489,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2976 90),(R Z6719 u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4208,(R Z7783 u94 94),(R u90 Z495 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5070 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2301 45),Z5701,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3255,(R (R Z6922 u16 16) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z772,Z4552,Z772,Z772⟩,⟨Z1577,Z5205,Z1577,Z1577⟩,⟨(R u113 Z2514 113),Z6052,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7085 u92 92),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z7092,(R u1 Z4 1)⟩,⟨Z808,Z4572,Z808,Z808⟩,⟨Z1582,Z5212,Z1582,Z1582⟩,⟨(R u113 Z2519 113),(R Z6066 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z162,Z3683,(R Z7411 u88 88),Z162⟩,⟨Z1000,Z4802,Z1000,Z1000⟩,⟨Z1849,Z5376,Z1849,Z1849⟩,⟨(R u49 Z2700 49),Z6382,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z325,Z3976,(R Z7591 u92 92),Z325⟩,⟨(R Z1144 u88 88),Z4941,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5498,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z6739 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z512,(R (R Z4224 u38 38) u102 102),Z7797,Z512⟩,⟨Z1369,(R Z5078 u78 78),Z1369,Z1369⟩,⟨(R u45 Z2310 45),Z5724,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,(R Z6937 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,Z7125,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4646 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R (R Z5250 u38 38) u102 102),Z1611,Z1611⟩,⟨(R u113 Z2552 113),Z6138,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,Z3758,(R Z7430 u88 88),Z185⟩,⟨(R (R Z1037 u88 88) u92 92),Z4839,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1887,Z5416,Z1887,Z1887⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z6450 u88 88),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z357,Z4040,Z7628,Z357⟩,⟨Z1164,Z4963,Z1164,Z1164⟩,⟨(R u43 Z2214 43),(R Z5541 u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z6809 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,Z4310,Z579,Z579⟩,⟨Z1419,(R (R Z5105 u78 78) u87 87),Z1419,Z1419⟩,⟨(R u109 Z2327 109),(R (R Z5763 u38 38) u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3327,Z6966,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3583,(R Z7218 u94 94),(R u65 Z64 65)⟩,⟨(R u90 Z923 90),Z4741,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u64 Z1638 64),(R (R Z5287 u38 38) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2604 113),Z6222,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R Z7501 u88 88),(R u65 Z227 65)⟩,⟨(R Z1089 u87 87),(R (R Z4868 u38 38) u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2029,Z5449,Z2029,Z2029⟩,⟨(R u120 Z2816 120),(R Z6538 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z384,Z4110,(R (R Z7657 u88 88) u94 94),Z384⟩,⟨Z1222,Z5002,Z1222,Z1222⟩,⟨(R u107 Z2240 107),(R Z5569 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3102 u92 92),(R Z6849 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4375 u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1471,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5825 u38 38) u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3390,(R Z6996 u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7328 u16 16),(R u65 Z116 65)⟩,⟨(R Z983 u87 87),Z4768,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1778 u102 102),(R Z5334 u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2661 120),(R Z6304 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z276,Z3854,(R Z7536 u94 94),Z276⟩,⟨Z1106,(R Z4910 u78 78),Z1106,Z1106⟩,⟨(R (R Z2075 u38 38) u56 56),Z5474,(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨Z2893,Z6610,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),(R Z4168 u78 78),(R (R Z7736 u92 92) u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1290 90),Z5042,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2272 107),(R (R Z5672 u38 38) u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3201 126),(R Z6889 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4510,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1527,(R Z5173 u78 78),Z1527,Z1527⟩,⟨(R u49 Z2496 49),(R Z5982 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3437,(R Z7041 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7101,(R u1 Z18 1)⟩,⟨Z812,(R (R Z4592 u38 38) u102 102),Z812,Z812⟩,⟨Z1588,Z5216,Z1588,Z1588⟩,⟨(R u49 Z2524 49),Z6082,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z167,Z3696,Z7416,Z167⟩,⟨Z1004,Z4806,Z1004,Z1004⟩,⟨Z1859,(R (R Z5382 u38 38) u102 102),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z6402 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z333,Z3984,(R Z7597 u94 94),Z333⟩,⟨Z1150,Z4947,Z1150,Z1150⟩,⟨Z2177,(R Z5521 u87 87),Z2177,Z2177⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6779,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4244,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5082 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2314 109),(R (R Z5729 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3283 64),Z6944,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,(R Z7138 u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4684,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1620 u87 87),Z5257,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2556 113),Z6174,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z189,Z3762,(R Z7448 u92 92),Z189⟩,⟨(R (R Z1041 u88 88) u92 92),Z4848,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z1905 45),(R (R (R Z5423 u38 38) u87 87) u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u126 Z2769 126),(R (R Z6460 u88 88) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z365,Z4054,(R (R (R Z7643 u88 88) u92 92) u94 94),Z365⟩,⟨Z1169,(R (R (R Z4971 u38 38) u87 87) u102 102),Z1169,Z1169⟩,⟨(R u107 Z2226 107),(R Z5546 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,(R (R Z6819 u88 88) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z590 u16 16),Z4330,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1423,(R (R Z5109 u78 78) u87 87),Z1423,Z1423⟩,⟨(R u45 Z2333 45),Z5778,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R Z6971 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7261 u94 94),(R u65 Z68 65)⟩,⟨Z932,Z4750,Z932,Z932⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5298,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2614 113),(R Z6244 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R Z7507 u88 88),(R u65 Z237 65)⟩,⟨(R Z1094 u87 87),(R (R Z4876 u38 38) u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2043,(R (R Z5456 u38 38) u102 102),Z2043,Z2043⟩,⟨Z2827,(R Z6558 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z392,(R Z4124 u78 78),(R Z7668 u88 88),Z392⟩,⟨(R Z1226 u56 56),Z5011,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2244 43),(R Z5578 u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),(R Z6853 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4390 u38 38) u87 87) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1490,(R Z5147 u78 78),Z1490,Z1490⟩,⟨Z2476,(R (R Z5836 u38 38) u102 102),Z2476,Z2476⟩,⟨Z3395,(R Z7002 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R (R Z7353 u16 16) u92 92) u94 94),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R (R Z4776 u38 38) u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1782 u102 102),Z5352,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2666 120),Z6318,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z296 u102 102),Z3866,(R Z7567 u88 88),(R Z296 u102 102)⟩,⟨Z1110,(R Z4916 u78 78),Z1110,Z1110⟩,⟨Z2084,Z5480,Z2084,Z2084⟩,⟨(R u113 Z2934 113),Z6662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,(R Z4180 u78 78),(R Z7772 u94 94),Z466⟩,⟨(R u90 Z1342 90),Z5050,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2276 107),(R (R Z5682 u38 38) u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),Z6903,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z750,Z4520,Z750,Z750⟩,⟨(R (R Z1542 u26 26) u62 62),(R Z5186 u78 78),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u113 Z2506 113),Z5998,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R (R Z7059 u16 16) u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R (R Z7109 u88 88) u94 94),(R u65 Z22 65)⟩,⟨Z822,(R (R Z4626 u38 38) u102 102),Z822,Z822⟩,⟨Z1592,(R Z5223 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2528 49),Z6114,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3715,Z7420,Z176⟩,⟨Z1008,(R Z4816 u87 87),Z1008,Z1008⟩,⟨Z1875,(R (R Z5391 u38 38) u102 102),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R Z6414 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z348,(R Z3996 u87 87),(R Z7601 u94 94),Z348⟩,⟨Z1154,Z4954,Z1154,Z1154⟩,⟨Z2201,(R Z5526 u87 87),Z2201,Z2201⟩,⟨(R u43 Z3009 43),Z6788,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4274,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,(R (R Z5088 u78 78) u87 87),Z1404,Z1404⟩,⟨(R u109 Z2319 109),Z5744,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z6956,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R Z7142 u94 94),(R u1 Z40 1)⟩,⟨(R Z904 u26 26),Z4708,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1624 u87 87),Z5265,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2575,Z6190,Z2575,Z2575⟩⟩,⟨⟨Z193,Z3769,(R Z7456 u94 94),Z193⟩,⟨Z1063,Z4856,Z1063,Z1063⟩,⟨Z1996,(R Z5428 u87 87),Z1996,Z1996⟩,⟨(R u126 Z2778 126),(R Z6480 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4068 u87 87),(R (R Z7647 u88 88) u92 92),(R Z374 u16 16)⟩,⟨Z1204,(R Z4978 u87 87),Z1204,Z1204⟩,⟨(R u107 Z2230 107),(R Z5553 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R Z6824 u88 88),Z3067,Z3067⟩⟩,⟨⟨Z604,(R (R Z4338 u38 38) u102 102),Z604,Z604⟩,⟨Z1433,(R Z5127 u78 78),Z1433,Z1433⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5791 u38 38) u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3372,(R Z6975 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3601,(R (R Z7298 u16 16) u94 94),Z88⟩,⟨Z957,(R Z4756 u78 78),Z957,Z957⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5306,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R (R Z6258 u16 16) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z249,Z3823,(R (R Z7522 u92 92) u94 94),Z249⟩,⟨Z1098,(R (R Z4882 u38 38) u102 102),Z1098,Z1098⟩,⟨Z2048,Z5464,Z2048,Z2048⟩,⟨(R u120 Z2869 120),(R Z6578 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4144 u78 78),(R Z7678 u88 88),(R Z402 u88 88)⟩,⟨(R Z1276 u26 26),Z5018,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z5655 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6863,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4410 u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1513 u94 94),(R Z5156 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2484 u128 128),Z5954,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3413,(R Z7006 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R (R Z7366 u16 16) u94 94),Z139⟩,⟨Z992,Z4788,Z992,Z992⟩,⟨(R u107 Z1818 107),Z5360,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2672 120),Z6338,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z300,Z3881,(R Z7571 u88 88),Z300⟩,⟨Z1114,Z4925,Z1114,Z1114⟩,⟨(R u120 Z2094 120),(R (R Z5485 u38 38) u102 102),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6713,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4198 u87 87),(R Z7778 u94 94),(R Z483 u26 26)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5061 u78 78),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u45 Z2298 45),Z5693,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3220 64),(R Z6917 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨Z1574,(R (R Z5200 u38 38) u102 102),Z1574,Z1574⟩,⟨(R u113 Z2511 113),Z6042,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7070 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7114 u88 88),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),(R (R Z4637 u38 38) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1604,(R Z5230 u87 87),Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R Z6130 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3724,(R Z7426 u88 88),Z180⟩,⟨Z1019,(R Z4821 u87 87),Z1019,Z1019⟩,⟨Z1883,Z5398,Z1883,Z1883⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z6430,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z352 u87 87),Z4012,Z7612,(R Z352 u87 87)⟩,⟨Z1158,(R (R Z4958 u38 38) u102 102),Z1158,Z1158⟩,⟨Z2205,(R Z5532 u87 87),Z2205,Z2205⟩,⟨(R u107 Z3031 107),(R Z6797 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4294,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1410 u92 92),(R Z5097 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),Z5755,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3322,(R Z6962 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7193 u94 94),(R u1 Z44 1)⟩,⟨(R Z908 u26 26),Z4735,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1630,Z5274,Z1630,Z1630⟩,⟨(R u49 Z2588 49),Z6206,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,Z7475,(R u1 Z206 1)⟩,⟨Z1068,Z4861,Z1068,Z1068⟩,⟨Z2020,Z5445,Z2020,Z2020⟩,⟨(R Z2810 u56 56),Z6514,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4092 u38 38) u102 102),(R (R Z7653 u88 88) u94 94),(R Z379 u16 16)⟩,⟨Z1212,Z4995,Z1212,Z1212⟩,⟨(R u107 Z2235 107),(R (R (R Z5563 u38 38) u87 87) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3092,(R (R Z6839 u92 92) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R Z615 u92 92),Z4350,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u26 26),(R Z5133 u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5817 u38 38) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3380,(R Z6979 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7311 u16 16) u94 94),(R u1 Z100 1)⟩,⟨Z970,(R (R (R Z4760 u38 38) u78 78) u102 102),Z970,Z970⟩,⟨Z1731,(R Z5330 u87 87),Z1731,Z1731⟩,⟨(R Z2653 u56 56),Z6294,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z268,Z3843,(R Z7532 u94 94),Z268⟩,⟨Z1102,(R Z4904 u78 78),Z1102,Z1102⟩,⟨Z2058,Z5468,Z2058,Z2058⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6586 u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z406,(R Z4152 u78 78),(R Z7701 u94 94),Z406⟩,⟨(R u90 Z1283 90),(R (R Z5031 u38 38) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2252 43),(R (R Z5664 u38 38) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3147 109),Z6872,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4484 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (R Z5166 u38 38) u78 78) u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2491 49),(R Z5966 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3420,Z7022,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3656,(R Z7399 u88 88),Z158⟩,⟨Z996,Z4796,Z996,Z996⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨Z2681,(R Z6362 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z310,Z3888,(R Z7575 u88 88),Z310⟩,⟨Z1131,Z4934,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5491,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2978 126),(R Z6722 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u90 Z499 90),Z4210,(R Z7787 u94 94),(R u90 Z499 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5072 u78 78),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z5709 u38 38) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3258 u128 128),(R (R Z6923 u16 16) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4558 u38 38) u102 102),Z773,Z773⟩,⟨Z1578,Z5207,Z1578,Z1578⟩,⟨(R u113 Z2515 113),(R Z6054 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7086 u94 94),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R Z7095 u88 88),(R u1 Z8 1)⟩,⟨Z809,Z4578,Z809,Z809⟩,⟨Z1584,Z5213,Z1584,Z1584⟩,⟨(R u113 Z2520 113),(R Z6067 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z164,Z3684,(R Z7413 u92 92),Z164⟩,⟨Z1001,Z4803,Z1001,Z1001⟩,⟨Z1850,Z5377,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6386,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R Z3978 u78 78),(R Z7592 u92 92),Z328⟩,⟨(R (R Z1145 u88 88) u94 94),Z4942,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2155,Z5500,Z2155,Z2155⟩,⟨(R u90 Z2987 90),Z6742,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u43 Z516 43),Z4234,Z7798,(R u43 Z516 43)⟩,⟨Z1383,(R Z5079 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2311 45),(R (R Z5725 u38 38) u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3270 64),Z6938,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R (R Z7128 u92 92) u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4648 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,Z5252,Z1614,Z1614⟩,⟨(R u113 Z2553 113),Z6150,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,Z3759,(R Z7431 u88 88),Z186⟩,⟨(R Z1038 u88 88),(R (R Z4841 u38 38) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1888,(R Z5419 u87 87),Z1888,Z1888⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R Z6454 u88 88) u92 92),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z359,Z4046,(R (R Z7634 u88 88) u94 94),Z359⟩,⟨Z1166,Z4965,Z1166,Z1166⟩,⟨(R u43 Z2223 43),(R (R (R Z5543 u38 38) u87 87) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z6811,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4314 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1420,(R (R Z5106 u78 78) u87 87),Z1420,Z1420⟩,⟨(R u109 Z2328 109),(R (R Z5765 u38 38) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z6967,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R (R Z7228 u88 88) u92 92),(R u65 Z65 65)⟩,⟨(R u90 Z924 90),(R (R Z4743 u38 38) u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u64 Z1640 64),(R (R Z5289 u38 38) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2605 113),Z6226,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R (R Z7502 u88 88) u92 92),(R u65 Z231 65)⟩,⟨(R Z1090 u87 87),Z4871,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2032,Z5451,Z2032,Z2032⟩,⟨(R u120 Z2818 120),(R Z6542 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z386,Z4112,(R (R Z7658 u88 88) u94 94),Z386⟩,⟨(R Z1223 u56 56),Z5003,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u107 Z2241 107),(R Z5572 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6850 u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4380 u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1487,(R Z5141 u78 78),Z1487,Z1487⟩,⟨Z2435,(R (R Z5827 u38 38) u102 102),Z2435,Z2435⟩,⟨Z3392,(R Z6997 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R (R Z7333 u16 16) u88 88) u92 92),(R u65 Z117 65)⟩,⟨(R Z984 u87 87),(R Z4770 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1779 u102 102),(R Z5335 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2662,(R Z6310 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z285,Z3860,(R Z7537 u94 94),Z285⟩,⟨Z1107,(R (R (R Z4913 u38 38) u78 78) u102 102),Z1107,Z1107⟩,⟨Z2080,Z5475,Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z6618,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4170 u78 78),(R (R Z7737 u92 92) u94 94),(R u65 Z446 65)⟩,⟨Z1293,Z5044,Z1293,Z1293⟩,⟨(R u107 Z2273 107),Z5679,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z6892 u94 94),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4512,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1533,(R Z5175 u78 78),Z1533,Z1533⟩,⟨(R u49 Z2499 49),Z5986,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3439,(R Z7044 u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7102,(R u65 Z19 65)⟩,⟨Z813,Z4620,Z813,Z813⟩,⟨Z1589,Z5217,Z1589,Z1589⟩,⟨(R u49 Z2525 49),Z6102,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z3707,Z7417,Z172⟩,⟨Z1005,Z4810,Z1005,Z1005⟩,⟨Z1862,Z5383,Z1862,Z1862⟩,⟨(R u113 Z2718 113),(R Z6404 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z3990,(R Z7598 u94 94),Z335⟩,⟨Z1151,Z4949,Z1151,Z1151⟩,⟨Z2178,(R Z5523 u87 87),Z2178,Z2178⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6780,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u43 Z532 43),Z4250,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1398,(R Z5083 u78 78),Z1398,Z1398⟩,⟨(R u109 Z2315 109),(R (R Z5731 u38 38) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z6946,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R Z7139 u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1621,Z5258,Z1621,Z1621⟩,⟨(R u113 Z2557 113),Z6178,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,Z3763,(R Z7453 u94 94),Z190⟩,⟨Z1042,Z4849,Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z5424 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6474 u88 88),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z366,Z4056,(R (R Z7644 u88 88) u92 92),Z366⟩,⟨Z1172,(R Z4972 u87 87),Z1172,Z1172⟩,⟨(R u107 Z2227 107),(R Z5548 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,(R (R Z6820 u88 88) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z591 u16 16),Z4332,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R (R Z5110 u78 78) u87 87),Z1430,Z1430⟩,⟨(R u45 Z2336 45),Z5780,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,(R (R Z6972 u88 88) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7269,(R u65 Z69 65)⟩,⟨Z936,(R Z4752 u78 78),Z936,Z936⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z5300,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2616 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R Z7508 u88 88),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z4877 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2044,Z5459,Z2044,Z2044⟩,⟨Z2830,(R Z6562 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z394,(R Z4132 u78 78),(R Z7669 u88 88),Z394⟩,⟨(R Z1227 u56 56),Z5012,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2245 43),(R Z5580 u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3124 45),Z6856,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4392 u38 38) u87 87) u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1503,Z1503⟩,⟨Z2479,Z5846,Z2479,Z2479⟩,⟨Z3399,(R Z7003 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z7354 u16 16) u92 92),(R u65 Z127 65)⟩,⟨Z989,Z4779,Z989,Z989⟩,⟨Z1784,Z5353,Z1784,Z1784⟩,⟨(R u120 Z2667 120),Z6330,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3868,(R (R Z7568 u88 88) u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨Z1111,(R Z4918 u78 78),Z1111,Z1111⟩,⟨(R u120 Z2085 120),(R (R Z5481 u38 38) u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,Z6666,Z2942,Z2942⟩⟩,⟨⟨Z472,(R Z4188 u78 78),(R Z7773 u94 94),Z472⟩,⟨(R u90 Z1343 90),Z5055,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2277 107),(R (R Z5684 u38 38) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z6904,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z752,(R (R Z4522 u38 38) u102 102),Z752,Z752⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5194 u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2507 113),Z6010,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R Z7062 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7110 u88 88),(R u65 Z23 65)⟩,⟨Z823,(R (R Z4628 u38 38) u102 102),Z823,Z823⟩,⟨Z1599,(R Z5224 u87 87),Z1599,Z1599⟩,⟨(R u49 Z2529 49),Z6118,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3716,(R Z7423 u88 88),Z177⟩,⟨Z1009,(R Z4817 u87 87),Z1009,Z1009⟩,⟨Z1876,(R (R Z5392 u38 38) u102 102),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R Z6416 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4002,(R Z7602 u94 94),(R Z349 u87 87)⟩,⟨Z1155,Z4955,Z1155,Z1155⟩,⟨Z2202,(R Z5527 u87 87),Z2202,Z2202⟩,⟨(R u43 Z3016 43),Z6789,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4276,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1407 u92 92),(R Z5090 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),Z5746,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R Z6959 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z7149,(R u1 Z41 1)⟩,⟨(R Z905 u26 26),Z4728,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,Z5267,Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R Z6194 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3774,(R Z7457 u94 94),Z194⟩,⟨Z1064,Z4858,Z1064,Z1064⟩,⟨Z2006,(R Z5430 u87 87),Z2006,Z2006⟩,⟨Z2787,(R Z6494 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z375 u16 16),Z4074,(R (R Z7648 u88 88) u92 92),(R Z375 u16 16)⟩,⟨Z1206,Z4991,Z1206,Z1206⟩,⟨(R u107 Z2232 107),(R (R (R Z5559 u38 38) u87 87) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3070 64),(R Z6825 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z609,(R (R Z4340 u38 38) u102 102),Z609,Z609⟩,⟨(R Z1434 u26 26),(R Z5128 u78 78),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5793 u38 38) u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3373,(R Z6976 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,(R Z7303 u16 16),(R u1 Z89 1)⟩,⟨Z958,(R Z4757 u78 78),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5311,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R (R Z6260 u16 16) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z258,Z3825,(R Z7523 u92 92),Z258⟩,⟨Z1099,Z4895,Z1099,Z1099⟩,⟨Z2049,(R (R Z5465 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u120 Z2872 120),(R Z6580 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4146 u78 78),(R Z7680 u88 88),(R Z403 u88 88)⟩,⟨(R Z1278 u26 26),(R (R Z5021 u38 38) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2249 43),Z5658,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6869,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z688,(R Z4418 u87 87),Z688,Z688⟩,⟨(R Z1514 u94 94),(R (R (R Z5157 u38 38) u78 78) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2485 u128 128),Z5956,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3415,(R Z7007 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R (R Z7367 u16 16) u94 94),Z141⟩,⟨Z993,Z4789,Z993,Z993⟩,⟨(R u107 Z1819 107),Z5362,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2673 120),Z6350,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z307,Z3884,(R Z7572 u88 88),Z307⟩,⟨Z1115,Z4927,Z1115,Z1115⟩,⟨(R u120 Z2095 120),(R (R Z5487 u38 38) u102 102),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6714,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4200 u87 87),(R Z7779 u94 94),(R Z485 u26 26)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R Z5065 u38 38) u78 78) u102 102),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u45 Z2299 45),Z5695,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R Z6919 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z764,Z4544,Z764,Z764⟩,⟨Z1575,Z5201,Z1575,Z1575⟩,⟨(R u113 Z2512 113),Z6044,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7073 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R Z7115 u88 88),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),(R (R Z4638 u38 38) u102 102),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1605,(R Z5232 u87 87),Z1605,Z1605⟩,⟨(R u113 Z2549 113),(R Z6132 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3733,(R Z7427 u88 88),Z181⟩,⟨Z1025,(R Z4823 u87 87),Z1025,Z1025⟩,⟨Z1884,Z5400,Z1884,Z1884⟩,⟨(R (R Z2756 u56 56) u62 62),Z6434,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z353,(R (R Z4020 u38 38) u102 102),Z7613,Z353⟩,⟨Z1159,Z4959,Z1159,Z1159⟩,⟨Z2206,(R (R (R Z5534 u38 38) u87 87) u102 102),Z2206,Z2206⟩,⟨(R u107 Z3033 107),Z6800,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4296,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),(R Z5099 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),Z5758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3324,Z6963,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z7203 u88 88),(R u1 Z45 1)⟩,⟨(R u90 Z920 90),Z4736,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u64 Z1632 64),Z5276,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2591 49),Z6210,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,Z7479,(R u65 Z221 65)⟩,⟨Z1076,Z4863,Z1076,Z1076⟩,⟨Z2021,(R (R Z5446 u38 38) u102 102),Z2021,Z2021⟩,⟨(R Z2811 u56 56),Z6522,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z380,Z4100,(R (R Z7654 u88 88) u94 94),Z380⟩,⟨Z1213,Z4997,Z1213,Z1213⟩,⟨(R u107 Z2237 107),(R (R (R Z5565 u38 38) u87 87) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3099 u128 128),(R Z6842 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4352,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1466,(R Z5135 u78 78),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5820 u38 38) u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3382,(R Z6980 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R Z7312 u16 16),(R u1 Z102 1)⟩,⟨Z971,(R Z4763 u78 78),Z971,Z971⟩,⟨(R Z1754 u38 38),(R Z5331 u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2654 u56 56),Z6298,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z269 u38 38),Z3845,(R Z7533 u94 94),(R Z269 u38 38)⟩,⟨Z1103,(R Z4905 u78 78),Z1103,Z1103⟩,⟨Z2067,Z5470,Z2067,Z2067⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6588 u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4158 u38 38) u78 78) u102 102),(R (R Z7733 u92 92) u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),(R (R Z5033 u38 38) u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2269 107),Z5666,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),(R Z6885 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4492,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1518,(R (R (R Z5167 u38 38) u78 78) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2492 49),Z5970,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3432,Z7023,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3660,(R Z7401 u92 92),Z159⟩,⟨Z997,Z4798,Z997,Z997⟩,⟨Z1837,Z5370,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z6366 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,Z3889,(R Z7576 u88 88),Z320⟩,⟨Z1140,Z4936,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5493,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6725,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u90 Z501 90),Z4212,(R Z7789 u94 94),(R u90 Z501 90)⟩,⟨Z1360,(R (R Z5074 u78 78) u87 87),Z1360,Z1360⟩,⟨(R u45 Z2307 45),Z5712,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3260 u128 128),(R Z6928 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z774,(R (R Z4560 u38 38) u102 102),Z774,Z774⟩,⟨Z1579,(R Z5208 u87 87),Z1579,Z1579⟩,⟨(R u113 Z2516 113),(R Z6056 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,Z7087,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R Z7097 u92 92),(R u1 Z9 1)⟩,⟨Z810,Z4580,Z810,Z810⟩,⟨Z1586,(R (R Z5214 u38 38) u102 102),Z1586,Z1586⟩,⟨(R u113 Z2521 113),(R Z6068 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z165,Z3688,(R Z7414 u94 94),Z165⟩,⟨Z1002,Z4804,Z1002,Z1002⟩,⟨Z1853,Z5379,Z1853,Z1853⟩,⟨(R u113 Z2712 113),Z6390,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,(R Z3980 u78 78),(R Z7593 u92 92),Z330⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4944 u38 38) u102 102),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2175,Z5502,Z2175,Z2175⟩,⟨(R u90 Z2988 90),Z6758,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u43 Z519 43),Z4236,Z7803,(R u43 Z519 43)⟩,⟨Z1384,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1384,Z1384⟩,⟨(R u45 Z2312 45),(R (R Z5726 u38 38) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3271 64),Z6940,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R Z7129 u92 92),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4674,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,Z5253,Z1617,Z1617⟩,⟨(R u113 Z2554 113),Z6158,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,Z3760,(R Z7432 u88 88),Z187⟩,⟨(R Z1039 u92 92),Z4844,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1889,(R Z5420 u87 87),Z1889,Z1889⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z6456 u88 88) u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z360,Z4048,(R Z7635 u88 88),Z360⟩,⟨Z1167,(R Z4967 u87 87),Z1167,Z1167⟩,⟨(R u43 Z2224 43),(R Z5544 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z6812,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4316 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,(R (R (R (R Z5107 u38 38) u78 78) u87 87) u102 102),Z1421,Z1421⟩,⟨Z2329,(R (R Z5767 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3339,Z6968,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3586,(R (R Z7229 u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R u90 Z926 90),Z4746,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1643 64),(R (R Z5291 u38 38) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2612 113),(R Z6238 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R Z7503 u88 88) u94 94),(R u65 Z232 65)⟩,⟨(R Z1091 u87 87),Z4873,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2038,Z5453,Z2038,Z2038⟩,⟨(R u120 Z2819 120),(R Z6546 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z388,Z4118,(R Z7664 u88 88),Z388⟩,⟨(R Z1224 u56 56),(R (R Z5004 u38 38) u102 102),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2242,(R Z5574 u87 87),Z2242,Z2242⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6851 u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4382 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1488,(R Z5143 u78 78),Z1488,Z1488⟩,⟨(R Z2457 u16 16),(R (R Z5829 u38 38) u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3393,(R Z6999 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R (R Z7334 u16 16) u88 88) u94 94),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4773,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1780 u102 102),(R Z5337 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2663,(R Z6314 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R Z294 u78 78),Z3861,Z7543,(R Z294 u78 78)⟩,⟨Z1108,(R Z4914 u78 78),Z1108,Z1108⟩,⟨(R u120 Z2081 120),Z5476,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2921 113),Z6622,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R Z4172 u78 78),(R (R Z7738 u92 92) u94 94),Z455⟩,⟨Z1306,Z5046,Z1306,Z1306⟩,⟨(R u107 Z2274 107),(R (R Z5680 u38 38) u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),Z6895,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4514,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1540 u26 26),(R Z5178 u78 78),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2503 49),(R Z5990 u92 92),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3451,(R Z7054 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7104,(R u65 Z20 65)⟩,⟨Z820,(R (R Z4622 u38 38) u102 102),Z820,Z820⟩,⟨Z1590,Z5219,Z1590,Z1590⟩,⟨(R u49 Z2526 49),(R Z6108 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z173,Z3708,Z7418,Z173⟩,⟨Z1006,Z4812,Z1006,Z1006⟩,⟨Z1873,Z5385,Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z6406,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3992,(R Z7599 u94 94),Z341⟩,⟨Z1152,Z4951,Z1152,Z1152⟩,⟨Z2195,(R (R (R Z5524 u38 38) u87 87) u102 102),Z2195,Z2195⟩,⟨Z2999,(R Z6781 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),Z4252,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,(R Z5085 u78 78),Z1399,Z1399⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R Z6947 u88 88),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,(R Z7140 u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4700,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1622 u87 87),(R (R Z5260 u38 38) u102 102),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z3764,(R Z7454 u94 94),Z191⟩,⟨Z1044,(R (R Z4851 u38 38) u102 102),Z1044,Z1044⟩,⟨(R u109 Z1931 109),(R Z5425 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2773 120),(R Z6476 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z369,Z4062,(R (R Z7645 u88 88) u92 92),Z369⟩,⟨Z1202,(R Z4973 u87 87),Z1202,Z1202⟩,⟨(R u107 Z2228 107),(R Z5550 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3063 64),(R Z6822 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z596,Z4334,Z596,Z596⟩,⟨Z1431,(R (R Z5112 u78 78) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2356 109),Z5782,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R (R Z6973 u88 88) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R Z7294 u16 16),(R u65 Z70 65)⟩,⟨Z941,(R Z4753 u78 78),Z941,Z941⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z5302,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2617 113),(R (R Z6253 u16 16) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3818,(R Z7509 u88 88),Z244⟩,⟨Z1096,(R (R Z4878 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2046,Z5461,Z2046,Z2046⟩,⟨(R Z2839 u87 87),(R Z6570 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z397,(R (R Z4134 u78 78) u87 87),(R Z7673 u88 88),Z397⟩,⟨Z1254,(R (R Z5013 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u43 Z2246 43),(R Z5585 u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6857,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4402 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1506,(R Z5152 u78 78),Z1506,Z1506⟩,⟨(R Z2482 u128 128),Z5854,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3403,(R Z7004 u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R (R Z7362 u16 16) u94 94),(R u65 Z128 65)⟩,⟨Z990,Z4781,Z990,Z990⟩,⟨(R u43 Z1789 43),(R (R Z5355 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,Z6334,Z2669,Z2669⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3875,(R (R Z7569 u88 88) u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1112,(R Z4920 u78 78),Z1112,Z1112⟩,⟨(R u120 Z2092 120),(R (R Z5482 u38 38) u102 102),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2946,Z6678,Z2946,Z2946⟩⟩,⟨⟨Z477,Z4194,(R Z7776 u94 94),Z477⟩,⟨(R u90 Z1353 90),(R Z5057 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2278 107),(R (R Z5686 u38 38) u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6905 u88 88),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z753,(R (R Z4524 u38 38) u102 102),Z753,Z753⟩,⟨Z1572,Z5197,Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6018,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7065 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7112 u88 88),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R (R Z4629 u38 38) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1601,(R Z5225 u87 87),Z1601,Z1601⟩,⟨(R u49 Z2530 49),(R Z6121 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3719,(R (R Z7424 u88 88) u92 92),Z178⟩,⟨Z1010,(R (R (R Z4818 u38 38) u87 87) u102 102),Z1010,Z1010⟩,⟨Z1879,(R (R Z5394 u38 38) u102 102),Z1879,Z1879⟩,⟨Z2731,Z6422,Z2731,Z2731⟩⟩,⟨⟨(R Z350 u87 87),Z4004,(R Z7603 u94 94),(R Z350 u87 87)⟩,⟨Z1156,Z4956,Z1156,Z1156⟩,⟨Z2203,(R Z5529 u87 87),Z2203,Z2203⟩,⟨(R u43 Z3018 43),(R Z6794 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4280,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1408 u92 92),(R Z5091 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z5751,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6960,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7167,(R u1 Z42 1)⟩,⟨Z906,(R Z4733 u78 78),Z906,Z906⟩,⟨Z1627,(R (R Z5269 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u49 Z2579 49),(R Z6198 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7458 u94 94),(R u1 Z195 1)⟩,⟨Z1065,Z4859,Z1065,Z1065⟩,⟨Z2015,Z5443,Z2015,Z2015⟩,⟨Z2807,(R Z6498 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z377 u16 16),Z4076,(R (R Z7650 u88 88) u92 92),(R Z377 u16 16)⟩,⟨Z1207,Z4992,Z1207,Z1207⟩,⟨(R u107 Z2233 107),(R (R (R Z5560 u38 38) u87 87) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3076,(R Z6830 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R Z612 u92 92),Z4346,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1435 u26 26),(R (R (R Z5130 u38 38) u78 78) u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5795 u38 38) u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3375,(R Z6977 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,(R (R Z7308 u16 16) u88 88),(R u1 Z91 1)⟩,⟨Z959,(R Z4758 u78 78),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5319 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2650 u56 56),(R Z6280 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z259,Z3830,(R Z7526 u92 92),Z259⟩,⟨Z1100,Z4897,Z1100,Z1100⟩,⟨Z2054,Z5466,Z2054,Z2054⟩,⟨(R u120 Z2878 120),(R Z6582 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4148 u78 78),(R Z7682 u88 88),(R Z404 u88 88)⟩,⟨(R Z1279 u26 26),Z5023,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2250 43),Z5660,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),Z6870,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4476,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1515 u94 94),(R Z5162 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2486 u128 128),Z5958,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3417,Z7016,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3653,(R Z7374 u16 16),Z146⟩,⟨Z994,(R (R Z4791 u38 38) u102 102),Z994,Z994⟩,⟨(R u107 Z1827 107),Z5364,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2674,(R Z6354 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z308,Z3885,(R Z7573 u88 88),Z308⟩,⟨Z1127,(R (R Z4929 u38 38) u102 102),Z1127,Z1127⟩,⟨(R Z2097 u102 102),Z5488,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u126 Z2973 126),Z6718,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u90 Z488 90),Z4206,(R Z7782 u94 94),(R u90 Z488 90)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5068 u78 78),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u45 Z2300 45),Z5697,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,(R (R Z6920 u16 16) u88 88),Z3252,Z3252⟩⟩,⟨⟨Z767,Z4550,Z767,Z767⟩,⟨Z1576,Z5203,Z1576,Z1576⟩,⟨(R u113 Z2513 113),Z6050,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R Z7083 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R Z7119 u94 94),(R u65 Z29 65)⟩,⟨(R Z829 u78 78),(R (R Z4639 u38 38) u102 102),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1608,Z5247,Z1608,Z1608⟩,⟨(R u113 Z2550 113),(R Z6134 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3735,(R Z7428 u88 88),Z182⟩,⟨Z1031,(R Z4825 u87 87),Z1031,Z1031⟩,⟨Z1885,Z5409,Z1885,Z1885⟩,⟨(R (R Z2757 u38 38) u56 56),Z6438,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z354,Z4032,Z7618,Z354⟩,⟨Z1160,Z4960,Z1160,Z1160⟩,⟨(R u43 Z2212 43),(R Z5537 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3035 107),Z6801,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z559,Z4302,Z559,Z559⟩,⟨Z1412,(R Z5101 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z5761 u38 38) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z6964,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R Z7206 u94 94),(R u65 Z62 65)⟩,⟨Z921,(R Z4737 u87 87),Z921,Z921⟩,⟨(R u64 Z1634 64),Z5280,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2602 113),Z6214,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R Z7489 u88 88),(R u65 Z225 65)⟩,⟨Z1077,Z4865,Z1077,Z1077⟩,⟨Z2022,Z5447,Z2022,Z2022⟩,⟨(R Z2812 u56 56),(R (R Z6534 u92 92) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z381,Z4102,(R (R Z7655 u88 88) u94 94),Z381⟩,⟨Z1215,Z4999,Z1215,Z1215⟩,⟨(R u107 Z2238 107),(R Z5566 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6843 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),Z4366,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1467,(R Z5137 u78 78),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5822 u38 38) u102 102),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3385,(R Z6983 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R (R Z7320 u16 16) u88 88),(R u1 Z104 1)⟩,⟨Z972,(R Z4765 u78 78),Z972,Z972⟩,⟨Z1755,(R (R (R Z5332 u38 38) u87 87) u102 102),Z1755,Z1755⟩,⟨(R u120 Z2659 120),Z6300,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z270 u38 38),Z3847,(R Z7534 u94 94),(R Z270 u38 38)⟩,⟨Z1104,(R Z4906 u78 78),Z1104,Z1104⟩,⟨(R (R Z2070 u38 38) u56 56),Z5472,(R (R Z2070 u38 38) u56 56),(R (R Z2070 u38 38) u56 56)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6590 u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z429,(R (R (R Z4160 u38 38) u78 78) u102 102),(R (R Z7734 u92 92) u94 94),Z429⟩,⟨(R u90 Z1286 90),(R (R Z5035 u38 38) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2270 107),Z5667,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),Z6887,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z697 u16 16),Z4494,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1521,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1521,Z1521⟩,⟨(R u49 Z2494 49),Z5974,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3433,Z7027,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3680,(R Z7402 u94 94),Z160⟩,⟨Z998,(R Z4799 u87 87),Z998,Z998⟩,⟨Z1840,Z5373,Z1840,Z1840⟩,⟨(R u49 Z2688 49),(R Z6368 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z323,Z3890,(R Z7579 u94 94),Z323⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4938 u87 87),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5494,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2983 126),Z6727,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u90 Z505 90),Z4216,(R Z7791 u94 94),(R u90 Z505 90)⟩,⟨Z1362,(R Z5076 u78 78),Z1362,Z1362⟩,⟨(R u45 Z2308 45),Z5714,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3261 u128 128),Z6933,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z775,Z4568,Z775,Z775⟩,⟨Z1580,Z5210,Z1580,Z1580⟩,⟨(R u113 Z2517 113),(R Z6062 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,Z7090,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36835 ok36835)
