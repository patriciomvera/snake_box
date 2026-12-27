import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s26193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304192119652376) (lf 57349) (lf 57349)) (node (lf 34637904994343) (lf 7600923345159537033262) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223437) (lf 134155384815676) (lf 6510223437) (lf 6510223437)) (node (lf 17248690353) (lf 1153052355081388092) (lf 17248690353) (lf 17248690353))) (node (node (lf 13624270987) (lf 1008919579315667022) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 1116998268757835840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272265) (lf 1152996279987961864) (lf 15101272265) (lf 15101272265)) (lf 16980598971)) (node (node (lf 3825410057) (lf 8265042148516679974936) (lf 3825410057) (lf 3825410057)) (node (lf 34638576148511) (lf 1062972116733624328) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 792723698397610020) (lf 1990885) (lf 1990885)) (lf 3227925)) (node (node (lf 127005338427527) (lf 109959619084318) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893165191) (lf 1062972118746890278) (lf 13893165191) (lf 13893165191)) (node (lf 16712016073) (lf 9003056036550084984874) (lf 16712016073) (lf 16712016073)) (lf 3359063))) (node (node (node (lf 1597579) (lf 107215269134366) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 1116988373556199470) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632900) (lf 1062972121565462608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727597867093)) (node (node (lf 927837190347636870) (lf 138551552360572) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730989123407757334) (lf 1135012667670364224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 666610814203101198) (lf 1827019) (lf 1827019)) (lf 139105067245805)) (node (node (lf 12550627467) (lf 783720896249823262) (lf 12550627467) (lf 12550627467)) (node (lf 105565935550638) (lf 1004407180038225934) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047258181) (lf 7674728330355460833316) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 127555161342088) (lf 1135043453861691422) (lf 127555161342088) (lf 127555161342088)) (node (lf 128107132035209) (lf 1004417077522071594) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1098975073886765104) (lf 15772246187) (lf 15772246187)) (lf 3195235))) (node (node (node (lf 1613957) (lf 107213927465004) (lf 1613957) (lf 1613957)) (node (lf 105015105872015) (lf 9150593966940080570422) (lf 105015105872015) (lf 105015105872015)) (node (lf 581655) (lf 6272631650169745866760) (lf 581655) (lf 581655)) (lf 9298276040563618513108)) (node (node (lf 7748434236364146507923) (lf 7379472332187444281368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 138546921832524) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389369933) (lf 78069352562702) (lf 8389369933) (lf 8389369933)) (lf 115457101795695841518534718)) (node (node (lf 303139) (lf 927837185984806942) (lf 303139) (lf 303139)) (node (lf 8657575997) (lf 1004417076045676564) (lf 8657575997) (lf 8657575997)) (node (lf 16443547813) (lf 1153012772662378534) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 8633913991695816810658) (lf 9298023798844391161900) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12249052440094493458500) (lf 1004407182319927344) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826438291535) (lf 1153019369732145202) (lf 69826438291535) (lf 69826438291535)) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 1008911880586788928) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953460911) (lf 1116994970222952506) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002143725928598) (lf 7010555456314998652936) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66527500640313)) (node (node (lf 1745045) (lf 819738703521300504) (lf 1745045) (lf 1745045)) (node (lf 68723570860077) (lf 116009886015530) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537232) (lf 792714902304587796) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 141304224555201)) (node (node (lf 1876133) (lf 1008908577555300382) (lf 1876133) (lf 1876133)) (node (lf 46734412161093) (lf 1004417077119418404) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 1098971775351849002) (lf 66527500738633) (lf 66527500738633)) (lf 3375433)) (node (node (lf 11068532865973856059428) (lf 9150593961442522431532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 131405532717199) (lf 122608297689144) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960177) (lf 936856480001851452) (lf 16040960177) (lf 16040960177)) (lf 3391869)))) (node (node (node (node (lf 155655) (lf 1008895936929988632) (lf 155655) (lf 155655)) (node (lf 61027123601455) (lf 9298023799943902789678) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101206735) (lf 140752454680636) (lf 15101206735) (lf 15101206735)) (node (lf 1153052362329948336) (lf 9445615775728450175038) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11543855236) (lf 1008922875703066708) (lf 11543855236) (lf 11543855236)) (node (lf 16443023509) (lf 8265069192104676802624) (lf 16443023509) (lf 16443023509)) (node (lf 14564270233) (lf 7674728314962298044424) (lf 14564270233) (lf 14564270233)) (lf 2072701)) (node (node (lf 972861642219094152) (lf 1116976278525280280) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705567) (lf 950340894765252622) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 8707655926492527198244) (lf 1990887) (lf 1990887)) (lf 3490073)) (node (node (lf 15637733541) (lf 138546787221534) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 950356289807319082) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 9445831937515448074282) (lf 1925227) (lf 1925227)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 116561319460894) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155303) (lf 9150422830154240180278) (lf 105015240155303) (lf 105015240155303)) (node (lf 134704470204565) (lf 1099005867393450088) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028083)) (node (node (lf 401423) (lf 837753097467183128) (lf 401423) (lf 401423)) (node (lf 1107989974220161174) (lf 8265096218100487585864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 747675607495917582) (lf 2056403) (lf 2056403)) (lf 1153060609606975724)) (node (node (lf 4228112399) (lf 900814488306286622) (lf 4228112399) (lf 4228112399)) (node (lf 35738356260913) (lf 1062965520066510862) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 8707908128071660404772) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 90067113590792198824411146) (lf 7084333445201925619756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262138234951729288) (lf 1062972119015325738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930564993069) (lf 8707718983484380266544) (lf 59930564993069) (lf 59930564993069)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 1135002774548742190) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 7379562422871689527354) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777863) (lf 7674584199774221926408) (lf 1777863) (lf 1777863)) (lf 16712130803)) (node (node (lf 1243039678052057092) (lf 9150359763266782461976) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 1008919574685155406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 1062927584633257998) (lf 16980353237) (lf 16980353237)) (lf 70927023841345)) (node (node (lf 1351843) (lf 1135002771930857502) (lf 1351843) (lf 1351843)) (node (lf 8657575985) (lf 1153037513016737812) (lf 8657575985) (lf 8657575985)) (node (lf 7986815079) (lf 792726996932493354) (lf 7986815079) (lf 7986815079)) (lf 3424567)) (node (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1044957720908464176) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 127550328635448) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3178869))) (node (node (node (lf 13490135177) (lf 1135014321366990912) (lf 13490135177) (lf 13490135177)) (node (lf 1450157) (lf 9298167921729048674362) (lf 1450157) (lf 1450157)) (node (lf 8120901717) (lf 8707655911099364409352) (lf 8120901717) (lf 8120901717)) (lf 9445854497302812360920)) (node (node (lf 84022336846697872777953286) (lf 8264979098121896673304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1423205656265465900) (lf 1004392885984198664) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1153045214564942040) (lf 1153002877057728532) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17248821441)) (node (node (lf 10846928735012479320070) (lf 900825483422728222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 1099000915631702052) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598311496) (lf 936842186350624810) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3375437)) (node (node (lf 130303739125925) (lf 1116987274044571692) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 116011630624828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936145) (lf 1153029265336860732) (lf 17248936145) (lf 17248936145)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 107213926793246) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 9150512897748741242926) (lf 61026049810471) (lf 61026049810471)) (node (lf 696403) (lf 1062972120357503038) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 9445795923012080205892) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 1117015865977405536) (lf 5301985295) (lf 5301985295)) (node (lf 16375906452) (lf 9150539929242110165056) (lf 16375906452) (lf 16375906452)) (node (lf 680011) (lf 8781587002582412951560) (lf 680011) (lf 680011)) (lf 70926889558077)) (node (node (lf 118757524668552) (lf 8265096191712208519192) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823216607263) (lf 950352989393338382) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 855774093315112996) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 11879620745) (lf 1135020364117164062) (lf 11879620745) (lf 11879620745)) (node (lf 99135164195684672269221896) (lf 122606955462698) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 1062946276330897456) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 138549404860446) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 7822284278442500816950) (lf 131404458762415) (lf 131404458762415)) (node (lf 9002984002601856041108) (lf 1153051261945249900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104933028069)) (node (node (lf 663561) (lf 927825091356770328) (lf 663561) (lf 663561)) (node (lf 66524279136281) (lf 9298276015816687157320) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056347) (lf 8560054940210190172174) (lf 2056347) (lf 2056347)) (lf 1153060609204256988)) (node (node (lf 6509813785) (lf 1008900880973791262) (lf 6509813785) (lf 6509813785)) (node (lf 4362592313) (lf 1153037512614084622) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 792724797909237798) (lf 15906709733) (lf 15906709733)) (lf 3260715)) (node (node (lf 90068884532267569981440010) (lf 9150404810258172526636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302231115) (lf 1099000916034355242) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 8707746005082144538672) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 1008913531129298998) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 1220755) (lf 783709903146827800) (lf 1220755) (lf 1220755)) (node (lf 138001528610987) (lf 1008922873220038740) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 7231979438893234110478) (lf 794719) (lf 794719)) (lf 70926889590881)) (node (node (lf 1351717) (lf 100060658843678) (lf 1351717) (lf 1351717)) (node (lf 17181450430) (lf 950356289404665892) (lf 17181450430) (lf 17181450430)) (node (lf 7449927719) (lf 8707655929791062081578) (lf 7449927719) (lf 7449927719)) (lf 3522875)) (node (node (lf 33538124898341) (lf 1116987273641558060) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465414) (lf 1099000916437008432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 140746078781496) (lf 16040943791) (lf 16040943791)) (lf 3375481))) (node (node (node (lf 2885902347) (lf 109964250038344) (lf 2885902347) (lf 2885902347)) (node (lf 11289668611578869858322) (lf 900825483691229248) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288921) (lf 936823494652919816) (lf 6510288921) (lf 6510288921)) (lf 1153058410315186392)) (node (node (lf 12282159251) (lf 864774696439644184) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 1004399483054063624) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 765702100633337892) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 1008911876090232862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1004399485067329574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908967) (lf 1098971775351881770) (lf 1908967) (lf 1908967)) (lf 3359055)) (node (node (lf 15906250925) (lf 819750798149206062) (lf 15906250925) (lf 15906250925)) (node (lf 44535523156041) (lf 127558314950716) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906709713) (lf 1153035862406725692) (lf 15906709713) (lf 15906709713)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 107214597963806) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 9150593962542034059310) (lf 34637770711055) (lf 34637770711055)) (node (lf 1990867) (lf 1062972120760156228) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 9445831958406169002064) (lf 16443662515) (lf 16443662515))) (node (node (lf 113259295359110) (lf 123158389571680) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638441930791) (lf 9298167925027583557696) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810643) (lf 9445795890026731372552) (lf 1810643) (lf 1810643)) (lf 114852675792889672658288700)) (node (node (lf 1269907) (lf 1008889887871205400) (lf 1269907) (lf 1269907)) (node (lf 105015911309487) (lf 1004400582968360974) (lf 105015911309487) (lf 105015911309487)) (node (lf 8929278100447367282850) (lf 1062939679261163556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 96768164659336) (lf 116556688949278) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514274869385) (lf 1004407181917274154) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 936845484885508144) (lf 16846282987) (lf 16846282987)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 1008913530458210348) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 864791192469504054) (lf 131403384971431) (lf 131403384971431)) (node (lf 974937) (lf 7010402333927667777544) (lf 974937) (lf 974937)) (lf 16712114389)) (node (node (lf 1204243) (lf 1134990677302820888) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695576) (lf 1117015860944044108) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 6510321741) (lf 792711603769704462) (lf 6510321741) (lf 6510321741)) (lf 115457138711704186634747998)) (node (node (lf 532505) (lf 819750793317302302) (lf 532505) (lf 532505)) (node (lf 4362575929) (lf 1004396185324437524) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 936839987327369254) (lf 16443613413) (lf 16443613413)) (lf 3178801)) (node (node (lf 102815948431499) (lf 864785691555921964) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710789) (lf 116010288349232) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 8707908134668730171440) (lf 15906676909) (lf 15906676909)) (lf 3162479))) (node (node (node (lf 1122313) (lf 900827140743299136) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430828) (lf 8265042167208377647162) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1826967) (lf 7674611221371986198536) (lf 1826967) (lf 1826967)) (lf 70926621122665)) (node (node (lf 14295441557) (lf 7084369463003828371480) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998013082) (lf 9298276029010826690656) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 9002947934765865107470) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 1315106069256880132) (lf 100064014286878) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1614019) (lf 116009483075620) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 9445534699940041080874) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 59926672416805) (lf 9150512896649229615148) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 1062965522482430002) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1076488969238724782) (lf 1153051255569743928) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506553))) (node (node (node (lf 1400971) (lf 123158389325900) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 9298059838636526469184) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 1044909887320457224) (lf 15101272277) (lf 15101272277)) (lf 8389615675)) (node (node (lf 3825410071) (lf 9150449835259330035736) (lf 3825410071) (lf 3825410071)) (node (lf 35738356146207) (lf 950373879711924232) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 8707628904894762926116) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 12282290311) (lf 109956263641118) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 1004407181648838694) (lf 13893181639) (lf 13893181639)) (node (lf 16712016101) (lf 8560226092389193351210) (lf 16712016101) (lf 16712016101)) (lf 3375445)) (node (node (lf 26941189349415) (lf 9150422825756193669166) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465225) (lf 129757338239036) (lf 5436465225) (lf 5436465225)) (node (lf 15906513073) (lf 1153049056546455612) (lf 15906513073) (lf 15906513073)) (lf 83565232767000))))) (node (node (node (node (node (lf 90117) (lf 878307490654584856) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 7822284274044454305838) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223433) (lf 140746078969916) (lf 6510223433) (lf 6510223433)) (node (lf 1153052362330144976) (lf 1153055653616320572) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 13624500363) (lf 1117005970372755534) (lf 13624500363) (lf 13624500363)) (node (lf 12013838485) (lf 1135012667535753280) (lf 12013838485) (lf 12013838485)) (node (lf 16711950553) (lf 7231979435594699227144) (lf 16711950553) (lf 16711950553)) (lf 16846315707)) (node (node (lf 5973155865) (lf 9150485864056349065240) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 1071979315988381704) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 7010555471708161441828) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 8486322024707295297670) (lf 116553870311454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 1071979318001647654) (lf 15503777927) (lf 15503777927)) (node (lf 2040041) (lf 9445777894319919530026) (lf 2040041) (lf 2040041)) (lf 3408215))) (node (node (node (lf 1597587) (lf 109964249595934) (lf 1597587) (lf 1597587)) (node (lf 105015240155307) (lf 1135002772065714222) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762089264516544363790356) (lf 1062977069569114216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724936103172250681444)) (node (node (lf 122889) (lf 774702701744472088) (lf 122889) (lf 122889)) (node (lf 105015642841255) (lf 1008916274136842312) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 6272631653468280750094) (lf 2056415) (lf 2056415)) (lf 141304224719085)) (node (node (lf 1269909) (lf 819749693805658142) (lf 1269909) (lf 1269909)) (node (lf 105015844192430) (lf 1004410478573158414) (lf 105015844192430) (lf 105015844192430)) (node (lf 7047258149) (lf 8560172045895129923620) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 127555161325704) (lf 136347898544158) (lf 127555161325704) (lf 127555161325704)) (node (lf 8560262142083443769540) (lf 1044951123436044330) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 1153018270220517424) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228003))) (node (node (node (lf 13221666949) (lf 864786796906020910) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 9298167919530025418806) (lf 131404458746023) (lf 131404458746023)) (node (lf 103367511432038938879508502) (lf 6493992579054663139336) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523817079)) (node (node (lf 1220629) (lf 774702703892070424) (lf 1220629) (lf 1220629)) (node (lf 67624193466427) (lf 8265096221399022469198) (lf 67624193466427) (lf 67624193466427)) (node (lf 15101305045) (lf 882783596854083598) (lf 15101305045) (lf 15101305045)) (lf 2105473)) (node (node (lf 319523) (lf 954858784151683102) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 1044957719029415956) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 9445615762534310641702) (lf 15369543845) (lf 15369543845)) (lf 3195187)) (node (node (lf 8633859947400709554314) (lf 864785694911365164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386436) (lf 950367285326413872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438094895) (lf 8707718984583891894322) (lf 69826438094895) (lf 69826438094895)) (lf 3391859))) (node (node (node (lf 13490004103) (lf 1008913531800387648) (lf 13490004103) (lf 13490004103)) (node (lf 1450159) (lf 9150512904345811009594) (lf 1450159) (lf 1450159)) (node (lf 1777753) (lf 7231916385199915925512) (lf 1777753) (lf 1777753)) (lf 113643749955258445950943320)) (node (node (lf 14295408773) (lf 7084387477402337886232) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311917) (lf 122607358337072) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474257) (lf 8707655917696434176020) (lf 141302345474257) (lf 141302345474257)) (lf 17249018081)) (node (node (lf 11611185285) (lf 1116994970222805022) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 1044957720103157796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843598311524) (lf 1153014971685601322) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3408201)) (node (node (lf 97318390292645) (lf 9298167914032467279916) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532684431) (lf 129756532932664) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248936169) (lf 1044942872669356092) (lf 17248936169) (lf 17248936169)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 1008913529116033048) (lf 155659) (lf 155659)) (node (lf 61026184060943) (lf 864786794422992942) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 950367286265937982) (lf 15101206729) (lf 15101206729)) (node (lf 1153052362061512880) (lf 8560226103384309628990) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1171471) (lf 1008922877850550356) (lf 1171471) (lf 1171471)) (node (lf 11946721428) (lf 9298086860234290741312) (lf 11946721428) (lf 11946721428)) (node (lf 16711884953) (lf 9445615746041636225032) (lf 16711884953) (lf 16711884953)) (lf 70926889607229)) (node (node (lf 118757524684948) (lf 1134990677303197720) (lf 118757524684948) (lf 118757524684948)) (node (lf 34638307647519) (lf 950349690858405902) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 9445525689442251440164) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 11879637129) (lf 8456339486) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 1004399485335765034) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 801737494722134064) (lf 7449976939) (lf 7449976939)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 123156241842206) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 9297996782744185028662) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834406084) (lf 1099008065611399276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712114419)) (node (node (lf 663567) (lf 864774695634059288) (lf 663567) (lf 663567)) (node (lf 1107986125593821334) (lf 9150593976835685220424) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 765690006005432334) (lf 1728667) (lf 1728667)) (lf 1153060609606975708)) (node (node (lf 86441664369572064459407374) (lf 94563100622878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592317) (lf 1062972117136277518) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 9003074047650059616292) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 90068884532267570048622626) (lf 8264925065921484406828) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262142083443769480) (lf 1071972721200316458) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429645) (lf 8781505959779352690736) (lf 68726792429645) (lf 68726792429645)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 1135014320159031342) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 7600923351756606799930) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2023641) (lf 8560027915313891016712) (lf 2023641) (lf 2023641)) (lf 16712130791)) (node (node (lf 1243039678253408260) (lf 9297933715856727310360) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015911276715) (lf 9298276019115222040654) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 1071934784022216718) (lf 1810645) (lf 1810645)) (lf 70927023808609)) (node (node (lf 1368227) (lf 95665967710238) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 1004393987374891044) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 7010555475006696325162) (lf 7047274567) (lf 7047274567)) (lf 3178809)) (node (node (lf 26941055131685) (lf 9298059827641410191404) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 1062965522348212272) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538449985582) (lf 129749620326456) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195253))) (node (node (node (lf 900803497552822404) (lf 105564056043584) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460909) (lf 1008908579568877626) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 9002803816279254106120) (lf 5973385241) (lf 5973385241)) (lf 1153058410315284712)) (node (node (lf 10268893331) (lf 9150422813661565763608) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 1004393985495842824) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 747687702123823140) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157563659344150720)) (node (node (lf 10847144912193109418018) (lf 105558217064478) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026937276696404162) (lf 1153044111160246308) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1621361843598295112) (lf 1044928579018129450) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3391821)) (node (node (lf 15906218155) (lf 1135001672554086444) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125265038) (lf 122608700391484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248936113) (lf 1044949469739221052) (lf 17248936113) (lf 17248936113)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 107214061027358) (lf 1335429) (lf 1335429)) (node (lf 34637770743823) (lf 9298086850338686091310) (lf 34637770743823) (lf 34637770743823)) (node (lf 942163) (lf 1071979319612260414) (lf 942163) (lf 942163)) (node (lf 7986896947) (lf 9445831951809099235396) (lf 7986896947) (lf 7986896947))) (node (node (lf 113811198697611) (lf 1135030262339436640) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499191) (lf 9298113881832055013440) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 9002947931467330224136) (lf 1007691) (lf 1007691)) (lf 70926889492541)) (node (node (lf 1269787) (lf 9150539907251877609496) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 1004396184921784334) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925283) (lf 882795691481989156) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 15637815461) (lf 113258154016798) (lf 15637815461) (lf 15637815461)) (node (lf 99135754527527676485877768) (lf 116009885728810) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 1153018270220484656) (lf 16846266603) (lf 16846266603)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 138551552344094) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 8265006136212335362102) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002017000365523092) (lf 1153055659186454644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980582645)) (node (node (lf 5436219401) (lf 954846689523646488) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023577) (lf 1135017065716875336) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956932425629850) (lf 8707628892800135020558) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023726655)) (node (node (lf 532511) (lf 1116987273641295902) (lf 532511) (lf 532511)) (node (lf 4362592305) (lf 1153044109683851278) (lf 4362592305) (lf 4362592305)) (node (lf 16443580645) (lf 91263492096038) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 102816082665643) (lf 7084387488397454164012) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 1153037514493132842) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 9445615768031868780592) (lf 16980484331) (lf 16980484331)) (lf 3195245))) (node (node (node (lf 10134610055) (lf 878307492936286266) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 9298023806540972556346) (lf 3288719405) (lf 3288719405)) (node (lf 1728663) (lf 9445480638052814864392) (lf 1728663) (lf 1728663)) (lf 2039929)) (node (node (lf 14295408787) (lf 7600842268271616311320) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 9298276022413756923988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 8707718964792682594318) (lf 778319) (lf 778319)) (lf 70926889590849)) (node (node (lf 1315075282931302404) (lf 927841584031383582) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 140750441922736) (lf 1004399484933111844) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040927463) (lf 9002803834970951778346) (lf 16040927463) (lf 16040927463)) (lf 3244349)) (node (node (lf 59926403964965) (lf 1135001672419475500) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 1153044111965552688) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 1153029265336860728) (lf 16040911055) (lf 16040911055)) (lf 3408249))) (node (node (node (lf 5033517067) (lf 113262784528460) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 7822320312737077985344) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120901705) (lf 855758700152324104) (lf 8120901705) (lf 8120901705)) (lf 1153058410180968664)) (node (node (lf 12282159239) (lf 7600923333064909127704) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 116007604027400) (lf 69823350956091) (lf 69823350956091)) (node (lf 942181) (lf 7010528450110397169700) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 12282355879) (lf 1116998268757737502) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276495052932) (lf 1004400584578973734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915977) (lf 1153014971685634090) (lf 136904835915977) (lf 136904835915977)) (lf 3408207)) (node (node (lf 15906218149) (lf 7084387489496965791790) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412365) (lf 129749620514876) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709681) (lf 1062977062656868412) (lf 15906709681) (lf 15906709681)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 102259078152222) (lf 1597575) (lf 1597575)) (node (lf 61027123585063) (lf 9298167915131978907694) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728659) (lf 1099000917779185732) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 9003074085033454960744) (lf 16846315699) (lf 16846315699))) (node (node (lf 927837190347636870) (lf 1135043458626453624) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 34638441930775) (lf 1008911878103760960) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810635) (lf 9445831918823750402056) (lf 1810635) (lf 1810635)) (lf 114852675792889672121417788)) (node (node (lf 1269899) (lf 9298275989428408090648) (lf 1269899) (lf 1269899)) (node (lf 864796144299327662) (lf 122605076414478) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876069) (lf 1071946878650122276) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 127555161342116) (lf 1117015860944044062) (lf 127555161342116) (lf 127555161342116)) (node (lf 128107132035269) (lf 950367284923760682) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1044931877553012784) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 1116987276527599660) (lf 13221568645) (lf 13221568645)) (node (lf 105015105904783) (lf 927841587252805686) (lf 105015105904783) (lf 105015105904783)) (node (lf 729111) (lf 7674485120582419595272) (lf 729111) (lf 729111)) (lf 16980549861)) (node (node (lf 1543675923) (lf 83571339673624) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1135030259721961548) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 7231916388498450808846) (lf 8389402717) (lf 8389402717)) (lf 115457138711704186634616894)) (node (node (lf 794649) (lf 837765192095219742) (lf 794649) (lf 794649)) (node (lf 70922862567481) (lf 1004399483859370004) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 1044926379994873894) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 102816082649227) (lf 7600923344060025405484) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928820162629) (lf 122607358115888) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 9003074054247129382960) (lf 16980484269) (lf 16980484269)) (lf 3244399))) (node (node (node (lf 4899151881) (lf 107215269232704) (lf 4899151881) (lf 4899151881)) (node (lf 11879702701) (lf 9150485882748046737466) (lf 11879702701) (lf 11879702701)) (node (lf 2023623) (lf 8707628889501600137224) (lf 2023623) (lf 2023623)) (lf 70926621122617)) (node (node (lf 10268876933) (lf 7379517368183718068248) (lf 10268876933) (lf 10268876933)) (node (lf 1126002723126591642) (lf 1117015861346893920) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 8707908115977032499214) (lf 1827023) (lf 1827023)) (lf 141304224751841)) (node (node (lf 10773348923200854310916) (lf 864793387331960862) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 122606552842276) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 93462515351594) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 59927477755949) (lf 927836089694666796) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858267791) (lf 1071979318806954034) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960233) (lf 882809985133166652) (lf 16040960233) (lf 16040960233)) (lf 3187075))) (node (node (node (lf 1663115) (lf 138551552344140) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 900825487046672448) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 1062924286098374664) (lf 14564368585) (lf 14564368585)) (lf 8523833403)) (node (node (lf 1677893641) (lf 9298023787849274884120) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956079) (lf 1004417075240370184) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 9002776810074652622884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 15503646887) (lf 1008916274136809502) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 1004410480183771174) (lf 15503794375) (lf 15503794375)) (node (lf 1908965) (lf 8707800044979138199594) (lf 1908965) (lf 1908965)) (lf 3391829)) (node (node (lf 34637904994347) (lf 837765196658720814) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510223439) (lf 130856044576828) (lf 6510223439) (lf 6510223439)) (node (lf 17248886993) (lf 1071986461069115452) (lf 17248886993) (lf 17248886993)) (lf 89620398456856))))) (node (node (node (node (node (lf 155653) (lf 107212584878104) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 8265006131814288850990) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085573321) (lf 140751649374268) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153052362330144944) (lf 7674728344649111994430) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1417355) (lf 1135020368882270286) (lf 1417355) (lf 1417355)) (node (lf 16443138213) (lf 105561572606016) (lf 16443138213) (lf 16443138213)) (node (lf 15101272217) (lf 7674701293364533772296) (lf 15101272217) (lf 15101272217)) (lf 16846250171)) (node (node (lf 84628054252196339615170568) (lf 954846689524023320) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576082975) (lf 1099000913752653832) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 7674638258362913259556) (lf 1876131) (lf 1876131)) (lf 3277079)) (node (node (lf 11879637157) (lf 123151745384478) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 1099000915765919782) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 9003074050948594499626) (lf 1908937) (lf 1908937)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 13086851102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 7084387493895012302902) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632852) (lf 1062977070374420584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724936101522781798484)) (node (node (lf 3288457225) (lf 783709901133430808) (lf 3288457225) (lf 3288457225)) (node (lf 855784546461073558) (lf 8265069196502723313736) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 738668408241160206) (lf 1826971) (lf 1826971)) (lf 139104664527069)) (node (node (lf 1810581) (lf 837764092583575582) (lf 1810581) (lf 1810581)) (node (lf 1581121) (lf 1004417075643023374) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8560226089090658467876) (lf 7852630117) (lf 7852630117)) (lf 3260711)) (node (node (lf 1400875) (lf 138546921832478) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1044957720505810986) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 7231979457584931782704) (lf 1941613) (lf 1941613)) (lf 3342691))) (node (node (node (lf 13221798021) (lf 1008901984982138926) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1008906380545622070) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777875) (lf 738665109706276872) (lf 1777875) (lf 1777875)) (lf 8121147447)) (node (node (lf 1243006692703223812) (lf 7600833261072361553944) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 9150593980134220103758) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 936826793187835918) (lf 16980386013) (lf 16980386013)) (lf 70927023841401)) (node (node (lf 352291) (lf 1008901980485435422) (lf 352291) (lf 352291)) (node (lf 70922862534705) (lf 1062965520469164052) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892455) (lf 9445777892120896274470) (lf 1892455) (lf 1892455)) (lf 3227955)) (node (node (lf 8633913990596238000266) (lf 900814488574951468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285802504266) (lf 1004410480854859824) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503584176538450182222) (lf 104457765879864) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3424627))) (node (node (node (lf 10268778629) (lf 1116999922857476160) (lf 10268778629) (lf 10268778629)) (node (lf 12953460911) (lf 8265096210403906191418) (lf 12953460911) (lf 12953460911)) (node (lf 6510288981) (lf 7674638242969750470664) (lf 6510288981) (lf 6510288981)) (lf 113643749955258445950812216)) (node (node (lf 3691192343) (lf 7379535382582227583000) (lf 3691192343) (lf 3691192343)) (node (lf 1423172670715281452) (lf 1004380791356112904) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 9445746397716005191888) (lf 1062930883168141332) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 17249018049)) (node (node (lf 15369347237) (lf 1135009369000722462) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 1062972118612672548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 855777391849996330) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424585)) (node (node (lf 11879686315) (lf 1008900882987483180) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092566125297862) (lf 140752454680632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040927441) (lf 1062957271447273532) (lf 16040927441) (lf 16040927441)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 34637770743847) (lf 1008901980485681198) (lf 34637770743847) (lf 34637770743847)) (node (lf 123159329751240) (lf 1004410481794383934) (lf 123159329751240) (lf 123159329751240)) (node (lf 1153051262549885104) (lf 8707800059272789360708) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 3154370575) (lf 116561319805012) (lf 3154370575) (lf 3154370575)) (node (lf 16376021156) (lf 927847084810944576) (lf 16376021156) (lf 16376021156)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931)) (lf 68727732084845)) (node (node (lf 972861642219094152) (lf 83571340050456) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672815) (lf 1004392886386851854) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892515) (lf 90163980468260) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 15637815463) (lf 1008919572671741982) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 950357389318963242) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 96761050234928) (lf 7315742763) (lf 7315742763)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 123158389325854) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 837769594705231926) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117540287063797563540) (lf 1099008066416705644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549875)) (node (node (lf 5436219407) (lf 900803493189894168) (lf 5436219407) (lf 5436219407)) (node (lf 1107989974220062870) (lf 9298167929425630068808) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 7010528438015769264142) (lf 2056395) (lf 2056395)) (lf 1153060609606910172)) (node (node (lf 253977) (lf 927836086473162782) (lf 253977) (lf 253977)) (node (lf 70922862583869) (lf 1071972719321268238) (lf 70922862583869) (lf 70922862583869)) (node (lf 7852564517) (lf 9445795905419894161444) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 1071979318270083114) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 7674728336952530599984) (lf 68726792233005) (lf 68726792233005)) (lf 3260777))) (node (node (node (lf 4765048839) (lf 95668451393582) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 7822284280641524072506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777815) (lf 8707601867903835865096) (lf 1777815) (lf 1777815)) (lf 16712130743)) (node (node (lf 10268876947) (lf 774702707247513624) (lf 10268876947) (lf 10268876947)) (node (lf 138001528610995) (lf 9150593983432754987092) (lf 138001528610995) (lf 138001528610995)) (node (lf 2072797) (lf 1098956382189092878) (lf 2072797) (lf 2072797)) (lf 70927023808577)) (node (node (lf 1400995) (lf 837769590141796382) (lf 1400995) (lf 1400995)) (node (lf 12953567408) (lf 950352990869733412) (lf 12953567408) (lf 12953567408)) (node (lf 7047274535) (lf 7674638261661448142890) (lf 7047274535) (lf 7047274535)) (lf 3277113)) (node (node (lf 33538393350187) (lf 900814491930394668) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028197556239) (lf 1062972119417978928) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538181550126) (lf 130849266171960) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3277173))) (node (node (node (lf 1138699) (lf 107215269642304) (lf 1138699) (lf 1138699)) (node (lf 1581233) (lf 9298276008120105762874) (lf 1581233) (lf 1581233)) (node (lf 6510288969) (lf 7674647250169005228040) (lf 6510288969) (lf 6510288969)) (lf 1153058410315284696)) (node (node (lf 10268893319) (lf 9297996766251510611992) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 950352988990685192) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909264) (lf 6494019616045590200356) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 927847081589604382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954873085387358340) (lf 950352991003951142) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712016103) (lf 1062942977796046890) (lf 16712016103) (lf 16712016103)) (lf 3457357)) (node (node (lf 11879686309) (lf 6863008546213539004462) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092016033906830) (lf 122609505796156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040730801) (lf 1062963868517138492) (lf 16040730801) (lf 16040730801)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 100066497314846) (lf 1597573) (lf 1597573)) (node (lf 61027123585067) (lf 927837189206294574) (lf 61027123585067) (lf 61027123585067)) (node (lf 1745107) (lf 1153044112905076798) (lf 1745107) (lf 1745107)) (node (lf 111830139851395719213236274) (lf 8707908152260916215888) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 113811198697607) (lf 1135030264486920288) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638441930803) (lf 954868682575216704) (lf 34638441930803) (lf 34638441930803)) (node (lf 104576584825608356753915930) (lf 9445669789237164769288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 68727329366077)) (node (node (lf 2080595987) (lf 9150593950447406153752) (lf 2080595987) (lf 2080595987)) (node (lf 106115691405487) (lf 950356287928270862) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990851) (lf 936838887815741476) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 15637717129) (lf 1008922871206674462) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527527676485861384) (lf 122606955495466) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 855780690384879664) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 1122437) (lf 13087260702) (lf 1122437) (lf 1122437)) (node (lf 105015105904807) (lf 9150449851752004452406) (lf 105015105904807) (lf 105015105904807)) (node (lf 729171) (lf 1153055659991761012) (lf 729171) (lf 729171)) (lf 136905641205973)) (node (node (lf 663601) (lf 1008889885857398808) (lf 663601) (lf 663601)) (node (lf 1405158271937331224) (lf 1008919572671742028) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810525) (lf 9002776797980024717326) (lf 1810525) (lf 1810525)) (lf 69827243663423)) (node (node (lf 794655) (lf 1135001672419213342) (lf 794655) (lf 794655)) (node (lf 70922862583857) (lf 1004393986301149204) (lf 70922862583857) (lf 70922862583857)) (node (lf 15638241477) (lf 855775192826740774) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 96218878664843) (lf 8264979109117012951084) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197963) (lf 1153044111562899498) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 8560226095687728234544) (lf 15906726061) (lf 15906726061)) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1008908582051905594) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 864793391492759610) (lf 4362477615) (lf 4362477615)) (node (lf 1827015) (lf 6494019600652427411464) (lf 1827015) (lf 1827015)) (lf 66528440393833)) (node (node (lf 10268876933) (lf 8264925054926368129048) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 1117009264277127252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040479) (lf 7674728318260832927758) (lf 1040479) (lf 1040479)) (lf 70926889394241)) (node (node (lf 1315106069726666786) (lf 954863182198259742) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 17181450416) (lf 1004400584444756004) (lf 17181450416) (lf 17181450416)) (node (lf 15638257831) (lf 9445525692740786323498) (lf 15638257831) (lf 15638257831)) (lf 3277117)) (node (node (lf 59927477723179) (lf 94566456328236) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 116010422599730) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 1062977062656868408) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 1171595) (lf 116559171977292) (lf 1171595) (lf 1171595)) (node (lf 11289920813158002606098) (lf 8265042170506912530496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973286937) (lf 882780298319200264) (lf 5973286937) (lf 5973286937)) (lf 2056315)) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 122604673794056) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 7674611236765148987428) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 11745419399) (lf 1135012667535654942) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 116009617293350) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 8707718980185845383210) (lf 16712016103) (lf 16712016103)) (lf 3440975)) (node (node (lf 1062946280693907620) (lf 7600896323561772761134) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465229) (lf 129756532932668) (lf 5436465229) (lf 5436465229)) (node (lf 17248919761) (lf 1071984262045827132) (lf 17248919761) (lf 17248919761)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 107214866432030) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 1008901982499110958) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1153037516237963332) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9445795942803289505896) (lf 2007157) (lf 2007157))) (node (node (lf 113261375774858) (lf 136352529105016) (lf 113261375774858) (lf 113261375774858)) (node (lf 34638307680295) (lf 9298276011418640646208) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056413) (lf 6272559595874242691086) (lf 2056413) (lf 2056413)) (lf 141304224768245)) (node (node (lf 1532059) (lf 1116976278928293912) (lf 1532059) (lf 1532059)) (node (lf 105565935583414) (lf 116008006680590) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315726437) (lf 1153011673150750756) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 1044931881714614408) (lf 1135030259721961502) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455598217) (lf 1004410480452206634) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 1062946276330930224) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 1220741) (lf 1116999921515298860) (lf 1220741) (lf 1220741)) (node (lf 131404458746027) (lf 8265096208204882935862) (lf 131404458746027) (lf 131404458746027)) (node (lf 680007) (lf 9002650693891923230728) (lf 680007) (lf 680007)) (lf 16980549845)) (node (node (lf 3422724115) (lf 6420241640352802766872) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 123153758814284) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820749) (lf 8560081961807954444302) (lf 6241820749) (lf 6241820749)) (lf 115457138711704186097745982)) (node (node (lf 6510092313) (lf 864786790262095902) (lf 6510092313) (lf 6510092313)) (node (lf 4362575921) (lf 116008409333780) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 1062940778772791334) (lf 15906676901) (lf 15906676901)) (lf 3244337)) (node (node (lf 129205167055019) (lf 7822284272944942678060) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 116010288382000) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598572) (lf 9445795912016963928112) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 927848738507571264) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751783085) (lf 927843783054819386) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630359) (lf 9445498652451324379144) (lf 1630359) (lf 1630359)) (lf 66528306077753)) (node (node (lf 1220741) (lf 819738700165857304) (lf 1220741) (lf 1220741)) (node (lf 35738222026797) (lf 1135030259856408672) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 1417381) (lf 102259682131998) (lf 1417381) (lf 1417381)) (node (lf 1663171) (lf 1004407181514620964) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1044928579018096682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 59927477723173) (lf 8265096202707324796972) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 14160461880) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248936173) (lf 1062953972912341052) (lf 17248936173) (lf 17248936173)) (lf 3219847))) (node (node (node (lf 10403045515) (lf 13087260748) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 927847081589702720) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 1071931485487333384) (lf 16711885013) (lf 16711885013)) (lf 16980599027)) (node (node (lf 3825410069) (lf 864774699795087384) (lf 3825410069) (lf 3825410069)) (node (lf 69823350956063) (lf 1044957718224109576) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 9445498667844487168036) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 100617059360903) (lf 1117002666804314142) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 1004417077253636134) (lf 13490512007) (lf 13490512007)) (node (lf 16712016101) (lf 9445669807928862441514) (lf 16712016101) (lf 16712016101)) (lf 3473749)) (node (node (lf 26941189349391) (lf 7379562416274619760686) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395977) (lf 130856849883196) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248886961) (lf 1099008059235991612) (lf 17248886961) (lf 17248886961)) (lf 83567380250648))))) (node (node (node (node (node (lf 90119) (lf 927848735823216664) (lf 90119) (lf 90119)) (node (lf 34637904994319) (lf 9150449847353957941294) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448521) (lf 140746079068220) (lf 14027448521) (lf 14027448521)) (node (lf 1071986469257216176) (lf 8560172060188781084734) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1417349) (lf 113262784921678) (lf 1417349) (lf 1417349)) (node (lf 16443138197) (lf 7822347334334842257472) (lf 16443138197) (lf 16443138197)) (node (lf 16711885001) (lf 8560145008904202862600) (lf 16711885001) (lf 16711885001)) (lf 1135045111048913082)) (node (node (lf 84122707067016) (lf 1008889885857775640) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823216705583) (lf 1153044109281198088) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 8560081973902582349860) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 11208532105) (lf 136347495530526) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1153044111294464038) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 9445795908718429044778) (lf 16712016073) (lf 16712016073)) (lf 3359067))) (node (node (node (lf 1089541) (lf 113262784528414) (lf 1089541) (lf 1089541)) (node (lf 131403519221931) (lf 8264979114614571089974) (lf 131403519221931) (lf 131403519221931)) (node (lf 134704738771141) (lf 1071984269629177960) (lf 134704738771141) (lf 134704738771141)) (lf 13724936103172250566740)) (node (node (lf 5435940873) (lf 819738698689265688) (lf 5435940873) (lf 5435940873)) (node (lf 1107989974220161190) (lf 927851482857455688) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 8707601871202370748430) (lf 1728715) (lf 1728715)) (lf 9445872513900345131228)) (node (node (lf 14765211796) (lf 864785690750451742) (lf 14765211796) (lf 14765211796)) (node (lf 35738356260921) (lf 1044957718626762766) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 32438747504683) (lf 6715398563727063498796) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 1062965521945559082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478797) (lf 8560145030894435418160) (lf 68726792478797) (lf 68726792478797)) (lf 3178857))) (node (node (node (lf 1105927) (lf 1008913530592428078) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 1135007170112225334) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827033) (lf 7231862342004387381256) (lf 1827033) (lf 1827033)) (lf 8523800631)) (node (node (lf 10182981044251920580612) (lf 8264916047727113371672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576115755) (lf 9298167932724164952142) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843421) (lf 1044913185855340558) (lf 1843421) (lf 1843421)) (lf 70927023841377)) (node (node (lf 417827) (lf 1116988373152940062) (lf 417827) (lf 417827)) (node (lf 8657575993) (lf 1062972117538930708) (lf 8657575993) (lf 8657575993)) (node (lf 7449944167) (lf 792726996664057898) (lf 7449944167) (lf 7449944167)) (lf 3277107)) (node (node (lf 8633913991695749628042) (lf 8265042159511796252716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285802504260) (lf 1004417077924724784) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503584176538450182190) (lf 107756703416376) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3506547))) (node (node (node (lf 110511187370117) (lf 1135012670153392192) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953460909) (lf 9150593969139103825978) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 8560081958509419560968) (lf 5973385289) (lf 5973385289)) (lf 113643749955258445145505848)) (node (node (lf 3691241495) (lf 837753098675372056) (lf 3691241495) (lf 3691241495)) (node (lf 11658900736126696767532) (lf 1004384089891045384) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1013431976714764496) (lf 1071938082557100052) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 141303956119745)) (node (node (lf 1368103) (lf 102263037575198) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1071979317867429924) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004680) (lf 882798990016872490) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457353)) (node (node (lf 11611234469) (lf 9298276000423524368428) (lf 11611234469) (lf 11611234469)) (node (lf 8191291231262545068174) (lf 122608297689148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040927409) (lf 1071964470836232252) (lf 16040927409) (lf 16040927409)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 107212585287704) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 8265069182209072152622) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1044957721847988286) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 9445669822222513602628) (lf 1990771) (lf 1990771))) (node (node (lf 5301854223) (lf 1117015863829921888) (lf 5301854223) (lf 5301854223)) (node (lf 16376021140) (lf 8265096213702441074752) (lf 16376021140) (lf 16376021140)) (node (lf 1007709) (lf 8707800026287440527368) (lf 1007709) (lf 1007709)) (lf 70926889558125)) (node (node (lf 118757524684936) (lf 8265069170114444247064) (lf 118757524684936) (lf 118757524684936)) (node (lf 69823216672799) (lf 1004393985898496014) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 1062939679261130788) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 15637733513) (lf 1117005965339246622) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 116009885696042) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 855780690384846896) (lf 7449960491) (lf 7449960491)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 136352529055774) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 7600923349557583544374) (lf 105015240155279) (lf 105015240155279)) (node (lf 9003002018649834406036) (lf 1153051261139943532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662549)) (node (node (lf 401417) (lf 83567984230424) (lf 401417) (lf 401417)) (node (lf 66524816023607) (lf 1008916276150272072) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 7231889366900686536718) (lf 1663131) (lf 1663131)) (lf 1139548161054703836)) (node (node (lf 4362330137) (lf 954857684640038942) (lf 4362330137) (lf 4362330137)) (node (lf 35738356228145) (lf 1071979316391034894) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 765703200144965670) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 90068884532266470469812234) (lf 8264961094718503436332) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 1098994318964588586) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 8560172052492199690288) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 878307492667850806) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 8265006138411358617658) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728711) (lf 747672308961034248) (lf 1728711) (lf 1728711)) (lf 16577880247)) (node (node (lf 10268876947) (lf 7084333434206809341976) (lf 10268876947) (lf 10268876947)) (node (lf 105015911211163) (lf 9298167936022699835476) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1152999578522845198) (lf 1826911) (lf 1826911)) (lf 70927023611969)) (node (node (lf 1466531) (lf 864791188308672542) (lf 1466531) (lf 1466531)) (node (lf 140750441922736) (lf 1004396186398179364) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449927751) (lf 8560081977201117233194) (lf 7449927751) (lf 7449927751)) (lf 3391803)) (node (node (lf 59926672416811) (lf 1008900880974053420) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197523471) (lf 1071979318672736304) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943823) (lf 134148203708472) (lf 16040943823) (lf 16040943823)) (lf 3252619))) (node (node (node (lf 2885804043) (lf 1008916280780783688) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 1116994970625966138) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 74770817679368) (lf 8120967257) (lf 8120967257)) (lf 1121531563521933528)) (node (node (lf 12282175639) (lf 7379562404179991855128) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244527) (lf 1004396184519131144) (lf 35738356244527) (lf 35738356244527)) (node (lf 843877) (lf 765702100364902436) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 10847144912192639614982) (lf 954868679756480542) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026930679425286276) (lf 1004396186532397094) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 1071950177185005610) (lf 15638257865) (lf 15638257865)) (lf 3490125)) (node (node (lf 130304007577765) (lf 7084369475098456277038) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 127557509644348) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 1071971067906097212) (lf 17248919785) (lf 17248919785)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 100060054863902) (lf 1138823) (lf 1138823)) (node (lf 61026049810447) (lf 8265096203806836424750) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 1062965523690389572) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 9445795929609149972560) (lf 16846332147) (lf 16846332147))) (node (node (lf 95667109314694) (lf 123156242088032) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 9150593972437638709312) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 9003074032256896827400) (lf 1827037) (lf 1827037)) (lf 114852675792889672658419804)) (node (node (lf 3959676955) (lf 9298167903037351002136) (lf 3959676955) (lf 3959676955)) (node (lf 106115691372719) (lf 1004399483456716814) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990819) (lf 1044925280483246116) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 15637815433) (lf 1117009263874179102) (lf 15637815433) (lf 15637815433)) (node (lf 114912455614661) (lf 950363986388828202) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 882802288551755824) (lf 15906726059) (lf 15906726059)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 1008900885470511148) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 9298023804341949300790) (lf 96218744414351) (lf 96218744414351)) (node (lf 729159) (lf 639585917903945736) (lf 729159) (lf 729159)) (lf 16712114405)) (node (node (lf 1225023082331226120) (lf 1116976278524903448) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1405189058732695606) (lf 1008922871206674508) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510321749) (lf 792711603501269006) (lf 6510321749) (lf 6510321749)) (lf 69826975227967)) (node (node (lf 6510092319) (lf 94566456066078) (lf 6510092319) (lf 6510092319)) (node (lf 35738222010417) (lf 950352989795991572) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241445) (lf 882796790993616934) (lf 15638241445) (lf 15638241445)) (lf 3457325)) (node (node (lf 129204361732267) (lf 837764097147093036) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576127045770) (lf 1004400585250062384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 8707800048277673082928) (lf 16980484325) (lf 16980484325)) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 1008913531397734458) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477613) (lf 900822185156345914) (lf 4362477613) (lf 4362477613)) (node (lf 2023647) (lf 765686707470549000) (lf 2023647) (lf 2023647)) (lf 66528440295481)) (node (node (lf 1253525) (lf 9150368770466037219352) (lf 1253525) (lf 1253525)) (node (lf 1126004372998078618) (lf 1135023662786642004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 9002893891570336563214) (lf 778271) (lf 778271)) (lf 70926620958785)) (node (node (lf 10773348923200854310916) (lf 1008906378532012062) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 122606552809508) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 8707664936990316838954) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 33538393350181) (lf 8265069181109560524844) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929432590) (lf 1004410480989077554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1099008059235991608) (lf 16040714415) (lf 16040714415)) (lf 3449251))) (node (node (node (lf 1269899) (lf 116561319460940) (lf 1269899) (lf 1269899)) (node (lf 11289920815357025861650) (lf 9150485886046581620800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 936823494652952584) (lf 8120901657) (lf 8120901657)) (lf 8523849851)) (node (node (lf 31337759301653) (lf 8265006119719660945432) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956087) (lf 1004407179635572744) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 8560054952304818077732) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 15503581351) (lf 105561572507678) (lf 15503581351) (lf 15503581351)) (node (lf 5302198343) (lf 122606687060006) (lf 5302198343) (lf 5302198343)) (node (lf 15638257865) (lf 7674728333653995716650) (lf 15638257865) (lf 15638257865)) (lf 3457359)) (node (node (lf 1433647) (lf 8264979110216524578862) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 129749620613180) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248919729) (lf 1099005860212703292) (lf 17248919729) (lf 17248919729)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 105564055535646) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 9298276001523035996206) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 1062965524495695952) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 9445831973799331790956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113261375774854) (lf 138549404876924) (lf 113261375774854) (lf 113261375774854)) (node (lf 93696104730989123407855638) (lf 1116998269160849472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 6493920524759159963662) (lf 1810587) (lf 1810587)) (lf 141304224768237)) (node (node (lf 12550627475) (lf 1134990677437808664) (lf 12550627475) (lf 12550627475)) (node (lf 105565935583406) (lf 122605076447246) (lf 105565935583406) (lf 105565935583406)) (node (lf 7852597349) (lf 8707718976887310499876) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 127554490237064) (lf 123153758814238) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595131529) (lf 950373881993625642) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 1071953475719888944) (lf 16846250155) (lf 16846250155)) (lf 3162467))) (node (node (node (lf 1351813) (lf 94568939765804) (lf 1351813) (lf 1351813)) (node (lf 131403384971407) (lf 954863185017077814) (lf 131403384971407) (lf 131403384971407)) (node (lf 974919) (lf 7674512142180183867400) (lf 974919) (lf 974919)) (lf 16443547861)) (node (node (lf 12013707411) (lf 7084324427007554584600) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 1135043453861691468) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389369941) (lf 9002803819577788989454) (lf 8389369941) (lf 8389369941)) (lf 115457138711701987074490430)) (node (node (lf 794689) (lf 95662612267038) (lf 794689) (lf 794689)) (node (lf 70922862567473) (lf 1004410478975811604) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547845) (lf 1071947978161750054) (lf 16443547845) (lf 16443547845)) (lf 3326257)) (node (node (lf 6862972516324592599178) (lf 8265006130714777223212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947140) (lf 122607358148656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1062947375842558002) (lf 1957999) (lf 1957999)) (lf 3342703))) (node (node (node (lf 10268778631) (lf 954870336271843392) (lf 10268778631) (lf 10268778631)) (node (lf 11879702701) (lf 1008908577555447866) (lf 11879702701) (lf 11879702701)) (node (lf 2023575) (lf 792708305234821128) (lf 2023575) (lf 2023575)) (lf 70926621024313)) (node (node (lf 14295408773) (lf 8264961083723387158552) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 1135043453995942008) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 9445498659048394145812) (lf 8657838161) (lf 8657838161)) (lf 17249050817)) (node (node (lf 1351813) (lf 927843783054671902) (lf 1351813) (lf 1351813)) (node (lf 1613893) (lf 1004410480049553444) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1062942977796014122) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 11068532865974057410602) (lf 9150539918246993887276) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 113813078204559) (lf 14965768248) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960209) (lf 1153025966801928252) (lf 16040960209) (lf 16040960209)) (lf 3375485))) (node (node (node (lf 11476787339) (lf 954876383787122766) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 1008911876090331200) (lf 16308986035) (lf 16308986035)) (node (lf 14564368537) (lf 1098953083654209544) (lf 14564368537) (lf 14564368537)) (lf 16980599019)) (node (node (lf 31337759285257) (lf 900803493458673688) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148527) (lf 1062965519663857672) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 792723698129174564) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 127005875364007) (lf 1135017065582231582) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503843527) (lf 1044957720237375526) (lf 15503843527) (lf 15503843527)) (node (lf 15638241481) (lf 8707908131370195288106) (lf 15638241481) (lf 15638241481)) (lf 3490133)) (node (node (lf 61026184060971) (lf 864786791067549742) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436448841) (lf 134154579509308) (lf 5436448841) (lf 5436448841)) (node (lf 15638077617) (lf 1153051255569743932) (lf 15638077617) (lf 15638077617)) (lf 107212584501272))))))
set_option maxRecDepth 524288 in
private def p26193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a418689c2936732141348c71029e31dc1938ec902a61c4c3ed871f04da26cc15f8c591d2e26a418289269def1f6c38981529deb156461d8ef380aa060a764c3ad1d923122778c58f1ccd3bbe6488c3b1d53163c10b806f035930fe0c1805502a61c643de87030e261f6c39585090a1605ec2ac8c910b1e3aa40a783ad1892050414082bb035e01b40058025007a30fa0a9c3ad189205040a94eed8096083c0a08eed02da13bc27a81551db23baa776c1410e3e1c843ed87dd0e261cb40aa84f11dd5054e0aa8eb902a614a46498373191d1d563de87549dd701bc10781ac9ccf08447334ea9817202fc61f4e678aa23aa261fc3ad189230fc0178e669dd305040a94ee7898610ba772c4870b0e19ba74bc2210446314474b8c849daf01fc76b4ee3899a1aaa770c7db0e26056276fc3ad189207440a08e2303523244037823318753b7627a81709db7077463b4ed98dda1c4a3aec7910eb93b5e11281c29dab3a2c3894ed3875a31240a081f704623a8c0d54ed1899a12ca767c37b07553b3626681269d9307440ee8c59191e01e42cb8ec89d97012c0b84ec983ca0712763c37d00493b162c78ec39d8206aa757c1fd00de3aba760c72f0f9e1c5c0aa4ebf829e141c287818300320a02711c58f1c453af638a8e8d04b13ab60a781f71d5a3aee00b801d030614241404ead83ee053c75d8183003201541408c3b0a1e07f47564ebb83ee141c2ac81c7192207fc62c43738a720eb46248027006600bc6448c3f06b210a41b94eb9828214b40aa4eb7875a312475ac1d718ed3ace395871f035606a427a800702d93ac638b87cf0ea60b92757c141039606a2756c1c718b13aae23d84609c9f0504291815a8ce7010c727466b8cd6112c33947ab8f9e1eaa090c121023e00921d6c15d075a39c2754c1450e3e1cac0b6800703593a9e648824718753a9639786f1013d3a8e2c78c90875b01d461d83ad01523192750c20904b13a7e15d82e49d3b050c14b82728e031c0474dc7cf0ea53a660a181f702d605b414e804b190a08ec61d4e9783ee050c14c816b02d215440258c91047e30ea74ac59f09653a4e0548c3a8e831f6c3a046a98d5212743584e9186b20dca3e6c7bd0f993a3e2d782590f663a363ee873a8f6f324461d807f1c651bd637a87b69d171f6c38f46f18de21c8a3d2c4fb0dea1e92744c58d03553a062c98595096539ce62c8c651cae07ec1518c849cd71c7c3ed87388e971c84377c7dd0e590eb60c283ad18ed189e05e82708a4b08343778c58875b0eb464286271926149415e8e808a4b1d2c2928c588de71bcc3a346ef83ee086c10c8e6a8a4b31440f68c71075a321414c86271926050c2928c3f029201e40c98285191a31b42a680bd04e21d0c377872102d607dc10d81c30b3a32423a5cc71075a321462882990c4e324c0a18525187e083415f8193050a3234636854d017a05ac73f8270875b189c649874b18ee323c1d68c5903aa163462881430a4a30fc638828518da02f414b82c504e21d14378872f1ce606ba1d6c6271926314429281ed18e20524111803f03260a146468c6d052e01e461f8c6d017a15340a18af915f6070c0df85110b42167415d82cf192209c43a186ef0e4205ac1d6821d008e30ec01280c108ba0f94050474b8e9631da733ce2701891d2e3138c930a8207b4638814915f22bec2f985f7191a3254733865f0e9631642cb82230382070c16782d1010612cc35285bc8e97189c6498c510286149461f8c71050a31b405e8297058a09c415b87410fb61d2a740c28518d9189e628862703263232313cc770c4e1a543488e81191d189e638865d0a3e153431385629d0f0d64022854306dd3a161ac80450a860dc2313cc710cba147c2928c3f0f521bbc3e58627083a107c6448e8386b201142a183728ddb1f6c39545258a4a323c0c982830512323463b8c6d1926147c37686911d0317dc64a4e7f8e4239f63ee87428a4b0a0c1448c7718da324c34a85250ddb18440a38c71030a064c6288c8d052e197431187c90dda1c7c3a083ad001209d273dc489075539e623d8e77899610ba73ac223037d39ce0f6806d1ce300fc04447b58f6a39be3e787169cdb168404181c48f471bc43d184fa9cd730ec648807f0b3a070a734c4c308f2139a04fc1450096083c0b6409d813a005c04f4e6798ee325419d8c709ccb01242a6816c9cc7058c730c0dd0521397e04184b29cbb186429986409cb7174c28c4e598ab216442ec47678f821d9a72bcc5118ca07e462c4e3989b2120c37184e8978b136c71c4bc3978a2f0c2304e5585960a0428781c69ca70c845ae4e5185b61a0e34286830a310eb62a6816e874f0eb422483a69c9f0d64214853f06e539361ac854301c20dca724c1f7011a39222cdc59b0b3212ca725c4890219392645280911161391e08c811b00493916244810e9c871e542b5c7e30ef515a62b584ef0ad139061d883c09c7f0ed41f64e3d8d0238ee0d982d89c730de41f54e3786f2136420283e69c6b1a043574e338b3a071a16ac48b021d04460df81c3023a167c2d084b2820f0444226810685a70b5425882d29c6316342d74e2f8a8e163c2e44e2d88b6112c03483a89c5711dc15886649c5338a409f8133133538a64b98135152d389e61f80fd18e1389603b807b0965388e0a28215057e06aa710c14102ad) (q (ReplayFast.packedGroup 6 0x18c428c43738f3a1c4214ec4c50db613a2119c6c9045b19dc34c415b89b239a20abc03302ad056623d84cb0859054e1d68c4902b2319475a81530a4a32140ac8c6518ee0ca40ad8eb0835f1e74384417189de13c42e3415b8a4a32140d789b318d905662928c8503ee06bc63683ad189205040ad8c930a5a184411682c718b20894110822718763144648804b053a15440b8871f0e421f6c3ee87130e8609d40028158845b06bc636815b192618441d68c490a4a32140fb814106e631641198c51045608b461d806f03621cbc3e7874504e60a54638423386e631640d78c6d02b6324c30883ad1892149464281f702820a7413987470f7a1c943988723187608cc648858f0aa21c5a391c06f00963b740d84373835e31b40ad8c930c220eb46248525190a07dc0a082250442089c61d8c5119220a74025855104e639fc0b8415b875a31241b9815b0a52148c64785f319190dce2928c8503ee06bc63683ad1892050427a822d18a20a741b98c91044e08cc62c8c3b058e012c0b887210fba1cb476f8c7686e706bc6368525190a26cc0fb83ad189205041168c5109ea06bc6368525190a0a742c78c59044a30ec02581710e421f743a184f904e508b6110822d1d4631620adc525190a06bc636815b06e60a74628822d1922151c0c68c8c86e7149464281f7035e31b41d68c4902820dcc6488227045a08cc62c8c5118760b1c025806f03621cbc3e7872302d10dce27b8525190a07dc0d78c6d075a31240a0855118a208841158c5918760b1c03781b10e5e1f3c3a2827282b70dcc6478525190a07dc0d78c6d075a31244d387dd0e2a1cb43a189a918b2056c4d9c2bd18ed056e1d68c491db606bc6368525190a0884628829d075a31240a08271000a056a4d4c141058e074c74449a78e420dcc6478c710a4a32140fb81af18da0eb462481411d2e316416381d31d823a22395c14102b10dce1b98525190a07dc0d78c6d075a31240a08c770e56074462c8225044230ec628804b053a26cc0b8472b835e31b41d68c490a4a321415e81f70282056c38987db0e3e1cac0d589a918b23144112829d1d9630ea38bc171000e06c2292c3ad189205042928c51045208d4121824118ca31646488c3b03961c5c754452598ee269c62c83ad189207444d3852518b1269e0d78c6d075a3124111823d18ca32442a88e990e3e1f6c3898eb502a514960a987130fb60eb46248ef11dda3a9a0d7c1af075a14940cc41fb807a00920d7c1af134e054c38a87dd0f521c4c3ed872b0a4a31940a783ad189205040fd8c8505463ab47398ebf1d76395c0e38c3b18b201bc75481ad187e3242739c1fb190a269c0a987130fb61cac1d68c49028208d412182411dde316272bce570345269e2928eb718c907ee638852518ca0cbc0d783ad1892053c0a081fb03ee269c62c8e67191e14a40ec82590f6e0552733c59700f207ac0e249a783f6149463283ad1892072c0a987130fb61cac4d382451d25269e63283ad1892072c6488e2318ed082602a809683f71494632820918b207ec638832f075a31240e589a6841331c42928c65065e082403c81af0a4a31940a781bf0392269e75e81528f6f3a3438a4209835e1494632814f0412081c3db41af98e20eb4624852518ca0aec0d78c85065e31dc0eb89a69caf155477947178e5e1f3c38b8152835f0aec1d68c490a4a31940a082cb18b2072c0a987130fb61cac0d78c9103fe163c0d541af875a31242928c6518b2072c0a987130fb605040d781f704863acc62841af875a31242928c6518b2072c0a987150fba1ea438987db0e5606bc61fc4f109ea16346478c710bba176c64a8c8d0cbe158a0d7c52518ca0eb46248c590396053c0a081af035601bc72b8e731de914960a78ec50a4a3b2463b45258a4a053c1348ec51c4e316461f8c769c4f01e473a4c3f82a61c4c3ed872b0a4a30fc1188ea31dc130fe7138c8f02a61c4c3ed8525029e3b0c2f08c910b1e399c62882a300aa30fa761ce27191e054c38987db0e560eb4624814118763aa47614ebb829e3aea713c1530e261f6c3958525029e0eb462481410b1a3b84713801700da01d477b81ac9dc30eb4624814103ee08bc0d6806f1875389e1348c71011200f47138107067209b445f4ed3801a0222762c52504d20eb4624814105760b2c62c8c7703a2054c38987db0e563b4c7628c8f0b1a3b840d74ec58a4a0b2c62c83ad189231dc0e882bb02a61c4c3ed872b1da609a40a08ec503523b86036806f1dc230ea762c52505963164134814f03ee3b1400b80751def30ec10b820f192231442ac82a303053b160fb8ee11d8a30ea770c089001a025a762c2171d87178464845258a4a0eb46248c7703a23164292826918e2053c1d68c49028201e463b808903ba009c0208c8f1912165c29781c31d2e26ce770871e935307dc1108edf18b11496292832513660aec4d44e9b9d361c5a4d4cc77134f3ac40a9452593660aec6428269029e0eb462481411df231644d38c510a4a3bdc75949a79df231644d982bb075a31240a0818d191a148c4d381f7045a3b1464849a7875a312464685231df231644d9826904f20aec642814f075a31240a089a703061564648858f042a3b0a4d3cc8500aa30ec10989a9134e0bd44904ef9936632141348c7118ee0c9c0a9871304f21f6c4d6871f1d2e) (ReplayFast.packedGroup 6 0x3dee01d806a9ef3013c0354f158c3a3c527bbc5a5078d3dd633b86b89ee70ea47b8c45b0ce13dbe71280888f8b11e43e24f6d8a323dae1d985cf07c93da63bb83d49ecf19dc32186b89e8b142432040f181e23d127b2c0350112005c0354f638cf6190c36586ba87c3166c1f083b68ccf0ac43334f6186f20f9a7afc37707a53d7601d836c9eb7120c37184ec8f8703cc3e14f5989061b8c2724f578cee1a5a721ce4308413d563b583c49ea73b2c1e84f518eda1df27a7c4230ad61e5426847878f0e1fda7a6c0e10c813d2e3218f498cee1aea7a3c4430fe61b027a2c27b01813d0e29f836e9e83131c2734f3f823a049a798c4b70da218842688e4308493bae2198e870521396e33d86ba9cab14d41b74e4d82e60ab2713c6d10c4238aa3f7c3b107a11f8e141818905551f7613c82a48fb705cc15247d78b0e0e9a3eac53506d51f2e326866e8f8f00dc01d842c8f8b130c27247c381e200923e0c7710ed11efe2458f308f7b164472d4111829a04423dcc03f1c991e760a78e5482af14bc0ab475983ca389a313c1431dd513860a3862682d3050c0b44275828e09d2139c14704e509de0a3827684e3051c138416d828605b20b5c14302d506b60a281ac835305140d441ab828a06aa0d8c14503610d8e1ab836286cb0d5c1b24155828205521e9c4d307a5109620884248843104421044d189a2138235dc4d50d7504ae26b812a8d7b135435e46b989aa1ae2360c4d50d810f6626983d887af134c1eb43d189a60f421eac4d307a91d463ac87508f0f1e743c3478b8fba1e2a3d9c7dd0f951d6e3ee875a8e2b1f7438a47b18fba1eca3b6c7c10ed91cde3e087368c2b1f5c30a44438fae110a3d0c7d70fa91e363f1878c8f071f8c3c1476b8fc61daa3c2c7ef0f091d5e3ab87be8f231d5c3d8475f8eae1d7a37cc7910df103a63de80e88e9b1ef43a647038f7a1c0a27dc7db09f51e7e3ed87b88c2b1f1430a478f8f8e18523c6c7c30c2913ee3cf84fa8f171e8427d44958f1a12523c4c78b09291e1e3c784948f0b1e1c24a47838f121252221c78508851c163c1844281d31c140744f1d8a9a05be0a1816e8d7f135435f4e2b8c8a38aa76bc48b1e39056620a81589d8b13647624ea9828a3aa271fc14d1dad38ce26d8e3e98930534719436b86b20daa1b8c35906e1030620d80c08307052c0c141bf829a06fa275c4d909d5139e26c84e689cb13642724433882a10ca216c415085910c620a8430876f0d741db436d86b20db21b7c35906dd0f9e26d83e689db136427641c7829a071a0e0c14d038107160a681c4838705340e143e989b60fa21f2c4db07c90fae26d83ea87db136c1f643ad875a3122140c14f0501399e0a68e669cdb05347364f3d898e3b7a79dc6c30e4513a626c848309d13ce626384d90902102c2734efb801e02622bcc66d0cd63bec3248578885f11f4265841501c218e42174f379e320e42334c4870db216043344f359dce1992782c4cb082a038478246b18b6e18ec3584f3388be042a798c10b020e117c02c866f0abe0e52797c7e90edf1e743b74f2d8efe1fa2388c3771c820e44388876a9e5703bc0864f29854e1a62793c7d30cc53c9633f867d0a313c8e25886ae8ecb1f5c3b24f218b6e3c82786c4c51e193c862d985189d87136426286dd09d11fb63f784d50fda1aea3e7c4d91d851d163e787449e3f19ec26a83030c8e1aea78ec64d0ce1199e32286669e37169435644c988fe132278cc7710ec1108e20884229e2f136427444c98c7a132278ac41101861092789c45d02111dfe3ce877e9e23136424284e88ee31fbc3b84f0f8d0239a2628c14d18a13c3636e8ede9df7192c2b686689d1b18ec35744c9882a13247464bc5880e2f12317c62f0a311f8633282a7854e1f82751cefb0cc907ee06881fa81c7038c7514ee1882a132c0708ee0854f1f8c3e942a5854a117c1534f0b81b203bc23f810a9e13127424f82d69e0f104431084249e0b18f42174f03890a3c060778eb09dff0f7404e4efd84f20a3a77dc56b0fa53be632182329cf3105473c474f8fc61d3a77bc41106c210823a1c6770e853bd601a80888e8f132c3a34ef381ae3bc608e8ecc9ddf03440124ee793661f423c0c7ef0f02110a73bc4151ced3b8623f842e9dbf1364205848109c93b7606181269db7035c7664ecb8fea1dde3e087769d9318f426486aa9d8b1b84761c4c509d13b06189834c9d7b035c0834eb7883212ca75ace2500493ace245866d08be3ac606b810a8e47136424187228af315e428c86a78b6619fc3534ead882a3b9a3a4c7d70e911c1e3eb87069d4f192c32485189d47034c0124e99899a1a043554e97842e367a749c415085d10ae20a842a8f371e743cd4e8d81b210ba744c62b0c6e146273fc27905a539d633c82df0d3139ce26686ac9cd309e416b4e578916042a649c48b0c513246263812698e3121c3bdc5810ce11b6e36d877a98db03ac07680248dcf136424186e698a3165c0e14c3f8f2626ce3f787ec935309e415449a789aa191c17b86ba8ec7035c093474781b2049a3a1c4d50c8e0c3c35d47318c8e0bdc119472d81aa0334012429d89b20a72391c4c709d11c7e1bc83aa8e2f1f8c3f046e7898e1b9c27447118fc61d8a119c4d50cee1b2411986bb0e131f8436dc7e30fe10a76241829c8c5303bc08545258c52))) (q (q (ReplayFast.packedGroup 6 0x4282813c1e509b642640548b528f7705740f28b5303d62d9403c84db204e1eec8428b0d213e2d9c850c59d0ab2176284fc4db041642764a58a15811e28523ddcb531696066c84d8b670b1608143dd509b89b616742a985d8a1330274586502782ba07945a981eb16ca01e422b84592132409c5b3823d04722d745a582ad16ae0a644ac502789b6264c0fb8b5b0392162c3dd8b4b046a08dc5ae8b0d06520f2c12c897716c21ce481385fb0f3e2d8c2a385c6a13307dc5b280792132426c5b347bb89b61eea84cc23d047e426284dc4db0b16426c5a587bb8aa2171c3dd86f102da011c02580991619426e11a823721332d740948b0ca12f01fc6245093894a128c84950958ce219b42b68e88a12709e416d509182da423e2b2908d8f221ca2845c04f013142262528497024d421e1448126a10b136c03f80550141420e2458670a1030a34214828aa0ff01fc11b81c2a0fb00ac710507b873a3a1a83cc23f038541de27784f50b6141d62e186bca0e7121408550718ba60dfc1f24f4b8d8a3d2a4d6c39f0a6a00ec1b8443788ce26b21e8c7f50fee1ddc3cd83d1086e1342837c079038d41b601d8535073e0dba773c6431dcd41ae11381c2a0d3036421650678a7614fc3544d079a0e35ac68b81cb1b35341e68381cd03ae33da683cd0703a2353a832c59d1fa9418e14880bf0501418607d805c9a07352c68181d11b29347e83090631a3e076c688506383ae07646ee50619a0636a40ee8d94a00f401c819c13b2065417e032805f0049417626184791e2d39162c28e449cb7190c72d505b8972134282cc40d20af18341ee86049eab3d543ca505588f63912829c4cb1e7d41462b885d50c15124638787770e1a135c0478377088612441e9504f893a127c16c504d82ee1572825c6c50cee3b9e3328ee70d7141261da8024a08f16541db504588f60eaa7dac03d1f693d4e2e1837707623d4c36050438a620672820c6790d3140fe03a809aa07b1cac81dc56520731e4438e50378cf61fb281ac44d08ba0ea2819c135115140c609a8401115d40be37c87ae87ab0ec41ea502d8d9622ea815c5bb0d5940a60d982d2870f0e1c210502784ce0d4a812c965025a23b24d6c4bd06c226b2811c13b117140862d6869aa03f19143218a46a03b0c0c1878962a03727dc36589faa033072c0ec81d71ad927b60e881d31b390bfe17f89ed06220c1c4a649ed92720c244f642ff85fe0c0c187893a85ff0c2c17f830d12cd405e48c812d133d403e237900ea0071914801501580863a42809c4070c153d1e1bb8f46a0231afc61fcc3f09a1403e23484771221403625e8424922740341f34471922611c4566500d848e0f92801c643200625627efc5331fbd05160a281cb02ad3a6e0e881d71aa90ba60aa8e9b05d1402e2dd80888fdb1fb4268500991be04b44ab500792c204b44744c3598621a5461a442386c2108a802cf2d0459400e09688e09e6b19dc79a86ba947f190c3228a3e91c3190c32288e0a003190c3228a449fff3ff445b813512293ff609d812d13353fee48b8ff9825a26727fbc3610f0d3fd603781fd03513fce20484ea98a307ac6284ff1923604b44d04ea388d2188425f8ea29fdf12c40934e4586f2101c1d5415980d203bc72240df86d2037c0ac4fed87d63fae22484e49fa33f441d14fe98c761aa23dec6ab0d5212b433e87bc8fdb1fb43c947bd8f7a0f927f3c2b112453f9631086649fc701fc0124fe18c6619aa7efc5310d513f762fc84e49fb710242eb860a9fb3126c2724fd78cf60c1c35d4fd580f2070a7e9c401080627127e8c03b1d213f3e1ae84b29f9b150432049e98d8e27a27e5c26d069d3f26175834e9f8f099418a834e9f8b11241f24fc386c237827e0c17d004926a6226844b062626a27dfc3130afd3c3e0b9819a8aff047478745778aee15fc28c4fbd82ea06627dbc5391f23164428c426184c20d3a7afc1bd05b126fe71088bf8ebe1c72089c9bf02261b0c45f8f51890a249a4e1c53b06dd044e45f811301b2044c4df88bf0986121421689c19d2614fc4e08fb706dd27062618485085a056c1ce8106822722fc4df84850226249e2638f16822726fc36e8113124d26f601a8f8282273e4408949bb8fbe1a5a4dcc08f1ebd044e08989c0935b10847a883c68f0f12f47208f510841044e4de89b9117e26fc24284c709ce044c20489ba82270ec425e8411117e26fc2638f03022626b43c389c29f771e143b447eb8cf21e123c3c4d70cee1e1c3a141138226049a3a8c7510fd53ee623f80d9099610b4749853f020e01941b74fb789963ed6020842c9f67116c1d54fb186f20f927d7c4cd0c3a1aaa7d6c04106d915e624585789f5701047d4c53f06e13e9e1bb87ee9f4b122c7d1c5830ce13d3e25b846507fa0d847a74fa18b0619aa2bcc6d90af13c8e2668f231d993e7e72381269e2711247894f498c8e3d222bec57d0a313e56245810c937f3e544df4f9d8932049a7cdc28b1cba0a423ccc7770f313e661d585351f2f01047484f95826a249a7c9c49307893e4606b88be9f1f01440cd4f8d88f23c12751cea308493e2e01e8f6e917f22fc09689268c7f11e40708e93085a18fc7c34f8981c210b27c3c04106dd3e1679686969ed33da43fa4f8380ea02227b0c4071ec13e0621f876507213dfe1e284930d2d3df60bd86510ab9) (ReplayFast.packedGroup 6 0x9c2c78ea9035606b4039807101910a6e027809a8193133c22a844701920fbc13bc585074503261e287690ee21e1433d85cb0b8e153c1e94027972a096419b8b90801709dc2c78b9c80070014020853b1d220dbc1c2800b09e2000a002cee9000a0552001c2ff0a7601041b780270b1e3a4438987190dda1c0c0d6800301920384160400b870a13c4013858f0056002c76c8ee8804f2e9414d802689e3148c2a3903b02a9002e1c282ff00563ba438c871d0e061e440058523079f151c2b242ff89b607dc0ff820504162dbc58982c380aa40fa005c00b174a0a6e1cd80b31741002e20e800b016603845a1839b168109de26d8b9d17d607fc75481ad1c462c8c0368007181a2d8c5bd805504820282064c0411d220dbc20e802703fe002a013caef073e2e92005c1ad00160322002c52d0a4614bc27984f10a36009c0018005005600bc14d81ff035a1cbc3a282c317d62cfc60d828717ae0b1413b42c386de0b043398c2920da2c12160cae7073e2d0a154c14103921cf439c8e6f0dda055c7748155000600ac017851b09e2148c296852902d207ac14d81ff03590a6e5ce8b39176210a480a41698c5e3092094c16903ca04a2117c04b043a2d8a094c16904be08a40b4822f0e3a1bd438986ed0252072426d829b17322f9c0f88c110a520aa46098ea9013a2c82154c5eb1c621a4c60a429b84d60a52106c58b04190a565ab832082d304a4114815d0392136c5e0816903ea2e2c3d587131d161bb414a829b179e3aa458b8075014201540238b7104222d8a14dc4db1cb22dc4776809d162d0a5614a8bcf0486091c5b88eed162d0a560fb858f1d5206b458b800704822d8c5b8416982522f0411481c903d62f3429481550e263a2c0b481f7047608d411e8b1716e22f3c0258b6284f70144155420d8d2616ba0b4cbcd0a52055438c875517822efc0b4829306420c8c1928e9e82d32efc0b481a986722eea0b4cbcd0a52055438c87550e9a2efc74f906f09fe143c5dd82b5056e194c17486890d2a2f4407e864101c22cea094c22902ba072425284a305d604a415d82d905ae06cc13c81e5177e07ac5e6852902aa1c643aa8169035227c449c82fd069a27ba0d4cbbf03520bd417241a985d6252c17b834d127905a60b48bbb05322dc48429099162e087c5e7416989b605a44a989590b862f3c84d9099033505a617c82e4825306a40f281a9045207245df81eb179a14a40aa87130e323a2c3a6820d02522dc40b48299177505a60fb816b02d215440258bcf047e2c5a094cbbf039207ac5e6852902aa1c4c74587190e9a083438e86f50282136c11c8237179e2c5c0b9827b02520a544c9830312a50a5626d8309060228ea094c3cd02522b8c5df82eb03920a544ac82ed069a25da14ac2c3057a0b042c584cf06061adc2e0881709f616c42d784c10d2a18543c4427b8b1614a40aa87190eaa1c4c571814109b6133c09489671036257c4a686b70d6a1acc17b85c107960f3c5e982e712b613ec5e385fb0d2a1b945e4901d1776198414a829b0f1a1c12106c079029a071c62485070a1e14445e7820d16e2421458b821f04f600640bc828105fe2edc15e89fa84f70bac22b845903060a4c1548bbb04f60c9c15a8025006a00f457880ff1675083626d8551043605b4023804b01422c5a0d4c22902ba072426d84d904d22efc0fa8b8b057e1eac389871d1d161bb43c88e23179e176c2c88bc90a4606a472c85d90bba2dc42a2856317a6083480d41a983ee06ac0d484f5000e01bc0b68b17048a2dc23d5c14108aa115c22c844702ae3ba475c8bc3005e2f443398b3a845f05040e481571dd20554015802f0a4614b4294822f03e218be5808b47185a306421489ac845f07c4612422982ba18bc3d589f504522d9c57485db04a207d2114c9f5045208bc574c25b16a508be2df84db04a20934124807500aa0262114c9f5169e07241148b53045e09040548b0c845f07245a789f504522d4c2df84db049601d404c804f015e2ba2114c229045e15445a549f596c22da44fa85e716cd27d65ad8b4f09b602745af8b0d16aa085c849831f13ea0afc5ae4b6984ce2d8626d8b5303ea027458680ad0be22d825b1c55102d92d7e5a784db013a2c343dd821316ba394c5abd093063d1eee26d909c8f57057431787ab0f752d5625284a31ca60c8416c82fe8f772d8c5a784a50946115c26c8497088e049c5aa87bb05b527d626d893b011e27d25aacb5b16c6129422b84d9092e111c0939007058a2d543ddc28716ae2da4337865d1ffd1eae06b90888e9701d404c422f845208c41178b4b16ce2c3404f874b1d5118be0ae81c903d607945ad8b6516a61eec81381b70c5e0cf40f58b6516c614740f28b5303ee072426d84d904b21cf43d586f116be2d9c303854721412d7e0fb823f04722c345a5804b0a9a05b2317c1f7029a428c5a58239046a08dc2aa8b6716ba2c342c583290d6609645b587390f3e18bc2e483cb0bf62d82317c2590e761ec427790771d1e1a545b485330bf62d841dd8b5f06b201043178e90a14707dc8528b0d214e2d9c11e8b5d0652178c8518b6b09de13d43498e8ea14f154485150a583ee01e426d823b047e2d745b383290aa2096439e86f102da011c04c50a3809605b40568e8b16c21ce42fd8259067e2daa850c565213f0e14206509989b6)) (q (ReplayFast.packedGroup 6 0xb5c26785fd024e0a1c06444cf8352129425184d9092e1ab409380d7050e133c54c8975026223ea194c4db011a0aa60488990840f000c26d845508b2125c1038191030a027402b832906460aa479f4329840e2ba40a683130eb1081e1038ae7040e053400184db08aa115c22c8447069602743ac8329059619c4145819700ae0aa2103c457088e0634103834b0ce20ca60a680030946125c03c875918a2070c16586ad09fe143c1458f4d0519081e0c5820700060ca4582828b0553053403c803d0386144477741a980060c945788b1903520aa4577826306420a5413c881b02f201e40e1828b0a2207ea577caef15e92bf616c8a3b80f23142154cafd03520c9415485f714750aa60d4818515e20c94142826305512c1622a845900ae2c140bc8320963312942518b17829e053416d4b0f961e2e540e98bf8961f07440ee8ba8961b050c7324b0588aa11640ba8056960709e41904b0183962d6a578c32515e20c7c13181a895fb2bf41a0833917c92bf65ef834718112bee5fc8bbf03b22d6a57bcc09176a07546184af597ce0cc45ef4af1864a115c22c8aef17ce0284726829a95df0cac19c8be095d701e40df4ae984460614573c81b06412b8e4f186cf13d50326251845709b2125c22386af01912a962b190390e55257617e82f312b928ee25184970d5e115c26c84470dd617f43374a2d85d60d32512c3170699142e2858181004906a6512833d035128965df834317bd27d6028804f049527c60da8fc093df25bc1b0896885370bb44f7829b025225da4f7c2ed129e28e44afc30914492566279827492a716340d6494d83ce0b6a40dc45708b20ab4155832905291ade54c813512e908a60f886ac814301c435b80a10451205e26c8a2314361b2c50f47858f0a08741088b128f0b2c3c10b8b6e8d6f1e14038c0710d6d1e16114895b0b830c4452a4229941608a42e087848f57023c500478d8b1616c23c2c745127a0bdc49c474585fa0c3c4f746b78d6e27ec17e893a8d6f0bc4179894a8d6b1b543648a1c8c5f13643178a1d0da22882317c6c70c2b1b1450c45c1894a128c734454f940a1b1c50544f196d62d6c3498b64899f133c6008c090d1e2fe2267cc350d261a4461643379daa08ba194c2cb063d0bfe29686110c450bb617682fd05ee0bcc4a642ed85da28b4178895885db0bb417a8966858306cc16d42a9894a128c22b845905ae0aac190429b861e0c0c4ad422993e624f41848a0a840f08dc842416980922d8a094c30114a9032633786ea81430c14183897680e70a640b5407185f60be41778966800704a4057800280db01240b740058dae1b4c56e4003800604a4128822902ba136c00281f500da07dc039807500e20284577805503f22baa039c1f709b601cc72c80c9162607e458740c983fa080c5b74073975a07f4597406d839201b45d68bfd160607240388b2f1dda2e0c0c78c270a46055438987150dda1cec75782bb058a0afc5ed8c13054601ca038c4db019101b626d85db00da2e9457e807101922c9a038c5db17e2136c7768b7f1cb2090c0388c0f0e720afc3768eae80db136c29181550e261c54376873b00da2bbc57a816915ca3bb47578aeb057e39641218af682d3136c12c832915ee091c04e406d89b6177c03680c980ea422a036c52302aa1c5439d806c80e3136c72c82450bbe01b60388258800b07ac00181290452072403c80c90e261c6438e87151d161d043aa86f50e7600140fb806d040e2c0c0b480a9165d081e0fb807909b642641038aeb04060274572420783ee312415d859d09b617642a2909902d20a6c5878b81040e14a45bc82cb16e60aa42708273166a13e430885b10b5e2e143498673170e2dec2f483bb16f90aa60fb829306420c94172429b8576080c1008b2105962c6414d816f001209c214dc297163505a626d829a80db07dc26d8bfd15ea42645bb820305362c7a002c1c904b2072426d83250666001419e8bf917fa2f9c294859d21321764190815516ee151414987131d1605aa002c333067a2ff411e8be6800704a411481c909b60aa400181eb00f202bc0368259000a027404c823b009e2bdc1948af4800b08a409482a90392000c0f580af00da096400281b302d20ccc1608b77046a2f9a160c0a9058105a60b48ed501910b06587823504b20ca459041698b7e09440b3855102d6093c1498073863a0c9412c4005839208a409482a9000607ac057806d000a096419e8072819305040ab8ee902aa3ae401785230a5205a2039cbf9163e14a41178ed502a901c619e8b1f015a2fb2002c1c9045204a4154800303d602bc03682590252000c054800480db01e40a684a5092e07dc102820b000a002c5728b2b163e2c3c01a852900a2055438c875505ca0aec8378511004a009e06881268017136c04e4005800a2c7c19b8b1a800b421419e8b76800708a4094825102ba07240fa80050e261c6c74586ed0f3e1d74001800b004e0bfc26d8073014a02cc59280750132011c02a8b6316f9009e02c8455088e0e942f883a88017072400580330a5e16941548027039201c41b181c900e20bfc26d84d900e601b41fc8403156901ce26d84d9081901b626d806c80e30bfc26d84d9081a01b426d84d908020fd41ff8aa480db2e8457d858f1d5206b4592806d2115009e005838506ca0d8c20884bd05fe) (ReplayFast.packedGroup 6 0x2e9260cc3fd06c2390c2684c1588fe3ee43a38b851c8d304e2658c1198223a4a1dcc3b90d2d304623d8eea981f1c5c3b584c10b5a3dfa606ce87086530060a4828a97fb035c76d81070232046c82f4bf1970200fc5f6c03503452fae23d8f0497cf1334070863d1dd52f96184903697c3021c7cf400d801a003c04b471f8902101438f42c1823a1a04160448f891e3e4a5efcd090f1e35425edcd851bfa07446954bd78c8a190c51c4b7f81ae2dfa5e9c975025a23ea5e8c11d1c752f3e6648ca703a232ca5e6c15d03310b1e0968820857f0afc6ba8dc3058a377215fc2bf1ada0af46ab42bf858e0afc6df4bc99abe19746c24bc7811e25ba5e1c8e3025a256a5becb0108fe3d0c5be4bbb84fa2eea09bc88b026e20a25e0c44508a604225ddc0eb01812ede222845302152ed62258f329763053c0a582aa8687365c6d0841f19c10cf619e83390686368a19ecd93067a3742198cbb106720cc41a18d9497632ec46c7833d1b892ec6199832b1b192eb61d583a50a6a3a425c8c11b0232035c083803517212ea608c814f050214547234ba5882212f43c14ba18bae3ec25cec6bf17333b2c1ea47eb822e1faa4a0c46912812e46044815d17170a441458619050120660498e32902b205440c8024970f20c44198024970b03b40308108970704743b14b81837606cc0444b7f80d2041a5bec0d91ced2dee7bb8f2296df0bcc16f8b6e83f707ec7664b7989962dde08e8b7381c2049a5b8cef1007a2daa5b7c643097a18841194b6b8d0238f416c81bb011115fe18c857e96d318745b2c4c716c92d9e09988b896cb11e40708e9296c304cc45146258a3e15340828b0d0e421ca43d987910c4a159425e842296bf04cc09f88b493db190c825408189360202285c14b0a151d1618887448f1f072c4f64471a01e11c2333c4770ccd104e209878e96b71b345ad49a7896e269a214c53f085115f633b857c82af167483541418282055a425c47910952d762428ec496b719ec1798b578c861aea5aac3eb07d20e048244a0f84f205840af8a0e87c31054755408181020f823f0c6430fc208b25a9c29105161864320489b91361b543688864913721a436b889a969f1b941aa4b4b862a0d325a3c0d719252d0e3f887170d2d2c062658b0096830c5c12744c388f2130c2154b3f86b22cee23c84c31f112ce61ac8b00966b05741484b338d0e12ca4a0c62112812cbe36f8b129657190c81b4b27826a04b44054b2589621ab2591c26d0b060682590c4b11dc50b3e16784b2963f0ffc21b45a38b460d4a58dd06f03e92c6634086ac962709b41aa4b0784d60d52582c4cd06ba105c08e868109652c0623f9068913b2c0436b86cf11392c0643286cb10d92bee2dd86a895ef11f4265842c95eb11f42164af1826a20d2574c48b082e0d6c32680ef08c12b9e2d182da95cb057413381a2911b202c096882c90fb216c1b0885e90e321f443883611119283e152817902f6048434182d6934f11942684941897e3e14212484b898610b2214c42906e115f636489a68aeb15d42be48498aa6166428c481788de3cc214ac07f0b3a41e2005c459088e3ac400582948f771b0c1aa4295852a000c26c87ad826a04b4463429580061364451813b1261002e00581a9052a1d643c2c5a306991d663ac8785172a075c5a74785839a2c023accbbf16a607445c545a380f2314418a8e66892f003400b8088852b2bec14a81d703ba2f3214acb5303b62d920d4c1a9094a125c3b1829489e3010426fc53b1d21133e53f832987fe29d214ac4d9052a25c409d88aa852b04d409688f6819317542e885188017098c00540a1827622ea005c4a50946032400582eb05b209b4050400b81920ca414a800b16250a561948003099e0a540058b3309e2168c59284df0eb21784597819716662c6c26d845709b2111c59386710cbe286456d85c315891d665998b1f0946136424b86ad1656075434989e28b47002c5998b1b163e128c22b8497088e17e42ff86ad16562c9c33881d50d26197c4f344f180162ccc58d8b1f08b2111c572810f020213c426f8b2516662c6c58f84a308ae125c22385f90bfe1ab45958b270ce21a4c32f8ff089e3136c26c9017118e235448781d50b862cac2f08b2e899f002c590432995ce022c0648457088e13c42d18329099e085c3c28b91176a06145a78759031a19c23acc1a909b206345d285470cbe148c2b187ad0e9a18be7fe82b8865313c42d18ae70192128c24b85e1161e1ab457b862f172a2ea434983288c5f083c31781d516ee06145ad462f8bc22e040c28b64899f2eb45fe820f03a2133a2d1c0c9052a2e642f58758852b03241a5829489e32b9c064862f15d213c42d183cb0bee18046108ba103aa2fb22d1c4db094a136424b8941141e04c43b188d289e3032457384f118122ed40e88b6b0322028c58344f1819218bc25184a108ae136422388170cda19c42b685330c6618ac2f98b0f0b461eec42484f10d8e0524423851890932124425851895df281450586cb140d205e26d84d90f76205c3658945011e283a40bc4db1422023c4a3462f8946115c24b84470bc217ac2f386ad15ee19c4317881695d30324609826d05292b9e00181a9103709b40894759842e304a267cb67030a2e0a064c26d0191081e09d88a48193081c00184a50946125c03c8c51037e)))) (q (q (ReplayFast.packedGroup 6 0x1a9e33c867714d5199e5a18f4a888f111c259429f8a7214ec2194105864a04143748b12840f135c3f541b988d211cc5544105840e030c14f8105097211bc0dc813b11721b7c2668667023a30c4340861d0d5a169420084d10f2a1dac2b583c5201a0ebc1d888b31162105426d84b28ccf22e436f846f097222a420084d10f2626cc45d86430cf63f5c3f688a505d60982312c3b107e6170c1e886be8c3f170c04883d4891f0df41d542d38c3a4032150c597038106e609d80c30802205c07088b2835f11ec7224105818622d423b81b905620394169899d0dbe13344cf82a118621a0430e86ad1c5616943e887d30fb226cc3b581af1012041417580b1091e2d5a150c0c308ee191415882d3133a267c26686df01ca25841818f1f0fe21fcc070856b0f421c1c3a48995201a199c150861f0c4a07dc35342d3856219140618ea301c226520dcc8b512ae06e44ce84cd05a60c4c40442d3933e1b7c23b80c312c219ec07089950ffa12f4175831716ae1fc42b584250c3a2bec1368c128373255c416882b01861ac4189899f0cee038406880dd04f2265416982a5128216b449881b902f11ac62608957116a11dc06189610cf2038406e89951e0e18844a087790ad616b44d987d3126209ac4cf86431fae198c4a2855f1b1e388a14fc135053d108e1f9905a853f1ac410388df025a245c36f84cd053e047461886810d5a0a1c57382d6853f039c26b80c311d20c0408b89190cf63c7c3f887f701c215ac1b9900f122204ac25e8ba5011e023421183af121e0a7c46a48df8186130409689190e861fc42b580e1201e3c1c48846b1826a1ac2404c11d0dbe1a045b88afc8f7b01e404446b1840e04b446f891901861ac4474811d0626038413c8fbf201e244416b82d3122e12f478386750ef225044d985ad1e96231c18881b311a91ac6404880b09ae030c08b83090cf62d5c3f8856b01c2403c48884bd07722e948068423122e0ec430e89010dbe1334358890f080e0de43de4701822e19e47324435886a0c2418889f6886b29ac1828a1c840f081c21a8701116a34ac7218ef11339390e45a899f098234ac79f9053093a26543108e2b0fa21f4c4d987171e96329c175830d12622f444a24d2b92c2267c0728f1f060609bc3f94701886a081c695812d1232390c073830f0e861fc43fb856b0e2e0dcc38088d5169709945a5470189820aec046812b20a6045480789110c42329c7838421045a00c617280310e0130362658e791819393629c86409c873bc448b4d2b9a5604b448b84cd0dbe23a408b830101ce246478f87f71d9a0dcc25784b10256390c77186ad011a02ac04789110c3a169446a8437121e0a7e5d0890084df0ac432287a10e9238ac14f861d04de0a3a6abcd731aaa075c67e4d2b825a23a448c8679022e0c04404880b0982039c26b87430fe21fdc38b83b906e638f4488812b118e132c0458be1024e12bc046808f11aa243c2eb87a387020fb221ac207086a255c69587a3133a1b7c26687fd062e09b460985bb02ba1ab46a8c1f50cfe41ba609c94512c2355c49846a7928a2584332861d15f61a9c49881c1034e358a3fec6df1f951e8e4b088b508ee1a2426086790ffa0bac4cf86431c2e1fc43f987170f423544498826b1826198c2af8e4d0f45304e30e8621182626523fec7fd17cf09ac1a647fd933e190c4b084c1126238f43ef89b31fae364c4a2443b899612ca21ac207025a237c21a8b2f122d10d669588e9123219e408b84c109ae190c1848f4b0fe21fcc3fb871707721e841b98d511222231c2658c1104d6187421a8663087639341a6443b8abe1e8a21ac4d7087610d4239812b0f062404045808f075e3d844874751822e28741828679098227943a88a1c8ff319dc7a585ad16851d4e310843682f305e40124413812a0092103c207082604d4237813b115a12e41fe84d10f2626cc3a988b90dbe2f9c45988bb18323ebc78f868111511d4e32287970f421e543a98c0f0cc6228c2af826b0f47021c71147538c3a188445984cb1dd516ae3b583c08b4f132c2194413840e04d409d846f0972100426887930f2a26cc3b5841311721b7c26688bb1e3e22a434086ad0b4a123c1368fc916ad104e3cb87a10f2a1c5c3c989b30f361ff43fc86451ce2303c33188a302ba0a2c13788bb1e3e19dc11682e50d721a5c20987530a8e16ac2d387a29ce318743108e791165314662881a29cd305cc1244e6587721fc47a54e5985d63d2a3a8ce3d05c2069c3a84e53860e1fb2726c58502ba0a2c151819a9c871b7c7644e3d8cf2354271dc5b50a31388e572815d18a33e3c03540f1823203c257ecafd0d59081e1038c5097932f246bf47518ea20b2270bcb571e9619ec4b24dc3827622ca103c401040d364e132834c840f34ac23784b909a21e4c4d981350142190c819867b1fae2d5c175834d04ca081a050c135014127c612789f10499354617090209a570c4c6a883131a55363e2c28d7d82ba3c3a6abc1a704a62bac6aa4d5184f20b4c0f3828a9a5709e4169828b00f239c2659cdf11afa075470b4ca78c4216b47ab4c51826a04ec4534c358b5a0f12618c6df1d312e862038ba0985b00fc614c15d0111309e20087ec8e031c040624c258cee1fb2610cbeb09e20e9a60dc34d03160ab260ac0d718290ee638b856b098211a431084210772) (q (ReplayFast.packedGroup 6 0x1aec52485ab14951aee26b81170cf61aec3f88809174a0ec454546b1954218843584a8d96fe18fa4afc30f12bd1ac6205840914f62a341b089b90d6210825bdc3610841283e1d88752806304cc018442188d212f421047c781ae3bf23a1c1e70f790ee60e48f6e82bf057c08ac15d1edd00c631f8b7f006218fc7798105149e29d431f803109922a3c1b084bd01ae0ffc2398a9b05e219ec5ab87f10ed615ac5bd8420806304145078a331532130431f80f509ae2a6c33b87430fe215ac38b87c7151e11a4310811507722aa42108ca700611f1e082863f0f8e218c43080df81be3052507c63f02b21f1a08ac11510121fc23e3c1051532130431f8a7508e61f1c5198fb9151e0d8431084210ef226cc3a18a9a8f8f041431f80d714ea11cc54c84c110c621843e38a8f06c2188421087791366335c527827915360a2c7a582eb141d335e082811515311f1e265847f01b22df43e38f2a996f1304171902093ef130473a463f820a18fc4fb48d3811a234a31dc63b0c5a146231fc1330c7d234e04788d28c7f04b431f8cd711e632dc47a85ab1e1a23ba2d5c4bd07ea0ec41b089b90b561dca66bc12d0c7e3c3436e840911de1f141ff88f506c23eb47074cbd82e6067265bcf8d0c7d32462638bb78dba3fca532c481080a139231fc1330c7d23662d083b6919f0fd4720463f9e7218fa3a9c3f507a518fe09688fb0c7e238c26088ef08e6233c47e86430cee1d4c0d9825f16e223d41b0862108421de44d98f4b0e861ae417588d90b7e39a23a9c12d11de0ffc08985ad16e21d4c47a49b987fe0ec44dc48cf825a233c47e812d11de0ffc23984c10c8619dc1888f530d7623cc3f884090ad6056c53288f48c7f3ce409688fd025a131c1848f4b0fe2202431f88f4974311e475643a589020de420283a497230d6c7634b858dba40aa2bfc681023a15fc13c8a3b05b52dc60708b33898e11e47da8b70960710141bc84811fa21c7a3e1c0850f852bee2eb8606958f096c6be488984b62222532c6211ded29663c1870a947b072c68e4a179cbe0442332c645055e19924fbc12d020a2d7c47b494d87622e92488c4c11c790bd617e82f5148922260b98bcc90ab0a4429c8b529033188434c47f985fa0be450e4115822a3d2c54d47d982ea06723b6c2db16060b623a8ca33061e2a6a358c7770ef912563bb849485e3045452782fd14d5045617883091535041608281150927131c78180d717062e44648430b8ab20682114c5150a220d745994115820a045406b86df06aa13340838127176e00d425284b104523dba08acb13020a035c75e803500b2388c08a8acf08d20c2c14884bd16fe0574556808906c20ffc03a807b0e222b1c1ba83c188921174758437587da17a41f3430b822a2b740828e23159e1874185437380ea1faa185c4bd08d209b45bf834d155a0ffc175836108421de43be89b30eda2d5c24983c084f729141858a1c822b041406b8ebd1c46194c13d87d905d60d2c18a831306ea0a441b986b0806308b408a80308d6300d40ca808900ea1ac43108a1713ba02341298cbd0cba32da358c6b100d23a0c3a885ad1356271c046836119ad1d462608667163e2aba358c4c115a21fe44ee437581ae1f645c1849d023a194c1ba86b1050a2532358cb53051616e457d437380be05745a98f9b06e50dd632980d70fb20c4c18a8b83093a047475e803501121ef400b82db04fe0a1472e864106e713f44fb427b820a035c2608e2304f60a441b982eb06ea18845688a651e961fc438b8e3d02ba27721bac10501ae3af401a827b05220dcc711815d06e90dce136834c84f7041406b8ebd006a130471186530c3a237c136834d05d60dd404286b10b4a09ec234837306461d442b5842106c2202442b885514b212245c2810b01d60092404c4d7022e19e41dc4751a0021f4c3a8437381ae02141a680f1101109ee1a682eb0c3a22244458ad114ca190c7a581170fe61fdc3d0837304f60c8c51e80e70256022c0478ac30bae1d445e281b88ea3198c2af815d03ea1c0611a819a84f7035c0428ebd006a2ed407780f112220094142827a8d6313043338ad114d6104423486790d621a5c1d783b10fd22b243bf842106c22abc2448b851742025c7b0437585d6135c04483750b5a26d44f2870113b90dd617584c109ae199c5688a6b082211a408b86790ea21ac41dc8317076240045228ac901ce175c40c83750e091fae02780968fb30d3408387d90fd5388e08280d920a6132c59c847f1602388c7dc81049c47037c5c287471e1630545d4814921010dae1b6836b1d0e00ec29a81a29b1f1ba41aa478988861e22695d06706d530c6370835496f718745bd4c1380f207125d8d063051910ce03a8096853f132c2198e79053e3e1a5b8c4791d5a3d0c4254b43824612ca57ec53f1f0d123604181c6878f075c69643c3878612341e34a27944e0c241808a44944f29ac1878a26889b112c22682aa95f70b2c0fa4ae787363952554c4691e0d27de0c1819a9377097451249418dd22c1a488c34d03ea0c5c0e34179889a112c1558bb102f1243e30b86869203023c1e948e9898e049c08d80888ccf19dc33348df89fe143c32048d581fa3392404cc2d16a63e6c145819b0a020a8c14047fd825a24423f5d04f1e7d1f6601a874983ca1ef2383c53f1f2d1ac633c82071375) (ReplayFast.packedGroup 6 0x3c3449448399e761eb241bc225037d1eb64f487ad106e20e4319883b107a2ff241cc9e90d862c843d64837907220dc4f48bfd0f59271e72f89c693d327a436187ad15c63e24089456d8c9615b43384e4b8c9619247db4e2d88be38b403486731c953ede3068fb70c151eb684787ad2119423e3d68930a11b04ec4515089825a24c2420c0d7180120fe6988cb9041e352241ec8410d9620f241dc83f107542162038fb0a10300f4093471186c21c4283cc3ef20ed27ae096893293d327a44f589e50d8a278a4f5c6d10d9627aa4f4c9e113d2279a41fc8370d9620fa83bc4c709d52b8e57186d50d922792838c139119901f603e906b9d6e0272834c3e70bb1419e29a8f86a0c703fc014805c961b151c2b287a71d160844586409f8a9a1594846809ea0a70aec140504b976a420a7e7c54d071a149c8478b0c8e6702f43994a4b8a9a012c848452d873a3f3c03544f78a5a0e3452587190e3a1f343c8862309ee159a73cc04106de39e47484bd797ae1ea2824c54d1fe140e601d89c2a05f159c817805c981b038460650338a1e16f2816c38500d540ae099898a963316ec58c5029845608227b9c4871ee51dee243864d0ef522fe2978365117e0502813c03500d50f0e2d683c287af0ddc1fc83d6986b0ec461a502180ea402a1ecc5c306ee0ec41ec4f358c42190c79a501d8b0e3ff2360c5c30d813fde23986211fed406e1b08ba4a02b0d846d6500d860e170c33d86c09ffb121c1d542a5829e052c1524ffb89ee05ba003c5510b1e08440034ff182da42342b14d7798760e3466a4c599aee0e3462c4ef9871a348272bc4bf0c423be2067c0eb019e395a7f4c6331f413f96099882e9faf208440f8e46876f0edc2594fd180fa02627e7cfb906d9292e2968a4a962f052c0a6824a935703ac58b48bd917a26aa756c11d05a2285a45ecead11793f363718f509d5b12142638f170dd23ab4089478f9f9a40643c78d489f9b340468c81cf19e1306e0778f011d7a112c60d4f898916035c7c48bb50ce13f2e06c905306453ac62448eb09f9300c45064df79f92197c32d8df69f93380c32e8df89f8326fc1b14faf88be3dc27d3c5b71fd13e7e2e78fb08eb700a428f838d083e0d943ad85669f2708142e44f8f8ee226cc3f7843f0d713e360c2834c9f133af40cb83549f0b131c71c4f7f87de13aa636cf71010e02146364f77890a3d027b8c0d71cad3d866ff8d1d03a635ca752c6370a6219aa313cea50c4d3d5e29a83709ea70eec1c583628f6b1214276420d805e14a40ee820d0f6a388244dc89b10c6225436988909e673ccc7a98a190da628127a9c6d50da2281a799ca1f14361b5c5044337866e1caa798cf31202e1b147fd4f31826a04ec8164f238a5a00bc3954ec58a461caa399c2971d8906b63948733000f05b400381ac8d371b2434d4f0f89021392783c6e91fe53c16027903e9dfb03648294eef82722d82776c0bd01892d7e5af88ab026a23da775cc81071a37a276cc37b0751007e01080150111004e00f801301113b2e1d983ec9d93006400e809a84bb0c5412e4ec78346066c02881829d8b3a2c3a0806d09ee09d20dfc07f037d3afe08b80e7060204aa5ebc52f17ad22f645e812d1241167e2cf81c49d7704d44b34eb9890613b275bc3e507d20e0404b466d891619b275ac04b040605b20e0c59f03813abe2668b1884bb09741a643d98d7e3b2c1ec4c4985963122756c1331241070e2d081c29d1b1a047464e439c860a3a755c10f03160d32590cb211db539c673886cf0daa2b5a738ca930d8e2a52559cab30d8e1b5453d4adf9ce21b5456f4ba9823a2ea2040c4af010106e623781b8891b16842464e9f854608d41658ebb1d7e071a749c3f11ea51c461f887109d1f11247b84a11811e02345084ab394f21b3c5594adf953a1b3c56f45738ae619c2746ca1705b11a6e33b869a9cef18cc74c46bd8cee1af273ac6c711f539c654f86c7153939a600d802106b6025c1f34e5f80d2161472f429f899a038431e829f1c69137e02084de9ccb00fc3a14e5f891240d40864e5582ba0a2a722c4171f9d390e7e6828a9c8337f46b881cf1b4130060a78c009bb337446ec81d51ac5104e0bb819a8127024c209475b8eb61ea271ec0a5198103c606880f084c30c5c1304e3789b641c428c86831d6d388e31e80e1053e1aa26bec56f074d0b2616487f0962f114c0768eb48c4b12e4312474f86222812164c74f05910b4e0a7814905160a3406182d289bf3a4426f8e8c92bf047458b412992be04a451c4429805614a43954043808610a266bc7570e51329e077831c823f033c08f4bd78e2a1caa47fc03111fd1ac613c86b0978f038c73c4bbba0ce3a425d2c37707e20e42554c15d036607d2182c30514152a363f987a10cc51b6e7a586db0b552a2e0278024950f11a47f241b1842e06c2525c02b0e55047e08f8bba80cb019406d81069493126c71b4a13811e284a4e0c15d163520262638b828d77131c79f46b1863240a21dbce25076d18fe1f88fa68b5712fc5544491897e39d2082c7570e3900c631f8031020a121406c8b01098e2702082c1050b5604cc31f8031098e2e0c52681171e0628c418080e70c8a12142738b7f14e611cc1f78409150e2f1c248812a8b5718fc0188485098e139c7a8810502663c0c5c18a8d17ae102436e86b112be))) (q (q (ReplayFast.packedGroup 6 0x99213bc22904ca04d4465887900621b144434265845204c41ac8277160220a423488cb105a20d432186cb07f6099436f8301106509961ac8b011052232c41684b708d20992407c6e91e210c0641a8359160220a425f8679002a008c010801b07f61fb4175830118362052132c67b0c861b2c3f682eb060e0d4c13288128723030c0708817105109de114884704ee1ffc618839084ef20d43ff8229087a005428a8503003620cc362813b105a09dc59f86e9104601ac4148641101d211e13682288ea735a46a681d719e90e4609d882c84530e4411487531e72212a402c62110b90e4611488050721203e02d86211935201621e88050d861b7459f8fe509ba005401180210036203c43d8031170d203e0998825106a2dbc414480b82661ffa402c43d02723d4426e8805101a203c36680310ffd1dd6096882e8d371c2434d439184520e4409f886e8ec335cc6d181cf1bfd0e461c88753827e08a22d3c0e10b4d0e461c88878872704e44054391887a2244098837704520d641f8840d07260e441c687530122029442382631b591d4e09883b1087a22444e98752872304c421e8891081a0fc41c98359002a008400d839100d6054c423809b012235da1c8c3f107620ddc1c8890110590e4623983590eea1d941c8836110e50e4e1f8847306ee278c1c98761136621f24f1c05900b63af440549d38eee1fd443ecb5b1131212e099882c8987212c14484c290bb1a6438b8f268f0f04ec4314229887a219415d8131002a105c00d885d09b209dc263885908e60fe44e98fd7003e08a42dd8ec30dba216c35484790c3a217c43e878693a7274c361812d1ea2200a4e9c4dd111b00c442d485d90ca21b4431889d08de0fec321885b09722f94410427786b20d6c240840b04ed0916122809a90a304d4419443d887a2174428883d0276200a445c465183110f6428843d1119221e597889490a3214444380d70576008c28a82930502041c0ca828a910f222c443430186020c0c41a488b8dca3ebc8414887887a21744414885826a218a428c43d10ba2144441c863026a2082428c43d10a22206326888290a3214400a80230042006c44048838dca3e92440c1351029213e3cd905a8e1f1b1c436443d90ba04c444086e7104210f414e8868887b1364574884f011e3afc38787770e16045c33c885b07620fd4260843c9103217444086e71041220642e86e7025a200a43fc12d100921ce580888a90bb04cc09f882d02723f343ff443d89a61e0c21e890090731364263811d1c89209e1b08c8a877f1a541df4131826221740998826826304c45978884900f13645824131826222044f1888309761b442378873110e19dc321801f080209ac51687ec82631a2409889e311060d6428a8503098e3cfc44380c31e9a130c43f83518db60bac1a84131904e278c011851510720a0459789e7100e274c098888093cf0d6428a8b0101ae390a4e9cb2f110a278c44184dd110e1b1401888729073274c7818359100e2cec43f8b2f110a20e41a8c6e906a120e64f1888308ee0bac44386c510721b6a4f1c6e713a7220409a882693a3165c83f45cd893e2c922e5c5cb09ea1732002c00515be2b6a002c00515421b4454d49cd8b7238ea4e5c4c509c924d662f892d815230da460c0751da640fa1e9c37706c20ec45d28f1907a520f63728b12907720ec36586d1144520ee51086c7143d1e963628f348dc3050c2a887a48c7f0c3431243d98fea1ddc31f4261888209842428ec284c311041308eef02261b8414e88c120ba1f3c1c287ad025a20f44978fad12560d846e942618882098441d83d9022520ee781907087b32d74466812d126d098622083d91e0624b413089351076044a49acf031ddd0986496812f04c124b678184c50f9e228c23a8ec308f224bc5db892d1256231602d8711897a1c42130c1130dc209821ecc441126a0f644628b5d053a044c0998932918b0a7446443d987b2044c5ae88c19076228a1ecc6dd09ba22f417d8f510c8613143d68f0d11822edc46288c301220f6249ac1390882044c3708b12924f19347d14441926a110409a89e28883274c22089e709ba1eb4018893491971214374892688831b9c089813312690b5603482d48257110409547cf91962dfc3e749c9826624da4e2c40b02b5232e46589c909ba1eb44e280311251232e3738113026624a23e7cf390f9d20ee26e87ad11861b9c01888c88f9f1f3c460483981fa3cd23e7c12d12511eb636187ad10721f3c46589cb0d9a044c5ae8f3d118204b441d49cb8f5a232c26287cf0d863b7c4e648cb8f9e1eb436188cb1e7a2732465c8390f9e1eb436186c51e7a272a3e7c7cf0f5a1b0c7a884c709d6232c7f9812d1259232e3d6840911891f3e41c87ad09ba1b0c7a884c715c627443e788cd0d8a1b3432188cb022627a4618835104ca17e417588bd0d5a19d47494ae38f5a131c3618f7e93a304b402d8377107211cc4e887750eca0e443d686c320ba24bc4ecc3611255274641c87ad09ba24dc36286cd126a044c6188265125622f42e1863e8f9f230c3d6848510721b0c3e789d50d8a274a41cc8390f5a1b0c49989d120ba277a4e8c1330f5a1b0c0898f51098e249c4648f3d1e0e13ac23189c913b20fbc4e8805b06ee26e41b08f3694b3045c52c8ebe93d31eb436184ea907b24cc7f388a29077) (ReplayFast.packedGroup 6 0x29da139cb9f048a09ca15bcb9310fe09a408942b5856a2e8c2a3852300122db420a818b15da00ac762871d0f22158c2b2865d070a0e345d78fab17350ad6004818d16d90a6603a902884e7028c5884103815e2bb207cc88501522c42026c385071a3eb45cd4009882a0a64139871b0df20af45cd8033009a0a5c5c6814f00122214576804901f20404058805d173e0e342ff8ba281f3013414b8b8d029e00244428aed015e2e22004c0f904e60af45cd803316220cdc5d58009009a0a4c5c987190e9a114424c8445067202a45c481971746040c5d98f170ce2197c317410384620d2c19040f99622028c576404d972609cc15e8b9b00661c643a687131d160ce421182b7056a2cdc32980f50202040c07c803d15da0b4c5c481d705d20d8c0268ba286c71a240a8841906c62ebc1468695029e2e9c44285310e822c421b1c5331e990b4e02681971745013638d875d0e263a2c570840f1e3a195c023804d009601ac3828b11070a15ac442836305a60d92211c33908451d0620c841700960cdc0b78bab0a8a3e42277c69508810af638e87910e361be420a8041057a2e8c4d68f5715da0e1401580490202017215ec415008215342b28563070a19747d48bae84e7105413984150531002620a8009053314bc2948b9b09e22e9a004c0090e421c5420a82738e5605540198b9b09e221fc5c94009972e0a6420a80090e821c4c1398f1d02de2e8c277872b006600ac5cd89ad15d909ce20a800100921cac7628aed0a5e2e8c4d68b9a801300245c94271910a2bb2004cb97053211442298167055a12ac254841908360b641408b8d057a09c413980091ff5221601a8417083601d4545487f83ba07445d3487d967a03fc5794447888a111a43dc551045e172666b85c890f31ccc37b48078a8e00ac1c78806887740ac5424097882a10ea002c6530009006e00d8021012d0016002886d0d961b1454c487388ce3bda437c36115a50f7e26d844f07be12ca436c0050d9e1b343648ad890bb01fc04b4857859e169a168c64d06410b3e16882ce90a702345094851897611bc61f8822909718845bd4847871a323a173c2b705ce0a4c829424580ea0f7402a82448fdf00cc3f7463f898218fa41cc033117d20d62938f52905312e44454699839e1a62412c3b31f3d208e3628f66904308f4624481d86ba2072040c4a70101020e04188d88387020c0e1426f962e27c2072c0e504dd199e3628666903b39a40114815898a2e12409c64b0aaa420a408c17f0559203619a8ea0900f40ec774480181fe01723ffc4cb1d211fbe2978fc08fa70104278904513851e662948e208d3307f403789528c8b14a483e463f87ea30d2084c48900ce04222d3c23f212d108e07e82b486a326544ce8621133509964ba896f0c4225ca12fc25b155108a60ae8f9a804709940118423164e08a421183510046097c32985031dfa005401080d701122d4c0f683550d8604d4274c03110f1108e465802304be137400a8021084600c4044843f8d862c1a211c87f004509961a8802304be0994211886910da1b14446442b8b763aba1c8c4c50d022e121a8c02302660d440118b2f11090d464038229804608a41a8842b0dd20e42215c22910a6108e099802286a3008c1148351072304d442b4351804608a47a8812d1001099609a8022827b18844f6413788560a2421641318b860bec35f4023906a097c01180150036008409e88150c8a0994416846f0452207409886cb026e0d4441984bb0cee0e44409830d07f61fb21c8c229103a097c1328023002a006c010813d102a2d2c09b43518046005400d8021102a1b7c412863f1f8e204a09bc821026e20cc0d48b04826f0bdc157882d0d9611bc79a8b79026d04f609e8229103a097c3e38351160a3efc0d443518ca614542818f0b0c8104f612f8265045220740988023002a006c010882d0ffe04f44198351102a0fec21183911e7d108e25d86d108de13443c989b304f23c2472c883486a312ec368846f07f613443cb87a106b2389c71588290c3a169a09ec82d027a0fcc412413d8ffe20b41a886df027a20821a8c835105a11bc3658eaf0b4a20941d884b91eaa108a132c229103a0994403883284cb2cfc12f8265104208a440e81311052188425f84690d12145432985030c821b4c00a80230042006c41c8675106a190c1a88a871dce3cd43e985c305ee1c5c40988150d320b8c358881086a30054011802100360abc15988150f8e1ffa132c4d90452207412f8b3f098e2c144148f3f1066030c1a8883484bf097c263825f04ca1b8c13284e904bf097c21f8863107a099221fc25f109510e61f984b9087210fc26887990fdd097e13282290262008400d80991046097c2df813107f604d44128833106a1b1c33b882e84bf214457881350cee1b1c1fd8825103a20bc2e18813003e097c406482f89720ec41e88f8f0d721e4c21c84d0901b06cc12683151019208e1148135103a1b6473b480d827e20823bac48707511c3e02d901a887b10f436786d5114110f6387886884cb09943ba880c84cb20bc411882f0266232c432422984ca10f44178265087a08a4411c135112108a611488cb04ca10f44068265087a1dd213bc64304ed0c0618187ec84ef11bc33d86cb1ca509961148265002a00846c7826b011109961328b2704ee08a44658899026a)) (q (ReplayFast.packedGroup 6 0x247c36a891882c70c9417b87451271036e06d81630521289e5248a6494273c5414549f1a0ea1f243f84425a00a10924f6c36112f927a627e857b1d8d279e6ef832f1ba1278e65c8e971a912766344839104c1274e2e183f51732208a4e4cacd0d9a2b421ebc09107ad0b4e16981f49363160c0ae8ec690ef21dc71a49a9895a12bc16b474d86261d32336c64d0cd924162c18ed690eb241443a86cb1521260e29b85410cdd254e51d8872929b0fb401149058d9e21d243bc28503e921d654a86d715a9138e4c184e3026a2ada271c983025a24147a88953129a138c096890510ee21d406b907301da2f824a9c12d120a035c474cebd006a23a24a6c12d1eee2412167c083059d04de74381368a4b149435449019ab6083c66048eb91fa39d447b48d99ce22a3a43fc87f0dae1b3c510487f943a1b3450c487994aa293c3658a50893f127c16d47538ea621fc0e8887890ff21fc68a48bf8d020a1416d48a198be074462a488d8892112c2ae488b9ade082c65548878192092243fc753039a341243ccd6903963662439cd5710e628f46d148739d360734685486d86b60d741f280228f1f1e3c4368873039a076c67c48739a120754676486d8f1e40640ee8bde90ab399c2cf86ac9003289c4ab89610606267a3f1c3e5052b0a542eb81c307cd1f3625e88728f671ecc6868d5b039636323d9c7b31a8e075c67747b383a2073467f40c98bae008c06444358f6610d44a28307133d1f26269894c8f7f15c47924203840634ba3d9c43512c11d7627e8f448eb7042c0758b8a8e9b26a40778eab0fb91d061458b8b024e00645d447059e163f2a37bc62110511bce82f81068caf12fc33b86c90566190c3108f29150d18be5af862f027604b44b8462f82722d7a311cd611ac619646ae4567899a38d228fc63b1e4a3b8a28dc4510b363a9a27dc4091eb513be03f809a88e311f423044239f8a139a20bc471201e11942358914881f07d43c787ac86cb31fc640868f18f50d8e025854d04063fc21a5c20f042e34fa17fc53d20850b9e4e48b4705ce0bfc099892285ff187413088090c7204cc17f892f097e1cc217fc2df12490b9e06b82e70266324c49142e781ae04cc5d082610f5a24dc49782f71e923ddc3f987cf07de1d9423389d90f7d06fe11d81be85a70a4435188548207081408142018402308a15ecb451856107c60b4201985619745f14147840a051a039c20100e505ae2a3851f0cba158a0a3c297020715440b5404d852e05aa004c009169a05740048b4d056a0a245d78283171a18445c78b93057a2e240a4841506960d8c2788b9b0a56040c170804d110a06540c38b1117462db415c865d0e421ecc311404d828e00245a682b5171e0a245d78aed05ce2e8c169865d009a035c080890285cf12a424c8009169a0ad414482e70d5617bc1b142e780122d3415a8289175e0d8c5c782e70cba196c17f8ba285cf051c1a58b9302060b8415a8b8f01ae040448d414797260d2c08182e100122d3415a8289175e10541b184f1173614ac1ab8283171a18440a381490832105c22884450ca619bc2ba8623031209c42c487c916da2eac2a884fa82070af45c4810300122d3415a8195030e0b9a1b1c009169a0ad41448baf17260af45c484a909322e9c35781db09dd0d2e1a58009169a0ad41448baf05062e343088b8f095212ac16d82bd17120524228845309320d8c0ca81890fc62bb45b682971d3a28ac37986af0e4a09c41398baa86c700245a682b5171e0a245d78451088a0d8a1a5c009169a0ad45c78289175e1144222834b06c72e8c337865d00122d3415a8b8f095212ac14182db171a114422980d711d60404576818716da0aac14b8a28869700245a682b505122ebc5c98695174e1a4417fc5ef17650b9e5d18b6d171e00245a6845108a611141448283175e19bc5c682ab0cba0a5c4d8410f88a6111408742d3882a113c2228e8307510af615e8aed00122d341698289166e00a40c2819316da2e3c5d180490a9a0b9c5cd838d10021bdc745816f052e0a145c642e7809200245a68289166e00a420a8e85070a0a14400887917190b4e15e8009169a10545d782d3030a064c5b68b8f1746147c32e8e8317461534576804900122d345cd838d0ace1e9c745816f052e0a0c5c642d3971e0af45768b37005200245a6841501fe06140c98b6d174601242a6851f0cba1d6c5cd8e85070a40ba15ec00903222d32004c009171d0ae62a68eb4856f148c2a68564856b12ac7ce4273840a05a2138c5530569013620a804c800b00144368adf152d03e624c84450bee3f72004c00916da09cc13880f8856b106420b85311f2109c65c4814b056a2c440578270856b02940c78aec81f309cc5c4800916da052c15a80f915d90ad6139815100b2068a139c00916da052c20c8417056a2eac2ac818b15da00ac15b832504e6164428c851b0a6214e43958ba3175e1c6432e874d02020ae2139c00916da06340048b6d03162bb401582b7172621fc77487190f9a1d543a68ba7064a106420d8ba304e62e6c15e8baf0cba1a5417f82e717190af620a870684e700245b682b51756062c576802b172621fc774871b0eba2e9c41a8272856f2e4c19c800916da0ad45d5818b15da15640a58419082e113c2288445056e164428c85310a7214ec5d18baf0cde2e6c1d4865d071a) (ReplayFast.packedGroup 6 0xeec20187ee82af13742068dff1b4634741e4815720b22e6c667415783b241b42f28de91c0205042c587130f3e2bb408dc18f1a8100b60ab802d190237fc0c98df903da00fc3a480891ae601d466781851a82083c7e78de90a8600fc3ff808902361ee4093402d82ae04a401f802d03921ef43b0402d9b46320426e802d037a368c64082cf070a08540d6cdff1bf214746d1803f00ea02240f38d730b1a06b46a082450c0906b60fc854d0aca1e440d642cf9b460b3c640402d9b4632046ff81bd1b461374640836b070a20946f4802d0bca38042d0804904e61c9c37c857e86d710342f283c91c02162c1b585a1831235021b5c27319ae2bb20abcc810252055c5cf42cf881a415c10ac0a5199d06f60598df082af37fc68e821503a635cc03c81c902ae38042948c81037a0e141678df10e9200f40208ce91bd217fc6fc89ab079d0b3e0e98d7303920fbc16780a7199d0b3e03c81571c7e08942d08fb1118106f66ff8529037a37c43a4803d008233a46f489ab06d506f603c8157037a37a40208748837b06f46ff83ef106a1d7c30186fb0e9216c401e8ce8842b34742948c81059e37c4322874f0e261c7441280410f3e1bd43c88df90e9235cc10a83850e8d08562c68df109ba3d0c2068e030bda0f247188e0109761a342a383cf1c5e158c2e2846d042a19543f6474f9bd237c42948c8102821c743c8836a8e8f0f3c2f68e008b6306346a08dd10092418a2bfc13b00b90dae2ff85ed1bf238041c683ce859f34741b58de9008214a464086450e3a1bd42008749059e16c21b5cd1d0a52320401589bf10690b460ca9056859f16346b942478a763e1a0dec38f071637e48338de883570e140cb818b1bf20adc6a0412985a2131c094811d180a3024123826306aa0dac3a78113037a1d844398e81035600fc29e8b6b0b7906f61318da306aa044c2bf8dff1812301426382cf037a053408e801f0e8e16f43408e9909660b5c30c80831e4215c47ed474784c615ec5f8457f83b2347401f8b808357131c08e8c0518123a0415d82cf035614f42de88bf1d3106ae6b98da303ee347443982610d1216f429d8de902821c4c3768ff503550b3e11d823d059e10247f6448399020224052833d80ea333a123c4c7180a3024123836b067a0d543a381130812139422484831ed62b8c2bf85bd0af614f4305906510e515fe3b082950c11120e08e8c0518123ab43b0887306423a0429e857f0b790cf61b5824706790dae2638edf06d62c1c241424784da294a0d5cccf0356091c2c78e0089073d44263905d1e2e3eb424189ef1bd11d3e1b582d08e8f02743d58cce885723fc456436b9e7a241219ecda304ae095445e42d185a204a2176c2b91a810b4616887f90c5e0bb45c48fa11f4a26c47dc836b1bd20cf43a842d18ff218bc16882ed1b4626144b8899f04ae24c4215899d09821d1c39889570632279a3a3c61d1f423b841a842d185da368c3fc862f0e9e28343a382d11f491d1e5c782550e8d28364a2825512e11fe617683548e8f28340188a1885db098c136874f05d618bc08e8c0518121d1c3fc82ed1c522e144b8899f132a395c4ce84cd0d023bc458c8f8a8ff309b4190874e8ea329fc547836114e90bd617a87508e9f377c5d087f90e9e2a6a5d0c7f912e12e7e0578da2973b18dc7484b9b8152368a5ccc1c901112e5e7758df8920703c40124129962604a247fc8ff12052e4e45783ff11591eae5c9808d0f552e4e4b6809112792e4655e803115b52e3e53f8031152d04a60948a53898e3d4479c905d1c723eb46f4890513df2e3c4f74905a0ba3eb46f48f51026604e45bd412994a604a4176c9050c5d04a6176812912e1294e5c48a5312e2098c19e4129863a04a46ef4b8f825a2e324f6c98713da265a5c6c8f1006223e25c5c18b1a812e267148b8580622e125c3c0351edd2e160998a7e96f722bc459836111592db609688f096bf02a46674b5d891a3a52529c31f086a377a402c6430cee20124f7c9ef12d529365268a510c42294a5aac1c91c6a1abc2cf878e902300d462845018a0240ca328c65110212d3e1868f48942b023450a4b4d80b632325a5c6770cf229ba59dc30715152cde36f8b06964f170c1fa809117392c96204815a964309ac5a747f98ff228ac4cf4b178b7638d2588c58f00921544108816d19ae171a582c65d1b352bc63708728905f03240bb824a87e70fcc4174aed8aa23e4a428c86d16a91b4636888508f4b11a43d24ae78056393a41ac02d106920960208ae68943101c412408189420202571c11d1d1926ae0178bd688b311644d54a4b8a46292a03ec4af00f90fc61f88ff695c30abc15988a688b7194422d464f97220eaa22dc45b0c9e3db256fc3cb1423087443d43d99422251c048898e8263170c1ec813087af170c1eb44618d9e29ba1edc3db08c125361ad835d12992b466e68d5b042e3302218c63908fa3e1c2184acf8d9e1b544d242ed863a0bb46ef4ab79d123e82532ca651ce21b245674aa98db23fa2550c2fb1517170c1ec907494cb39c45684a55a0de103a524c3e700450f4e23383f107a5291e2dd881504d23542509ca13051929161a28dc494871b244ce4a3d9d4e4252515c2fb05fa25120b1c2fb02c528a617b82fd12ad26c62c18e2c927309a44d8491992321b243678a429233291c36a8a448e8b))))) (q (q (q (ReplayFast.packedGroup 6 0x2a722cfc4c3000915262d3859d091a41a21e5c02d00020d542a440ad879602b22a5c19b0ab23b1a2a4c005098e3b7c7a884c30a4f20440d144c38bca41da0a1cebd0c5d00060a1800083ff152c2a441438b061812000c355000207fc01686090b3e102c20480231ea2363430285371b3a05242b881950312089c62f8d9f1a6215440a180491d0e365c29383570b1600fc3a18d49162208440b687210f621e2c30785a11c62072426180890c8201d46d0824b0cb6287a2d0c6c90d8a29dc02d88f88b3f181429b81490ae20014113858d913a226443186cd112115fe002802c8a9f2acc53a454b8a962af43648aba8a971b543678ac08a932a0c54286c714fd04de23e84cb026d11ae23588c4866b0cd452241ff8c0a07fc0ca80008a230a2476643bd8b162b7a0ffc1ff000200b40d0853705a225340a48571044e00fc3a18609104a160c2c282d1037a0d140d6824b077a10241aa8a0113fe27f45038a0907e2130c50143bd8b060d5479943a19076287430a8a1a867b01d461442d180ea30b210acbff17d2107c59e40078dda001a0bec17d1205082e2a78a0883ff07fc0004209815e24b20ffc1890c0906f671e8c6e835b222c0ff81fd1995055e63c80a5198d02b661b80ad18ed000601681bd0002317c0ab81c9006a1ef420741578c1206f40008c5f1b3e34040ab8cb90c0a20940c78d97041634c20abc1bd0002317c027802d006a36746cf8d010a52162c2968d9702821c7437a82090b5e1a2400081bd18be00b401a804f081e14b46cb83571a0236742948d9f0b1618140a283a10a6634c47bc85830dc22df430786408003182400081570152332a0abc1bd000231f4027802d081e01e401a833d1a36053430288250742379c7bc85830066050407a8f511b9a0d5438c8715068a1c0c39d825903ee055c28880250e5a02e40628ce682af071c7578004800300b40de840f00021eb43de8035188a076463d40018002055c0548ca482af000468c858b037a31140e4802d081e05146758551040a085411d8d110d6620342e387570e7d00060e4802d037a00040ab860482e302a46644157904a055c0b881ad19923794105c22f1daa05020d6c2050aa2209429482d1028202a466141719a6e32a40a0820b0e2a1cec1a4825882af20940c78c75186e050410587150e7609641a28c6e8003072401681bd081e000463d81571a7a081410a823b1bba1acc406873d0e7239bc378879f16c605c40d6421580f21faa000c529039200b40de840f0c0a20940a283bd03ee08ec10a855105a205043cc8ddb000220347358b6285a3162c389871d0e2a1e7c37a873b05a1085669b82151a690ef641281c9081e01e42a58141077a1c7437a85488a971fac63a43bd8a52162c0e48141077a1c4c38e87151d161e7c37a873b0b5e1a3c2a58551040a040c12c87310b8d152e20780790fd6313a241c4831b311526294878c8a430e141b740b3816637b227ac3bb1b2d120e0538cb8879702cc0528cc486d702e4062433d9bf6076468d41bd837a059c02c8198866f15442e4816885db0534341859e85a316bc2e386c904b10b3e0518cb8856f03fc77642279e4a39ca10ac1410f6e2032104cd9d1b3e36842c5868f0b5d06f60de80af1a6106f60de80a3015e32e20dec02d02af103c0a2c079046e0822094c2270b3a02ea08dc033066d04161c78b0c817707947ea409f8a820322016c129005a027c0f880bb006a022403a87491ae604142f08df1199e38041e5858f042e21ec5c541058bf2027e05d810503e606546fc81871a82368c01a84dd0e8602246b9807503f2333c15c87290eae027c0568df0813f06546fc907b0bbe37a470085211c5e027c1e4909e820b02ec0828df11b4600d408d808900ea0b3a08dc0bb020a37c468e8da3006a07240f580851ae6046c6fc8157070a05146f4835909e214ec3ff81bd042a35020dec1f9037908560a580511c8e038c09341bd8a46153415b87a70f523a2c38a816d035b00047104157a07237a41c48144823707ac6b981c920da37a408d85db1c01051620087ee823705143898e8b0dda001c08d41059a3a368c01a84dd02ae1ef4082415789ba07ac082cd7302ae17c46fc8523020a0e141ce83cf1bd21ea438a8144820b07fc2f88df9081a40e41e48de91c5e04140a240bb817606ae6f880b1190102ee2fc80bb007e07cc2418da2817732046d181bd1902347401585f11bf2148c05d83850e56148c38e8791079e055e2ef8e00817734742918c811b46177c70082471bd23bac1e787a70f523a2c38a8141014a07244398ccf13a209cc6a0402d825200b405d81911a3a37fc01a87491ae6074c0ab81ad006a1d246b981d30a5206ac3d4871502a906b66f882691fa5055e01a87491ae6074c2c685ff1bf217b47008547006a1d246b9818b04d235040448627067902ee0168129017613740ab81950c19055e6d180350e861d840ab8385074206b45af4157806a1d0c6b98da31bfe10341688ccf032a1a646fc872f0de2061c17640bb9bfe368c68e802d0252055c05d8214859f02b466742159b4602d46f840bb870a07642948c03180e0fbc1ce83a11bd237e4019814110721c6438e8465134e1c0c37a87910f261e5c2b285690f4213d42a4854b0b5e1e0440b8a8701ee02ec06241579bfe368c68e81d902ae37c4306906d1bd2) (q (ReplayFast.packedGroup 6 0xb64109820f161e35b41dd816d15fa14fc63887ff0a35089e10580050f5a04541138075118202241f1803d00824074207422780660b6410780a718ad08662e686a9099a421c1368218843f311463d81d318ad086626686ad0b321aa4134801f002608642ac863a843309a41318129099a1ab42cc85cd06961eb4009801f1d5e1aa410c828f0c623a9c7d2862e843300cc16c8219063e155a109ccf119d6083c652417b800200b4113817b04da064c30181ed030a098c1e9417b800209b40bd4115822a37b20bdc227099a1ab433f8eaf0d521734000802d04d2098c0e0801f002615fc30183d30c6609a43d68013003e098c266817b06960b620bdc28f0426155c18d817b0c75084e10f82131add0f4e009801f099a1ab475781c10cfe17342cf828f0a4a0f4c325855d06fe23022cfc239069701d41a5457f9fbe1efa1e9c6a90c62253411c83d3109a211436788428ad337d46b58217198d155e6b28d1103a637721e9c3d30a4913d653288d8844f00041368227007e00040f6808900ea1d24016818504c613d2113c00104c6089a019c0331a7914a668b81d31ad504de7d68136844f0004136822689ef214c4a4434ba102022216cc5111991089e016800105b213dc24b8013003e1eb4113857f0a52082c11c834b090e1dec2b681828697082c11c8fa10316180c57e834b026e11f431a8ea70ce114a616c86030f5a01d44608089080e00f401a8041081f2bdc09bc1ff081e37cc63d8de5071a04dc1a2cab3068a1b24557440f82da16b42074511994a074c65544f784d2000227ac2390415130e62b8c7d042e30da105c20b0d6a286c3678a2288e30844627440f887a0d121a4c41508e1089e016800104da0b643018749008200d401e81e5069207dc1128221081e37cc68c8c7b1bca33241138d3c881f07fc00287ad0b5216b4207849b01062bd45e281ff081a0f241a2843d1986379c43d8d36887b04dc1b08a64881f10f42068487081e0ea221ec3ed081f3c4c31743d39d4e15741bd837f08190d2616c86030176079424b8749006a00140208349033e0d2e28381831ee6249c20684491d950d260f2849708650cd603f906a847308e469f8d2f042e32a216cc583008d08e611c834b0422332a11ccd6f043a32aa0b6cd1303a6359a08acd6903a63452023c26d000900ce67581d31a5d00060b68047022a00b40198000844f0e345254033898a1ab42618d9b1e1a1a040198f51066900ce019834882db011c2638e39008e131c113860d081604546cd8d9d000200b416c80331d0e365c82e82391b422ef45df816c84731964347843d10de2afa0b6c03f013e057430b8f6e806707dc7a88d9d0a3a103c6808239047e41747d68d311972365c2a6804b149600cc0b6838d0e42317c38a8f650392388216cc40908160b641e9443d8cb21a3c55842d99b3a41742d38cb905b2368446f875d0bb10f4e6ce840f1a02167482e8fad0bb2365c3ae8da10cb21a3c16c84f707972afc5588ad307a62b2a113c0010986011e023802d0002089c2eb80230ba20f2c0ab4047805a000408a822709ea011a1a2cab31559011e21e82451b3a366c28e860d0ca60d140238eff0a21011e3298d9b070a15a43d786f90ef615640c3818318be36347d08f73008e19cc8318ce0868b36746cd851d0c1a194c82c8cb90a22061c1a24511997234c441f804b209113d62c18226887b103c21e82391a6208fc65c804b047a07dc6ce8d010a52167432983cb0baa175c01185252092366c1a985e50b0236640ff906709e910f62c181f8868b028c62f41f983f21dec2a542d98cb21a3c50f80911595089e000802d05b20d542eb80230baa0f2c00286a9044e3f7c2a0860d081e08e41a2819c85b30d54016800105b200121e5c149029a103a1a4c40f0b3a295208ac001005a045426686ad0cfa1aa416c8349013f052404f434985b2175c01185d5099a1ab42cc86a9081e053431d4345881a01a431743358d5215040a484cd0d5a19f40ae801f1eca089c424830a85b31aa426686ad0b323abc52a85cd0a210a3e43f8aee84071a1c487861b051d055e2ea8ab6826f153c1b088d8822b0d5408a8001005a080c0ab860d0b0200b475c81ff0a6e3e1c09b8349037b23642a783ff1f85055e00081570bae008c2e885d5005a04541018149156d055e000802d022a080c01f824505b2102c203848702ba1eb404481bd02ae01dc2b685d909fe166c09287ff1cbe18ba16cc1151f0a00b40008115081a174c2e781fd040605247448eb30c5d07f621e8899112a1b240fe424583ce4192101c2450406103c11c85e50335080e10182458b061832101c40f0b3a080c63884070aae1762101c5e503f107f621e886283f3149c76b854a82e705cc65581f9195106f65fc81cf172904561aa811482e707f4101415797ea073c0044115879600b400284c71dbe00042cf860d081204540028f51098e3b7c16c859f05a2055c1a281a082af061c0b9824302ae06f419a865f153a294454f8a350b420c0c6394115805a001482e8f5100020d1401f8005098e136412284ab0962045216cc005098e3b7c732905d1ea204742cf860d0812008c1a285af0baa05240d0824305b2058434145af823a001426382448b4f0574460434582ba3d92122c00509b206842ac82450bb206f42cd88df068a37dc5fa8bff0d1e) (ReplayFast.packedGroup 6 0x2a9a183c2f3060d0f360738411022e119c1bb84430f121c341e68ebe8b4704ec09f88fa8b4304d4492459f99c636c420f8dba8b3304d44ad458d8272245a2bfc411097e1e0a2bcc403080229c215bc3f5056d15a6096896a87ab04e445642b78c7e1f041ea402980520ada2adc4670e21155e30e87cc8a9f102483b448389061fa22a2c64d01de0aaa29ec53d123a1b4c48f453d8d9a1b2448d42a78c4212fc54382a720810d1e25f83468a4b149448d4531825e24221c3c69b0af900b620884bf005a188416781fd100a03dc3ef87e90f021dfc1c34529917600c44864525917200c4485451b8cf62cea183c309060e24f214cc299153d0b2633d82c889fb2db44b544c396d222ca241c76f078511c609988ae88bf04e4454443d826622a2212c9111e5e18fa1ddc13312f90d4e37181f8869f04e445c43478982138a18dc13911610b5609c88b2859f11a431084bf08490a664bb80311509090e5c688aa848304e445d421982722d9a0fec4bf103107e609c8133116d011e02383ea82af29dc1ff8a80808f0fa4224849b09cd00b625f862108d21f82000c04700020a640164137826e07fa019c03302ad00060168001008e01f602a84328003011c016814b000209040bb807d031e061c1a7803500ea07e4805800483f30d14805864903fa2734044407d805a05dc03e81f9000a00b40a580010b6e16cc2c6851e83f307e42c181a283f3011c238800080fb00b4023824106a5011e01680470316086403e81f9059e0d5479981ad147600020fcc219048600b4023818f00fa061c0fc4219805a011c0c582cf00fa000410c83550a360a3a10cc0010b6e011c0168187029615642ef82191e4a16ec207803505a90b3e016804700a201f40c782cf030e0d1c293877b0305085e27e8528808f085c1048047041209b400085f9005a063474783bb042e01f4105831b14761f4c2618569071a14921ddc2090bc2000210bcaa900fa00b40008a3b041206342f0818504da0a3c2618569042e2b44291802b0cbe0eec2a28aa4877700042dd801f0b6616dc016814b0a3d01f6131807c82ff05fc24142d58b76402c3d6807b00ee1d641dd8ed080fb0b5403e824386aa001211ac53d03e616f203ec02d02ee0b540a580010412061c2db85bb0f5a01f41a7858d1e423c9420c8035081e1d6411c407d8b761eb42db814b048608d44a68759077601f216ac531005a052c0008209030e3a947478355087a2534305834508be3a9c765840d05aa18ba1a2cfa5068910f633581750296177c10c8e4b1f4a31c48134137887a04da298c02d000206340c785f1015914a628385bc842f346c652821719e114966f38cc3042e359a28dca3b0359120e18e824c88770fd42008a88886307ac20743d398023a220abcdeb18ee0e346f0402d82ae000401685e106a9055e000815703e610c20abc157137a000401685e10bb606820abc001005a17841e981570876082a0abc3d3005a00040028431029216442ef821902ad0f4e1e98001005a176c2f08fe1051e10ee51d817287a710c4000802d0bbe08642ea83d3000110c6000802d0bb617840cd42278d8e219a10cc35b06ba292203ecf25099a2e1a016c07d1cca00b20f4c22708761b343678ab880fb07a403e819a83d300040168597037b098c05d407d805a00040de85f110da165c29881e90b7a053403e41bd800200b40de85a30b06086400080050b7600b4207c0791de908660cc81bd8be60002016c02d037a06441aa8218837b086459181bc843300b421884830432000428d8039081d10c610c84310341146e0b9824b0415120e0de84311fc111c601f840e8863160c0de4219805a00040c884310bf2098c10c820a886306f401681931fc1103e0f98f82837b06f4207835487a714f40a485b30a3d06f6000802d000a103c0de803f204108e62668f6e837b05cc125828e805b00b41aa802d04720f4c01680010b7616dc0de87ad0026125c00f800f00ea1d641dd84cd1ede05cc350857f1e4a0a3c2bc819d0c9619a403543d3805a0d54016824b00ea06f411cc0050b06066a0dec02d000216cc2dd85b72016004c00f8035033a01f62b8851e805b103c11c8075000217e42f9826304d209b4218807d07a606f40ff80890b3e010401a84cb0fae00b409b843d071e378a218c07504160034805440f847201d413480010bf2098c136828f037a02c477a802c87a7402c01e8ecc8473098c1368239051e08e4554820a87772d645de81cb0011086610c81bc8697079c57541ad835a278a1a3c5550ab6204c1a2cc710a4d02b6056848318bd0c6e0028ffd026d0b3e76b88130305082649a8209059d0b6628e804b0cbe0874824417382e620fa113ca8514fe1b2c5404219816200b2109c87d17b9083e6ad8dcb03a634320decd391ad208446f7417b9d1e407209bc3450a9d00b662b847118f90006000826d005900ce0198de3071e31d2019c389071631e2016c033000206140168033000207b401f817b025208642f385ed0322098c0448075000a3e847478541051240742188e8703fe082c0de8347120234ca019c00104da00b4000817b0432179c094826904c61eb424b8033031615640c18005124e1dec23e813682db14a46f9403384d21eb409480330bda04540098497003e098c10c85e7000a07fc1058227006a0224723866b00ea))) (q (q (ReplayFast.packedGroup 6 0xc0411484b708ca191c3d68303206e0cae200813512550c4e2d08228860308a409a892285cf08a409d82e7045204d445142e784c208a425b87ad08ca100c268879313660b9c4918f1f124a0474323832510363b6c1a6844105d60e82173c229096e1eb4232840309a21e542b58793136618541148925110224cc7b182eb1835098609a822984520984173811306560d1418080c306261b6c175881b06990c4e114832b068a098418080c30b561df43b3831305ce044c3e784c711963c1c46689d50e1e276a180c22905ce044c263880f06de08a417381130f9e228c02d8301068a0e143d686e91f5a3d94413892a86df0cac3d680310452131c0938077011200d40968ebd11850cae11482e702261b9c19588c911d208a417381130dce0cac06b88c8865708a417381130dce27aa189c22905ce044c3e786e708ce11cc23a82b106262322173c1331dde08a419582e712650cae195836f025e24da195c36f056608a413083450cae0cac3d2436f84520dbc4048b6086df08a413083450c421eb409987cf06de40ac4db884b1e5a27da1b7c92504c20bcc16f836e8453423c49889e51d7a1eb411489af168e0f5a114c229136a1eb478f87f1079a0f5e4f08031139d0f362b5806501ae2ed424585b7130606541eb866e84531eb484488c7079a24c421689af086a0c5445e89e50c8e3af41e08b83139e0dcc24d8031045227844eb83751f1110d65c180650f7a413a216d089118e1d341e6c3cd02250f5e30e842f0562273c74887cd138d0b2618482c91cb50e8625d8c2486df098472b834586020ac2189c0d90f9e0e1459943018f9e0e145b842b1856204cc49742b1822624bc15889dd0dce277c3d6803109c50ac609a892e855b076c0e78d6b1ae219746ad42a58ec207340ed8d8684f73d8413d8d2d03aa33f213dc1d103ba361a135c1d51945099e575878e84bb22dc36d88b281cb29b45378a6113f2296c5318b4b1515006e0ae80d70b89000e59b89410006006c07289a1106626744188c6d2045039600d800301ca266c372825c81cb09ac3dd8b210976039400d80031346261c33b84011ffe3c2c60d80d71d7a18a44cb82eb00b2118c24489a70fda25f44f68f810f2d0976072826b0c9a160c0ae834482fb0a94043808504ba05f4156425d810e1f0a00dc12d164204d400180e5111e224448a80f101ae02143794003887e03944dd80030d6a09ac1a68ec105d6006c78586ed026a26244d289490b4e259200dc65302761b82001c0e51376194c001801b04d60d5476086f5086a1b043218f4b0fe21fcc2b587a104ba192423b812d12f625144c2851b1096021c2ed898d132a0dbc26580e1182210b4093861d089212bc33183750abe0dcc572425d81ca006c4dd826b1d8210d432986f51e961fc42b580031e1609744bd89851096265212ec01b0ca603941358ec10d8226ec21a86f51e961fc478587f50eee19dc26a835500060e8401881171546138c2bf83d71d7a0f041d78ab5010a1fac1ba401b800603944dd84bb17ce0bac189801b1e16099a00dc4bb08de04d400d86770c861fb4079c401080625e200dc99913021bdc4c5400381ca26ec3298be705d60c4c13583550036097437a81590c9204b44158945130a13042d880030bb6263420383790942116c13d84cb01c20f840798be084f7194c1a886670b4a270212ec0e517ce0c4c4dd84bb04ba099e09a813b115e22ec45285a7115109760ac80e484530c3459340e592822c842e482291e62099c114900904ce097413d82b1133e267407282eb17cd03967a587f301c20392158c12d04f718c4133c43f027609741148635097604d445d867716f20c04454425d887e172413382292012099c114864904f60ac4096865504ba200213dc2b104f604b432a463184521922133c2670b9308a47ff4267827608a431a88e1082e18c41358a2d097619dc81887ec8453021c420822909962ce460a422984ce035c1a6835502ba08a42e442d3826a26920e3cb5d038d08a60ae82d304521c02388cc33183a107c5a4448f8c42199a031c063091d0d6e1bf8e3280370d6c1ae802300360dd2386c291017e0a322b9c64b090e15ca13dc27b061a0c3c4a2427b84f6267a37dc6430c422a347a546f59722267a376c4b9096e138a370c91f123623b448b890b0c861b2c237867b0dc116062c090128dc312e4613430188de22ec45788a711c2100418046c194ce25840188a5e8d6b26740188aba8d671acc09d8ff88d6718d448b469b826a259234cc5a91bf11a3e2d48dc08d1b1a4c64b413d88d204f2342c03111a119ce32186c51d4514a6294891c8cd312045d646559336267c4ce87a51329192648a88b50062241a1d0ca1907423f22322c99d157600c456c4635826a22e2318c1351175189e09a898a8c2b09e418987dd1f1a284a0a7c14f02920a3228bc14f0a0a052428b86410519183e323830d0d8118263638a38844f089c43545db89fe05942dc8b1a8ba337dc6e845c993d22d4a296c03b0a590e461c88a46859f1b1416742c38a3a0f3a115c22b0585171679f87408b6f18a43ad426f929a09ba2d8c09113a516be3428f5e82f7161c0bd40018002368a2d4c6c3000104c63218130879b04cc49840e788ce039c323841109aa0f347a343fb87f629f22d3c40104ed15662ac860a88870fbc1fd84031ed6) (ReplayFast.packedGroup 6 0x392446988a48aab015c01245498aaa1562107c20f0a9233bc0ee8d5e8a9307440ea8d0e8a7b14f45e982dd204914f617182e11785139e18c8e7e86cb0d94273868d1935139e34886951931123654283ff14f5121627183ff14e5108e54183ff14f104f609e807f012a102426c84c708461fac0a28641027a1364204809500fe131c21181e4836306c451043e58efa0f92211c1c30222113c380425d8812011a09ec13d089210247a0413d88120f9c24d813d09cd06c64a58031205504f620483e709363d641f585bf012a06c426e8479090a097414a813d03f1097620484230d86121423c83e709363d6404a848d0362137479f80c304ba14a609c852884bb0bec099821902720972211c4090f060f9a09ec2b3025e252c4a4813d12850a5645288d70a7a1a120d8c09508121b744e581b10892174c2a4829513b10f7e17b87a4812b10242eb8095008d09fe13f8db681a30374068802485db0bb41ef879918850f7e0ec81db18890bb66348c4d03ae31ea13fc1dd1a0902562eb8095098e1e7c204823b00fe05342b8857b05da108c1ef83e51ed618d413f89a88847131c25784228f3f089404a8e65046e1e323ccc1dd18bd1e3e20485ef20ed1e36207819c8f17075c691478783ae311a25bc1d71a41025604a84c7029a021c3c384b68f130dfc2b88f7c8f0f0344011478389363fca3bec4491e8109fe13f842c83630fac1f484491fb101be2c7806f03611dde09082da8aa721d454740df8aa6037a3b7c2790e611d9e13c828a8ec3193418046878c361a1a3afc4e308020fd45614609946e1824519475b92e21b1c4bb4751860a08a2194c40106511d3e1ac84e28e9b3a0429d85bc8b771d342dd8da9039a35d22ddc1db0b751d366ee8d65039e36523a3c55d08590c2e2b8830a8e8716a4602474197ba07345dc41c983923e2a39fc1c910a914060e48c12803f072400f417d83921402089c17d0225000e0018112842f072410b473d83923e0a2edc5db0225125e0e484968473072411c440f8392103a176c1c905d91cee58b81128e633954089472d9632044a38ac93902250e461c8811281b7036c089470f90ee044a14ac1c905291c060e487e28def2cd408946f383922baa376c1c9106d06fe0e481be8a2b145408946e7839223020e1c1c90385004e0e4801284bf097c08946b18d62044a370c81502251b4644481128d072b1c08946558392285a150c1c9054119260e487bc84df09bc08942c18582044a320cbcd022512de25b81128c7707247b24635839239b2318ce63022507ce0f9811283df07bc08941e783ce044a0f6c1ed022507c60f8811283d707ac0894087810e044a0f1c1e3022507960f28112836f06dc08941b5836a044a0aec15d022516d62da811284d309a408945bd839216f20e2c1c9038916e62dc811282cb059408941118392044212dc25b022506ce0d98112878b0ebc2568f1b078918562d48dd0802b3b84580801515f9172600485c9039a072c5ac45c9977a07445a845c5959a04d44cb45c19b9619746f945bb83aa352a2dbc5bb0b6e36e22ddc1cd03b635fa189c3130b7607547208b051b1916ee6a98d470cba353a2dbc1d51a9d001e74580068b4f16a46ff45a1824a2d0a2bfcded1a2a07646cc42c9822e0b2206fc59d0859005600a80de82fb00540be4093802a024a1e9c01507a50bb600a82ec8aef005451e4575802a2ada28fc0150a3d146600a8ea68a2b00544e64503802a3c82274c0150c7512fe00a8bc688b3005422c44bb802a38da0bcc01502f1038e00a80e283f700540fd44b7802a2f82247c0150ae9048600a812088ef00542bb4467802a3c92232c0151d11116e00a872c88830054723443f802a1a0a21ac0151ca110b600a8518804b005401243d7897e123a1e6c1cd17910c4e6dc83131b210e4e1c98d2903a235fa1c9c1dd03aa33da1aec1cd18810d664ca80311599099e001826702250d16165834c860b0c1c18289768603122c33742c7a00e0b8435942a58b76044a0fac1f50f1e044a0e0c68112bd0216042811281132f440894023802a05347f1401f8d02070200ac01f002a0d645808b3f011100560118015081221b42eb881c802b0a9400a802306ba007c44d82c7060221a4432885f10b618844148859210a1bac2df834486df0bec7a54345858e0054152801f11361454281864100460d6470983451c321b442038870868b1004163c015054a007c44d82c6862719746dd42a586263244011408981120a92163c015112213a44164015858e005400f880b10050b1e00f8139058d0cae1c48c86854b1e1c4014089827e0e4a010c1dd1a15007e001801e80370a943b08d5503aa36f200ac02309b62ba400a802101120c4c263801a8627008400a80890006220c180c133027e20b217cc3410b5108a6114893b13f60bf44f9422984520be42e0422992ce0bec4ad4113822608a409a893685cf3a0c38382908563132c5b94113845204ec1148135022509862378b2a8227228c08982b104521eb47858efd026a248c4928f1f0fee1e6c49582290f5a12e420084d108de10bc49941599cae0ce43d2411382b2044c09f822882b3098418082e7125208a40ac908c860308a409a832b0f2626cc18083130f5a0d142208f49169e0bac6c98920868b04741148edb21190cae3d68229134e0cac11443138626)) (q (ReplayFast.packedGroup 6 0x2392155c1ed03aa084a138c1ed007e05240c280790dda06441b74213832610540c48e8508a2114c5ee8be917aa2fbc0c8818517822bcc10982ab16ea0e3414b88da844712ac25482db05ae088c05d418983121054741418982ba06241388e6509ed09c6227844504e106262278445031209c60c981910751062615a82830512052420c82cd17d22ffc5de8bd506ae14ac308835d032a09c423b818915e62fec2c48b7515e209ca1aec2b5059a2f741448bff08a23b940a484a7089e11141d483a317de22140c385df0cba2c741f68e6504960f62166c01d0292129c22784450b0a0ea41d18885030e177c1f68e650012092c0e6874106721eac58a41cb810a00920d6c5130b79068631a81d706ba310a092c1cb18ad007613687850006125c58986df02fa085c37485f50dca17742f7826d0d86115c2d2834d05d60b3411a8c0d1d06111c01f8595096a04945cc873d07d2390c00e849f0496068402c841716fe0f042218ec10c52118c07283cb026a03cc26887931366385c1dd81ad12950f2e35a86f507ae1d3a072c0e507b20f2c22f867914322b1455c86f515162aaa221c44307b2117c5628ab90e9e156c555445f826a27b40798cd48887110c322901f026a25244d289890c4a2642221c1b908be0f5c31086f5069e110c66c445f947e1d7c3a7813505f6266220bc4170d663ffc0508f4b07ae1fdc271875f109e1d3a050c0a10de9111e58986df08ae09b41a682cd046a164c001849708be049c14182db088d0b3600187590b920b3222fc14f09561294220803f0599111e0018497162617d42f786df04da115c093803d173201ec22f819b034208d46068e830ec6164c81384470746113c22a81c888bf000c093803d0e7a2c4c13686df0dd2115c22f81870ec60b1c104449f8546060c18a828088af2cbc29c800302fa16f42ca859309ae00f409181251e9a111c372849f07720d5422b85f30ce1135e29c80030b7a164c2cb883d11be10542658b13064e00fc09384a50771127e22284511f450c9e24f83df0dca117c35183270005127e136800307be117c35185c90eb2127c29c8003098716f42658e80893f09b41ef85ef00ee000c5f68b9888bf1b7c13680030b921d641ef834d059b000c148828d024a048c0e48e81059a1a1a215c69b14d10f7e13681f4877f17ac1f443bb934a0b844b343a181ae0a421c9cd2503ba38521b7c453089e106c2aa426b979e14440ee826a822b04541b781d503ba33d21b7cd7b03a2349a1a9cc4103aa3132135c26b179d0d3e50a89930122252a00fc4c5003d0cc65ed81d503ba33ea0b6c39302d90c9e0be8e4c864b17446fb8dc90cb2373a008c01d00222e62150c1d719e5099e00182a104cd007e00f86ac82c7141c0b1431b819218120efc6ab03be1aa20b1c50f02c5020e041904703e90c3e01e864884c31b2c13042fb8d8e0e8217bc6c50df50b5683781f481bf053406f42cf807e2e640f940e7861e039a11cc23905490ace26b8a58855f0d843b48779077e1f3214ac0af0ab5095e1b084bd119d08ce2e9878883bf19f4281412f825e1b340988f511f0a07e2097c131098e3b7c7a8813307aa04c482e813302623d442638edf02722e4c3fd88af025e0c946958b7b1bd2383c20488b103be1a0433f88a905e60b7428d8e09114a0c747d3851f0ae21a0a0efc6e10d5a095c2fc8db282c7140c23386ac825f04bc0988f51043104be2638e3902623d440fc86c90d1204c42638edf1ea213740b1803116e2138c1578641025d058e0b186c90d1204c42638edf1ea2137409c842b052a22bc1b785b10fe20c6c2b5840910961f14459416382623d440fc81330c8604c47a8816303be04e445488af05e62dbc260823283bf04c47a882df08bd058e0988f51098e3b7c3648163036604e41dd8b711165058e171825704c6368a098c6c305f60b540b181a5026219dc15981b3196e0b8c2d687e70e6e095c0ef42b3826604c433b8163027a1b8c17d86c30566263c1938aa1128d0ace0988163027a1b8c36e82d505f60d4c26e85b1101204e414a413182c604f437186dd05aa0bec3618f39023a131c093803d170204cc4d08949132204c44bf416385aa202426e86c305f60cc401886dd069e0acc19882cf05f61374361803102c60b5417b83df01c21aea1efc4e712a90b3e19882d5023a131c76e82ce8777139c57083df114d0d4e404831a82c70b54404816305650cc616a880906a5058e1758e7f02c508ce261823285ab0cc417d86e30d8613740fc803105660bcc22f42b38dba137436182fb0dc607e4018834f1e720b545b882b30672395c45942d585f61b7437186c309ba07e479c803116e20d3c3d282d486630c947bb86011e060c7419842fd893a127a17dc4930bb2138c36e86e305fa261c4c488af0566195c3d282e305f60bdc4ae83bb0d62254217ec5d909c61b7437186c309ba14c415786410a4a04be17e812f1cae0b7c47342af85fa149409787a5055e2372320c2fd09ba09e43208525825e1492320c2cf1cae030c17187308a631b8c29845d9938a2dc21ddc4dd052a04bc49f43279e72131c1938f511c7207e2193c6e307750b3e36d82cf064e19ca185c30b0bb118d64508c4289ef002427b81cd03aa2f2a27bcbbd039e2fd223ac78718c500b636286430cee135423a802c855313dc42982a88ab3) (ReplayFast.packedGroup 6 0xa639986ff005103e61a680f90e921cf413581310c0202ac08a40f9869a04c43008263006a03e43798353043d03e61a7813101f20d142b386ea82630d34098840f069e03e40a14131869e1aa407c834504f616a419886910262087c05881150bfe05b432c8ad9027e2a72098c197041e05b419d865f04f103e60989079098e04c476f905d1f5a125c20b84d9069e0d141a68263041a10cc07c84e3042a04542048374842b01e43248111007a085438886930579083626384d904c6083408a84e500f21114088420d892e098c21984c709b210242f682a904d601e43248111007a2c2458e8b29165a2c2c1068b3081f3131c0988edf20ba3eb41a7849709b20d142d6827f08121d2c1a6826306ea01e43248111007a0af407c8c2e86eb09ac13d87ab0da60f621a6c34d03e904c61a78493082e13741a286c30262090c1dd83a1025a25d41ba85ad070a016c13f863b0c020bb213fc4c709b209fc08a8c1f04c601e408843bb869e15a21d0c34f068a137436181310926090c1ff812d06eb3ce44b4413189261b0c26e81310a510d465048a070d8a282a1a7c3df069b398432443459f421b8c37283a10c5d0cae2d1858d15310c9e01e8b9886470524005431788fe3ed422c43158122170c15b42fd84d2068a0f7c03500ea07ba169c8eb0e8a1b243678916858f032428c904d08590ab648c8608854f112c7d9426799c633840ee8cdc84c30104324422d825e0d3a0fec5f90bee1f120dccef9075903f62698a0f07621252079cacf1486267a073c0e7190a38141c68e0a81cf039c641838f1c0d039e1c5832a803b0074001830f01ce099c14540e780060074072c03f0c9102861588e8280f70bf479f401d800609b400e81f500f61ba437286df01ca039c1a683150e0a04743b180d71d7a0f0424d819506e63a0c1ba82ad07b20282073c11d050a0bf43b140e5823a07d4229816116f20d4407282850eba10d2072c463083d028619385c480f71b9437480a11ffe3af437286e901423ffc02c80d704da00740fa86df01ce1b9437480a11ffe114c00a8e8301de000c01f8b9900f60f2c1a6831705d61b0c085844909120dd420680e4814309b400e800303ea00fc5cc807701ce1b7c372834d05d61ba436182b101e618741428289024e12d405083cd030e3af2050d007058e1acc82086790fbe26cc5ab80a081e7000c0fa82ad032a3af416383511c81039e36f86e504da0d3417586e9003a07d401f80030d862e6403b80e71ffe401c16386b3056203f2073c0d7000609b400e81f50dca1b7c22980151d0600fc5cc807707960d3419182eb0dd21b0c0938107096a06540c38069049616fc2f485d703fa187407381b9045a03cc75d842b0c86199c80885ad0776295a079c1b9054e0b4c130813501e50a9e36182e10cf241043ef87e913661e6c5ab84d1062616b4313422d8c8a1b0480086f505c208b43848f7481cf171415381350c8a2b6c52086c115562b1435380e6854f258c4c389a1084a263a0fec2ad0b8a0c9c05480ab0686167c0ea8d4c81fb400c07e83450cf207f43ef813513662d5c80b40fd8cf20fdc15381fd0fbe1fa44d9877f16ae16ac07e88ba86a31acc7ff8621068a22cc09d8350889b073462d43cd889a18a2189c0b51b390ab61898463055a0f342e0441f9c82107c6dd44639c82076c0e68d84883f07546a943f79b8626521a2c1350ff90c9e1938345039a0fda1a2ccbf1976107c64f4327995e32d420f8c9c84cf09b4193834d04da000c03c83450c320b2c74f81bf1042099c5a08462868b00741a2446380220a021a2c26d03ea0d1413681f50006099c280850f144a2ec21edc4db07b5117e22784190e8d10ee21d8a7e88af324c4ab431b827e2672183c26306350bbe245856c836308a418282ef060e06c2229c149029a07d213fc57f04fe076c0eb8d26888f024c3d180248887049c7da8440882f1b7435443fd8b32293a1fbcccd1986107c65043d7812621421e5c03f0e790eee1fb83fd14b90d5e1ab81e886a702c408a421f843e0d4c0ee81d118b50dbe28f85bc86bb16a46ff86991bd235047e78c8086af0fd4200843b158a1b34564432988020ffc1948aab0d9a2aba16bc4f107450b362d48d150c023472162c48b0aed0ad62668eaf0e7d0aae2bc84ce84f309b454e427199b6331c0ea8cb084470c9410981d50c46360432d8d828427084c6ec8dd70cb23752109c2131c3e197470e42138cbe196c70d42018b3a16440fa41ef809e00920d3c0ef1f2a09e43b381870a89043e361907681ff21d44e4855281f312a420a84990d5a03e45498a950d8a2a4207cc12f15ae1b4c56a4057856a015c25584a9050603e416d8597044503e60c8810f08a2064c0c281ef02921064227801d0bc203e42ae850281f303e42fb853d0e85015e02b82830569015e07f81ed007e052425584a90836113c22982db030a01e401281910e7a015a07fc1ed032610540c48e8508a21114138800901fe0a24337820103aa2fa45f78bff0426069c0c88af31f9e06145ba421383da09c400481d517ba064c5f7865d082a06247428be914b60e340c88af28403114422281930cde12a424c86af04e200240f6841517b208045fa8c2b058a29b4171826d149903fe1388009032610540c48e8503222f041558c1717c62d145ec8c2315fe0e3407f8213058a)))) (q (q (ReplayFast.packedGroup 6 0x40411a859507c906b604a8a3a835306942fb81f3034506962048035034a17740d48493034d06a60d285dd035216e4204815b160506a6204803503021cf45e241a588121f140d481a5160606040f941a9881214142dc801103de289c0c041a780d63de41c083ea834b10243e28b03030207c43da84090f8a2c0c2934197803a0d440978a230da628820c0cf770c7505f631e86a882ef087c08a838f02d905c600e84a309521bac00286031966166c4878203003a035c19580b106c905ae00e81a882cf16a45cb410182020e9c0814151803a0a6c18e85ba829f1b0c15285cc828f007476d862e828301a4081411b89d2077a032c15d0345017e3b18ebd00ca017c2204103823604cc081411b803a050408d813512d1050600e8969092604b4477413181ae069a08dc01d14ea04cc4bd410b810e072a081c103027e25ea081c49307a904063a98d07071e0684019403782fa14e42618e4c801700dc151800a81ef14040fa40eb870606042ae40e99a8a0e346a140d5823a10d2066c01d087610041fd40c786c2365a05fc505035902f66d38c61071a3692059c01d1c51024e00b8b9880ff0074317407d803a1ada039c0d5019a021404987a308b500be24e8fee8017002c1464021805e01f401080731a39008601083c680fb00040108dbc80bb19ac338864b08c9013619281310426013402e865d044501ce0ec8002803b09b400e406f80de1134634406f83aa076c62a405d83aa3622026c1311bb100860ed802080973a6408e88be808737ac6bc81d11a4900de151828a805f21cc2cb814d00f2254c017817702ea0dbc29c80d1052100be01790510b2e053421882ff06dd00be2f8878c8047119c37540078c7609a2001c0071b3a05c401180031bf60f740038d9d00ea422c01b4023805e001e0018dfb0bda17ac10a4003800631ec01180af1b39000e0118d9d02e2001c02183cb0005010e003815d000e0f2c0118043000e012c0c38d3c809733246ce8d6d000e16fc0b385511d6a092c3908729032a1bbc3c88df300de372c15d816b1bfa0a1418f82be8087001c0f381a5000e008c6ce81951be6151c0c38dcb1a7a010c664804b1bfa05ac3d38e8b00e6051c6ee8dbf059606fa025c007034a06546f98dcb030e34f40218cc900fe013c1028547051233941428dbf009a0a5c42e908b0e421ca411d83c91cfa1d5c6ee87db0b9613841978309129d010e1028547000e05445f98bf70572012c39087250e5239f43c8875702d637f41448ce5050a36fc14b80bd09c209d427984f90c260d8c1e78a110b8e197c33083770592010c3c0873503c1010e07b80e88047001c01f802318f6028c6648075173207b2011c191000f046c02e800700fa34f2003c05d0086046c003837318f5001e0038d9d004634641398ed502810176021800703ea367408d81f7046e08ec69e8ddd06660174745873904b101766ce855100e6372a021c00703ea36742078037815e31ea003c0070046046c30085ff0b4e067c204822a800f06f408d800700ea00d45cc40079a32148c0aa8713031634f400381c2805f0c4c6f640238236017463d8dcb009e346401b8ce5180200bc02180b3017e3c8c3958dfd0a5e37941cf89ad00763dec213802301d6042a05fc05d18f6046c68c8ce5005e1c6438188d503de0dac67240b38086346401b8ce5005e046c02e8c7b009e37b46f985230a8e3b1438c871d05221c0c3c88565070a0e246f2803b0a7e0dc47bd8023083a03d405c80c68087346401b8ce5005e300408d805d18f637b401a81ef0172053c6f985230a8e3b1438c871d05221c0c3c88565070a0e247bc8de501ea14fc1b8841d018d00de6e5805d18f6010c6f981010e26053c02e8c7b006e046c027818f004634f405c80bf1b7e0a5c0cb8d9d02061c840598e7d12b104060218df300ba31ec745818f1a7a372c08d8101050e36fc0a381971b39053e0cb81f48203053c38681ee8087046c02e8c7b1bda34642af85230a8e02cc38e87910ac615942e080431bf902ce01b8d190e7a0552021c3850712010c6f2405d9a3201740598ded1be6148c40340b380ba02cc6ce8d19031a34f408081c383ca35b2080c02b000e1c4c774405d9bda02cc6ce827900ba046c11285bf00fe070c835405d9a32063469e802b1ada01740808dca80bb08440b487270df2163c024805d07f20cda13ccd19005637b46f985230a8e0e3c81e414195ce05046f988251bc9046e08d81711b39046e664827f18f6046c0f28d6d1d521cbc378818b04f106f60cb8df2823709fc63d8cc90236062c6f68d3d15be16242c781bd1ad9046e13f8c7b199234640cb8df30316148c69e84970a5a046c6f2427f80b233240518c7a84f308bc69e4215a0ee169a107ce871d060a9c1f0401d803a0d52005c5390512002c0e4803d042a0c8c10786a10471083e10a8513041d085629c82890016072410a875904f20a243ac8539001607242168617007a08e42de4215807a01e48058214839310642e4814d0b2e10b2005c2170d4a1a8401e82890a72002c13f85df0be20724286850708a2106c2e4845f00f2142c51d427f84fe15241448571033509fe14485390d4608543ac85c90b7a09e62c985950b4108562cb820f8a7216f2106cd03039a0a820bfc2630baa05fc1254143800a1bac43941318446084c32f81d50c45) (q (ReplayFast.packedGroup 6 0x5fc3738103030230da04dc1f70c02125c2fc85ed0b52059c6a08e0104f6040c10e8079080e026c66740c187960822031c0630c0206740318601007e0cf410440ad98be057c6cd406d9ad60e346b3406380c600cc056804100ea01b416781490a86181c7438e8320aa11ec1d5864f08ba0df408c80d31d92030425f8619019101b60ce8063806609a403180411d0e270c7a180f880c700cc13480631d0613c438380f880c711ec1d5845500c63b3c019836906ce105413480130e922e643ff84411c4a10fc233874d1e7209a42178170805b098c0bb802d00da00cc09e85eb0bee000c134819f1d063a1c0d7847b070a018c0cc86e702aa04140538cca833331dc69c8def1bd60b0c28e87a7161a3a2c6b4822f09de331209ec5a9035501b601685a902ee18042fc85ed0d3232046a080031c0201242a6819f027a0b0c3d387af1d161be40369063052e33a4141868e827b0e147438166805b04f4016417f803e08b41914105814e32a4663851d020a01043a48caa82ab313c63e8c77077a30da09ec13d02ee1804019838502a904f600f81770926131c76f8103027a0556743819e827b098c04e817700662e5c09e85f90bda000c0aa817f00b615640c0ccc7071a330a0bfcc7905b230da0bbc2630be617fc2f381770006007c0bf8c4f18fa31dc2c58adf013a30da0bfc5f30bfa17fc3e2826304d2064c2c280f902063eac02d801f0926156404e8cc50716330a0bbc5fd0b5232042fe85a90bfe02c46f8415b82b61184533415b8d9a1b5c53540b5889e105416b40ab816a02aa0abc15702b5057e1c68d9682b736640588c5e82af02d40578c76815702ac65c415598fa379c1c68df4827b313c69b838d1a7500ce1d38033020504862b8842c821f09e4170826c81eb120427640ed82b63a0a067c38d02050256266873a81033dc406780ed0215014e1bc8102808f3c3c081401f803e00b679c8102803f0e1400f813d005a124c27d817704fd007e00f8053034a10240fa818104d100b61c2801f081206041c2804701ea007c02981a508121374134808703ea01ac7bc81a702b602541c085bf07220f9c1d780810242043c3298299006207c41028347005a208c4d982ae824303d419d408181ea055a023c65308121374249810f0485007e02981a50812136426e815f027a025402385cf02fe124c26384fb024202040aa824303321b0c13c801f07210556081856100b605540abc3ff067505561d68c8f18ee07740aa82e90e321a4c3aa8c9505ca17ac15d82d48103040c0ab827f0446076410a805b011a0c4457c8c3b190a020442b412182be13ec249817f02062c9409e840902420b440ab827f0542016c1b08c8d0faa3222090c15f012a13ec0bf8103164a069420484dd0342048436e8eaf1a56039a090c1a109f6124c0bf8103164a057c04a813d081213740908331169a09e2090c10308e6066402d8c8d065a0ffc19782ff024208aa0d0c0470812178c83b419984861b14139417f964a10241bc84811f320e92023c40902be02540d483b300a6011c05d8145033105de096821482bf10240ad840902be3eb402083790cd1057e02981a503ea10241d281030a9e1b8c2fe85eb02ee0e940818053034a07d4131840909ba021475b80e7095a12bc18e4053898e014a090c31105ed014e0a481a50812136426e8f5902be04840bf81a103da181c2e7808107c610cc1b980530e3e083c08180e7023a059425d41a184c62bea0bfc3cb0243057c2048149034a06840d886070b9e057401f8497173204841da81610975007600e817e85570074155433b803a13f2011c01d0045050e00e8142855b00741564337803a329a19ac01d06ad0ca600e8328866700741fe40ff803a03fa198c01d08450cbe00e848c865b0074242432b803a2f4a192c01d0eb50c1600e8304845300741144227803a089a0abc01d02ad0a6600e8298848700741214137803a04da0f4c01d03d10c8e00e87aa84170074105428f803a0a3a17ac01d05e9099600e826483ff00740ff4321803a21e218fc01d09e90b4e00e82d2800b0074002431d803a1db2178c01d05e10a6e00e829a8627007440f4309803a218217fc01d12d50b4600e8a808597007453f42c9803a23ca15fc01d12d90af600e8a2e8573007454442a9803a23d2153c01d14610a8e00e8a8e85430074548428d803a2a62143c01d11e109fe00e88f884f3007447d4275803a23da139c01d11f909b600e88e284bb00745274259803a1baa11bc01d063d08ae00e89fe844b00745024223803a281a10ac01d12e5084e00e8970842300744a74205803a25ba101c01d12b507ce00e893c83e300744ba41e5803a25da0f1c01d1155078600e832083b7007418e41d9803a2a7a0e5c01d1469070e00e8a96837f007454d41bd803a28ca0d8c1a10812098c0d881bd03c6007408e876c837b007420481a104c606c402b84d9023a19543b641b1895a0f9c1df8fea83430684204825d0bd613aa0d0c15f034a102430385d70c1a1b0c7ac834b02ba007426e81b1063e16ea0afc4d905a2068425384ad02bd068620483e907ce178c7f541258c6a06840928c44834b1e3c0d241ad832a0a442c181951cba0a2a073c01d00660c7c0d680e6834b10240d29076835b06c4196875083530cd41f441a58dba17742fb81a50e3e102412381a9035a) (ReplayFast.packedGroup 6 0x19ec7d3830902c6147c2e9837f03d212f41098117012207140064091800a1b0c5e283ed06520ebc7dd83c4801b022c03d821305e2001436180390b5213347d3830902c6147c0068263041a08cc0ed408b80f602cc365813503c901ee01c85a905ba056a038c26902ba0b52035c263054a05742b8807109d101761d885c3201a02447b44039800a053c0a340118912040a002c2f9000a1b0c01c82ad0c9a31c400286c300720ab4493847d063e040c2d48011051a1a4434980a08073004401c820b05f2017415c809100f5017600280110b520be4146805d0d8601ac18f86910d2607fc58f8103080e05ea03dc5a900f609a400882f9051a00e404b820b0b860adc0ff405d800a1b0c03d826900220be404f8039041606440c580a700ba026c15c8f05012204a4135405d80f6062c05380590b5209a400882f9051a001436185831d1e01ac18f86910d161a4c04b8251013e00e4105860300ba0fbc0ff80ab0116024476582b8815710dc05b81030dfa12844d9860f0571029e36180050b0616a403d826900220be41468e8f012e027c01c820b0bc217e402e8f6b03fe0c5415c405d8b0601744468574812f06fc1718adc80f70a4c01c820b000a1b0c03d82530b061c540ae82ef0ae6149a03dc01100f60be40df407b812e00e4105830d0526004400285a90d860d042c18fa100f6029c15c85c303c236aa03dc28d0a960574142828905c20974122807a814f1b0c00285a900220a34349806b063e160408180a1963e07fa04dc5cf0ba615d204bc011012e16a2035c42f0009004609a80f3002100e636180050072026c03580ab014e028416940a7891619ac053805c8157089c36786d5113d029e31b80a6814304ec035c09b00721b0c131806b014207ac30240a180d600e40db809f0d8600142ea857480d7027c04d80390d86001413180a1014e15d41318039014200e4361809b0baa07fc131860b07de027c28483070b4a0014053851901d60b1416985a9085e0c7c04384f118e2040c09b806b086e016c3488c63067e0a32053c50f0b6a0c1a050c1650b7207d204fc89306121b2444b40978d220be41464039813e1b0c01c80970b2e05342ba8004813f085c04bc09700731b0c00282630072114c0fa81610b063e84315830680731b0c002809f00723e8204fc263000a1b0c00580bf042e15d204dc583000900e600285830d860014315809f0b4a026c31c831f0c3a098c30583ef0142164c0ff8e83007210dc08140399d1e18ac04f8285029218dc131877b0eea00e40c389f5110e1ddc0ed40a1800a18dc2de409b800a18dc04b85970b79025e131806d000a05842c181490d8600147d08e8f0c560b1c2cb830680230c940f8400b8a0e144c28781f50a2a07d42c984ff0a0e07242ca87590b42025c005850f00220a0414540978a26141c27f80d504fa08040fa85950b2604740508759012e13c405385f50bde040401a87530136131c28983d703de033405583390f65029e05081f50b66047404d84c70286164c27f8507039216543ac85a100fe160c82540a18b6a07d204dc1f50b26165428384ff03921d64259400b813607d410085130b6a002c3a98011016207bc092409b83ea08042da85f100161cf401a8cbc801707d4125800b049901c60fa81b700db01c40368ebc80e3018c03f406d881e07d2031c49703ea01e422980d1098e124c26e81271e7e110401a800105da02bc13380fb00c62d5415a86330d86090c16e843c80c7043c1718b668093047416d403398b20754019403d874e040c1c9803303ba06e2019c8471c1900b60388305045100ae0748c52800736b41c68db480030004001802b032600cc0c28049005a102c6378dc7019e3722001c0630002000c11080bb0de6141c3248497007a1d9c0c14063800200ac03680330006026c000802b006601e413180a100c60d7426c84c708160444069810280db00040c6817680070284053802b0002000c10f81d300da35cc300800303a60004015821f00da35cc2fe803280db1b0c2d4806d01f203d4081406d8b5201b4060c40b020501b62ff806c814f03040628001188a17fc2fe8d1504f6029c2d480ad194903160158d1301823114000803302da0fbc1c6810308160b32060c02b1a26311406080331a2e0e3408190350146125c652873d007a04243a5840500fd030605885f11a29028601580010bf217cc0194049830a064c0318048805701040098497088202840154049805a1852015c0410e7a1924015821f014609aa015c001005617e42f987d2805713c4123800106fa0de41cb82630bee07f481f85a9199e37c40538c808003055c01580490002091a05cc3a9020501260248156815b01d400f84970131012601585f1005603240568103000317d420580008057030417680af03ea00ac0a28208805707d41308105020602b41768d3100f20c3c081805b19c20124680802b03ea000c21487130e323a2c38180cb1dda03141a18d8b017214cc30c80df1b3e15440b4816f03ee086c149879d1a3d04161768d310092000c680802b03ea01e41c28b99007a3384214871b0df2418207ccd67071635a2069caf317d20e345f740c98192007c24b874b041103262d48033015e32042fa800305da073c01f864918ad02961b082a8800316a40008c81004202941e58cce813707dc04d801f0816))) (q (q (ReplayFast.packedGroup 6 0x2fc836804b0c0e07ac12589f50132244c25782b0808300cc02b80c5008a01040ce40a180ae0314020c0bf009100ce02080850296015c0628e91006605d4071403380ae031474880bf0066052c0ba80a0818b14ec29a8606817b08c411e81f480bf3abc0514057817a015c022805f05f9030e13185df03e9030645a813304e902f603684cb16ee09a405e909f008a021405f84ff0a0a16e416a80410bae0ac42578119088d02fe020852080db010403640bd808201b4290853f16c901fe10c832a808b3a0c0228149002901162a180450a4201fc06080ed00fd02ee5da83008173124c19540b78376028a045cf13017100e601c80b680cb0504032406b84b6057400586f70c560f4c24784128087131436e806f0116010c7d3806b060d02de01e8024816b06cc051409384be028a02dc263008e007c04e826b0ab2016c10f8035806a024c8164037800605ac01b40ad8bae0f5a055c3ff08060b2a023c0c1008d028e05180ab0405028e09680a2815704e4051c0ab015a124c05140a78186016405340b388da1374002882906c218741ca855f0ec102c60118066815b137409f8332815722a4099826c814f122c795406780c2014c03340a392c204cc12e4069805a014c034406b800601aa04ac003012902862658442813f000c1c8409b80061bda04bc0030581022e20b806f80060a92036c38506d901a61d5810280cf0e8c0814061880e040a02fc39b0205015e1ce810280970e6408140498b0a040a01ec061020500e60338102806711ec081402d890e040a015c0030e1d00a600283588047161c081401d80061b82009c3f50c3d002613180ef0006093432881b709d2079c06d870d04dd001e00380d7000e133409384b10992137a003c0290076001c7a18f5d01c20a42003c03b17d62eec36e807e8007004c0018035092e110403e81468007001c266800308a6002435686a90cfe1a0433e850101ee006c2a08039000a0c1c302801f061500260048003000e01b2004c16b02c2000c0728009000e0004037803f0dba1b6422984cd003a1abc33f867d004600e42db83cb173200a40158103074e0dec2f48f7d02a100ae1c2838f006617a41ad840c803b001c00180e509ee00fc266869d0771002626686811c6a0a140244003800e000c03e80210bde17d40038c21048e00ac51d8100800700742fa869f02d600f40008007007e399411c802900120734001401d807a052426680430a06125c01f8e65079600a4220804b028e00040038f0d020600740bf802d046e02f40e68cac807b0524266803c8087142431681de807b16cc2f7857102350086002802080070e9c081803d0086000c632404387120e3c631403d874e00f4081402b874e040c00080430056015c1c58c6703ae312a02bc78b1b5d010e1d381030002010c02b838f096e000a02bc4750001010e1c4838d02a500f66da8c67071636ba01cc537024100ae69281d71b69001e003807900560ad4207800100d22e647328041007217f401e4039800e01e40158601056900ae00380790072399a003c02b0926136400384cd00be17cc02b8043006a18ec5cc8481016a389434f84ec808717cc003806900863c3412340438002010c1d3810318b207440dc40578be60a7426c84dd099a015c0c8803f01160ee40818e870d02098c073405f800e01a408a80970136064404581031d0e00ce019800080571334009805f00fd001e2fc800680531ee42a18e830c7a39e2003c2630c0217b42ff8eaf0d5200a40028f0d015a124c0bf810315fa00b411b8007187209c41c68cd080531334356867f0d5209ec0a48191030a00fc14282890a8205f42748dd9111a3a440008ed9020600ac01481d5013e3872014ccdf18ba00a46ac409f99320e34708409b9af238540ea8dea812f064c08a406980d2040c1ff840300fa0aac048c1331309022e0c983a717d63a0a034cf0d07de01fc2c280691cf61174758400b836e002a03ec49300fa04bc120813300fb022c03e8f391d8611e40818493003e024404b812d0591025e4dc87730ed604b412b82a88123040c0f1820508d60afa045c493067604bc815407d9e722dc479c81031f0a124c00f807d0122022c45c88b1116e0fc4459408b8266022a048c4710675022e081828706560aa416483f104fd01f679c81031f0a007c03dc12d0272085417f81f1057e0fc4102405d80fa04cc18d400d801a02bc0518cbe801b30f40548c6a800b00345548004801b0014361800d0d0207a42668e9903823abc08e872d0c3a14e42d285b3053e0dbc07f8b1f020615bc0b585b309be017420383b7088a062476c84310bf2172202ec56f06f635f41d18035088a08e201cc3271de10036048807b0116003415c80050d8600e419084cd1f4e0c240b1851f0a12070c0df86430a0207a419a805d051e098c417409180f6022c0068039061201d400284971fa207ea006c0050d8601ec19084cd1f4e022c18481630a3e06fc33d84d51c4603fc20885d306fe07a425e8213022e024403a8005007201ec19084cd0d86388c07f8411011606fc26a867b1f4e0c240b1851f0ba60dfc0f484bd0426045c048873d000a00e403d8321099a1b0c7d3808b0612058c71180ff082206fc26a867b0a3e174c1bf81e9097a084c08b80910796001401c807b064213343618e2301fe104404581bf09aa) (ReplayFast.packedGroup 6 0x34a005c01500510026099800780fa001c109803100120bd40de800d00fa00040df8aa9051a3d243f8871700160a8c2b5800f0c3a035c14880bb032a041a007c0d7082201f40df8aa9051a19dc16584c109160c2400087cd0d2e008c01685ad01160ae401e83b1011e0acc05f810a801b002c06b82e6801701f41848014801301f40038031085e01f40038031037e2aa414686770596130410982a30822037c08b80c500120894005800d0572023c3e480fd0e1604aa005c26301be01f41518aa9051a0c2416580ab06c2004c036800b0572427c00740138002120c488400b8822130400587790f9a187433687610c6203c42fd80ac8017175c10383af00e6324a004c07d000e084c01880df018a045c151864d01de06fc554828d0cee122c165800103ee02344f8805705720034055836100da38146688c0b07b5001e09a800900020c4c17f81f3004212e420087930f2a1e5c3b8856b0f42006c0f884cd1552079410a801304ee190c23782bf012a01fc30e86630abe002c1028b0101b211fc18b80070219002e00084211052002a00dc313002a006c01087950ad60bfc102801d042a212c002401d80421e5c3b2879313661dc417f8401001207cc00081e500262d3c15f8211001a3d3c05380b2801b122c030800c803700843ca82ff0802000400181f1181e1874770801b04c90026000813505fe002400181f1003e00843ca871712220072010c2ff08020c4c00089a7002a081200fc01b03ca191c00181f105fe100410a846f05f60c0c02e801905d6033a00dc00303e20bfc2008001085e08144d387950ed60f0c31f835f06c200b415f40198006098c03e800104b2008401f8235173202dc00d4009826a0bfc200800100322c0410289a70f2626cc00f800904223c7c0f24009826a0064580820500020bfc20089a70f2626cc00f8025004e0854189802b03e2079433d86430d7216fc06b800901e2044c0f7844b1e5500ae09a80191602081400082ff0802269c3c989b30f2a007c0128027042a15ac42580111e01009e00081e51e3e08443268112804b007c000813505fe100400c8b01040a269c3cb87650f2626cc18982eb004a2aa40f881e501aa012c35e85bf01ae03c47ca80590166009c0da8038804f098c4fa810a804b0bac00f8001026a0bfc2008019160208144d38793136608547b181e4803f000409a82ff080200645808205134e1e4c4d98263016a079400f82eb009e08447a481f100de13340158096803f04d41898089095a007c2eb8073005d007e0448675016a04d40f282ff04c6000415f83f30b7e007c124401985fe100425c8001003200cc15f85bf076210e41e881e50d721afc33a867b05d6022200fc24d00aa021404c401d8ed610040008c0f078618fc30e835f1dc2032415e82a706c2188401681ca8033175c019401780fa030409f813503c5003e14a9014801b03bc02984db004600b4034864d0f9600ec1a48b9c80170d7c0088066800b09a4024806480030004134800b0002001426386c3008e4174036800d001e01bc2298042801f001426380850d8641dc0238493003e0574007804501321f6436885f103ea024c11d80cd1b2a02bc639400f800a1b0c391905d098e011c249801f001e330c03d80b1014a0a1a007c0050d861c8c82e84c7008e007c002849300f602c40548287018e0aa2006c001010e001426380850d863c5c222872320ba011c249801f09b20574041809f001e1b0c00284c7008e124c005801f013a0824000815d013e021c8168051010a3c5c222872320ba03440068173032d003600284c709b2036c0918b528017000400286c3001a002c037801d00be114c33f804300e1002e002801f001a000404384c7010a1b0c78b84450e464174023849309b20574041800b001f01742598517001e15ec2b880a0801700040ae800b001a021c00284c7010a1b0c78b84450e46417483b804709261364068800f16a617c409180db03e9002e0068001000a1b0c83b800b0bbe17940ae8683012602f406180cd008208fc3498da90152334a005c00102ba0004006800b000a007c26380850106021c3618f170e46417483b80470926145c007857b0ae217c421681f5016a005c7de8441004e009200bc4450926007c26c8045205a063c0d68019049e1684025861b02f1003e0d1819b00a240b2006c2690003001426386c31e2e111483b80470926007c26c8035000200342ff85f904c6005c007803f0222016a00bc005092600d400080030d861c8c82e84c7173201dc03c812700b60a24026807b068209fa006c6c3000a131c02387231e2e000c07080b9088a124c34882e100ba049c06e8b99002e01d4816800d006e0a2403140b981720012070c003000a1b0c39180b1800a124c0fc86d3008100c6109800500620b2a016c02d016100c601881c2814704b41094071857601c204ac0950145037e09880a281b70aec0e340d585760cda069c76f0145034615d85da819f16bc05140cd85760a6a015c02b0145032e77980a281931f1c05140c585760bc204bc097014502fe08f80a28113022405140a1887e028a03fc6810145017608e80a280af0aec11b404f8632028a025c2bb03b501160278efb2059010602e849300fd00ce12d80330082092402b80a103d6181a020c04100ae03147cb40418066015c06280850082)) (q (ReplayFast.packedGroup 3 0x2e217834701ae001c0058133000e0b7c03e8985133e16b41c384568017210406b800700fa04cc005825500d62512005c00700fa267c17982df0016015c1348d948017001c17982df04c63654649804a800b000c003807d0122001c099807d1056002c03e899b0d12001c000841d08d21884006800511be03244ab86650fa226cc2be899e801b01f44cd862108d2001c00084910fd21f943bf87a10f9a19940088f0112ad001603e899b000e267c0ac800700fa28a451580190019000e03e8009133e26144ce8aa91336032c264807d155200a40038b5b0fe215ac00180d70136155c002400f802e04fc003400d81ae) (ReplayFast.packedGroup 1 0x1807d000a028c000400582760002001c139000301f40008017000e003c00180051082002c06f8009130a267c4ab86770afa1fc438b8cb70101))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26193 : (runProg 6 (evenMask 217) (s26193,get4 s26193 0) p26193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h79 h84 h90 h92 h94 h102 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1153,Z5544,Z1153,Z1153⟩,⟨(R u8 Z2064 8),(R Z6596 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2886 120),(R Z7795 u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1306,(R Z5765 u102 102),Z1306,Z1306⟩,⟨(R u107 Z2273 107),(R Z6855 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u16 Z582 16),Z5024,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1584,Z6016,Z1584,Z1584⟩,⟨(R u113 Z2508 113),(R Z7425 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3415⟩,⟨⟨Z981,(R (R Z5284 u79 79) u127 127),Z981,Z981⟩,⟨(R u107 Z1828 107),Z6388,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2671 120),Z7625,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4216 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1175,(R Z5585 u127 127),Z1175,Z1175⟩,⟨Z2176,Z6660,Z2176,Z2176⟩,Z2958⟩,⟨⟨(R Z352 u79 79),(R Z4732 u127 127),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1385,(R Z5788 u127 127),Z1385,Z1385⟩,⟨(R u109 Z2319 109),(R Z7044 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3189⟩,⟨⟨(R u109 Z664 109),(R Z5208 u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1623 u79 79) u127 127),Z6140,(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨(R u49 Z2525 49),Z7468,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z5310 u79 79),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1882,Z6428,Z1882,Z1882⟩,⟨(R u113 Z2726 113),(R Z7658 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4368 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1191,Z5699,Z1191,Z1191⟩,⟨(R u43 Z2223 43),Z6780,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2993⟩,⟨⟨Z455,Z4957,Z455,Z455⟩,⟨Z1469,(R (R Z5837 u102 102) u127 127),Z1469,Z1469⟩,⟨(R u45 Z2337 45),(R (R Z7128 u92 92) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5228 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1641 16),Z6212,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2557 113),(R Z7538 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩,⟨⟨Z1090,Z5471,Z1090,Z1090⟩,⟨(R Z1965 u6 6),Z6464,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2804,(R Z7704 u94 94),Z2804,Z2804⟩,Z3830⟩⟩,⟨⟨⟨Z176,Z4570,Z176,Z176⟩,⟨(R u84 Z1232 84),(R Z5729 u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u107 Z2241 107),Z6821,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3072⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5001 u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1528,Z5903,Z1528,Z1528⟩,⟨Z2456,(R Z7229 u94 94),Z2456,Z2456⟩,Z3306⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5263 u79 79),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1742,Z6328,Z1742,Z1742⟩,⟨Z2642,(R Z7595 u92 92),Z2642,Z2642⟩,Z3652⟩,⟨⟨(R Z1120 u6 6),Z5500,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z2038,(R Z6540 u92 92),Z2038,Z2038⟩,⟨(R u120 Z2870 120),(R Z7776 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4102,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1157,Z5549,Z1157,Z1157⟩,⟨(R u120 Z2083 120),(R Z6600 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2890 120),Z7802,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z4674,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u90 Z1353 90),Z5769,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2277 107),Z6863,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3158⟩,⟨⟨(R Z613 u80 80),(R Z5033 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1588,Z6102,Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z7430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3437⟩,⟨⟨(R u84 Z1019 84),(R (R Z5290 u79 79) u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1849,Z6402,Z1849,Z1849⟩,⟨Z2681,Z7632,Z2681,Z2681⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4232 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1179,Z5660,Z1179,Z1179⟩,⟨Z2201,Z6684,Z2201,Z2201⟩,Z2973⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4926 u79 79),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1409 u92 92),Z5802,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),(R Z7086 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u16 Z732 16),(R Z5213 u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1627,Z6154,Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z7479,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩,⟨⟨Z1063,Z5421,Z1063,Z1063⟩,⟨Z1887,Z6436,Z1887,Z1887⟩,⟨Z2744,Z7663,Z2744,Z2744⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4414,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,Z5708,Z1196,Z1196⟩,⟨(R u107 Z2228 107),Z6787,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4963,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1490,(R Z5846 u127 127),Z1490,Z1490⟩,⟨(R u109 Z2361 109),(R Z7141 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3268⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5233 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1645 16),Z6230,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2577 49),(R Z7569 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3575⟩,⟨⟨Z1095,Z5478,Z1095,Z1095⟩,⟨Z1996,Z6476,Z1996,Z1996⟩,⟨(R Z2810 u56 56),(R (R Z7736 u92 92) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3842⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4584,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5745,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u43 Z2245 43),Z6825,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3099⟩,⟨⟨Z533,Z5007,Z533,Z533⟩,⟨(R (R Z1545 u14 14) u26 26),Z5972,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R Z2484 u80 80),(R Z7264 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z957 u20 20),(R Z5268 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1772,Z6344,Z1772,Z1772⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7599 u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3671⟩,⟨⟨Z1128,(R Z5507 u127 127),Z1128,Z1128⟩,⟨Z2046,(R Z6574 u94 94),Z2046,Z2046⟩,⟨(R u120 Z2874 120),(R Z7781 u94 94),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4196 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,Z5569,Z1161,Z1161⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6616,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z7829,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z310 8),Z4700,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5776,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u45 Z2306 45),Z6871,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3171⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5042,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1592,Z6118,Z1592,Z1592⟩,⟨(R u113 Z2516 113),(R Z7453 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩,⟨⟨(R u84 Z1027 84),(R Z5296 u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1859,(R Z6412 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z7648 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4246 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,Z5666,Z1183,Z1183⟩,⟨Z2205,Z6700,Z2205,Z2205⟩,Z2983⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4930 u79 79),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1423,Z5814,Z1423,Z1423⟩,⟨(R u109 Z2327 109),Z7102,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u16 Z784 16),(R Z5217 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1631 16),Z6166,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2549 113),(R Z7503 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3522⟩,⟨⟨Z1068,Z5451,Z1068,Z1068⟩,⟨(R u45 Z1892 45),Z6444,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2757 u56 56),Z7669,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5714,Z1201,Z1201⟩,⟨(R u107 Z2233 107),Z6800,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4971 u102 102),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1507,(R Z5856 u127 127),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7145,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3276⟩,⟨⟨Z883,(R (R Z5250 u79 79) u102 102),Z883,Z883⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z6302,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2588 49),Z7574,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3596⟩,⟨⟨Z1100,(R Z5485 u102 102),Z1100,Z1100⟩,⟨Z2017,Z6488,Z2017,Z2017⟩,⟨(R u120 Z2817 120),(R (R Z7740 u92 92) u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4620 u127 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1275 u26 26),(R Z5753 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2249 43),(R Z6842 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u107 Z554 107),(R Z5013 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1575,Z5984,Z1575,Z1575⟩,⟨(R u49 Z2491 49),(R Z7414 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3322⟩,⟨⟨Z962,(R Z5272 u79 79),Z962,Z962⟩,⟨Z1781,Z6356,Z1781,Z1781⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7603 u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,Z3680⟩,⟨⟨(R u70 Z1137 70),(R Z5531 u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2050,(R Z6584 u94 94),Z2050,Z2050⟩,⟨(R u120 Z2878 120),(R Z7786 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4208 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,Z5578,Z1165,Z1165⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6640,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z7842,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4708 u127 127),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1365,Z5781,Z1365,Z1365⟩,⟨(R u109 Z2314 109),Z6880,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3181⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5050 u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1609,Z6128,Z1609,Z1609⟩,⟨(R u113 Z2521 113),(R Z7457 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (R Z5302 u79 79) u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1867,Z6420,Z1867,Z1867⟩,⟨(R u113 Z2718 113),(R Z7654 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,(R Z5671 u127 127),Z1187,Z1187⟩,⟨(R u43 Z2213 43),Z6740,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2988 90)⟩,⟨⟨Z406,(R Z4935 u79 79),Z406,Z406⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5829 u102 102),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u45 Z2331 45),(R Z7109 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3232⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5223 u79 79),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1637 16),Z6184,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2553 113),(R Z7533 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩,⟨⟨Z1076,(R Z5465 u102 102),Z1076,Z1076⟩,⟨Z1949,(R Z6454 u92 92),Z1949,Z1949⟩,⟨(R u120 Z2773 120),Z7678,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3818⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨(R (R Z1223 u20 20) u56 56),Z5720,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u107 Z2237 107),Z6812,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3063⟩,⟨⟨(R u78 Z498 78),Z4992,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),Z5866,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7161,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u120 Z3301 120)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z5257 u79 79) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6314 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z7587,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩,⟨⟨Z1108,Z5491,Z1108,Z1108⟩,⟨Z2022,Z6518,Z2022,Z2022⟩,⟨(R Z2839 u127 127),(R Z7765 u92 92),(R Z2839 u127 127),(R Z2839 u127 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4632 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1281 90),Z5759,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2269 107),(R Z6851 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z571 16),Z5018,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1580,Z6006,Z1580,Z1580⟩,⟨(R u49 Z2499 49),Z7419,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3357⟩,⟨⟨(R u84 Z970 84),(R (R Z5277 u79 79) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u107 Z1815 107),Z6372,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2665 120),Z7618,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3707⟩,⟨⟨Z1149,Z5539,Z1149,Z1149⟩,⟨(R u8 Z2056 8),(R Z6588 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2882 120),(R Z7790 u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R Z4053 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,Z5545,Z1154,Z1154⟩,⟨(R u8 Z2067 8),(R Z6597 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2887 120),(R Z7796 u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4664,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1341 90),(R Z5766 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2274 107),Z6856,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u16 Z584 16),Z5026,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1585,Z6020,Z1585,Z1585⟩,⟨(R u113 Z2509 113),Z7426,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3417⟩,⟨⟨Z988,(R (R Z5286 u79 79) u102 102),Z988,Z988⟩,⟨(R u107 Z1830 107),Z6392,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 (R u84 Z2672 84) 120),Z7626,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4220 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,(R Z5586 u127 127),Z1176,Z1176⟩,⟨Z2177,Z6674,Z2177,Z2177⟩,(R Z2968 u26 26)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4922 u79 79),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1397,(R Z5791 u102 102),Z1397,Z1397⟩,⟨(R u109 Z2320 109),Z7069,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3195⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5210 u79 79),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1624 u79 79) u127 127),Z6144,(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨(R u49 Z2526 49),Z7469,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R (R Z5311 u79 79) u127 127),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1884,Z6430,Z1884,Z1884⟩,⟨Z2731,(R Z7659 u94 94),Z2731,Z2731⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4382,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,Z5700,Z1192,Z1192⟩,⟨(R u43 Z2225 43),Z6781,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z459,(R Z4958 u102 102),Z459,Z459⟩,⟨Z1470,Z5838,Z1470,Z1470⟩,⟨(R u109 Z2356 109),(R Z7138 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3264⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5229 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1642 16),Z6216,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2558 113),Z7551,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩,⟨⟨Z1091,(R Z5472 u127 127),Z1091,Z1091⟩,⟨(R Z1966 u6 6),Z6466,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2807,Z7708,Z2807,Z2807⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4572,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5735,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,Z3073⟩,⟨⟨(R u90 Z505 90),Z5002,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1534,Z5906,Z1534,Z1534⟩,⟨Z2475,Z7234,Z2475,Z2475⟩,(R u120 Z3307 120)⟩,⟨⟨(R u90 Z926 90),(R Z5265 u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1754,Z6332,Z1754,Z1754⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7596 u92 92),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3653⟩,⟨⟨Z1122,Z5501,Z1122,Z1122⟩,⟨Z2041,(R Z6554 u92 92),Z2041,Z2041⟩,⟨(R u120 Z2871 120),(R Z7777 u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1158,(R Z5550 u127 127),Z1158,Z1158⟩,⟨(R u120 Z2092 120),Z6602,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2891 120),Z7803,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z300,Z4676,Z300,Z300⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5772,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2278 107),Z6868,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3162⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5034 u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1589,Z6110,Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z7433,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z5291 u79 79) u102 102) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1850,Z6404,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7634 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4234 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,Z5661,Z1180,Z1180⟩,⟨Z2202,Z6694,Z2202,Z2202⟩,(R u90 Z2976 90)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4927 u79 79),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1410 u92 92),Z5808,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7098 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z750,(R (R Z5214 u79 79) u102 102),Z750,Z750⟩,⟨(R u16 Z1628 16),Z6156,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2530 49),Z7484,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩,⟨⟨Z1064,Z5426,Z1064,Z1064⟩,⟨Z1888,Z6438,Z1888,Z1888⟩,⟨Z2751,Z7664,Z2751,Z2751⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4416,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,Z5710,Z1197,Z1197⟩,⟨(R u107 Z2229 107),Z6788,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4964,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1503,Z5850,Z1503,Z1503⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7142 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3270⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5234 u79 79) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1660,Z6296,Z1660,Z1660⟩,⟨(R u49 Z2578 49),Z7570,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3581⟩,⟨⟨Z1096,Z5479,Z1096,Z1096⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨(R Z2811 u56 56),(R (R Z7737 u92 92) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3843⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4586 u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 Z1242 120),(R Z5746 u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u43 Z2246 43),Z6827,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u107 Z542 107),Z5009,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,Z5976,Z1572,Z1572⟩,⟨(R Z2485 u80 80),(R Z7402 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R Z3313 u127 127)⟩,⟨⟨(R Z958 u20 20),(R (R Z5269 u79 79) u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1778 u102 102),Z6348,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7600 u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3672⟩,⟨⟨(R u70 Z1131 70),(R Z5508 u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2047,(R Z6576 u94 94),Z2047,Z2047⟩,⟨(R u120 Z2875 120),(R Z7782 u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4200 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1162,Z5570,Z1162,Z1162⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6620,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2908 49),Z7832,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z342,Z4702,Z342,Z342⟩,⟨Z1360,Z5777,Z1360,Z1360⟩,⟨(R u45 Z2309 45),Z6872,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3173⟩,⟨⟨Z618,Z5044,Z618,Z618⟩,⟨Z1599,Z6120,Z1599,Z1599⟩,⟨(R u113 Z2517 113),(R Z7454 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩,⟨⟨(R u84 Z1028 84),(R (R Z5297 u79 79) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1862,(R Z6414 u94 94),Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R Z7651 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z5667,Z1184,Z1184⟩,⟨Z2206,Z6710,Z2206,Z2206⟩,(R u90 Z2985 90)⟩,⟨⟨(R u8 Z372 8),(R Z4931 u79 79),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1432,(R Z5816 u127 127),Z1432,Z1432⟩,⟨(R u109 Z2328 109),Z7103,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3220⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5219 u79 79),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1633 16),Z6168,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2550 113),(R (R Z7522 u92 92) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3525⟩,⟨⟨Z1070,Z5454,Z1070,Z1070⟩,⟨(R u109 Z1930 109),Z6446,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2762 120),Z7672,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4516,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),Z5715,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2234 107),Z6805,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3052⟩,⟨⟨(R u78 Z492 78),Z4972,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1513 u94 94),Z5860,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7148,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3277⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5251 u79 79),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6304,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),Z7576,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3601⟩,⟨⟨Z1102,(R Z5486 u102 102),Z1102,Z1102⟩,⟨Z2018,Z6492,Z2018,Z2018⟩,⟨(R u120 Z2819 120),(R Z7753 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4624 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1276 u26 26),Z5755,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2250 43),(R Z6848 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u107 Z558 107),Z5014,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,(R Z5994 u94 94),Z1576,Z1576⟩,⟨(R u49 Z2492 49),Z7415,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3324⟩,⟨⟨(R u84 Z967 84),(R Z5274 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1782 u102 102),Z6360,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2662,(R Z7604 u94 94),Z2662,Z2662⟩,Z3682⟩,⟨⟨(R u70 Z1140 70),Z5532,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2051,(R Z6585 u94 94),Z2051,Z2051⟩,⟨(R u120 Z2879 120),(R Z7787 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4211 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1166,Z5579,Z1166,Z1166⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6648,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7844,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z349 u72 72),Z4724,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1366,(R Z5782 u127 127),Z1366,Z1366⟩,⟨(R u109 Z2315 109),Z6883,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3182⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5054,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1620 u127 127),(R Z6132 u92 92),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨Z2522,(R Z7458 u94 94),Z2522,Z2522⟩,Z3495⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z5304 u79 79),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1875,Z6422,Z1875,Z1875⟩,⟨(R u113 Z2719 113),(R Z7655 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4358,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1188,(R Z5692 u127 127),Z1188,Z1188⟩,⟨(R u43 Z2214 43),Z6742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u1 Z408 1),(R (R Z4936 u79 79) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1466,(R Z5830 u102 102),Z1466,Z1466⟩,⟨(R u45 Z2332 45),Z7111,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3234⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z5224 u79 79),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1638,Z6188,Z1638,Z1638⟩,⟨(R u113 Z2554 113),(R Z7534 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩,⟨⟨Z1082,Z5466,Z1082,Z1082⟩,⟨Z1955,(R Z6456 u92 92),Z1955,Z1955⟩,⟨(R u120 Z2775 120),Z7683,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4560 u102 102),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1228 84),Z5722,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u107 Z2238 107),Z6814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3065⟩,⟨⟨(R u90 Z499 90),Z4993,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1517 u94 94),(R Z5867 u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7163,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3302⟩,⟨⟨(R Z908 u26 26),(R Z5258 u79 79),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6316 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7588 u92 92) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨Z1110,(R Z5493 u127 127),Z1110,Z1110⟩,⟨Z2029,Z6524,Z2029,Z2029⟩,⟨(R u120 Z2867 120),(R Z7769 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4644 u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1283 90),(R Z5760 u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2270 107),(R Z6852 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z576 16),Z5019,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1581,Z6008,Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z7421,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨(R u84 Z971 84),(R Z5280 u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u107 Z1818 107),Z6376,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7619,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩,Z3708⟩,⟨⟨Z1150,(R Z5541 u127 127),Z1150,Z1150⟩,⟨(R u8 Z2058 8),(R Z6590 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2883 120),(R Z7791 u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R Z4054 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,Z5546,Z1155,Z1155⟩,⟨Z2080,(R Z6598 u94 94),Z2080,Z2080⟩,⟨(R u120 Z2888 120),Z7797,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4668,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1342 90),(R (R Z5767 u102 102) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2275 107),Z6857,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z589,(R Z5030 u102 102),Z589,Z589⟩,⟨Z1586,Z6024,Z1586,Z1586⟩,⟨(R u113 Z2510 113),Z7428,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3427⟩,⟨⟨(R u84 Z1016 84),(R (R Z5287 u79 79) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1837,Z6396,Z1837,Z1837⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7628,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4224 u79 79) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,Z5653,Z1177,Z1177⟩,⟨Z2178,Z6676,Z2178,Z2178⟩,(R Z2971 u26 26)⟩,⟨⟨(R u8 Z359 8),(R Z4923 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1407 u92 92),Z5797,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),(R Z7073 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3201⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5211 u79 79),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1625,Z6148,Z1625,Z1625⟩,⟨(R u49 Z2527 49),Z7474,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3503⟩,⟨⟨Z1042,(R (R Z5312 u79 79) u127 127),Z1042,Z1042⟩,⟨Z1885,Z6432,Z1885,Z1885⟩,⟨Z2734,Z7660,Z2734,Z2734⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4402,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5701 u127 127),Z1193,Z1193⟩,⟨(R u107 Z2226 107),(R Z6784 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4959,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1471,Z5844,Z1471,Z1471⟩,⟨(R u109 Z2358 109),(R Z7139 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3265⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5230 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1643,Z6218,Z1643,Z1643⟩,⟨Z2575,Z7560,Z2575,Z2575⟩,Z3557⟩,⟨⟨Z1093,(R Z5473 u102 102),Z1093,Z1093⟩,⟨(R Z1967 u6 6),Z6468,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2808 u56 56),(R (R Z7733 u92 92) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4580,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u120 Z1236 120),Z5738,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u43 Z2243 43),Z6823,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3075⟩,⟨⟨(R u43 Z522 43),Z5003,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5960,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2482,(R Z7261 u94 94),Z2482,Z2482⟩,(R u120 Z3308 120)⟩,⟨⟨(R u90 Z927 90),(R Z5266 u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1755,Z6336,Z1755,Z1755⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7597 u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3654⟩,⟨⟨(R u70 Z1124 70),(R Z5502 u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2043,(R Z6568 u92 92),Z2043,Z2043⟩,⟨(R u120 Z2872 120),(R Z7778 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1159,(R Z5561 u102 102),Z1159,Z1159⟩,⟨(R (R Z2097 u72 72) u102 102),Z6604,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u120 Z2892 120),Z7819,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4692 u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5773 u127 127),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3163⟩,⟨⟨(R Z615 u92 92),(R (R Z5035 u102 102) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1590,Z6112,Z1590,Z1590⟩,⟨(R u113 Z2514 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463⟩,⟨⟨(R u84 Z1022 84),(R Z5293 u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1853,Z6406,Z1853,Z1853⟩,⟨(R u49 Z2688 49),(R (R Z7643 u92 92) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4236 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R Z5662 u127 127),Z1181,Z1181⟩,⟨Z2203,Z6696,Z2203,Z2203⟩,(R u90 Z2979 90)⟩,⟨⟨(R u8 Z363 8),(R Z4928 u79 79),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1411 u92 92),Z5809,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z7099,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5215 u79 79),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1629,Z6158,Z1629,Z1629⟩,⟨(R u49 Z2531 49),Z7485,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩,⟨⟨Z1065,Z5444,Z1065,Z1065⟩,⟨Z1889,Z6440,Z1889,Z1889⟩,⟨Z2754,Z7667,Z2754,Z2754⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4418 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1198,Z5711,Z1198,Z1198⟩,⟨(R u107 Z2230 107),Z6789,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z486 78),(R Z4965 u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1505,Z5854,Z1505,Z1505⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7143 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3271⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5247 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z6298,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2579 49),Z7572,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3585⟩,⟨⟨Z1097,(R Z5480 u127 127),Z1097,Z1097⟩,⟨Z2012,Z6480,Z2012,Z2012⟩,⟨(R Z2812 u56 56),(R (R Z7738 u92 92) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3847⟩⟩,⟨⟨⟨Z194,(R Z4588 u127 127),Z194,Z194⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5750,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u43 Z2247 43),Z6833,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u107 Z547 107),Z5010,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,Z5978,Z1573,Z1573⟩,⟨(R Z2486 u80 80),Z7411,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3318⟩,⟨⟨(R Z959 u20 20),(R Z5270 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1779 u102 102),Z6350,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2659 120),(R Z7601 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3675⟩,⟨⟨(R u70 Z1133 70),Z5521,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2048,(R Z6580 u94 94),Z2048,Z2048⟩,⟨(R u120 Z2876 120),(R Z7783 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4206 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,(R Z5571 u127 127),Z1163,Z1163⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6628,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2916,Z7833,Z2916,Z2916⟩⟩,⟨⟨Z345,Z4704,Z345,Z345⟩,⟨Z1361,(R Z5778 u127 127),Z1361,Z1361⟩,⟨(R u45 Z2312 45),Z6873,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3176⟩,⟨⟨(R u45 Z631 45),Z5048,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1600,Z6122,Z1600,Z1600⟩,⟨(R u113 Z2518 113),(R Z7455 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩,⟨⟨(R u84 Z1031 84),(R Z5298 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,(R Z6416 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z7652 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4252 u79 79) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1185,Z5669,Z1185,Z1185⟩,⟨(R u43 Z2210 43),Z6712,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2986⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4932 u79 79),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5818 u102 102),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2329,Z7105,Z2329,Z2329⟩,Z3226⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5220 u79 79),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1634,Z6180,Z1634,Z1634⟩,⟨(R u113 Z2551 113),(R Z7531 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨Z1071,Z5459,Z1071,Z1071⟩,⟨(R u109 Z1931 109),Z6448,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2764 120),Z7673,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4534,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),(R Z5716 u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2235 107),Z6806,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3054⟩,⟨⟨(R u78 Z496 78),Z4974,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1514 u94 94),(R Z5861 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7152,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3280⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5252 u79 79),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z6308,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2605 113),Z7577,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3602⟩,⟨⟨Z1104,(R (R Z5487 u102 102) u127 127),Z1104,Z1104⟩,⟨Z2020,(R Z6498 u94 94),Z2020,Z2020⟩,⟨(R u120 Z2820 120),(R Z7759 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4626 u102 102),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1278 u26 26),Z5756,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2251 43),(R Z6849 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3105⟩,⟨⟨Z565,Z5015,Z565,Z565⟩,⟨Z1578,(R Z5996 u94 94),Z1578,Z1578⟩,⟨(R u49 Z2495 49),Z7417,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩,⟨⟨(R u84 Z968 84),(R Z5275 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1784,(R Z6366 u94 94),Z1784,Z1784⟩,⟨(R u84 Z2663 84),Z7608,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3683⟩,⟨⟨(R Z1143 u94 94),Z5535,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u8 Z2053 8),(R Z6586 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2880 120),(R Z7788 u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4212 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z5580 u127 127),Z1167,Z1167⟩,⟨Z2155,Z6650,Z2155,Z2155⟩,⟨Z2946,Z7845,Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R Z4728 u127 127),(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,⟨Z1371,Z5786,Z1371,Z1371⟩,⟨(R u109 Z2316 109),Z7040,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3185⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5055 u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z6134 u94 94),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2523 49),(R Z7460 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩,⟨⟨(R u84 Z1038 84),(R Z5305 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1876,Z6424,Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R Z7656 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4360,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1189,Z5693,Z1189,Z1189⟩,⟨(R u43 Z2216 43),Z6746,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u1 Z414 1),Z4952,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R (R Z5831 u102 102) u127 127),Z1467,Z1467⟩,⟨(R u45 Z2334 45),Z7113,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3235⟩,⟨⟨(R u16 Z796 16),(R Z5225 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1639 16),(R Z6198 u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2555 113),(R Z7535 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩,⟨⟨Z1083,Z5467,Z1083,Z1083⟩,⟨Z1960,(R Z6458 u94 94),Z1960,Z1960⟩,⟨(R Z2785 u102 102),Z7684,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4564,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1229,(R Z5725 u102 102),Z1229,Z1229⟩,⟨(R u107 Z2239 107),Z6817,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3067⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4994 u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1521,(R Z5868 u127 127),Z1521,Z1521⟩,⟨Z2435,Z7190,Z2435,Z2435⟩,(R u120 Z3304 120)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R Z5260 u79 79) u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6320,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R Z7592 u92 92),Z2626,Z2626⟩,Z3639⟩,⟨⟨Z1113,Z5494,Z1113,Z1113⟩,⟨Z2032,(R (R Z6534 u92 92) u94 94),Z2032,Z2032⟩,⟨(R u120 Z2868 120),(R Z7772 u94 94),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4648 u102 102) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1286 90),(R Z5761 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2271 107),(R Z6853 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u16 Z577 16),(R Z5020 u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1582,Z6012,Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z7422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨Z979,(R Z5282 u79 79),Z979,Z979⟩,⟨(R u107 Z1819 107),Z6380,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2669 84),Z7622,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3712⟩,⟨⟨Z1151,Z5542,Z1151,Z1151⟩,⟨Z2060,(R Z6592 u94 94),Z2060,Z2060⟩,⟨(R u120 Z2884 120),(R Z7792 u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩,(R Z4055 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4096,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1156,Z5548,Z1156,Z1156⟩,⟨(R u120 Z2081 120),(R Z6599 u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2889 120),Z7798,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4672 u127 127),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1343 90),Z5768,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2276 107),Z6858,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3153 u127 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5031 u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1587,Z6028,Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z7429,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩,⟨⟨(R u84 Z1018 84),(R (R Z5289 u79 79) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1840,Z6400,Z1840,Z1840⟩,⟨(R u84 Z2674 84),Z7629,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3733⟩⟩,⟨⟨⟨Z35,(R Z4228 u79 79),Z35,Z35⟩,⟨Z1178,Z5658,Z1178,Z1178⟩,⟨Z2195,Z6680,Z2195,Z2195⟩,(R Z2972 u26 26)⟩,⟨⟨(R u8 Z360 8),(R Z4925 u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1408 u92 92),(R Z5801 u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z7078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3205⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z5212 u79 79),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1626,Z6152,Z1626,Z1626⟩,⟨(R u49 Z2528 49),Z7475,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩,⟨⟨Z1044,Z5419,Z1044,Z1044⟩,⟨Z1886,Z6434,Z1886,Z1886⟩,⟨Z2742,Z7662,Z2742,Z2742⟩,Z3793⟩⟩,⟨⟨⟨Z88,Z4404,Z88,Z88⟩,⟨Z1194,(R Z5707 u127 127),Z1194,Z1194⟩,⟨(R u107 Z2227 107),Z6786,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z483 u26 26),Z4961,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1477,Z5845,Z1477,Z1477⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7140 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3267⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5232 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1644 16),Z6220,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2576 49),(R Z7568 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3559⟩,⟨⟨Z1094,Z5476,Z1094,Z1094⟩,⟨(R Z1969 u6 6),Z6472,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2809 u56 56),(R (R Z7734 u92 92) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3840⟩⟩,⟨⟨⟨Z182,Z4582,Z182,Z182⟩,⟨(R u84 Z1238 84),Z5744,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2244 43),Z6824,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3077⟩,⟨⟨(R u43 Z531 43),(R Z5004 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1541 u26 26),Z5964,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R Z2483 u80 80),(R Z7262 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3309⟩,⟨⟨Z936,(R (R Z5267 u79 79) u127 127),Z936,Z936⟩,⟨Z1771,Z6340,Z1771,Z1771⟩,⟨(R Z2652 u20 20),(R Z7598 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3656⟩,⟨⟨(R u70 Z1127 70),Z5506,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2044,(R Z6572 u94 94),Z2044,Z2044⟩,⟨(R u120 Z2873 120),(R Z7779 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4120 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,Z5567,Z1160,Z1160⟩,⟨Z2102,Z6612,Z2102,Z2102⟩,⟨Z2893,Z7822,Z2893,Z2893⟩⟩,⟨⟨(R u8 Z309 8),Z4698,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5774,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u45 Z2300 45),Z6870,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3169⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5037,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1591,Z6116,Z1591,Z1591⟩,⟨(R u113 Z2515 113),(R Z7449 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩,⟨⟨(R u84 Z1025 84),(R Z5295 u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,(R Z6410 u92 92),Z1856,Z1856⟩,⟨(R u49 Z2694 49),(R Z7644 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4244 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,Z5665,Z1182,Z1182⟩,⟨Z2204,Z6698,Z2204,Z2204⟩,(R u90 Z2982 90)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4929 u79 79) u102 102),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1420,(R Z5810 u127 127),Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z7100,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u16 Z783 16),(R Z5216 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1630,Z6160,Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R Z7492 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩,⟨⟨Z1067,Z5449,Z1067,Z1067⟩,⟨Z1890,Z6442,Z1890,Z1890⟩,⟨(R Z2756 u56 56),Z7668,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4476,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,Z5712,Z1199,Z1199⟩,⟨(R u107 Z2232 107),(R Z6797 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z488 90),Z4969,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1506,Z5855,Z1506,Z1506⟩,⟨Z2382,(R Z7144 u94 94),Z2382,Z2382⟩,Z3274⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5248 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1673 u92 92) u94 94),Z6300,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2587 49),Z7573,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3591⟩,⟨⟨Z1099,(R Z5483 u102 102),Z1099,Z1099⟩,⟨Z2015,Z6484,Z2015,Z2015⟩,⟨(R u120 Z2816 120),(R (R Z7739 u92 92) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4604,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z5751 u127 127),Z1254,Z1254⟩,⟨(R u43 Z2248 43),(R (R Z6839 u92 92) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u107 Z548 107),Z5012,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1574,Z5980,Z1574,Z1574⟩,⟨(R u49 Z2490 49),(R Z7413 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3320⟩,⟨⟨(R Z960 u20 20),(R Z5271 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1780 u102 102),Z6352,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2660 120),(R Z7602 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3677⟩,⟨⟨Z1134,Z5522,Z1134,Z1134⟩,⟨Z2049,(R Z6582 u94 94),Z2049,Z2049⟩,⟨(R u120 Z2877 120),(R Z7784 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4207 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,Z5572,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6638,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z7839,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4706 u127 127),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1362,Z5780,Z1362,Z1362⟩,⟨(R u109 Z2313 109),Z6879,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3179⟩,⟨⟨(R u45 Z634 45),Z5049,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1603,Z6124,Z1603,Z1603⟩,⟨(R u113 Z2519 113),(R Z7456 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩,⟨⟨(R u84 Z1034 84),(R Z5300 u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1864,Z6418,Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z7653 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z5670,Z1186,Z1186⟩,⟨(R u43 Z2212 43),(R Z6739 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4934 u79 79),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5823 u102 102),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2330 45),(R Z7108 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3229⟩,⟨⟨(R u16 Z787 16),(R (R Z5221 u79 79) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1636,Z6182,Z1636,Z1636⟩,⟨(R u113 Z2552 113),(R Z7532 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩,⟨⟨Z1072,(R Z5463 u127 127),Z1072,Z1072⟩,⟨(R Z1939 u102 102),Z6452,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2771 120),Z7674,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3817⟩⟩,⟨⟨⟨Z139,Z4536,Z139,Z139⟩,⟨(R u8 Z1215 8),(R Z5717 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2236 107),(R Z6809 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3061⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4976,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1515 u94 94),(R Z5862 u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7156,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3283⟩,⟨⟨(R Z906 u20 20),(R Z5253 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6312 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z7584,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨Z1106,Z5489,Z1106,Z1106⟩,⟨Z2021,Z6508,Z2021,Z2021⟩,⟨(R u120 Z2823 120),(R Z7764 u92 92),(R u120 Z2823 120),(R u120 Z2823 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4628 u102 102),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1279 u26 26),Z5758,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2252 43),(R Z6850 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z568,Z5016,Z568,Z568⟩,⟨Z1579,Z6000,Z1579,Z1579⟩,⟨(R u49 Z2496 49),Z7418,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩,⟨⟨(R u84 Z969 84),(R (R Z5276 u79 79) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u43 Z1789 43),(R Z6368 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2664 84),Z7612,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3684⟩,⟨⟨Z1148,Z5537,Z1148,Z1148⟩,⟨Z2054,(R Z6587 u94 94),Z2054,Z2054⟩,⟨(R u120 Z2881 120),(R Z7789 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4214 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,Z5584,Z1168,Z1168⟩,⟨Z2175,Z6658,Z2175,Z2175⟩,⟨Z2949,Z7851,Z2949,Z2949⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R Z4730 u127 127),(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,⟨Z1383,(R Z5787 u127 127),Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z7041,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3186⟩,⟨⟨(R u109 Z663 109),(R Z5056 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1622 u79 79) u127 127),(R Z6136 u94 94),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨(R u49 Z2524 49),Z7464,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z5306 u79 79) u127 127),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1879,Z6426,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z7657 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4366 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1190,(R Z5697 u127 127),Z1190,Z1190⟩,⟨(R u43 Z2222 43),Z6758,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u65 Z440 65),Z4956,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R Z5835 u102 102),Z1468,Z1468⟩,⟨(R u45 Z2335 45),Z7116,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3236⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5227 u79 79) u102 102),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1640,Z6208,Z1640,Z1640⟩,⟨(R u113 Z2556 113),(R Z7536 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3551⟩,⟨⟨Z1089,Z5468,Z1089,Z1089⟩,⟨Z1964,(R Z6460 u94 94),Z1964,Z1964⟩,⟨Z2787,(R Z7701 u94 94),Z2787,Z2787⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4568,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u120 Z1231 120),(R Z5727 u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u107 Z2240 107),(R Z6820 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3070⟩,⟨⟨(R u78 Z503 78),Z4997,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1523,(R Z5872 u127 127),Z1523,Z1523⟩,⟨(R u16 Z2455 16),Z7226,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5261 u79 79),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1731,Z6324,Z1731,Z1731⟩,⟨Z2628,(R Z7593 u92 92),Z2628,Z2628⟩,Z3641⟩,⟨⟨(R Z1119 u6 6),Z5496,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2035,(R (R Z6536 u92 92) u94 94),Z2035,Z2035⟩,⟨(R u120 Z2869 120),(R Z7775 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1287 90),(R Z5763 u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2272 107),(R Z6854 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z579,(R Z5021 u102 102),Z579,Z579⟩,⟨Z1583,Z6014,Z1583,Z1583⟩,⟨(R u113 Z2507 113),(R Z7424 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3412⟩,⟨⟨Z980,(R Z5283 u79 79),Z980,Z980⟩,⟨(R u107 Z1827 107),Z6384,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2670 84),Z7623,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3713⟩,⟨⟨Z1152,(R Z5543 u102 102),Z1152,Z1152⟩,⟨(R u8 Z2062 8),(R Z6594 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2885 120),(R Z7793 u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z4056 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26193 ok26193)
