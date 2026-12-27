import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s33599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 8781587004781436207116) (lf 90117)) (node (lf 1008911880453079184) (lf 9663905808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276495052932) (lf 8264916051025648255006) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 9372063005305799114848) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 3383707) (lf 936842191719497770) (lf 92918464454791)) (node (lf 10994736873683535806474) (lf 8855446040869469945872) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434573) (lf 8855256902879259574312) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 1004407180440879124) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394321764490) (lf 136352529055772) (lf 114360350015526) (lf 927828394321764490)) (node (lf 12550856883) (lf 9150404799263056248856) (lf 12550856883) (lf 12550856883)) (node (lf 1728711) (lf 9150593961442522431532) (lf 1728711) (lf 1728711)) (node (lf 9372063017957968363702) (lf 1004417078864248894) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 1116999922186387510) (lf 10671562903) (lf 10671562903)) (node (lf 855786745484361882) (lf 15033171996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 9371864823832450269238) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 93467615510536) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3424599) (lf 96766553096206) (lf 1597579)) (node (lf 10773348923200854310916) (lf 9150296708473952649232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460473105837752328) (lf 7527091324072197799966) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 8121098345) (lf 1044909887320645640) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476770955) (lf 10939924496) (lf 1044939577892864062) (lf 11476770955)) (node (lf 3288702989) (lf 1080947480969052184) (lf 3288702989) (lf 3288702989)) (node (lf 7583965201) (lf 9150503887250951602216) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488242360368) (lf 122609506451536) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605750792) (lf 878301994170105896) (lf 8560226092389193351210) (lf 10035389090457605750792)) (node (lf 134152365310100) (lf 7600977376260437671960) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120967257) (lf 113262180548666) (lf 8120967257) (lf 8120967257)) (node (lf 13946306040905086091322) (lf 1099005866588143720) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 10805780629) (lf 918841539252813888) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244511) (lf 954865381221548060) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 9371810782835944980538) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 134149546344456) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 7010528441314304147476) (lf 10000343173)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493458444) (lf 9371810767442782191646) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 1004399483322499084) (lf 1958123) (lf 1958123))) (node (node (lf 81000833945388945089052676) (lf 13087473688) (lf 91270471270436) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 6715371531134182948888) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898653840) (lf 112161729380396) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 66528306159701) (lf 14161313828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114910844559501) (lf 918828892922937388) (lf 7674728344649111994430) (lf 114910844559501)) (node (lf 1581239) (lf 10603446300) (lf 1581239) (lf 1581239)) (node (lf 680011) (lf 131955086458956) (lf 680011) (lf 680011)) (node (lf 14093884496544365527102) (lf 76974940848136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 837756402512576650) (lf 954875282128011340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866551) (lf 1117004865827602460) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 7822338327135587500096) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 1044923083876270092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 936838893184614436) (lf 10134560903)) (node (lf 11342766217) (lf 8264961079325340647440) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 9150359772062875484200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974445) (lf 950349690858405902) (lf 1974445) (lf 1974445))) (node (node (lf 43432789794827) (lf 1597468) (lf 104464611000356) (lf 43432789794827)) (node (lf 132504104607917) (lf 9371720692151699734552) (lf 132504104607917) (lf 132504104607917)) (node (lf 9002984002601856041108) (lf 8264979109117012951084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1004417077522071594) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (node (lf 12953395353) (lf 1008898681950502940) (lf 12953395353) (lf 12953395353)) (node (lf 2056403) (lf 139654083887216) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 10738532360) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 1117024662070427760) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624206496) (lf 1144050653250650140) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258149) (lf 9150666030031676768320) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7231889365801174908940) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 134149814779916) (lf 77978150488493595035746308)) (node (lf 319523) (lf 918813493921284112) (lf 319523) (lf 319523)) (node (lf 843847) (lf 100066161770526) (lf 843847) (lf 843847)) (node (lf 15638257863) (lf 1004380791356112904) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 801737501433020464) (lf 6198790635083801870468)) (node (lf 1053944578930204834) (lf 9372026932528314974224) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465169) (lf 7527109343968265453608) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017742) (lf 1098994317488193556) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 13087522846) (lf 7674638261661448142890) (lf 9346855575561)) (node (lf 16308986035) (lf 7822257240352062128152) (lf 16308986035) (lf 16308986035)) (node (lf 2023647) (lf 9372062976718496792620) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583272) (lf 1071979319612260414) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 837769590141796380) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 9150539923744552026166) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 8781442887394336833544) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3359067) (lf 114358739402766) (lf 1089541)) (node (lf 11611185285) (lf 6862945479326081286160) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 9371765731446508404766) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820840) (lf 1098994316682887176) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 837759150552727568) (lf 13154648132) (lf 13624270987)) (node (lf 11879686315) (lf 6346391613663047041048) (lf 11879686315) (lf 11879686315)) (node (lf 114912858316945) (lf 8265096200508301541416) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194345) (lf 1826976) (lf 16175194345) (lf 16175194345))) (node (node (lf 97316511015053) (lf 954870334661230632) (lf 8560145030894435418160) (lf 97316511015053)) (node (lf 11437512784544503578662) (lf 8265096191712208519192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901657) (lf 136351925076026) (lf 8120901657) (lf 8120901657)) (node (lf 2056379) (lf 15571083368) (lf 2056379) (lf 2056379))) (node (node (lf 7969714099905612644488) (lf 954870336271843392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956063) (lf 1144016568389681180) (lf 69823350956063) (lf 69823350956063)) (node (lf 8302034753247350751392) (lf 9371873833230728282170) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211559) (lf 78074720927756) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 104463537258516) (lf 11074117765)) (node (lf 26940786663433) (lf 100065222246416) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 9371864810638310735902) (lf 13758980237) (lf 13758980237)) (node (lf 16846282987) (lf 950367282910494732) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 878307490654584856) (lf 7674611236765148987428) (lf 112709673787531)) (node (lf 35737416572945) (lf 8264898033328603856920) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 131952938975276) (lf 1728707) (lf 1728707)) (node (lf 16712114419) (lf 950367284655325222) (lf 16712114419) (lf 16712114419))) (node (node (lf 114910844690577) (lf 1144008871808172067) (lf 114361960628286) (lf 114910844690577)) (node (lf 12953510057) (lf 927828389891653660) (lf 12953510057) (lf 12953510057)) (node (lf 614427) (lf 123159127523406) (lf 614427) (lf 614427)) (node (lf 1148555360443678942) (lf 720657313366704136) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960965571011592206) (lf 1117004870861127756) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287689398) (lf 1080977167783411740) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990887) (lf 9371864829330008408128) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 6272631652368769122316) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11007164452) (lf 11208417415)) (node (lf 97318121808009) (lf 8264979093723850162192) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300559) (lf 112161460944936) (lf 114912858300559) (lf 114912858300559)) (node (lf 1679533) (lf 950357387439915022) (lf 1679533) (lf 1679533))) (node (node (lf 9961593089371192508422) (lf 107214866432028) (lf 114360215797796) (lf 9961593089371192508422)) (node (lf 132503030800529) (lf 112160387203096) (lf 132503030800529) (lf 132503030800529)) (node (lf 729111) (lf 7600977387255553949740) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 14161362986) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 16107044931) (lf 10268876947) (lf 10268876947)) (node (lf 1116998272919339160) (lf 11543085084) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 2056347) (lf 7822257256844736544822) (lf 2056347) (lf 2056347)) (node (lf 3260685) (lf 7231862342004387381256) (lf 3260685) (lf 3260685))) (node (node (lf 106113677910169) (lf 6198790635077291409424) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 7084306415907579953182) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 8855365009061525962828) (lf 1908965) (lf 1908965)) (node (lf 3473729) (lf 7010555458514021908492) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1044923084010487822) (lf 1335429)) (node (lf 1368227) (lf 1116971880478375952) (lf 1368227) (lf 1368227)) (node (lf 7047012421) (lf 113260301500446) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 950350789967396872) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309946753158) (lf 878285499884830736) (lf 1044931881311469616) (lf 756688309946753158)) (node (lf 1417261) (lf 10200776728) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 9150422822457658785832) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788341966) (lf 122606553661476) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898505) (lf 878307491057238046) (lf 97867943788586) (lf 44531361898505)) (node (lf 1466533) (lf 9371783742546483036184) (lf 1466533) (lf 1466533)) (node (lf 2023575) (lf 113261912113206) (lf 2023575) (lf 2023575)) (node (lf 1693419988130267224) (lf 1044951125180874820) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261021641035644936) (lf 1080966176089964602) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3959791645) (lf 954863182198259740) (lf 3959791645) (lf 3959791645)) (node (lf 1827023) (lf 9371954895824997842998) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 7674701293364533772296) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 747685509006147604) (lf 4630585349)) (node (lf 10846928731713944436742) (lf 8855193839290336739344) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 8855274911780210950174) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 950340894631034892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1099005863165591656) (lf 1155085)) (node (lf 97318390243469) (lf 7084261376612771282968) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 9150593959243499175976) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 1004399484933111844) (lf 16175145169) (lf 16175145169))) (node (node (lf 97317584773263) (lf 1116985077504344104) (lf 107763951239216) (lf 97317584773263)) (node (lf 12819292339) (lf 8855446045267516456984) (lf 12819292339) (lf 12819292339)) (node (lf 16711950553) (lf 116561118134336) (lf 16711950553) (lf 16711950553)) (node (lf 16846315707) (lf 5239505895649074839560) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080595987) (lf 1080969474624847936) (lf 2080595987) (lf 2080595987)) (node (lf 69823216672799) (lf 1008911876090232860) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 9371900854828492554298) (lf 843877) (lf 843877)) (node (lf 3457321) (lf 7674512144379207122956) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 127553281785876) (lf 13221798021)) (node (lf 57727649128485) (lf 113259361976336) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738501) (lf 9150539910550412492830) (lf 14832738501) (lf 14832738501)) (node (lf 15772246187) (lf 1044957718492545036) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 1008913529116033048) (lf 7231916400593078714404) (lf 774698310208405636)) (node (lf 11215908654132547092496) (lf 94568200896536) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 7527091331768779194412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 1044957720237375526) (lf 16712114389) (lf 16712114389))) (node (node (lf 7674638256168252850316) (lf 13087752250) (lf 127556503011396) (lf 7674638256168252850316)) (node (lf 16711606441) (lf 1116979577059786780) (lf 16711606441) (lf 16711606441)) (node (lf 1810643) (lf 123159530176596) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 747685508200841224) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 1008922877850550356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019321196298398) (lf 1080980466318344220) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925315) (lf 9371873836529263165504) (lf 1925315) (lf 1925315)) (node (lf 3326259) (lf 7674584201973245181964) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677795335) (lf 3473785) (lf 936839992696242214) (lf 1677795335)) (node (lf 128104447385737) (lf 7600923328666862616592) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 131952670539816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1004417075643023374) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365063) (lf 112163272884252) (lf 8560054953404329705510) (lf 87420906365063)) (node (lf 1080961228892078224) (lf 131951596797976) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 581655) (lf 9371864818334892130348) (lf 581655) (lf 581655)) (node (lf 17114800375) (lf 950363986925699122) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 837769597188259894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8254906427) (lf 1008900880973791260) (lf 8254906427) (lf 8254906427)) (node (lf 6510321741) (lf 9371783759039157452854) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 6494001586253917896712) (lf 3440913) (lf 3440913))) (node (node (lf 123708011454623) (lf 7526956208386795044880) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704884293) (lf 8855193846986918133790) (lf 5704884293) (lf 5704884293)) (node (lf 2007269) (lf 9371900865823608832078) (lf 2007269) (lf 2007269)) (node (lf 3260741) (lf 96766418878476) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 90169483231246) (lf 1335431)) (node (lf 10773096719422698307588) (lf 86871082516496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436383241) (lf 136350046027806) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642343) (lf 950363984107126792) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 878294295977984016) (lf 1044932980823097394) (lf 2885787659)) (node (lf 3020251173) (lf 918817891967795224) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395921) (lf 8265006128515753967656) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 116010423418930) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398541) (lf 1144021518340046878) (lf 104465013653546) (lf 44533509398541)) (node (lf 1351829) (lf 8265006119719660945432) (lf 1351829) (lf 1351829)) (node (lf 729173) (lf 136351656640566) (lf 729173) (lf 729173)) (node (lf 2056315) (lf 1071979320820219984) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853262856) (lf 1116999922454822970) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 173726729863196) (lf 1144014369366392860) (lf 173726729863196) (lf 173726729863196)) (node (lf 12986944728738600517712) (lf 7822284280641524072506) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 107761266884616) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 936836693356052500) (lf 2483200005)) (node (lf 1035927981128999074) (lf 6715389541134645952528) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 7600923336363444011038) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449384) (lf 950349690724188172) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 42333143965709) (lf 107212584484888) (lf 6272640672762163413028) (lf 42333143965709)) (node (lf 792728653582860428) (lf 8855148807692109463576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 9372062974519473537064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852679219) (lf 950373881590972452) (lf 7852679219) (lf 7852679219))) (node (node (lf 97316510998665) (lf 13087637548) (lf 134152230699056) (lf 97316510998665)) (node (lf 12282290327) (lf 9372026936926361485336) (lf 12282290327) (lf 12282290327)) (node (lf 761939) (lf 139650862661696) (lf 761939) (lf 761939)) (node (lf 16779215068) (lf 7231754255613330292744) (lf 16779215068) (lf 16779215068))) (node (node (lf 10671579275) (lf 1116999922857476160) (lf 10671579275) (lf 10671579275)) (node (lf 106115691372703) (lf 927853678659469340) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 9150666026733141884986) (lf 942187) (lf 942187)) (node (lf 3260715) (lf 765699906978791436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 792723705108496420) (lf 2617319431)) (node (lf 97318121824421) (lf 136349106503696) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 9150666011339979096094) (lf 1695823) (lf 1695823)) (node (lf 1925293) (lf 14161117196) (lf 1925293) (lf 1925293))) (node (node (lf 918828891447050372) (lf 89620801110044) (lf 7010564478907416199204) (lf 918828891447050372)) (node (lf 106114751766697) (lf 7822194189957278826520) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 9150404810258172526636) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 14966636582) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422740499) (lf 13691805772) (lf 130857453863016) (lf 3422740499)) (node (lf 2040001) (lf 837761893560287260) (lf 2040001) (lf 2040001)) (node (lf 1827019) (lf 131956428636256) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 855771899257929736) (lf 3293443) (lf 3293443))) (node (node (lf 105014166282383) (lf 1080987066810892384) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575601) (lf 1117015860944044060) (lf 12953575601) (lf 12953575601)) (node (lf 8929278100447367282850) (lf 9371900858127027437632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178813) (lf 91268860657676) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 792727003643379754) (lf 1677860873)) (node (lf 8560081976655523119240) (lf 8855355968876922372112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092016033906830) (lf 7084369471799921393704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538450182222) (lf 14966439950) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113810124955783) (lf 123158389325852) (lf 8560090982201348735014) (lf 113810124955783)) (node (lf 1466419) (lf 7084369463003828371480) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 8265096202707324796972) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 1071972721737187378) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 918841538581725238) (lf 1677910023) (lf 1677910023)) (node (lf 34638576115755) (lf 12885426204) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 8265006136212335362102) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 6494019600652427411464) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 9150269686876188377104) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 6715389548831227346974) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 9150666041026793046100) (lf 15369543845) (lf 15369543845)) (node (lf 3424585) (lf 8560172032700990390284) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 114358605185036) (lf 155653)) (node (lf 8265006124671624741008) (lf 819734300642738192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172895966150788) (lf 8855211861385427648542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 9372063014101892137072) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 3408255) (lf 1044928582776586282) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 9150593946049359642640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523155985) (lf 9150404808059149271080) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735759) (lf 1004410478975811604) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394321764486) (lf 139648916504604) (lf 127554489745446) (lf 927828394321764486)) (node (lf 12282388627) (lf 9371765728147973521432) (lf 12282388627) (lf 12282388627)) (node (lf 2023635) (lf 9371954890327439704108) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 1044951124778221630) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 1144021519950659638) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078634) (lf 16107044892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810645) (lf 9371873831031705026614) (lf 1810645) (lf 1810645)) (node (lf 3473689) (lf 7231916385199915925512) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3473751) (lf 7674728318260832927758) (lf 1335443)) (node (lf 11611218085) (lf 9371657637358869921808) (lf 11611218085) (lf 11611218085)) (node (lf 12101532535097922191368) (lf 7822239229252087496734) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 66528037642281) (lf 1044951121154342920) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 9664225296) (lf 12751994942) (lf 13624254603)) (node (lf 3020201997) (lf 1116976278524887064) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 9371864816135868874792) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792661942320) (lf 130856850292846) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10035389090457605734408) (lf 837761900606865448) (lf 114360618450986) (lf 10035389090457605734408)) (node (lf 1499191) (lf 8265060162915189489688) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 116560715481146) (lf 6510288921) (lf 6510288921)) (node (lf 2089211) (lf 15570108499) (lf 2089211) (lf 2089211))) (node (node (lf 10805780617) (lf 927847081589604387) (lf 10805780617) (lf 10805780617)) (node (lf 69823350956091) (lf 1008908577555300380) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890896033) (lf 8855355991966666555450) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260709) (lf 720654015100207116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 93468420816916) (lf 11074084997)) (node (lf 26940786663461) (lf 8855211853688846254096) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052438445024641036) (lf 8265060166213724373022) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056427) (lf 950357387305697292) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017446539126980612) (lf 878301993096364056) (lf 6494019616045590200356) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 6862945483724127797272) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 113261241024556) (lf 696403) (lf 696403)) (node (lf 66528306045013) (lf 14966620196) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 97317584773257) (lf 918841537910636588) (lf 8560172060188781084734) (lf 97317584773257)) (node (lf 1499305) (lf 819741997224149020) (lf 1499305) (lf 1499305)) (node (lf 1007699) (lf 136353133035596) (lf 1007699) (lf 1007699)) (node (lf 14093884494345342271550) (lf 720654014831771656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1946329101) (lf 954875284275494988) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866527) (lf 1144026463994478620) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 8265060184905422045248) (lf 1876163) (lf 1876163)) (node (lf 3244337) (lf 1071944681640542220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 1044925284241702948) (lf 11208302727)) (node (lf 15637749927) (lf 9150404794865009737744) (lf 15637749927) (lf 15637749927)) (node (lf 100948774286038799349235726) (lf 100066832859176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16174915757) (lf 1004392886386851854) (lf 16174915757) (lf 16174915757))) (node (node (lf 43432789794823) (lf 100066497314844) (lf 8781532974780047196196) (lf 43432789794823)) (node (lf 132503030833297) (lf 100065759117336) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 8855274919476792344620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147507) (lf 1044957720505810986) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711688361) (lf 1080956277062172700) (lf 16711688361) (lf 16711688361)) (node (lf 1728667) (lf 139654620758136) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 92369580261406) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 9372026958916594040896) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 7674611223571009454092) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 738678309348737038) (lf 1106053)) (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 102265185058846) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 950340894362599432) (lf 15638257831) (lf 15638257831))) (node (node (lf 684626317392527492) (lf 3539327) (lf 855780696961564720) (lf 684626317392527492)) (node (lf 1053936882281627786) (lf 9372062961325334003728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 7822257249148155150376) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 14161182740) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 819744752982736926) (lf 8560081977201117233194) (lf 26939175854093)) (node (lf 102816619585683) (lf 8264979098121896673304) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826967) (lf 102266795671606) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583256) (lf 1099000917376532542) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671546503) (lf 1008908582051905594) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 864791188308672540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 9371900852629469298742) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 96766150443016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3391835) (lf 127552879132686) (lf 872488965)) (node (lf 15369347237) (lf 7084306408210998558736) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 7084387480700872769566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 14161084424) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 1044949473497514064) (lf 11476885643)) (node (lf 95119232770189) (lf 86871619387416) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 8855392010868080934952) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 950350791846445092) (lf 16175194321) (lf 16175194321))) (node (node (lf 88520417992841) (lf 1008898686447255592) (lf 104465416306736) (lf 88520417992841)) (node (lf 11437512784544503578646) (lf 8855392002071987912728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 139650460008506) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 15972810835) (lf 17114816755) (lf 17114816755))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 918839882200645660) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764448) (lf 8265096210403906191418) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 720657313635139596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 107762072190996) (lf 13221601413)) (node (lf 57727649128487) (lf 102264245534736) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432133) (lf 7822347315643144585246) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 1004410478438940684) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 918841536568459288) (lf 8560054952304818077732) (lf 95117487743109)) (node (lf 62126769446953) (lf 8855193843688383250456) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990867) (lf 136350985551916) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1004410480183771174) (lf 16443662549) (lf 16443662549))) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 127556100358206) (lf 6493974569610265067656)) (node (lf 12953510041) (lf 954849988058529820) (lf 12953510041) (lf 12953510041)) (node (lf 1007643) (lf 131955220676686) (lf 1007643) (lf 1007643)) (node (lf 1148555360443547838) (lf 8781316786604770230280) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551960982613777399830) (lf 1144026463994478627) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751548574) (lf 1117005965339246620) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892547) (lf 7822347334334842257472) (lf 1892547) (lf 1892547)) (node (lf 3227955) (lf 6493992581253686394892) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 765703206855852070) (lf 13356032135)) (node (lf 128104984289445) (lf 9150422809263519252496) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967695) (lf 113260972589096) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992568731861164) (lf 950363984509779982) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 9961593097067841052682) (lf 105564055535644) (lf 127554355527716) (lf 9961593097067841052682)) (node (lf 132504104607889) (lf 113259898847256) (lf 132504104607889) (lf 132504104607889)) (node (lf 680007) (lf 8265060173910305767468) (lf 680007) (lf 680007)) (node (lf 8523800691) (lf 14966669354) (lf 8523800691) (lf 8523800691))) (node (node (lf 10268876933) (lf 16107724912) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 819749693805658140) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 8264979114614571089974) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293453) (lf 8560027915313891016712) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954585) (lf 83572547584016) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 7527028273677414498334) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8855446073854818779212) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 7231916387398939181068) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1071944681774759950) (lf 1597573)) (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 7047094343) (lf 116558836432926) (lf 7047094343) (lf 7047094343)) (node (lf 15503777959) (lf 1004393985495842824) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309946753156) (lf 89619861569552) (lf 1098975076840013872) (lf 756688309946753156)) (node (lf 26941055131685) (lf 819738698689249304) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965261) (lf 9371783751342576058408) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696983758) (lf 122606956314666) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398543) (lf 918841536971112478) (lf 7231979454286396899370) (lf 44533509398543)) (node (lf 1466517) (lf 7527136356769936703512) (lf 1466517) (lf 1466517)) (node (lf 9076798002143725928598) (lf 116560447045686) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130793) (lf 1099000917779185732) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330573011789929414664) (lf 1080966172667043898) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362444829) (lf 1008906378532012060) (lf 4362444829) (lf 4362444829)) (node (lf 2089183) (lf 9372062982216054931510) (lf 2089183) (lf 2089183)) (node (lf 3408159) (lf 8560145008904202862600) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 765699907515662356) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 9150341744470226436112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 9150422816960100646942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 1004384090159480844) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559947) (lf 1080971122617221136) (lf 15570567272) (lf 15944059559947)) (node (lf 11879686309) (lf 7526983234382605828120) (lf 11879686309) (lf 11879686309)) (node (lf 123709085556881) (lf 9371954888128416448552) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145137) (lf 950357388916310052) (lf 16175145137) (lf 16175145137))) (node (node (lf 114909770817679) (lf 1116999921246863400) (lf 8560226095687728234544) (lf 114909770817679)) (node (lf 12282388647) (lf 9150593950447406153752) (lf 12282388647) (lf 12282388647)) (node (lf 15101272217) (lf 123158187999296) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 720652915320127496) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080595979) (lf 1080969471201927232) (lf 2080595979) (lf 2080595979)) (node (lf 106115691405495) (lf 1080969471201902620) (lf 106115691405495) (lf 106115691405495)) (node (lf 876645) (lf 8855446063959214129210) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 81373255860236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 130851816718356) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 116557896908816) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758931085) (lf 9371900839435329765406) (lf 13758931085) (lf 13758931085)) (node (lf 1974507) (lf 1071979316256817164) (lf 1974507) (lf 1974507))) (node (node (lf 918813498284261508) (lf 1080971123154092056) (lf 7674638258362913259556) (lf 918813498284261508)) (node (lf 11216124835161333661736) (lf 6715389545532692463640) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 102762974726248130400632900) (lf 7600878308063751618604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040053) (lf 1071979318001647654) (lf 2040053) (lf 2040053))) (node (node (lf 7674638256168252850312) (lf 12885426211) (lf 130855037943876) (lf 7674638256168252850312)) (node (lf 16711606425) (lf 1144001175226662940) (lf 16711606425) (lf 16711606425)) (node (lf 1810635) (lf 131955623329876) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 765699906710355976) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615247) (lf 1080980471888609364) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 1117009263874179100) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 8265096213702441074752) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 90169349013516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 1044926383753330726) (lf 13745036271621)) (node (lf 11879653513) (lf 8855301925681393827856) (lf 11879653513) (lf 11879653513)) (node (lf 8191291231262545068174) (lf 136350717116456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 1044957718626762766) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113809185431687) (lf 116559171977244) (lf 7674638259462424887334) (lf 113809185431687)) (node (lf 1080969475564863632) (lf 136349643374616) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974871) (lf 8265069181109560524844) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 1004407182454145074) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1237015) (lf 1237015)) (node (lf 3959840811) (lf 1116987273641295900) (lf 3959840811) (lf 3959840811)) (node (lf 6510321693) (lf 7527136373262611120182) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 6567788562548890320904) (lf 3457297) (lf 3457297))) (node (node (lf 106113677861009) (lf 7822104113566684741648) (lf 106113677861009) (lf 106113677861009)) (node (lf 6778626117) (lf 9150341752166807830558) (lf 6778626117) (lf 6778626117)) (node (lf 1876165) (lf 8855446074954330406990) (lf 1876165) (lf 1876165)) (node (lf 3293509) (lf 8560145011103226118156) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 7231916388498450808846) (lf 1597575)) (node (lf 10773348923201055662114) (lf 6715326490739862650896) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7046995977) (lf 139648580960286) (lf 7046995977) (lf 7046995977)) (node (lf 8121032807) (lf 1004407179635572744) (lf 8121032807) (lf 8121032807))) (node (node (lf 2885804043) (lf 774708755769425936) (lf 1071954578587369522) (lf 2885804043)) (node (lf 3020251149) (lf 927825091356753944) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418129) (lf 8855301938875533361192) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 122607493185586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398537) (lf 11274616867) (lf 7674728333653995716650) (lf 44533509398537)) (node (lf 2007205) (lf 8855301930079440338968) (lf 2007205) (lf 2007205)) (node (lf 8120901717) (lf 139650191573046) (lf 8120901717) (lf 8120901717)) (node (lf 8523833459) (lf 14161674320) (lf 8523833459) (lf 8523833459))) (node (node (lf 1261056275853246472) (lf 1144016570873266234) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 173727132516380) (lf 864793387331960860) (lf 173727132516380) (lf 173727132516380)) (node (lf 12986944728738600517712) (lf 8265006138411358617658) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 8560226073697495678984) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1044923084413141012) (lf 4630683653)) (node (lf 1035920284480454790) (lf 6862963493724590800912) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249052440094493458500) (lf 7822284265248361283614) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8255299691) (lf 1004392886252634124) (lf 8255299691) (lf 8255299691))) (node (node (lf 42334217707533) (lf 878288798956634136) (lf 6494001601647080685604) (lf 42334217707533)) (node (lf 1450033) (lf 9150296712871999160344) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 100067101294636) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8255332403) (lf 1004417077119418404) (lf 8255332403) (lf 8255332403))) (node (node (lf 114908697043081) (lf 819749693805658147) (lf 8560145031993947045938) (lf 114908697043081)) (node (lf 16577388711) (lf 9372062965723380514840) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 113263388508236) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 7674476113383164837896) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 1144019869408149568) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117047) (lf 954875276826345500) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 9372026955618059157562) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 792721504743063564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 801730904363253796) (lf 2617368583)) (node (lf 11342766245) (lf 139647641436176) (lf 11342766245) (lf 11342766245)) (node (lf 61028331806735) (lf 9372026940224896368670) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974501) (lf 14966423564) (lf 1974501) (lf 1974501))) (node (node (lf 918828891648401540) (lf 107212987154460) (lf 8560090981101837107236) (lf 918828891648401540)) (node (lf 97318390276241) (lf 8264916047727113371672) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002018649834406084) (lf 9371765739143089799212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 1004399485335765034) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 13826023502) (lf 134156391448686) (lf 3422773267)) (node (lf 1384601) (lf 864783491727163420) (lf 1384601) (lf 1384601)) (node (lf 2056415) (lf 136354475212896) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 882793497022201864) (lf 3318163) (lf 3318163))) (node (node (lf 105014032031887) (lf 1080987068958376032) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575585) (lf 1144037459110920220) (lf 12953575585) (lf 12953575585)) (node (lf 1876069) (lf 8855446067257749012544) (lf 1876069) (lf 1876069)) (node (lf 3244349) (lf 6494019602851450667020) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2751602697) (lf 3277179) (lf 801734202898137130) (lf 2751602697)) (node (lf 1400875) (lf 9371864802941729341456) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7527091329569755938856) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 950349691261059092) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 711647915559436422) (lf 131952334995484) (lf 8560145025396877279270) (lf 711647915559436422)) (node (lf 11289668611578869858322) (lf 7527091320773662916632) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777863) (lf 9150539918246993887276) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 1071979318806954034) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691192343) (lf 954870335600754742) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276715) (lf 13690830876) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 8855301946572114755638) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 7231889363602151653384) (lf 3293461) (lf 3293461))) (node (node (lf 864779649745617040) (lf 9371630615761105649680) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1026937276964839618) (lf 6862963501421172195358) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 9372026969911710318676) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 8781532961585907662860) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 127552744914956) (lf 90119)) (node (lf 1008911880453030032) (lf 837748699420655632) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1630279) (lf 9150359766565317345310) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1004379691844468744) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 3441023) (lf 1098971778305130538) (lf 92918464454789)) (node (lf 102815948431499) (lf 9371954874934276915216) (lf 102815948431499) (lf 102815948431499)) (node (lf 6510223439) (lf 9371765736944066543656) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 1044951121959649300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927828394254614662) (lf 139651063988252) (lf 7010555475006696325162) (lf 927828394254614662)) (node (lf 16308953267) (lf 7084387477402337886232) (lf 16308953267) (lf 16308953267)) (node (lf 1728663) (lf 9150666019036560490540) (lf 1728663) (lf 1728663)) (node (lf 66528440393833) (lf 1044957721847988286) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282175639) (lf 864793393975787578) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 16643981340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810637) (lf 8265096208204882935862) (lf 1810637) (lf 1810637)) (node (lf 3490073) (lf 7674638242969750470664) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3490135) (lf 107761669537806) (lf 1597587)) (node (lf 95119098552453) (lf 92368640737296) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098593296392) (lf 8264961087021922041886) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7584161833) (lf 1044957718224109576) (lf 7584161833) (lf 7584161833))) (node (node (lf 10403045515) (lf 13087408144) (lf 936856485370658884) (lf 10403045515)) (node (lf 97318390292645) (lf 1143997876691763224) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 8855364989270316662824) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 1310803) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 79724190736521) (lf 878304193193394216) (lf 127554758180906) (lf 79724190736521)) (node (lf 34638307680295) (lf 8855355973274968883224) (lf 34638307680295) (lf 34638307680295)) (node (lf 991321) (lf 123157785346106) (lf 991321) (lf 991321)) (node (lf 2056435) (lf 15570985064) (lf 2056435) (lf 2056435))) (node (node (lf 14563942553) (lf 927847087293972544) (lf 14563942553) (lf 14563942553)) (node (lf 35738356211743) (lf 1080966172666970140) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622460577) (lf 9371864826031473524794) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 6493893502061884063756) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 96766955749396) (lf 13221568645)) (node (lf 22542605918217) (lf 9150359758868735950864) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 8855355976573503766558) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1925323) (lf 950363984375562252) (lf 1925323) (lf 1925323))) (node (node (lf 81000834017453136196747268) (lf 878304192119652376) (lf 6567806592340562624548) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 7527028270378879615000) (lf 62126769446957) (lf 62126769446957)) (node (lf 679955) (lf 116559775957036) (lf 679955) (lf 679955)) (node (lf 1675405039932162148) (lf 950357389050527782) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 114909770817673) (lf 1008900885470511148) (lf 107764890763326) (lf 114909770817673)) (node (lf 1499289) (lf 864777994168942620) (lf 1499289) (lf 1499289)) (node (lf 679963) (lf 139651667968076) (lf 679963) (lf 679963)) (node (lf 115457101795695841518534718) (lf 6493893499862860808200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 954876376337989660) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 8855355995265201438784) (lf 1876131) (lf 1876131)) (node (lf 3260721) (lf 1098966279404814348) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 1071946882005975076) (lf 13355786375)) (node (lf 128104447402121) (lf 9371765723749927010320) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 102265856147496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1876173) (lf 950350790370050062) (lf 1876173) (lf 1876173))) (node (node (lf 9961376916589078724614) (lf 107214597963804) (lf 8560226089090658467876) (lf 9961376916589078724614)) (node (lf 106114751733905) (lf 102264782405656) (lf 106114751733905) (lf 106114751733905)) (node (lf 729159) (lf 9150422824656682041388) (lf 729159) (lf 729159)) (node (lf 8523817079) (lf 1071979318270083114) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688345) (lf 1116985074618007580) (lf 16711688345) (lf 16711688345)) (node (lf 2056395) (lf 7084387493895012302902) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 6272631650169745866760) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140077751713934) (lf 684626310076760080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 6715371534432717832222) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 9372062987713613070400) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 8560054939110678544396) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 792721504877281294) (lf 1138821)) (node (lf 417827) (lf 1008885487810871312) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 105563719991326) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 950349690455752712) (lf 16577847527) (lf 16577847527))) (node (node (lf 756683911430455428) (lf 107213658325027) (lf 882802294725836848) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 711652306021744664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412305) (lf 8264979106917989695528) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080995317913796814) (lf 14966489108) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898509) (lf 878301993499017246) (lf 96768432144426) (lf 44531361898509)) (node (lf 133603213631667) (lf 8855274908481676066840) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023623) (lf 105565330604086) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164312) (lf 14161526846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 1008913531397734458) (lf 12282224791) (lf 12282224791)) (node (lf 4362559533) (lf 918834384642424860) (lf 4362559533) (lf 4362559533)) (node (lf 778271) (lf 8855446061760190873654) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 8560090965708674318344) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 130851414065166) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 7822176171160722800656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 7822257243650597011486) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 14966390792) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 13959954512) (lf 13624500363)) (node (lf 11611234469) (lf 6715326495137909162008) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573265) (lf 9150539916047970631720) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194289) (lf 1004396186398179364) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316511015049) (lf 1080956280485314600) (lf 7674728336952530599984) (lf 97316511015049)) (node (lf 11437512780695877238806) (lf 9150539907251877609496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 112163071557696) (lf 16711885013) (lf 16711885013)) (node (lf 17114816747) (lf 15973736558) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612379) (lf 1008913531800387648) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705591) (lf 927847081589604380) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714698912) (lf 8855392020763685584954) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 6493920523659648335884) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 8560226080294565445652) (lf 11074183301)) (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 8265096195010743402526) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 950373879980359692) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 927848735823216664) (lf 93469494558756) (lf 112709673787525)) (node (lf 62125695639569) (lf 9150341748868272947224) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728659) (lf 139649520484396) (lf 1728659) (lf 1728659)) (node (lf 2007283) (lf 1004417077253636134) (lf 2007283) (lf 2007283))) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 130854635290686) (lf 7674566190327676371080)) (node (lf 16711688375) (lf 1008893184392282140) (lf 16711688375) (lf 16711688375)) (node (lf 104576584825608356753915930) (lf 136353267253326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555359906676926) (lf 81372987424776) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960982613777399822) (lf 1144026468625399884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287689374) (lf 1144027563506122780) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1892515) (lf 8265069192104676802624) (lf 1892515) (lf 1892515)) (node (lf 3277107) (lf 6567779557548658819084) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 792724804620124198) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 9371783738148436525072) (lf 11342749833) (lf 11342749833)) (node (lf 131405532717199) (lf 116559507521576) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 1004407180038225934) (lf 1957999) (lf 1957999))) (node (node (lf 9961593097067841052678) (lf 107215269134364) (lf 7010528451209908797478) (lf 9961593097067841052678)) (node (lf 864788446778294416) (lf 116558433779736) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 778263) (lf 8855355984270085161004) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 14161412144) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 16644595832) (lf 14295441557) (lf 14295441557)) (node (lf 4228341811) (lf 837764092583575580) (lf 4228341811) (lf 4228341811)) (node (lf 1810525) (lf 8855274924974350483510) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 8781388844198808289288) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910161) (lf 6715299469142098378768) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663171) (lf 7600815249972386922526) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8855392031758801862734) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 7674638245168773726220) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 10738581518) (lf 1138823)) (node (lf 1466531) (lf 6198817656675055681552) (lf 1466531) (lf 1466531)) (node (lf 7047012361) (lf 123155906297886) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266164902) (lf 1004396184519131144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 107212047613968) (lf 11812470832) (lf 1138699)) (node (lf 3288703019) (lf 837753097467166744) (lf 3288703019) (lf 3288703019)) (node (lf 5436448785) (lf 7527136365566029725736) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 116010289201200) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 954870333990141982) (lf 8560145027595900534826) (lf 26939175837705)) (node (lf 2007219) (lf 7600923333064909127704) (lf 2007219) (lf 2007219)) (node (lf 1777753) (lf 123157516910646) (lf 1777753) (lf 1777753)) (node (lf 16712016089) (lf 14161576004) (lf 16712016089) (lf 16712016089))) (node (node (lf 1261056275853262868) (lf 1080971125435793466) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1423172670513840156) (lf 1080963973643681820) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1826975) (lf 7527136375461634375738) (lf 1826975) (lf 1826975)) (node (lf 3440927) (lf 104462731952136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 792721505279934484) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 9371702673355143708688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 9371783745845017919518) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 116009215295500) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 15944059559941) (lf 1144021517400522768) (lf 15973220462) (lf 15944059559941)) (node (lf 11879686285) (lf 7822131139562495524888) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353681) (lf 9150666016837537234984) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 950363985986175012) (lf 16174948529) (lf 16174948529))) (node (node (lf 114910844559503) (lf 1144021519011135528) (lf 114361021104176) (lf 114910844559503)) (node (lf 12819292327) (lf 9371954879332323426328) (lf 12819292327) (lf 12819292327)) (node (lf 16711884953) (lf 131954281152576) (lf 16711884953) (lf 16711884953)) (node (lf 2056437) (lf 6272523563778688778248) (lf 2056437) (lf 2056437))) (node (node (lf 3959676955) (lf 1080971125838446656) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405471) (lf 1116998268757737500) (lf 106115691405471) (lf 106115691405471)) (node (lf 942181) (lf 9150593969139103825978) (lf 942181) (lf 942181)) (node (lf 3195179) (lf 738678309214519308) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3375473) (lf 747687708834709540) (lf 1105927)) (node (lf 57727649128457) (lf 123154966773776) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832738445) (lf 8855446048566051340318) (lf 14832738445) (lf 14832738445)) (node (lf 16175161517) (lf 1098994316951322636) (lf 16175161517) (lf 16175161517))) (node (node (lf 7527046280383705464964) (lf 1116999920173121560) (lf 8560081973902582349860) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 6862963498122637312024) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762089264516544363790356) (lf 8264961094718503436332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 1098994318696153126) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252833928) (lf 12886237248) (lf 127557308317776) (lf 7674638256168252833928)) (node (lf 1581225) (lf 11274616860) (lf 1581225) (lf 1581225)) (node (lf 2056413) (lf 136353669906516) (lf 2056413) (lf 2056413)) (node (lf 3252619) (lf 792721504474628104) (lf 3252619) (lf 3252619))) (node (node (lf 105014166282395) (lf 1117009268907638868) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592305) (lf 1144030862041055260) (lf 4362592305) (lf 4362592305)) (node (lf 1990851) (lf 8855392024062220468288) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 7010510422517748121612) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795333) (lf 3539321) (lf 1098969579281874982) (lf 1677795333)) (node (lf 15637815465) (lf 9150449830861283524624) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297806) (lf 139649252048936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 1071979316391034894) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124972175) (lf 116561319460892) (lf 8560081975002093977638) (lf 113810124972175)) (node (lf 1080969475564830864) (lf 139648178307096) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 103367511432038938879508502) (lf 9150512896649229615148) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130743) (lf 1004410480989077554) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 864791194952532022) (lf 1677910035) (lf 1677910035)) (node (lf 3959840795) (lf 12214255644) (lf 3959840795) (lf 3959840795)) (node (lf 6241820749) (lf 7600923349557583544374) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 8560036922513145774088) (lf 3522833) (lf 3522833))) (node (node (lf 123705863905425) (lf 8264825971336519286800) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681115943859833552900) (lf 9371702681051725103134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876133) (lf 9150593983432754987092) (lf 1876133) (lf 1876133)) (node (lf 3375433) (lf 104463000387596) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 7674638246268285353998) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 6862900443329807499280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094281) (lf 6863008537417445982238) (lf 7047094281) (lf 7047094281)) (node (lf 7584161893) (lf 950367282642059272) (lf 7584161893) (lf 7584161893))) (node (node (lf 9597722763) (lf 878296495001272336) (lf 11946688562) (lf 9597722763)) (node (lf 3288703013) (lf 954846689523630104) (lf 3288703013) (lf 3288703013)) (node (lf 7584096337) (lf 9150449844055423057960) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 116011228725310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389073414974177288) (lf 11275624488) (lf 8560172049193664806954) (lf 10035389073414974177288)) (node (lf 2007189) (lf 9150449835259330035736) (lf 2007189) (lf 2007189)) (node (lf 5973385241) (lf 105565599039546) (lf 5973385241) (lf 5973385241)) (node (lf 8523833451) (lf 14966980688) (lf 8523833451) (lf 8523833451))) (node (node (lf 10805780631) (lf 1144021520219095098) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 918836583665713180) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 8855301948771138011194) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 114358336749576) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 10738630676) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 7527046280379342618640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344237589254090412032012) (lf 8265006123018195828766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 1004393985764278284) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 756694357796782104) (lf 7674593222366639472676) (lf 42334217805837)) (node (lf 35737416605737) (lf 9371657641756916432920) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966672) (lf 102266124582956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9224480056519836713138) (lf 1044951123033391140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97317584773261) (lf 837764099630121004) (lf 104465550524466) (lf 97317584773261)) (node (lf 105015642841255) (lf 756691601501437980) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 116561923440716) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529118) (lf 8559919828922833928200) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 1144021520621748288) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 1008918473160097820) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 9372062984415078187066) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 882793497290637324) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 855774099891798052) (lf 4765048839)) (node (lf 92919941079177) (lf 6863008529720864587792) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 9372062969021915398174) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175112365) (lf 950340894765252622) (lf 16175112365) (lf 16175112365))) (node (node (lf 1171471) (lf 107213658325020) (lf 97867541135396) (lf 1171471)) (node (lf 132503030833321) (lf 8855211858086892765208) (lf 132503030833321) (lf 132503030833321)) (node (lf 8117540287063797563540) (lf 7527109346167288709164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007253) (lf 1004407181917274154) (lf 2007253) (lf 2007253))) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2039977) (lf 918826688060915740) (lf 2039977) (lf 2039977)) (node (lf 1826971) (lf 139653010145376) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 936836692550746120) (lf 3326211) (lf 3326211))) (node (node (lf 8191075032088930599054) (lf 1117015865977405536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 1117024657037197340) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852597349) (lf 9150593972437638709312) (lf 7852597349) (lf 7852597349)) (node (lf 3277117) (lf 6567806579146423091212) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2751668233) (lf 3416479) (lf 855777398426681386) (lf 2751668233)) (node (lf 10994520700901422022666) (lf 8855364976076177129488) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436465229) (lf 7822239234749645635624) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090831) (lf 1004396185324437524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600770206283894702214) (lf 131954482479132) (lf 8560172046994641551398) (lf 7600770206283894702214)) (node (lf 11289920815357227327522) (lf 7822239225953552613400) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023641) (lf 9371900847131911159852) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 14161428530) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 1008913531129298998) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 13825064988) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 9150449851752004452406) (lf 15101305037) (lf 15101305037)) (node (lf 3375385) (lf 7674611221371986198536) (lf 3375385) (lf 3375385))) (node (node (lf 1008894837821472912) (lf 711647907975233552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 954875284410613892) (lf 7527046288075924013086) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944167) (lf 9372062998708729348180) (lf 7449944167) (lf 7449944167)) (node (lf 3490121) (lf 107761535320076) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 130851279847436) (lf 155659)) (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 647239) (lf 9371720695450234617886) (lf 647239) (lf 647239)) (node (lf 16577798375) (lf 950337595827666952) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001391241) (lf 3473791) (lf 11409817642) (lf 92919001391241)) (node (lf 837764100167843978) (lf 9150666003643397701648) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7583965263) (lf 7084387486198430908456) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 1071972719723921428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 878294296917508126) (lf 7231916403891613597738) (lf 1187857)) (node (lf 12550824083) (lf 7527109335172172431384) (lf 12550824083) (lf 12550824083)) (node (lf 1827015) (lf 9372026947921477763116) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 1071972722542493758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671546515) (lf 918841538850160698) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998013082) (lf 17046683676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 8855392018564662329398) (lf 794719) (lf 794719)) (node (lf 3522841) (lf 8560081958509419560968) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 8560226076996030562318) (lf 7158066364012550996100)) (node (lf 11342749829) (lf 6715371526736136437776) (lf 11342749829) (lf 11342749829)) (node (lf 12101532535098593280008) (lf 9150404802561591132190) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8121032745) (lf 1071979315988381704) (lf 8121032745) (lf 8121032745))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 1044942876427747396) (lf 11476787339)) (node (lf 97318390292621) (lf 6198817661073102192664) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 9150512894450206359592) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 1728672) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88520417992845) (lf 918841537642201128) (lf 134151828045866) (lf 88520417992845)) (node (lf 30239992635415) (lf 7822347312344609701912) (lf 30239992635415) (lf 30239992635415)) (node (lf 729113) (lf 131953878499386) (lf 729113) (lf 729113)) (node (lf 2056427) (lf 15570108511) (lf 2056427) (lf 2056427))) (node (node (lf 14563877001) (lf 927847081589628992) (lf 14563877001) (lf 14563877001)) (node (lf 69823350956087) (lf 1116994970222805020) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764496) (lf 7822347331036307374138) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 7674485122781442850828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 8560145015501272629268) (lf 10000375941)) (node (lf 57727112241189) (lf 9371720687753653223440) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 9150503881753393463326) (lf 13758980293) (lf 13758980293)) (node (lf 1925291) (lf 1004407179904008204) (lf 1925291) (lf 1925291))) (node (node (lf 95117487743115) (lf 864780748853870616) (lf 7231889378995314442276) (lf 95117487743115)) (node (lf 62125695672337) (lf 7822176175558769311768) (lf 62125695672337) (lf 62125695672337)) (node (lf 1745107) (lf 123156845821996) (lf 1745107) (lf 1745107)) (node (lf 1675403390463279188) (lf 1004407181648838694) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114910844559497) (lf 1008913530458210348) (lf 8560226103384309628990) (lf 114910844559497)) (node (lf 2039991) (lf 918821190502694940) (lf 2039991) (lf 2039991)) (node (lf 1007691) (lf 116562057658446) (lf 1007691) (lf 1007691)) (node (lf 140204310388927) (lf 78074452492296) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 1080976073842098252) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 1008919572671741980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 9150503900445091135552) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 10738565132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1098968479770247204) (lf 11208351879)) (node (lf 11879653541) (lf 7084387473004291375120) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929432590) (lf 105564391079976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1876141) (lf 1004399483456716814) (lf 1876141) (lf 1876141))) (node (node (lf 81605370651179753903570950) (lf 102265520603164) (lf 8781587017975575740452) (lf 81605370651179753903570950)) (node (lf 132504104607913) (lf 105563317338136) (lf 132504104607913) (lf 132504104607913)) (node (lf 974937) (lf 9371783753541599313964) (lf 974937) (lf 974937)) (node (lf 8121147495) (lf 1099000916034355242) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 16107044899) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711491737) (lf 1144006672784883740) (lf 16711491737) (lf 16711491737)) (node (lf 1663131) (lf 7527109351664846848054) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 6493992579054663139336) (lf 3244301) (lf 3244301))) (node (node (lf 88521357598865) (lf 5829855753602429288464) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 6862945487022662680606) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8265069198701746569292) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 93467883945996) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 801728704132038670) (lf 1204357)) (node (lf 1351843) (lf 1080943082922541072) (lf 1351843) (lf 1351843)) (node (lf 1035941177349128326) (lf 112160789856286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 1004392885984198664) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309476966532) (lf 1597475) (lf 936845490254381104) (lf 756688309476966532)) (node (lf 1053944578863022218) (lf 756688302966538264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 8855274917277769089064) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374734) (lf 116009483894820) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26939175854089) (lf 864780749256523806) (lf 8560090984400371990570) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 9150422813661565763608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 112162400469046) (lf 1630359) (lf 1630359)) (node (lf 1693419988264484952) (lf 14966833214) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1253401) (lf 1080966172666970147) (lf 1253401) (lf 1253401)) (node (lf 4362559517) (lf 927841584031383580) (lf 4362559517) (lf 4362559517)) (node (lf 1843423) (lf 9150593966940080570422) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7231979435594699227144) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 738678309751390228) (lf 2483101701)) (node (lf 1368103) (lf 8264898028930557345808) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 8264979101420431556638) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 1004380791624548364) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 954870333050617872) (lf 1071984265401319528) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 6862900447727854010392) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595473) (lf 8855446054063609479208) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 950356289404665892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114908697059465) (lf 1080971124227833896) (lf 8560172052492199690288) (lf 114908697059465)) (node (lf 11437512784544503480342) (lf 9371900836136794882072) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368537) (lf 113262583201856) (lf 14564368537) (lf 14564368537)) (node (lf 17114816699) (lf 16376389748) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959660571) (lf 1080969471201902627) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705567) (lf 954868679756480540) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976446263456) (lf 9150539925943575281722) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326247) (lf 6567707499954620760076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3260783) (lf 8781587009179482718228) (lf 13221666949)) (node (lf 26940786647049) (lf 112159850332176) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432077) (lf 8855392005370522796062) (lf 14027432077) (lf 14027432077)) (node (lf 16846250155) (lf 1004417075508805644) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552868493) (lf 954870333587488792) (lf 7010555471708161441828) (lf 112711552868493)) (node (lf 62126769446929) (lf 9371702677753190219800) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 6863008545114027376684) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 1044951123167608870) (lf 16712114405) (lf 16712114405))) (node (node (lf 7674638247921714299016) (lf 12483584058) (lf 114362363281476) (lf 7674638247921714299016)) (node (lf 12282306713) (lf 1080950779503951900) (lf 12282306713) (lf 12282306713)) (node (lf 1827037) (lf 139651802185806) (lf 1827037) (lf 1827037)) (node (lf 1148553160883421374) (lf 738678308946083848) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960982613777367054) (lf 954876383787122766) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019871287656606) (lf 1008922871206674460) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 8855365002464456196160) (lf 1990891) (lf 1990891)) (node (lf 3309875) (lf 7231862344203410636812) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3449251) (lf 801732003874881574) (lf 1122313)) (node (lf 15637749925) (lf 7527136352371890192400) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 123156577386536) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574827) (lf 1004410478573158414) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87420906365067) (lf 112161125400604) (lf 7231889380094826070054) (lf 87420906365067)) (node (lf 1080969475564863656) (lf 123155503644696) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 974919) (lf 9150503889449974857772) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 14966718512) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408773) (lf 17047249022) (lf 14295408773) (lf 14295408773)) (node (lf 4228341803) (lf 954857684640038940) (lf 4228341803) (lf 4228341803)) (node (lf 6510321749) (lf 9150422830154240180278) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 90169080578056) (lf 3375377) (lf 3375377))) (node (node (lf 123705863954577) (lf 6862873421732043227152) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 7822176178857304195102) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9150539936938691559502) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 8560081960708442816524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 7231862345302922264590) (lf 1204359)) (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 7047094341) (lf 131951999451166) (lf 7047094341) (lf 7047094341)) (node (lf 1908841) (lf 950357387037261832) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 855781796473192498) (lf 1006739467)) (node (lf 26941055131661) (lf 864774695634042904) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 7600923341861002149928) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 122607358967856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 1080971123556745246) (lf 9002866885365735079978) (lf 44531361882121)) (node (lf 16443138197) (lf 7822284261949826400280) (lf 16443138197) (lf 16443138197)) (node (lf 6510288981) (lf 131953610063926) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 14966882372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573011789929414664) (lf 1116994973108994106) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173727132631084) (lf 1116992771199516700) (lf 173727132631084) (lf 173727132631084)) (node (lf 1843297) (lf 7600923351756606799930) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 8560172030501967134728) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 882793497827508244) (lf 4630618117)) (node (lf 819747502366670982) (lf 94567664025616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 42336231399437) (lf 7527136360068471586846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465768) (lf 122606285062156) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 24740957921293) (lf 89620398440472) (lf 16375873652) (lf 24740957921293)) (node (lf 11611185293) (lf 8264852997332330070040) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898670284) (lf 9372026945722454507560) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367650955440) (lf 1004407181514620964) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520417976457) (lf 11544059948) (lf 127555160834096) (lf 88520417976457)) (node (lf 12819292311) (lf 9150666008041444212760) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454554264) (lf 136352327729216) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 2007261) (lf 6493884492663606050824) (lf 2007261) (lf 2007261))) (node (node (lf 10671579283) (lf 1116998271643877440) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 1144019866924613660) (lf 140200686117051) (lf 140200686117051)) (node (lf 876647) (lf 9371954898024021098554) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 747685508469276684) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3441009) (lf 765702107344224292) (lf 1006706695)) (node (lf 10920940892388331929608) (lf 131951059927056) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8117504253868195217548) (lf 9371954882630858309662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925325) (lf 1099000914021089292) (lf 1925325) (lf 1925325))) (node (node (lf 918828891648401546) (lf 1144021517937393688) (lf 96768029491236) (lf 918828891648401546)) (node (lf 91882494649641645356941328) (lf 7527046284777389129752) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762974726248130400632852) (lf 8855256905078282829868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114389) (lf 14161330214) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422724115) (lf 13087801408) (lf 130855843250256) (lf 3422724115)) (node (lf 1581209) (lf 819747494782369820) (lf 1581209) (lf 1581209)) (node (lf 1810587) (lf 139652204838996) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 801728703729385480) (lf 3285391) (lf 3285391))) (node (node (lf 105014166282391) (lf 1144030866671910996) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926223028272) (lf 1080987063388209180) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 9150539929242110165056) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 8560036924712169029644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 11141382182) (lf 22541666230281)) (node (lf 15637749897) (lf 7600977371862391160848) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 6863008542915004121128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 14161133582) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 113810124955787) (lf 123156241842204) (lf 96768163708966) (lf 113810124955787)) (node (lf 8855301943827363070096) (lf 6863008534118911098904) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777875) (lf 9371873825534146887724) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 1044951123972915250) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 878307492667850806) (lf 2080579607) (lf 2080579607)) (node (lf 8254873651) (lf 12482723868) (lf 8254873651) (lf 8254873651)) (node (lf 6241820701) (lf 7822284278442500816950) (lf 6241820701) (lf 6241820701)) (node (lf 3358995) (lf 91268592222216) (lf 3358995) (lf 3358995))) (node (node (lf 123708011454617) (lf 8855121781696298680336) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747289221) (lf 94568603549726) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 9371954912317672259668) (lf 16443547845) (lf 16443547845)) (node (lf 3408201) (lf 7674728317161321299980) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 8560081961807954444302) (lf 1335435)) (node (lf 10773348921001831055364) (lf 8855148803294062952464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532535098593296452) (lf 7084369466302363254814) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 8121032805) (lf 1004417075240370184) (lf 8121032805) (lf 8121032805))) (node (node (lf 10403029131) (lf 9663963152) (lf 936853186835775550) (lf 10403029131)) (node (lf 26941055082509) (lf 1008889885857382424) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 9371810772940340330536) (lf 6510223377) (lf 6510223377)) (node (lf 1657386792662138960) (lf 122608298491966) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10035389090457605750796) (lf 11274838056) (lf 107763548586026) (lf 10035389090457605750796)) (node (lf 16443023509) (lf 9371810764144247308312) (lf 16443023509) (lf 16443023509)) (node (lf 794713) (lf 112162668904506) (lf 794713) (lf 794713)) (node (lf 8523833403) (lf 1071984269629177960) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893321) (lf 918839888039215168) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 927843783054671900) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 9150449853951027707962) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 127552476479496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 7010510426915794632724) (lf 9463472261)) (node (lf 1035927981061849222) (lf 7822194185559232315408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12248998395249496195084) (lf 9150449838557864919070) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449960491) (lf 950356287794053132) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 878294296514854936) (lf 8560036937906308562980) (lf 80999653353768227677749252)) (node (lf 26941055115281) (lf 92369177608216) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898670224) (lf 105564659515436) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 1044957720103157796) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 878304193461829676) (lf 127555295051826) (lf 114909770817677)) (node (lf 9076653868811560468630) (lf 774706000279355420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 123158993305676) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 8781280757807751200776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627467) (lf 927853686511222860) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 1080976068271767580) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 7600977398250670227520) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 936836692819181580) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 882795697656070180) (lf 9597689991)) (node (lf 11879653543) (lf 7084369458605781860368) (lf 11879653543) (lf 11879653543)) (node (lf 61028197523471) (lf 94569274638376) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974477) (lf 122606285078542) (lf 1974477) (lf 1974477))) (node (node (lf 43432789811215) (lf 1335324) (lf 8560145024297365651492) (lf 43432789811215)) (node (lf 106114751766673) (lf 9150359763266782461976) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 7822257251347178405932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 1004410480452206634) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 15033172003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039961) (lf 954855485616750620) (lf 2039961) (lf 2039961)) (node (lf 1728715) (lf 136355548954736) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 1044923083607834632) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953460897) (lf 1144046255204073500) (lf 12953460897) (lf 12953460897)) (node (lf 7047258181) (lf 9371954901322555981888) (lf 7047258181) (lf 7047258181)) (node (lf 3309885) (lf 7010528436916257636364) (lf 3309885) (lf 3309885)))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 882798996190953514) (lf 84122371432583)) (node (lf 10994736881380184383522) (lf 9371873810140984098832) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750412365) (lf 8264961092519480180776) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 950357387842568212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927820697673220230) (lf 136350381572124) (lf 8560226090190170095654) (lf 927820697673220230)) (node (lf 11289920815357025861650) (lf 8264961083723387158552) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777815) (lf 8855446056262632734764) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 1004410481794383934) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 1080971125167358006) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 14227767324) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 9371810780636921724982) (lf 1843421) (lf 1843421)) (node (lf 3408153) (lf 8560054936911655288840) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079192) (lf 756683904920027152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026932878448541828) (lf 7822194193255813709854) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 9372026976508780085344) (lf 7047274535) (lf 7047274535)) (node (lf 3539273) (lf 8560226075896518934540) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p33599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe041807f004d4abe44087d2a55b48e443452ab880e207e440881f09e94aa637b86fb0bb14a9e91e83d6a467152c91944df8a5e137a3f6c7ef0fd94a96443880f90b6203a951c7230e954a8603c8198a53f1b748fa529d82ca065294dc0b91f8d4a6629085730b394a5e2c386e90e3e0eb439f923b0b3946fe25a85ac865346fc1c3415986520cbc0ac82fea52b16541e19170a52705b426f52918a4a4a3e310870e8b33147c24e8598a51b1a3c751528b895e11da944c4ef08494a1e2be84b10b4d4a1603c8192a503165494052838a3e127c2cd5281876a45c2907c4c7241d49fe2c184dea4fb15cc917524d8fc61fac440883d0f2220ec92681caa3f3131c8fc527ba45e05dc41f81cb0f371fbc3cd52798afa12cc2d452778ad21ce23eac86f0fa949d62b98523245e0654939c83724e321bc3c0526f8de61bbc2ec522191024882936c57f24d71ca439c526989ea1df4440881ea4cf1f8c3f58881107a1e4441d81cb0a7e1672909d21310fd49962c983bd03be15a43a55245a48a1e42396c46b0d191cae396872b0bb1498e00e80d8a4c3132c39586bca4bf164c39783c30ea14976263858109bd496e26384dea4b3131c26d5257907a20ea92ac5850c821aa48fd52538f161dfa928d1810329024e0bb922c812302440058092a49f15fc39c51e58c0a17a48f2524d89d21672925c301070149261808384a48f19ec33f85d8a483162c9205245910220ca910c58b2441490e2ca83b9031a077a920c59d10662204910c79110fe488291fc1b901de0772912c51d0986489291ec83b107a1faa91dc8332473220443f52378212071291ac58b0dda0e9c39f52338b161bb41d8873ea4630efc0c69170a45f148c2ce521d8b1e4872916c58d074206d40e5522b817201e47995229884e489e40b87f790fa1fda912c4d7032a488e40b887d0efd48860e584f30e7d487e3c888811066167290ec5312431486e30287488d9f037c09046c98d921b3c2ec4799907a1e623c5c87d0f1548662bf85aaa42f20ec41e8872a42b1e44909c8810fc548460c09170a377163c8dd520f8b0614b426f421d807a0872906c5290331482e05091bc8c23184c3088512a413193434552078e5e481637e874a90cb08443098864a40721cc900c83d0f0918c62f48630a3f717a433551d98c8e0284157828ca3a70b448e9879e81b702ac2b540d781ae003406d47a1a3b21e823dac64705111e9e31f91fa8b6f071c1e345b180b6081c3d382330b6216dc10d91f323f51e9e10387a70f5221dc43c879d0f6a086c2d991faa3ff318c1808c64a34f13ec27e91a68fbb21443ee51fd8e461ce28fdc09b050147e62bd84dea3ef029c14551f58b061ce28f9c7b30f391fce41887f2a3e31eac3ce51ef81b2115622484550ad5479e04d91e6a3db08542e385cf047e005c187427f8c7e09fa2e4c215002a007411f85c9061d47ae10385e5043547a604b810b017d479e103829304f94796354863290cb01ac11e475f8ebe21928f1c1bf037a009a8f0c20b06de0f548e751df83862da28eec10b05a1476e0de8384a3b3219c3ed440387d2114c201444788a2111c2b547c790ee1f1a3c3c1990ec71d8c3c348638d8e059c3ad8862a3af475c3e3486187d2100a3f8c3e507ea1b1c3f8885110c1475e43b87d8a3ab019c11d51d390f21f028e8c237047200542e3828e8f5721dc3d347558eaa1eaa322c5bb0ebe212a321c6430c8a15aa8e2c7a710ee1efa12cc259041e474411685bd0b7e47128e8c00b001a08ec2e3828a8f9b191c14542fb82ae0bea3abc7570f99473e0e1809905360e5413e91cd8f661f628e5c7b30ec947261f480510bf20ffa3bdc3e900a217e4200475b8eb61dea3d9c8770f65471e3d487c990f21f228e2c23b002a0a2a3b5c8310ed5470e10780510bf208b28e0c8670f4121163aa88450b7546fe05391bd8c9a0a2a8ddc57b0a5616a28dcc76f236f22043c8410389ea1e5443788208203040400a810294ef46dc53b849308fa29f28dbc4a1092a12246f44a7794ee121c53c51b580b217fc1194c618c4a31828d9c0ad0ad546c62ec86810cd546be0538647051d46b630786410d2546ae372870f23530f5c436886f0fcd469e2c785a50e92159423851a5852a0dcc65e51a389e2065a5f8c85b0ff518e631c8bf30c422fc231cc6250c4e316231bc6390b7a18da8d0c2cf15e13dae12582431ed5467e2c785310b5546762c784a5085a11ca8cdc64d0d1939167228e470a254666327828aa32f1924344519587121ccc39885d8a32745f40f291918372009a324c64b0c9215aa8c7c835231b21f440b48198aee13540e28819231721bc3c651898ae607142cd878b10fa20d28c3c429087920467da82671f751d863b0881089db13cc276873ea30b1cbc3a646918c9a0a3a347c6910b8e1a3a8c1c19923031e44440877ca2ff1cfc1c1c799107a22221c0c3830ad20e028bec187036e07928bdc65722f319942ec4b71a2f22e8c1c68b70a2f30e3c1c98ce0a2ef0b3c24d80b9023d45d62c681ad22d945ce32c86670bb145c60dd81dea2df14a4385516d874a45a28b5c5870a2e15bc2ce516982fa072a8b3c571093210f28b2c5870946148c2d051638a4616628b0c09f014615aa13fc20b06de09fa8afc20704393da67b48035005e3ce27b4cfcf00563da28aec04701a5) (ReplayFast.packedGroup 6 0x485c387532581723d0298ec71f0b160eb4376873ea5db15cc38f81af075e490692084e909ce45fa8dfc58f03de46fa974c07b25d94a4e2c986830e921d3437e83c6a40f148438f83af24814816374870e9a13189c03d83f1084d2b762979292947f16541e292049097165434180f50e921434945481790121fd23e9c0cd004d135626184d485ef212c2bf92f9102e32fc17b87d3109615fc2c781ad147e2b749038d0895bb205c42587d30afe32fc17b81ad147e2b742c782ef0c6e317c67792071a0d2b769748c5e947f317c0e383a915ba0b2c98e8cd30a2a05dc51f8adea63b317c165858f0b56169c0fd81490c6e33bc98e4add9a0a20c456e481785ee1f4c425857f0b1e071c39493230a56205c39c86bf264a481e9038368a64b2b8495e8cfc902f212c3e981c70afe0bdc40b9322947f0ea451f53238b1e16ac2d38ad7896a07ea40bc84b0a5614542bf82f70fa632fc3948c5f0e72197c35f93230dca20c43858ad915ae21ac261857707e221f440b84d2a6472b7c95e8cfaa63f15dc98bc16524490bde42582f7242b15fc97c4cd38b1a48523c8c58d07ae1f8c3f3888110de1e4443681cb147b13cc38742f79996149442585330afe163c2d3847b0b5607d43e98cbf035a16343948c5f147a334c97982f7148a34249038cd922da1e44440876f102a1ce435f86dd19f6130c2bb84d7038633d603d812285ef212c299858f0afe16ac0fa85a7147a334c17b8cbf18be4bcc31b8cef1486189c03d81a31f0d33be311913699a711ec3e98cbf1096163462f84ab0962334c5228cf519de0b2406f840708524c5c9774cd390961f4c65f858f18be28dc164807b263e22043c8917519a6037c976d2ed02424c863fc886f0ee1334e67b920719a54c7e03d87f50ede4bb409180b919d128f63e98cbf1096317c1d48a3d25e60bdc62f8637147e4c766828625226d28f61d4857f0b1e169c0d6858d095612c451e8a4519ea33bc16480df039a46e49774a3d875228f41648a3f8c4e46aa51ec729147a227431387390dba1b6c35883fb147e4c6e1f89150a633101c212531788c64b76404876ea5b315e4962529d90da21bc42b521f8f222204434870e90971f4c394884b197e4b7490f8adb02ee4b643c888810efa4a7428e8cf923eb1b448fa52d9835a16348ba81cb19aa0ea49818d02a53b4a740ca8cf902c249fe296927ea43f4b74425921f0a2e148c56c92558b064be290fc84b068e1f4c4258cbf25ba1ca43699317243e4b6496f9255073a14b49888ad8a5b32b8466d83a52621487e3e98cbf25ba4c5c0d6884b18be15cc2c6872926324b7c1ce921f0b1a2b4c03e817725b2066292ac7290de2164c3a4871724aa4be298cc1ad0b1a2b8466d817702ca49448b653178ae606b42c683a90b3a4c444198ad311021e448b65315a60632ea989c2cb07ad4b761af884aa5830fc420f521fa43e45b2425d2dd198d20c61d486e50b1a05dc294884b25811d6600488310eb14b7696e8ccaa62315cc0d6927b8b1a49ea949c6dd25254c3e1c081bf237b084c8de530d8bd21762984c1770329137e263858309bd4b763e98cbf038e4b740ff83450b1a4a6441988810f2245d465d52dd8fa6163494c883b107a21cc41988810f22148475492dd06d2481c98490a307523332985c07703314c262c69299106622043c881ad073a072c0bb8ad0a5bb1f4c8ba92dca60f291c05c8cf0a60b28e405c8cd0a5bb1f4c3948ea918be4b740d6858d0dc213cc37281cb073a1d2c1a28cdaa2d316341d89168a607164c9035301884a4bc65f887828fa71f4c9788bf6a5ff02e47dd52fd8c6e42ca97dc0d701723fc23bac7ef0ee94bc62bf92f925e120264408808a5f31ca497bc6d30e714bc63e681bb25e20da497ac72924914bce16582c914854bc63e683bf06d11f362bf858f03d614cc2d5419b84261f320c8c19b09d2064293fc4c724fd4bbe05c8483023d4bb6313852500f6101c244842490b3216c42c52e38de618ac38b520f82f649d23e9d20f0fa62fda970c6230e1d4b6e2c392e08fa7331c39483c303760e1410a8329070e1f4c39492df19951f4e17c92e30b0e4a6441b886f0f0220ec41e8873106622043e98c5f0a4232ec56886e925b61c3a971c2150b2606ec1e1818103ca029c145864d23094b7e2c986f10e950ca637e832924bd483e66692df241e2fda93fc6d124fd483e971920f25d71ca40dd9248a5d30b2c664520fa41e331a971d2e3198d4b9e3f183d6a5cb147494e52e3877e483a949c4c70b064a4a907cccb06be32ec2c58ad102f649d40b081650da6483c66252dfa5be3332425c8810fc621a43be83d70e1e09540cc41598b76056442587e10fa14b869539298a5bf162c3728c5f198e148494c883b107a21cc96ec6270e1d4b6e0bd832d049a066296cd18103954b5e263929286531cbc1e081bb06524b1a96ac71f25a70ebc8bfc58b22fd4afe29492bea5a3064c967c5790172462e3c0918b03894b36041870aa5971afc39c52c982c2064a963c595031a06ec0f252c581720712961c42d0ad54b063c8887f0396152c39f52bf832a480c38552bd8aee05940bb9224a5774a24383517fa2fe072a95cc6fd2547164c95152b78aaa155c1c252b58c421a92918c5952461481e1e09206a42b072c90a83d6a56711ac08052b18b1e46fa041d18d10d5)) (q (ReplayFast.packedGroup 6 0x462233ec42f0cfa11c2399c1bb06024b1c1c283810e6647da9d9c6e50e794ec6426920324094ebe0dd81e486071d8c445418983120c0a9d6c0a723794eae3ca880d1a114ea6426920322dd4e9e2788198a74b14b493f86d102c249640c983ef09e210829d1c71f27431b9439f533b8d7e4cea324c64908da10ca971d2e3266e1ce2426c17b0331209e20384628c5318a4413884ca577188495d539f8a6216ba9cec5310b4d4e6e0bb81ad0391463e8c784d2a73315cc2ce81ad272f20cc8db81c8a72b48ec2ce5393a31a20d42ce539187e2135421d938f900e206a9c6c22f04f14e2e26a918d271320d42cd47fb8aea0fc43fd84d4a70f118434f87618ec221723fbc41f0fee10ea9c2c187004d4e0e0ee81bb07914e0629185a0a6ff0eac0e543038606057a9bec5f707fd020e04184d2a6f71c7c1d5917ea6f310a423153778a92118a9bac60f047d4dce324868ca6034c040cc437786ee1f829b8c7230e99473e2bc816525ca0fc48e748298eb220a29b7c6fd0e954db62f683fea6d749c44118529147a4b929b4d22303254d9e05080d8a6b3188421352e990464ba49ac83ef0d7e138a9b2d2170b414d663108710a5e746dc41985a0a5d31fe441186212533107c94bc4ef0e1d4a4e341928b8e461d22941d2870e9149d62148460a4cf15cc9af524da4b2496c0b783fea40f013c1ff51d1885a11ca8e7d22309a946d63388460a36317b41fd51938082011426e406580ca144a8c4c57b0b4d3dae21d84611012200a684c58926b133be32091b091031224974484b90964a4a43ec58724e921ee2c3926690f3161c92647f18bc61fc2105c20b239d21de2ca91929033130c40c486f8b0e4622436c1b5240d219e28c8d0890b70b2c67748538a424a5a428c2bd25e521262c8928a908f161c941421d8bce0872421c5872531210610991d08f6b084c3da483d84923daa17dc20d05f520be12691b4839b16340e64231841208c22d0c5870b410bf610682fc85ff083417f4233841208ca11ac20904690a06105828084fb082c13e428384160a0a1fac3e507e9086e103821a8443081c11044638b12118a26bc4c309ad134e26184d28b3f161c2cf473f8b161cfa0e8c58d03a107262c681c8839f16340e747418b161d0239ec58b0e791d162c5874488cf162423344618b121182232c58908c9087e103821e8433081c10c475d907a1d723fec83d0ff91d4e4338752904f21e4413479f90f21e7a403c85b100d1dce42d87728f63216c3d8477790de1dda411c86f10d9208643e8820900b21f440247e19102208a0aec88102b910ae3f0842a905b1f84429472190a21c823bcc8510ef120ae43b882a8edb21dc3b6472190f61c822ddc8470b7520ae42085ba905321242dd4827908616ea2a6c82f0a992096416854c904720a42a648219056153227ac82309e9200641384f48eef208427a475d904a13d2215c801085505763bb815c80131d7400447538ea600229b1c6e525a71c7c0da92d28b33161c2cc536182fa072e2c681caa6bf148c2cdc5870b354d760c081de8e87162c3a1516f8dd245ba8b6c58d22d9486e2c9921aa4f3163c93c535b83f24ac2908c595242148662c992188f4f082c3d351f7842647da8eac21123a9482e109920aa35f084c8d752df8c1e466a8ccc213233146162c991848d23084c34843fb87d20fea200c3e908011af626586bc82bf13340af422d841e08b211ec211047908fe108823e850f084c14345ad8b1e16b22d5c58f0b5516a62c785a88b4f163c2d3423b842208ea11cc211047108de108823689c7131c27144dd898e1372270c4c709c110ce1f6843287fb0fa41fe43ff87d20ffa239c59108e516be2c785ae881f0fac207428f84260a3a144c21305110a36109828c8517084c14544758b2211d2238c59108e111de2c8847688f3164423c47518b261d423a4c5930e911d362c9874c861f085418741e38b2a078a0eec59503b945c62ca917083bf16540ef41e18b2a07823a5c5930e951d3e2c9874ea58f0efc96352b98e464b7a930c3bb2571476637b9260854b084c8ec4259854a09628bec59522f9342624a8d0883cb16540f2535983921524231535782f6458e2918587033249cc8b153558a4645ac9a6c787107d4cce0bd832ea4371bec90d52878db21b2c923527d8e4628fa26dc62709b548fe32992a8a45f165491f520f8b0e483a913c58f250d20ee203918708421fde3fb88048ff7489c20f47818b0e48bc41d8837107a21bc439878126651e162c3927c89b7131c03e8529269a13cc27781990f061e1442d883d0ff621cc211871107de1afc26d535390b613bc3fd84248e1b020c38640ef81de03c401353338a5201f43139332a6a3060494a459d8b0e16729a7c6e90e154d3626385290c4e4d2c38784f110e221cc42d883d0ff61e14211819107de058426e534b8a5201f4313934983324d1e901870ea68b07ac91853438b1e07ac90846a18e2e185c35053418b1a05dc0e5533f8c461e4299ec1610321484e90983d6a677058492d533989d21e4299bc7270e4a17623fcc86f0ff14cd69398190a663196c99848178a4e06623f7c817083d1e3e3f7878ea37f15fc8df5333947a0662998c6530bb10bde17b8cbf265f0e3c65e532d88fa33aa995c70f10d221fe440858b10fe1cfa994c58f24311f2e43387caa64f) (ReplayFast.packedGroup 6 0xed41c28cf30aa60c246778470913b227465f4941893202e4437489d82ca51dca1b916b106e49c41aa94450321226e0048cc8869b2da456c8009197e335c1a6834102ca15dc44d8947128a33546808d0302f61ba49f28723244a1df435f92af0cb648fc9518749073a491c19582f923b1226e4a181ed07b6226c44e817b197522762bb92e524e220dc2cd84991281226e1ed889b113a301c523494382ca15dca3c8bf927ca1dfc8c6865f09aa0fc45fe49418cbe33c44a08943180f48fc951434d997e33b41a68c0699db51746814c07997e2da40048ad919ae05942bb83db2572336c0bd92e50efe49c432f878b231a20dc67884d50b36126421c8a47038a07b40d68c0699af05942bb8cff1a0e49843918cd702f64f94912877f24e21afc3c5918d106e13542cd87390b0a33b424c8439148607140f681ad180500260048cc4a60b46049fa5237801a022a5fdc51d02ca15fc0bb8a3724661afc935834d19ca24ee49d93de801332fc5b4800906822fea919c177035a14740b28577279e135c40a881d236e1e3c91b81c899cf14649c84bfb97f62b42602c17702ca15dc9f292250efa1afc8db926b27ea47f46734a4582ca15dc5238a4524492fee0f881f90cde28e45fc817b0a3a05942bf8577180a2fec98e9485110930160bd948724d528e628e81650afe15dc0d681771472301403c93cf03261afc938926b0f2a512a602c177035a14740b285770dda50ac1d8879322fe463438c92cb09ad28e651c86ed22d24b543c98a3b231a4f74935466f8afe07c43378bf9180e1c8ca2e9307180919be0b2857f0aee07e40bb866f260a4f64394872319b65224919877ca7b305dc28e81650afe15dc03c92cb279d4c1e28e81650aee1ba496592cca60b147451c8a470dd24b34522c723259519be0bb851d02ca15fc2bb8a450cde336403c93cf03261afc3be926b236e4fd4672466f835a14740b281f90a625174337930719e233de1f88818948b07e4522945d148d33468c0942a95b7101c9ec493b8f2a49c4942466f8afa169c23d84a500f233dc20393d480130024662417580920342004ccbf0682520456c8b6915b600245684073814e009a004ccbf198e07b48b5883724e24c140b28cd1291215dc41a918d09aa0f943c588330b0e06540c8817309e605ec0ba817900e624ec0048ccf0e5206ec1da838703ca02ce32391f6801348e42bb84c3035e1c7c0e287e10e7a02e405986710cde0022982d3e5147133468b5857702ca20d48c684d70d7e20dc938880503da1c8c0ca873902f650dc2c284a3260a33444374adb997e07f4a3e8adb19aa34049f2920110e6515aa3ed16b106e208c65f947d15be2b4ca2bc6e906aa515aa3ec10728fa32faa44d3e519b5521e35f922499a315240d78ccf24d61614982844119a152169388194a8fb0594a3e548382ee21f2383c6210e0d52061ac8cbea8ff0594907547da86e21f2a3dc36d072d51e60bb947782ca21f2a3ad3c508cd51ce2a985a6a8e34984666546f904645baa36d3b5106551ae1f6856aa8d351642ce54678ade166aa32c68308e1518e922916aa8c31afc935545f87061d0aa2ec3db25711cae302872aa8b714440f2537f80f218849d85233a47246dc9198ce7036a4dfaa2cc3ab036a20cc8db9360a8af4b8462f54558ca202b414554538fae1f543cc9451910a48caa27c1b5075e1c7c920544d8dca1c2aa25d3df199d51262f894478c821762a22c07718bd510e18094418e5e0e129f9c0df27e61192a1fc303033150f606f811ca877037c0e45439845e0cb29efc1b527bd50de0bd8177147207b45fc4ad9a86e2b642918cf8a86f147428b8adaa6ab01dc9aa543580ee4d5aa19d13109a24112342c6870d0a1762a18c5f307fd508e3a4874b0cda0e74a118466a85f06e407b81dca85b188429286e50852101c3388461284a2032a15c1ad22d150a60d681caa6f705f49bd482781be209a9c7c4d3271e1112a13c7e110054ef6406888527795096411870ea847204c3cd81cc8ebb1d7443954218dda507e3bb8884a7f34fe40e445f78bee0feaa0ec79b10e9506e4399419a4ae1672a0bc8230e1550563978750a827151c220523f8cb648faa08c4290fc1503e02583fca81b037c0e6540b880e49d2a04c56f0a2e12441f8938aa7274e4c26b54078be61002a02c067047d500e3139204a803049c23953ff8e464ff63788748861b0c3435e442b81723fda004c42b00114fee2fc8860a7f313c423153f788fe49d29fac3ab036a4d829f9c54903914fc61ce874aa7df0e743368750a7db190433553eb87de1afc92c53e9a4e6499a9f3c0b927814f960bd92e4a7c70f140ef53e1901e221c3a1522987e215d491484d4a59b4b3426b53df875e4d029eec6bf09ad4f6e02583fea7b3162c0bd86ed0eba222439e53d788c24a9439e53d582ee037c0c993d3a4e24eaa9e8c51103bd4f3620380df279a4eaa9e7d36909ad4f363fc8424a347109c21284d123454e9e29386bf09c60fbc9d38420a6f706d49bd53c38dca4f0a684c17701be34229e5c52707e205949c8854910314f261e193c78e5e1d2a9e2c80f0f2d4f0e338873ca78315e43c58805038a152421e53bfa4460642182c6f9060a1af29dec4612777151c39e53b98a961cfa9dbd16101a94ed68db9239246748cc8b444f589ea2fc421251898a56))) (q (q (ReplayFast.packedGroup 6 0x3eb6391822b0e7216e4154831d25461bec37b82af24c20d54889831b05220f4c8608fad0f461f741cd947b1faa070c81f4fad8bc2088410d8039006a09447d645b9a4c24a8c37b86fb0e4608ac1aa91132572198431887390636199c33486dd0e9a1904a02886105220f4c2dc911721e243b485c904121dd445e17c838122320c941b691168b730be41c0926125461bdc37d872304560d5488992b90cc218c439c831b0cce19a436e874d0c825014430829107a65344a6685b92977536486f45b985220dcc2dc94bb222d5346a6890c10b7317842dc54d1a1fa534485f54d9a28653462f385b986e60e5c2dc87db0fb247043d9822100020a0aa66c379064a445e4b8897322e5444e108823d003645ca2dcc5b90b660dcc1cb87db23821f2c110800305fd41061b683970bc200f44ccc7db23820882115c2f925461bec37b94d122e6533418d822a924b0dcc88c422ba99a088c95186fb045616142c1822910c20be495b857f0ada1b8495c82ad056e19843188319124a532c4cc836d0bba1ae41b98fdf222641040e1803302ae1344431499986da0dcc88b4925924a26544cc94b7131953362c182f90e461d3495186410e6e199ca0294b92999535e490897f296e2602a6ac97b13124fd448a54d380424aa2a68c5830e6e533e107802300225336190835702e1532e1b68373222953263ba883ea98f02e409151ef8ae652da8b0c29107c23f240f69161038247baa62c4a50b4d530e0fb9328a76f190414885930cd61ab4a5e93b71f913ee67dc82991f6953062c186d90be64962a5fc379210d3016602870ea97b193414454bba1c20c9486050bb849a42eaa5bc5210c464c9c2ce44558c82115406881c1296e078aa5cc023004a4aa2a5bc0f50d195016008801325514b56307940498071cec60192d493e327c424c84a3164927c64fb849713e152d6290859ca5071c8c2c19282a96715c42cd54b18ae2125c2cd40f981f203dc01354af8a46127c03c85a124e62132a56c5cb0ba21a32a55c6050c5e16fc34654a9847e1bec3078750948305f4374852107622904a36d46d0b394a0e9418738a6cb44d409f8ff0a677208c938933a865b148424e9365251d0836104820d0659529e1c08385037e0a2a2a0c797101e1e542c680df080e1ddc2a08462832b14a40ca54a58a5615ec2d5537f8a524dfa99dc529267645baa51c54708c14cee99d8194a94315542ab8386a8bf0ec4a2f942aa2fb184411f4877a2fa52840f288770ace103423954a18a1e062c239949f8862009aa4ec56703c9526e1ed9094a91b18848ac40efa91a03ba941c723247e4a0a077c0ef232352340f181e103164642040c0850102009a9f4d3e925c94c1e24f9306a933148c2ce549783da0ed41f0538987e215bc8c3880527115256844837320f1524e1da81bb07091136226940ea92306ec0f05463a8c64d8290bd16f242e1e12a47c40d01e611ca9c6c617271952360db818703bd4e4e2b79392a2f319048bc548b8a2e15dc24c80b90b3621bc41a94898a92340aa43c47f290b10a42325417a82e1e52a40c72907094e160c59384a36b124c214840723694e462498429272150de2be9436a4a3059428e81ad24a151f625685aca8e305ec0bb8b42a7a31ba43728b98a4cb4f442d584fd09fe49923aec75d0e1d4f462ab8555077a4f441de874aa8bb162c2c48a7ea8af13f43a5544b8b124aaa51dc57d147513d62c4840709e91c3628d870d09ad511631090b2a62f15dc0bd9316a86f12cc2d653dd8a5201e4426538f87e242a22e7c5cf0cd54b162ba83f1271d49460be925126c1430e20392c49fb747043b34fcba35e0ae27e4cfc9053a0a641518fda9f933f247e5829b21853f2614a82a11f914f669ec8c09075e342a9ecc3ad0762302a9eac17724a24d029e5c04f10c14c1e03c9162a5ab1bb458052ada55a1c3a962c07927a9403629e859c9f471d0c91d859a9e8705f40bd8aba8c0f182430385129a0f14642928b2d0a4637d2681c8050881340614c829d221933fe10d87a107351016202859a99e31b943748a6499db05ec0ca4ceb87e2135266bc3b11a25335637286e91b15301e3858c05a42e166a601c6e50dd22c0a600c6e50dd236425fec529104649c438784f303292fee06f894697f300341454ad98e52290c1c44a45895616b2521c2af0335290629f853d22fd28ee25885ac94734ab498e4a17883642a24a3cfa31e860454806493b8946167a44ec573035a0a840e2400980123312337c0911e810d3691f874a80132b4465f834d03e207e45b480090cde24ec44e8a170aee197c5fe80b9092a4f2a44ec57f02ca15dc0bb947117f648940bb81ad0a3a05942bb86bf24d6251451d807903261df43bf865f236e1e2c962889c928b1b940bb81ad25a924ee28e81f103f224ec51c8944927715fc28e81f103f224ec4a2cbf902f6473c32f8bfc927705dc52292330d7e30148fe8cda91370ec465d466f8a3a05940f881f91486300c0bb92330d7e15fc9358ce31276341c930866e869b0d34568440590fe20ca1a6cad916d232fc1a6889b068210124a1c077032122765fe93df19b910162c581650aee130c65f889d128e251466a817b0dda4f94912877d0efe1afc8db881f0f162014a158405180207b432f865b148233ac05c81c5035615240d7844119c211ec241872924d6) (ReplayFast.packedGroup 6 0x4262496c0d103da070418a83808e1b1c8c39c822b0e1a0c547e648af925224544578881139d1e3e294857702ca135c40e87630f1e4f940e280b7114d233645f88bb119a2244440c0df110124ae4c088d513aa24047a1931e9247216441c470d8e461ce418a801901ee08ac1c0893f22220dbc89e45c58b06161443040198426083c10885c504564a8c37d86e125720064491894f05be0ae41f081f9026e18bc13c870d0b7224c4495832d1259253e49b8923042608541c085d3041e008c008801f0b8a08ac95186fb0a061444391874d0b263f344a7866b22c204f422a494f8022007c2c280d89247084c10a83810ba6083c0118011003e4a8c28187230e9a164c32f868305d610cc1f081f303da07042b5858302e21cdc1904019a5461bec391874d257200648238213042a083c115894f12463f3449b401986aa00624a7c213041e004400f82d9057219a406949238022007c06840198456084c10a8381041e247400c8923129d00660088211042a00647b9835701111c361098215070244ec887836f129d19963108b628b7316e4128824b04aa3d8a2dccd0504a6091c7b840f78e4631dc33285bf0e9a4a8c37b86fb0b7226641aa870d07c2143428886db0e72154c2ab857f22e648fc3468357124203dc4c8920b05e30bc46444d05a1763d9a644d0d705463fc2178c29d05423f4a07bc1fd05e2079407b828a8e1b1bec37b864122e61c32630cc61052a0a748654c61a1aa0a6488549998e464a7a2dcd2a30df61bdc8b985b8927b295c05c8d408b7326642dc8c7719121c8c3a692a30df616fc6b684fd298224f434682e518be17a411586f70a1a4ae493086db06ae1ce42a985f518c23e34a5091f708e6051c6824f8d98be3e341878017001e023c682cf5f20e609148314c6198be189c6308d049f1b317c1908ce11fba43747b9cf8d04a6091c7b94f8da1f209147c64fdd8082023a7ebd05b20de091c84c4999933235b639186ad0e99322663b85bf25461bec37b850d0e461d341489179247e17c439c85531ada322406b4fcd9f9a0a641518fdc9f9b431414d8fcc9adb17c42df85f51ada3f567ea90cd05463f9a7eac29b05323f4a7e8c29b05323f427d6cfe3054643226b6c7230e72154c14892a30df614343a691f705161a340508473133233760a48fc7054641a2644c9970d1931de95187230e9a1904954493d87a60b7c0f98008924743641b790c48b734a8c37d926119b908ae951926106aa35b42dc87230e9a0be411586411fa916e617c83811f5a254417c838125721c8c3a692a30df60d54823822b0c821c347d6893d0b724a7c286926112461ce4a67857f0b0a48fc1ab868d05e231dc7eb8d2898ef322463b8c8f19162d646468ac31fe7125c0bd93e885e3035c1788fc89faf154c4c889971a4e188c878829b1fad265e094814108e526461f08fc9027e5002491c2f907024ae4391874d25461bec1aa9047045619043868fad127a16e428185930db61cdca0294b92552248c4cb89910cd64edc35691609323197c86789909f5b1c8c3a686410b7208ac951926106d6437c7d68ff3295241f286fc36b0e461d3432085b9253e08ac17c92a30df6498436d85f506420d541ab8ce1047a41f41468ce3801a00740b84ce18016005c0b8493d8e461d3432085b904560be495186fb24c23f5449e907d19bb0d5411c493d85f21c8c3a6822b0c824a7c4908fd507021ab495186fb0dee1b8495c893d19ca337466f8ce30cd615d436d87390afe0d5467094b718bd433e3119102a17311fc9c4507d86e60db48764d6d8df608e2667c97112e64aa22dcd2a30df61c8c3a692b90b720d5482345b986aa4a8c11587230e9a190438685b9064a0be495c92611faa0e046b694cb199e4106892829921d535b6192836d18ee25c44b98d6f247e188c6b645b984564a8c37d87230e9a4ae42dc864120fa41041aa870d208e44a414e90dea08f1aa431850418b7241f4391874d0c8208ac17c92a30df64ae43568fd52082501482340a583a60292820c5e90bea410283ec7230e9a190494f822b05f20f4c4908fd520fa17a42fa85f32976445283ed2a30e461d3432082f9070208ac37d86f725721ab4335893d29960d5431840a5814a03ea49ec93d127e45e2823c3550c6208b4820d1150532437a81fc021002603627f9c2130c9a534c146492187a60f841ab80088b7316e411592a30e461d3432089211fe60b943868c5f048e0f7c82e49218e461d3417c822b0b7219047ea892125463fcc172870d21c13fce391874d0b721ab411589989fab529ca5e4933889e12f2497c92f0c4224ca7d6c01900364aa2490c7230e9a16e4356822b124226661aa82f092430a8c14c8fdf027a41f22dcd2a304560d54391874d0c8216e4386c5f5280a08b22dcccff18be44ac14e90e0864f17d4116422ba5461bec37b86e10e461d3495c926107a60a4411587390c82199c33486610d7e1b74a02886106360d5431885b904260aa4157917306ae0c744cc870d064a0c9c4908cff125222fc98f88dc99ff091c12590ce924344a482390df22863fcc12185e7038633fa386c92112fe25ec4c089791186188c2ba870d02ca23924ccd26125461bdc37d872304560d5488992b90cc218c439c831b0cce19a436e874d0c825014430829107a63eb487d90fd217e00f42f3899928f5)) (q (ReplayFast.packedGroup 6 0x16541d083a317e9176e1d883ad185516c62c9859509b3347460683af1a710a0602c90dc84ff0eac6d0421b8c1e08ea046c6b905f90006148827f00020234865802f04321e7c3e0821b05aa35b4796421b8b221654083810f21e10236000827f0576432c82385db05720a441408ee51c4e136414887a71cea16c4769803f0b22164c2c78595011a3c7c2f0821b0f3a1e7c3d987c123ce0dac1b9836f1df63c2419e83cb07a60b4c34a869d12663c62046c06304ca02323d3c5910b2a392a140c5910b2a436c1408ee31c4a1e9c7258e728f4f436c2c885930b6246b476842818b22164c2f0821b0f3e1f041408e150f4e38242d891ad1c251e9e2c885931a0a16442ca82d5020e0402140c5910b2a1e9c4f08e4b0bc2086c3cf87c105021f2c16949e18b22163c22786ab027612f2140c5e104361e7c3e0828105aa1f2e34e8ee11ce216c476647a78b22164c8d64281820e0a022edc00121960a441578e5321b639442f0821b0f3a1eac2ed8f731c79176e2c885950bfe08cc02a805b1c5e029c08245b580be041226cc1371d45000672d82af00010a061e9858f0b2a136408982811cbd13662c785951d420a060d18202819f0cd41e740038b2216548784001a19609fc72d8e79052200043ce87ab0f660c5c00180cf08320a0422784d8850316442ca8ee10c7e1e9c1408e71012a001486e89e11d9916ce31f828089b316442c784b70bb61a5408382d4819f39e414885b50d36136422780cf0b6516d614885b50b22163c16a81070bb616cc244849f1be6198c6f345db8b22163c22784b88b6716442ca85b28b6b16442c78595086a136416a8107097212542d9cee11c3e18fc3d382811ce202547b144d98b22163c2ca86950d3612dc7708e1f0c7e1e9c1408e71012a04947b14003800618fc76f43178096114ca1840018432000410d40038b22165476f87a7050239bc04a800521ba278476540018bca179c2da85b30bb600a400080030072136414087b70f9639f47418f13062e3bd41b982fe9cfb114c1ff4e79840e0a443e187bf23821ecc10e82190436000401c85db0b661794157828109b33b7c73e8ee708a613649e5427f9dde09fc1538e5a9c0b016c86e427f9dde09fc78790cb1c0a1e743d985910b2616547e682df05c20f74080928d05223bac3d38e789f9b164c2ca8fd7079d392e092810084ff09fc1548e4a9caf0eac6954e4b84fe0abc7204e33868608fa13fceef21960a447e68e050f3a1ecc13f8eea9c0b081c148821d0432086c01780390bc2179487d82b51c96381471990ef1cad2f9e6438be70752324a877c4d908013f367e690eea1f3016c1194fcda1f216442c9868f05c60b747e6510f8b22164c87ec6ad0d1d43ee15a8e50a1f316442c985950d1e0b8c878c1011cf143be15a8e52a1db0d140ff50df8eaa08ca6f4cde918c943763008232a1b716442c986a90d1d3f5e7eb83cca1b316442c985951836353c06f8a5aa19f16549ec50cba08e3b0a862c05b0bfe08ca7b9c5910b2619347b950bb814e1a4283ec1ad0ae60712823c2b71cb53f5e2ae855b1fad3fce0fe835704013f8e28b94669faf0c041c44fcd944a3e362c8859517c6037c6354f738c1e1a4a7b8c3d51e1d3d8e02f80fc9bd3164c2c7859518ea2f8c63792ed16a935b62c885931a0b1a543474c898c1e475263bc03504312786033810493bb14cc2d549d5805e457a4e7c647055247da396c6410c1e1aac39649c9806a457a4e0c05b0bfe0b548e28232932314cc0fa92789303101c242846292fb270c4e08026929f12442428de8927f14b42c189318da24962497c681081611c2496c66d08f110062f68045080124ae241943c9243146496249078a3e12142cd49018a3e168247cc0672951237627284f10b3649140e548bf8ce246d437693e0913301149b644558c8e17d4156866a84570aac02480d881ef188447e401986ae08ac2c28583003203dc00985d10042170c391874d07a6115444c866b01b200243568355051608b47e448998456160c00c80f70b0a15fc2b692a30dc24ae4930866106aa22644b294d7117e274c469947f11f922fea5b892911ba51fc45f4899930223544ea89c913c224047f989dc88ab08ac2c1801901ee009400981710e6e16142e885c325461bdc391874d24c20f84356866b05520acca50830f064108ae1ab84550e461ce42c9801901ee0fb495185030ad6004c2e880250042170c00d822b0df61bdc3a692b924c222641878999120e19ac18d8355047a411c0e088f907be24ba47cc3e103da034c47c49078b26006407b83ed2546140c391856b0e72004c2e880250042170c115874d0d5a19841aa828b07c22484116892d1f9923e614782b891331c8c94f87230e7223e435f801901ee498444c870c91f3006407b85d10e46198418a94a691334ae42c9801901ee0fb495185030e4615ac0dd84550e721afc2e885c304561bec93086950cd60c6c1aa86311256006c11e86bf0dc20c541c082a907c222640fc832d11f12266009801b011222642dc8f7321b5226644c8929120e237491988be88ab006407b85d1004219a4145845491f325f446888f9262e2742386c9d312fe234c98b88fc88ab1c8c39c831b0cd21c8c32f8593003203dc1f692a30a0615ac39c8013004a008437d85110e9a1c34496831507021152497cfd7125e) (q (ReplayFast.packedGroup 6 0x16545f48c3f28da35f26f4c58f0b2a07fc1a28001034232fc2ae855b0b262ec41c88e411b352fa628d86e50b2a45ac41b88230e1e2fa4520862718f12fa63138be89137164c2c785951bb2374c61d8d771482375a2d8ce97054238da284ca6d07562992283c55d0ab6141c44d839d070e16c41a08e128a0f00042ad8e91139e191c8878289294e0a2c184800d0042028428385091d6e39b472382a3221e3c242c885931986333422d86711e021ad466445099d221424000910f0c8e0a242ad94a706120a2c00680210a0e02847318e5a8a0f17d4283826b0459226e7488f0e8a1300042c9859517ee333444d83af1bd232f2283c6470426141c28482590bea18542ec4e918b26163c2ca8ea907ba43b41e74e8d842a084c1c44a438142290a417c209105d3a0e2e3828a9cf315742ad85930b2a033c1c24ad98002317c777829d1d85068673c81a10aba156c2a78739062a0e240508ad89cf30f4c2c98595079a39e2740c01101b139e673c8f0e9cfb01241934e7987a616c273ac5ef1ce701241164e71a3e631da737c1310201399e30582389cbf1ae417f4e41879e0e1271dce5f1c820a7471d4e5f85460a847584e1b84a20a7c62f4d05806a34125afc6e526f5068675483d30b1e165470f8ea907a6386c77781a11cbe38b472d80010ab2153c27c8b5f02923c747338ec306320c6c8e18e8d1e5e496c78b84570386134421c8bba9ccf0a8c62f8253048a3ca476c8b3f8c160e6e19a823883430f4c2c7859503fe0f4c7878e5b000215742ad8595068a06841cd8e8d070a070c1888b3f1cc70a8c7614e5f8b1e16540d181430405386e7b88e5b0002153c27c82a118be397c76183190636470c746925b1e5e386c78b4e5f8486093c1288ed91c5a3ca419a823c9caf06d49a04e538a4a42e2138c5ef04e20996021822c847b099411e4e4586020f3a5b5c5c70cd52cfe59f83a516d5389618d87389c37070c2688b6e8a1717942854e0f84823b0c12182511db208f47944e09806a025c682cbe7044127861f88c3a8737164c2ca8e090736176c3e5c27f18810e6e70485930b2a307c6bf8283875e359211ec60b00c608f2000c9e100020a0c1cd8d050aba156c2c9858f0b2a153c27c831106360c6492d87cb070a384c7638f0b1d023bcc124824b0d72055c70d8f0508023bfc01d84d10bc6304c6918d571aa24bb443147cb8b2616543e54d058482164c2ca8239046e182c03183111a0a1f2e3e583ce9a0b15742ad8e2493c30d04682439b850600044f0839a9a9705dc9a4439b80020a0c76c82411a9608e411b860b00c60e6c75f82551c1d0e6e1208251049e0e6a6a5c24106820cd46f485b11d6e09441278f0505ae386a285c03504410a0e6a58eef0b22164c87e8f2d1ca60a442ae855b0a0e1424285854f09f21ce415482b5062a0c741c385b11c8a3a0476e8ef30132070c31f8373050647341cc4e5385523f326a5c5910b26352c77782e107be4a32728c60f0471352e1a083591dde16442ca82df05c20f7c0808e5f0b22163c2ca8d4b21b219c46088d491a2229046a64e4b8ce22df271ec311070938be03382369c4b0e147098e1b04aa3c122d8ce250b26165469c85b11bd238ba6a5c5910b2a295c60b80df1a9538be7138c0d074e3022713c3a907623432712c5930b2a389469583a9181538962c9859507420e8c60d4e138b2616548678c1b1cae346a6f4c55d0ab649224f0c2431d8524ce1b98b768f8b018c11d439b847208dc30580631c490dde031823685af018c001c60b047500061bb89e105ae24cc1e9829100021f743e282d11ddd00061bb83d305220e6c16b80030ab6153c000831f0e71000600081c31d1924ce2c88595020e3e3487842d793c224cc1bb85910b2a0b7c1ee8101144a3e3472f400392660ddc1e98001052216442ca80030202041c16b82d10f86470463b83db1d210b5e1ed8e96800700041bb829100060f4c16b8eee9adb19c463542d7852247743e191c118ee3b0a001c3d31cc6399c63b879f0f820b4408c82d71ce239cc6b680031ce935b62c885930d561a3a4f0c35506ed0b5e2c8858f020e046473886b1097d000e1e9869905ae041c001493386ee0d542ad855d1bd20e14180837706b2164c2c7859517c631bc63a8c63148231ca3e5c3db1d511e9e376937a86ef384c1bb8933000202c43e582b913c235b478785950f4e2f8c1d291fe9adb389c75449e18b2616541bd83cc8f970aa47e68e2f0aba156c1c387cb13c235b474f4e139c26319a717c2db16be3aa2713c58f0b2a387e1ad81fe93c32d7c74f437793c2387c633437586ea0dda709c00112663aa45af82db020e384a70fc00112663aa45af82db020e2784709c2911dde3b0c8e98c7693c315742ad8d0513c20e147094e098b2a382470ac3a9074e0e8c60e4e098b2616547044e138b26165478790cf1c13306c1d28d1a9adb16442c982db05c6052409887cb0d1e3c247808e6d08b631aa682c58f1d5216548764be79fb602fa5afc58f0b2a08024f0c5930b2a0f3a499c55d0ab6164c2c7859512660c441c283cf068a07fc7544933844624cc643858f1932164c64f859517d24bb45ad493384461654499838f167a0c642c7859309f22d845b3944f0ae215bc5ae8b5f0dba4972499c22318c91f2e2c9859517ce164c2ca87a717d20ebc64f47a78b26) (ReplayFast.packedGroup 6 0x4fac20f54d1a1560d0c31b54cf832a53363f383d6a76f14a437283a9276d4d4e1d48d2aa36342948d890aa9a97352c9a98782a34f1a0c2558a45234e169aa61c58d298513ae2758820a997491c3a454c58dfa1d22a61c42901be120c89d81c909d653064108792a97714a403c8621240706649018708a94f17a4317547b8596188c8b0516f8852432a0cac82324e21f5478e916f032a4834195832f0d72055ca3d549f87520e946c8545187425142a42cd59059631baa3dc2ff238e20ba3e4c3a91ab91ea63d487c905fd39161c48e45070d519e1d28d14a21f46dc91c910ea8cb4d8c6ef529d8e124a7434f5451874a35aaa27cd3307423492a21c07d03311c062e585d50e024372a1ec5c30b9618ba765c5cb07d617441f68ecaa59b146c96649f3958e01ec4f95425a4721d0a9fdc05127f5504e313807b1f3d503603c8f60a80310a4203877710494fa62f983faa7c71b9438f83af265518c690d8630a7b34dec6b553cba8a60ec419553b78e1621a48db923927724d02956c6e52742188c9564069846e08e40348610a7634fd464253a9815a0a3a2e7c5c10b9d11161078213057110fe21f853b08894e4691c93a0a7174e2c1d783ab1b214e2e6db83b11ad54e268b7941d27e94dee03b93498c463cb299cc2a929414c7e323828ea60b1b940bb934aa57f05dc95f52f381be118a284c509075e0ec452e52eb8dd21b9464252d38a3614a459551d7a3ae0e52962c33d061d4a960bb943aa51f1bf43a744f989f215aa946c5f10be6138a93dc47f2965499614283868b770cac19782ff0c0616ea92ec79528a14336886829d219910362068478a4934c147b552298dca46b2905c495080e44ea041c6270aea0fc404151ff8dca4d2a8f9c07914b9195632a85d8a3cf0fc48a7518f89220fc48c7859aa3b3130423a51b38b261cbc8d98386a3a7018c11f51cd95b21cfa8e2c571293146b60bb92d29eeb1884a124e15874a0e846b84c359c2a3dd461a5179875221fc27491aaa2c306d41d09339222d452e42882c318bd44ee21480df03924f14231512985960b1462f5113a36e48e48894197844605ec37488230faa065c8b7832b02c21afc17c8320a22f06d41d08cd2a22b14f4a09487f8dca0ea41eb8cd30fc6152c43f51138752443e9d0854b268143f61d192131e0143ee1d081771cae460490650f5a36e48e40e6854b274143c6294870e9a9714a46a550ef8852101c7ed50ed8dd21b946bf50dd87d6132428946658c4e199286dc5710b31031e06380cb004d436623e8491178d020e28d8082a1ab0c1c0af417f89ee14140d4415f82fe057a867cf952296094c8704f7587423dd2865c4c30aea2082479c8f311ea009a85fc8e511c6009a85cc6c30d820bfc2ddc7570b751c2638484e70e21411e37286710e864a94a42490d8aea146c31083f10107020c388490b921624340134fdb8dca1c7c33893d69faf0e8c1cf8b989fa3162c91c881f0a864e827e6c4ad0b5213ec27f84730ace07727d6c57519d5065e0bd86e90a52208c93887d51e3a065c197861700de08bc7c6c22304f13dd61cf83a31851333e37e8cce9383092c4e04f738ae651b27b8c6e9296d3dae294930a9ec714a49d44f2f8a3e4a3a796c529276102a62a980a89e53146491447fb8a321fea71dc6471c75176e1d385da929f12744a74f1f8782510a78ec52924091316294884c82bb13140ae4ee18b263b8278cc57d298908ae050822a9e2f06349f1421d877e4baa103c20704393c4e15487b49e1f145c2b7938a9dd706047754e138a56384a785c53329853c260f892649e0b15fc9ce4f018e3e0e8c9d04eff8e524a7a77dc30923b13bd633894a30e813bce23b8475081a527a777c599093a20e442c86a69dd707a494046498ad602a605486489dcf10a47b54e93893211147498fe29dcb06ec2ca87290b0a15aa771c1bb03b9260621489809dc313241f585350de2144a76fc479096d3b7608281509db714ac2bd92589d9b0fb42e883eb0b9612b47664ed9817a22b2769c89511ea23c405d89209da314c42be85aa9d9b1a2c2384ecb8d1611e2134c26904593b1e06e806f0295235631088d49cdb25ac41ec67112dd16e62dc8e6d107a42fc1278f749d7f3f447d64eb7875e3ac639f8ead89e6072a754c0130042197c06c437d86fa15aa751c4951241061637e81849d431ca42b54e97875e50324dfc491090a26fa749c80710713a461f683eb28c939b62dc8f8721aa091487a4e6384d639d2723c52d09b9390629a84c907d61bd40c2c1850a2538ee154866a9c6f26841f889a89c5b27341f889d69c3f15e429381652721384e2bd84dc9c1f14cc90c4c3f987e330a6f4c3ab262136863c2923b263930fe06f8a3697d34bcc0e74ad98a7a152c93d4a398a5228e4902489b9136153c1aa850715b1226e283889b1d8638b41278eee9137153c1a085071c1e3bba201c04b0be6100a2a7c5070002068465f854f1c76226c758829914863b6a44dc5070002068465f854f1c76226c14a8a431d59226e00081a1053a32fa2a7c58f0b2a153c70f8001034232fc2838e970b620a545218e928a9f000419384f90002470c2a7831909ba0c440d08cbf0a0e163c2ca80490b6207fc1af83451136163c2ca81ff068a0d7c00081a1197e15742ad85931bd22fa45db83911c8236825f4c56f0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c17b82e321291b8e1c78d2a846b1b8c11a8627170e558c8bc46e3846a4ac45c095650c4e14942118b868d8f50643f544238dca0cdc387853d28350cde372932a85fb45d4a0e9204846b189c381823484af0e841d28b88846b1c8c859921b0bd218d202ac055157e01543e492b1066e14943138235035a53acaa78790846b1f24958862700aa0cdc55095671549015619b8055046a06b46558c74846b01543e492b1066e2d9c372911310d24a445b1405582ee1c0c3e492b10c6e15fc19b85250c4e20c403e934b240643ec0cc8f2d0dc213bc37386e306d21df43c191b70f622fc4212842308f616a427f8055035a4d041ce935306020cfc1ea822f04ad01562f18f5f1a560c0484c82fd0fa21f1c3ab875f0fb21eb4363839909a20af481d82571fba015411a47c98f922afc3e48aef0c4e1f243f883370a4a210c41b88230e1e1b9457a47c98fe206b46558337191a1f246594cab82ee14942c686e522260ea48bf88690efa4d042a1870f241a53743ca47c9866e1fc46468177035a149403e81990efa46dc3e481ca991b15cca91878118e91fc619b87030fe218dc85986210c4e32dc657952315951fc654883370fe22d84a918b668fe320c45ed852502ee01f40cc9271106e20c48e2865f17850cde2928703066e4ac4aab8637294a0e743f881ad216618843138cab15962e760b293d48fe31c0c31b866521650cde381833726060da219bc3370fe22e7464690a7161651ec59850a782ee5544a279116973b14941c78843106e2e746478ac30c4205dc9b5887d191605842c1914a973b15cc3c08ae48fe306b4391870306d21bf43a58749073a0cd433f90770fe22e74646c38f19192e7629287030c4e42cc3c88635048617bc83447f1a622136e1c78ae4881f0c148bd4337866e103c38186370e461994a9383c10dfa0c0478f875121420e040df83d521220aa48de440f866e1fc4ab78665173a16142078b592ac64582207d56d09b6103a499c621214d103e3c0807d0ade43ec69143378fe21c0c39183692606212c75387230b260da437e874b0e920cdc198867f0a26427420780150d2224cc84347f18e0614dc77f87030a6e1b7426784fd2ad618dc332950f2ade1fc45ce84a92156558c24e916117492e765ce8a8f16ba2d648e283a1248a395a5ced56d0f0201f42b890fb173955b654a947b15411fc6ab684350fe155be54f8ba316c201f487d47f18a4a55bc480883710461fe438784ef0dc6107c21280310fe155be24e8485179155b625b90ab21b2253c5de556b8e46212c3a4865f0d521aac85990ad0c4e43645ae5569859654caab3c2cb22f106f67b09069048a41da0b4c169037921be0b0886ea1ab148486a556587522e1aab1cb5505962e0a86ac7e30fd648e492b90d4aac349148ba555f874a342a70ac3a91c295576165862322f1556e49186a4a56315fc9585353873a0e84aab9352aab31b748fc5557a43213f4951555586864b52aa9c2490501445e88b8cd3035a2e8aaa8d551071e36cc1658c8caaa32f5c1658b60aa9f0b2c57850f5a36e43d40e681ad154955361c98ad0aa970d0c55f4ad395260e4c56955498c460b2c3525547842a084c1c0550daa1a45b2aa2c1c31f8d550ea4791e2aa83101c23e8420aa7f0d6c633553d96b6500c5c552f1a5e24c62a9dc8130f360722a9cc8231e394c3e1e08f1f06024c3ca0a475d8a521ba43ae51d189524742a9bc06f033154d631b90b329b718843138c9a990f321c3c08b04a7c705dc8c181c8a17305dc6ca93631b9133ae3c08c668813124ca6d40838aea146c261817d0dd21634313808328064f8c3ae886910d610249579239231a0cac9d08ceb0e3a42e2a01c525280533de05c8cf6a1ab40349d041bd837a4352a03d40708ad54ce1d2817d19a55436a868794905720ac42f51c785fe471c119550d82ee5432a98c77d24195446a2883c72145452e24e92e8a25317841104bfd82c22ff2518c5332a212146428914b225228c274bc1b51d2d480e03e8627240554be0e783d701ba0aec0a9552d8bce0882a95c66d29f554a61d28b74aa4f1c0c1b45525832a1e528d3d1a70d0612ac2a9855508e214343a4540b88fa502aa91c52107521b940bb911315b25466419951922fd5486280856aaa3712942d447d78dd205f419587d724ae1e64a8d551f813a0552a8ed34f10d221cc8db92572a3745b4a8cc53f0b39301e2908c06aa0b05f4a8247618d4a1d8423355178dd20e940be832f0e1e0f5c4e081ceaa2b42547b0824f20d146868d089ea8e23188429288230e22544e2779290aa2312d42d7550f8e0618dc33290b0a82f45d43749416aa1b1ba41d28194aa170b241eb55098dca52da9bcc47f26f10a0e1d88282a173055c85c550387e2540aa83c77510395416203875caa07146c2ba84d2a36746cc2b555019fe23e2c0849020a9ff0b3c6ac54fd859231baa7dc6fd07825052a7cc723078e1d2aa7bc6db0d9a1762a7ac4ab231153ce90d862ea9e31d543b354ef89264b02a76d4e5162d46a68d4870aa9d70ea457a51b38e5e46cc1c394e98ca210caa73c483230d53961f891b0904f12542148826a9c7188478e51f98a5647e2a70c22306d1537e1618ccca9bb10543bb54db8aea188467587fb231a13bc4359290a9b31b946ec54d38cda49d29f5c86925211c4641187f90e22) (ReplayFast.packedGroup 6 0x31f6294934b239e53625cac529239e37525c6c5290c464d1c97249c184ae247e295857f0dba3b6c2f9924c903b327c64d8c970dca21123c8c1770afe06b401d87232432555ca5285ad09fa0e742568749268219b43c987950f2e4634938880f0f224b946e047918a52502c6e581651f5917ee01d8ae684af00ec57385b700761e442fd8257138234ca12bc03b1a663bfc36e81ad02ee1e1441991b70392037441b9271106a1e2c2c18529007642e45c6825702c2138c1f7891f2a6e207248fcde325da367240ec4910f0a20d4402857300760ba40a58153016212bc8c38d1d25da37422fdc7910a5205dc2db81ad007617ec48f8dc31ba605941f88fad1032205440e80b1017a46dc3b18cbf0392064c16d8ec68bf73bfc01d8b951b8631f429481ad0bf531f636e85830a5206b40b0925b09c613f41f7944f26821e5441187f918fa376c3108493253131f60e3884b29f1095e0b08256972b3bfc0d681770f0a20cc8db81c901ba20dc93888350f1614a401d8b8d26220e745ca4b8d82ee064c0378b8c972b1b742c18723172931ee36e9311073a160c391817710fa2e560b0945724b52e3683e80b102960b6c65f8391017a3652431c1651a611e460bb85b70076218c3c88579171a32648ff8dde971b00ec6754b21a8ca366a569cc870f024bb464f49c18b6e247e01d89c092370594a0448638e4616dc01d891f10c6246a48fc52902ee247c3108ad31932370c9a5807d092613bc9804ad38ae633aa48fcddb0e46247c9884a3d886e432a4e0c17728ee34c248dc91b123f0e749b79526923705dc0d6934126221e546e9927125c9218ea93884b8e46196c37e874b0e920e7498889ad13564a1c1829246908b124c8da86710852101c40693d70a861dda400d1c909c51fc6216948e8fbf1b849f747d1890a373a3e4d2c11aed1e466e48c95260a2c4a2fdd44f27a909fe141827f1afd16de01d8b78846b41a4121907680ab1afc9a7403b80aa0d6c01d419787e2271201dc03b0a4a06b402a85b7032e17ec3e486210f220aec11a8af50dca0cdc948886910d621c48db923921ea20145f881cb0e86037427886710d3610940378153029612cc25680b1222a2c8211ac1ad0a4a08d49ea816102ca55646ab47c98bf64ac457881ad0a4a08d49ea816102ca55646fd45fb87520e941a18d1a832f01540cb862121661a54120870304ea098c13b826f212a41dc7b09069058a016401785e9043218bc3ce85fb0f5608ca3d6c833236e1d7e8ba8ae28b6f1c0c39185b70d2a188485986e7a436529a2dbc5250076065c2db857f2aae0e74a5292b10e4606b4578873926824f540b286bf0f2a51bc6c345b7aaae0e74a5292b1035a4c0c578838f27aa05946d64197807606b43af86e7071e065c6c6950d1661065e01d805505d2519c85185250cbe16dc77f93e921520e4c0cb8b2307e22ca20cbc1ad26824f543ca81651b0a065c67c475f8076210c41991b722ea1b9c68b803b00aa0ba484a8843106646dc8ba83d52622198456946e78686015201dc05506b62a4401d8b87046b05dc292858d0dca0ea48898cab10d21df42a2854b046a1c3a198c6e522264faa12bc49d0a4a160c97441b3893a0cc2038c6fd261d00ee01d80550dce095c1b583430f5a05f437483a50ebe1884948886910ea46dc95787ed041a0f5c16283990fbe2a440be858d1e5a01c403a93410a8a06cc0d8875d07ce1d623afcbd7294a50dc9f48bd1271e2efa12bc6e70686095c5508a9515264fd437487b084af095c2c681770ebe18843d68f2d1e3a01bc4348875236e1fb472b93412a5e2e8c2a284ad0eba101c5cf47ad97265294a1b93e921521e865c883f117191d7e3918bd7174a2e542bf92cb27111b9e1a18b83065a1ba45ba461f893a168230dc4fb08e500ee02a835b007508d690693a1082a507a01dc03b046a4ac45c043319066240211acb872a462a4201dc05505d21a5408390950cbe00ec1b58eff27d242a411a90b3082e106c19890ac846b090413b826f1ec241a4018829d0bce087c3d0839880771c8c11a865f00aa0ba484a92b10d2a041c0e3884b29f2186c30b861f0076514485187470d6e194c32d940507fe42a420d83319ec20984136812f027641dc83490151f8e0a7c4e0403b8dee1b843918525066220dc411870b0d7e194c32d8739253e52e4a0285c5061e05c4854909d207a1ae40ab84d10076218a30dc1c729f21b84292870f10e6495ca8883318cbe14942d090d9090a2ee211ac05505d2425439193030dfa1d243a58331213a1984a5e91a5210d015630d86e7035a08d402a85250b1a1d7c3d687d125d61f243108c81196e32bc0be83a522ea15fc29985a922fe1e6c25685431002101c65247d1868a01523e4c7030c364bf23d6c75f046a1eb402a47c38dd245d43d8d41d25211eb67078c6e8ebf01541a286e7108620cc8db9175046a318a30dc61b256208d4637461b80aa08d4373875f108620cc8db91750f5a1a540838c750ae606b429283a92482108c96d871d0e36187c30d839305aa1f0c48d891f1089137626e937d24b51eb69818add0cbe31f49f4938f18f51d7e11a86e7071e3192373c23516a90bf62038901106620249fb42358e06189c97e85250c4e08d417e81ad00aa4ac4373875f10860d1468a475f906620dc8db8823147a072a373c23507aa)) (q (ReplayFast.packedGroup 6 0x15e405c81ad0392340c3c941e3830207ac0f150b98e5e1d2212dc33504b608da590d2b1146e33045b480d725351fbe2bf8cc90fde333466084930c4243645688b21198612b485c4b218a4a124c372858b21de101c4228cbd164205cc0bb839d22e22fda86cc533172a16a42568cc28fdf332466092190e4615fca52852509fa16b4662874908f612b431083f10cda330ca0584070fdd42e666091bb29ca33127e6c4b5273d38565b48a41199a06b429080190e460e7470a929f15a22e746624e15831e3f345fb8b690ae6385465e83b3076e32ec5208ccc9c2b148470a946919753f3677583b9077a32f465d8ccd16d23eb62b988529f4f15cc2ce4e15868a2b4264bc16516d1073e1d49239236e073a4d1c809236e268a29dc59f0b4214ec7d344e5992e20cc2724c359c2a30d237cc1ef1f9902a62b380a8861b1be418646518a323eb22e4c65127510cf619e837b0b9247b414750ab8b064e92853c527234515062448540a0fb14748e7501d8a3a4f3a41dc47d1075403627787449d6f06d491c91b70e3e3ada7eec3a90ce23752756c60f241132960be8ca489cb037c2468ead0b4214fc29d84e5039a4f149794fa789d23bd27bac53f0b3d3bd606f953b08c9227606f848d1d5a167c1ce88330ea246dc404866d113937069da8dc09ddf0ea491041cf839a073c2a584ec9d8f127c4804ead891a167c64b8832909b1df44264dd9906637568db92390e821d0c2a58eac90f70ea43f187eb10f648e492b900d09d937263128eee9b8320cc2cf4a2d80f228b26ced273032536367d38115203920ae41586c49b0f1d0c2778ef49af7357c3388d4c99d71df493891b7106e33aa205c40b08e535d6251943499f3495c3cc8ceba93214fc9a04cb38a4605dc1d886ed28da2b6429f917e994b1bb48bf4c9f80fa4d5a64cc01b00420fac07d8472992f20248db80df039e07342789376992b2b640bb85210dca443ca8c4c8d8bea088c3354c8781c219d44144c8187e24d6229cc0dd290d104e29c8412881f103c36685d90db6103a63ec2cf1a4d31ee264946a98f3128c2d04a71a84a20ca34fc6210d3d1f5e24f848514e117fe24f849d14e514e6290817d074a21ec1eb86e905960b1429c859d0b4214fc34e921f22d914e6374817d106620dc8db92af10464fd40e7832f0e1e0e6402d85ff21be1f6a209c5212a3a0e943eb86b902fa21ec374858d18f216742d0853f0a7245b43ca88230eee104c3874c79874a0f5c374817d106620dc8db92af10464fd48b681cf2a2e0cbc38781b100b60af42ff91c687430e84aaf4bfd885a548423c4b1b8b224b0a4d9c0910c6e16e24d7c5210c42187c24e883717fa4ba244ec89d091a4fca4d1c0df13450eee1dd8ae2934f01e495d49a3a7e62276278846690970b1c353481d80f204823e8c5f3266d1f2624685710b3620cc8db88090f6310a406f93f88bf712743e842579f36439412290fe810701c4041899104ae1ec40388add0a4a020c01d87c9103a15cc2ce8835106e1e2c41187f9109605843348cbf113a17ec69a484b8a4a1c0c1ad863729b61c3c38484ef0dd235dc6bd849d1096107a40ec7b100e22b7401d8baf176615bc2cc883710460d6ca9e47c98cbe020a2fdc6211ddd020e038803b0bf614940418dc30afe14cc70792b10b5237246e2847b095a1b946df84070ce23dd49de408380e21f242998e0f0afe16a423d84ad00761ec49588c7b010620741ad8c78903b188440e942d1b96268c6ba89a71635207687685250b1a37646bf8dd109865412041c7c90afe01c429985a9095a00ec3d88e0f2562149463d858d1baa378c6bd89b3135e0ec40be808306b6207263cc5250b1a31e40be881c98f72b740384b5b8816144a590c67127c249d258dc3b101051f2612b85fb8a4a01c401d85fb0ae6167441b88230f922b4ea01953e8f9317ec2b985250b3a20dc3fc882300e22b7401d87b11ae612441ad8c790c4e4a5c3e4484b89a240ea3d8c34500e117ee292807100760d6c2fd8bab092252cc41b882328062d6a2fdc345171516de1c88cbe84ff188c9024257807634ca038c5fb00e250dc12b4071807634cc03882570b0a16dc01d827f0e521ec49658785106a46342b98529242e135c6bb47b18b6e4c441ce825706024bd41c081bf0cd2195c14544d782ca135a038c07102ee00ec77f8b2104ff01c42db803b262209fc01d85b700e215cc1a18ad280e300ec699803b04ae16dc3d880710cd232fc2b98785106a20dc3c5882324e2212c58d86211e3a35dc0b2889d1ddd2c6e6bd93e51ba9212e32f825680e316dc12b803b0dfa19a465f8071109627061c88d9a90971c8c9f893108f633bfc01d8257109627046cd8d790cbe1ba49fa87b11bb5270663d85b6909700ec2db8d330dfa1c8c3c2931110720e7442c87510cda212c310849d0d3d212e4258d348f2315cc7b842578076095c958879116262c6c249862113822c7c5ca8b15095a46eca764b958c42124c21484070ce24e1a4e0c57f25622c6c31084930e4648642d684fd095a1d2458a866d0852101c9c34791807634b401d85b704ae4ac43c889c10a5205dc2c68b951a6a124c3108c7d0dca21141a18c81095a46c41f88d772a724972640c529239e372a63ec4931bb20fc470f91b1095a37425cacc7d0a521c0c31b8b95103a124c31084ad2155) (q (ReplayFast.packedGroup 6 0x37c338846489db220c3c9871f09da48b29a5c205040206049d75347874a4942182c725060913560b284d480e307fc0384a7187524c420c9ca710f0905e602b817903254cd60fc919e89af15dc26b492b81721ec43b7892aa62b00fc045930f802a034a97dc57702ca0712968c1f12651480e2bc80b929cd473e99e93a6a38f160c2b5511ba36e50a286fc1f5243942960dd818103ce077a7bec18103ce3b8a7b4c3f1092a3efca0790a499eb0afc67a4e478dae473a709c6070c65331e3d887888c9705dc43f44338c9610ca661d2712999095e66190bd049a095a661c21704a6095a64dc1ad01be4f8a231c42921be118a61fc6e50e852c8688d841b1ef900c60188f68946f0f0c95c4a2ba66a167241dc6dd2ab2462476d816f0fe717cc22583fe8f8704240c94771835a54ca30ec21504260e2a210c18103b90fd61678a588583214465f82c119360b1c51542c1857e0b0453943a19f7604247aa4379874230241cf8c0a830b164c0c243319a3a30341d58d0c82030de41928d0a816b331c05a8ad10a66040418fc57f0b4d04063f781f703d607d42998b6917ee28dc1988101187e0fd49138cc101ae0c7a1faccbf146e332417982cf20410cc625584a516410c7e05c8fa8816b331c5b4833119960c7c3e18cbf0fde02d40f78bf70662332c29881ad074a45b49288795198a49c42bd86d724b605842938cec816b0cc466580b502f60c7e1a38cba816b0cc46658f05146e0cc4665853108f6149c03c80b5096212ac6608cc30af202e48de883b198a0fbc49f40b5946e0cc466587c30fde01e429385a308f632fc2988cc905e60b3c5908435094a330c2038e470ee2048c05a91bd063e1ffc3b192a0863f331420393190842187431283ef07ea3b6c70987f3063e1e9410390d6a37b101c2c48527098605942bb901d03261afc3be8783103e2fc437093190c2e1c5a723c5270ff249c4210819307de05840b28e4719891f0e1988ccb237a063c3f783d3001246245b481f117ee06b40bb81f9146e149c03c87c3094a4b4466051bd831e1fbc1e9800902c2342636b91f88f8728dc03c8527187e4f8a198c18f0fde0cc41e9800923121f0c8dd8cba8f871fbc0fc8a3700f22da40f88bf7035a14a49f18c3f09564dfc6644331997e2da49978331199a1f0c64bd20309bb0f0c0dd872f070d0cc63f787c303de28dc5b48331197e14a4372838f197a325c66291890af614ac25884ab1982035c6618579017201e47a0883b09ba0fbc18e8eda992f05942bb92cd0d7e49b23e1cb69066232fc294818f0fde2fdc0fd838f035a12d465e950d231232ec662930302ca33341d493d486631f0c65f8cc90fde2da459081ef06612c865b48cc1199232fc51b82f3059e4bea3e1ccbf19921c0c2be86210f86169c2598a3705e601e416791371f1609dc31b47c3997e33243f785a5164207bc5b4833197ee0cc41c787c3199a4c5465e4b21999232fc51b82f309420b3c89a47efa61e2b443f7857d0a4e46f466494370b5616b451b853108f6129403c8ccb1986188420393190fea46dc4048d0917ee471c65f82f3059e42523f7cb2119824c3c5688cc9243a332c3f78a3709365294662862100f2325c794532b81ba078a987c57f13b94c1609e812903b9460e03b851d2306395a980c00f061d18c63918630a5fb34941c88b80876f0edc00c5265804e478c93252f383ce4d42737c1d91cdd4bbe0d2819d0a2549d639191170cb61b3491f94ca8e7b49d4277873ca5d715f4a8d52e9892e167a96ed23f0d5a4a2a8c9d16d035a104a3a8c3430ea101ae035823a90f714849ca8f0089cf1f8c43d88792472139c9dc44dda326137287ac47f296643d441947518ea21bf4644833e8b6f0e3c2db52d78de21d3a946d28d09c6114c9ed4a2d8c1647524f9c9f300fa28b2965c5330b5d3a7e148866a9d3b3a7c74e8512a5870ab4138502fa58640d4817824320614b0e96181c31f694b0e0e18fbb04863eda10fc7150c6d00e62f28039043d4b060fa89dca543149c95052bb876222fa94cc3bd00314a5e0db81dca50f07dc4ee524da77e19423d8c809236e06b43d846f9895a1be20c1c18303ce03c40ee52478dda4f2a922d0a3297e4272920c245049e43da00bc017003a03fa823c481208d2eee2b785710ae62eea910c1ad272e167a90fd2ed197130162908c04a41b14849cc5209a1f6532408f5203878606ec9e391850a224eb40f241d1836a05f41d581d08113068c04451ff814e0a3a8d9c00d01fd19261e181bb0e5e164c8d944e98c92516a212c4e909e210928f6cf1d04aa131247cd4a911f2062c0f251cf8a5e4b5a8e3cf0903e233348e391bd1991471ea528cc50a364ca427f92810c4232f438f8341197647161d68336a37b28ec59051bb868232fa70accc71976332c70a8bf6a363469491d8f00a34b14842d051a3901248e423251878d064ffa8b0c033038602fa4e4c2511391452e04b80c2a0cf018c12e808ea0bf419c81784d120bd445e391924ea2271bb4197464f8c9e0a2287dc5710932167a87ac5890ae2504286fd2dd25dd078e0f581812706078a40ec49f103943661e980828ea31bf43a8446588ce119427793ba8df303d437c81ef0aa6155c2398f758a1e07724d1c83324723c0441b86e502f60e9c0ca453b891a268c4198f750a750726214848301be) (ReplayFast.packedGroup 6 0x296c6408d63233e2e1c2be8d45289e0d9457a4c81877a2b6c4438a5b236629146408d451e162bd4a278b8699030ef456d857d19024a1c57a4c8187720ef456d8d1b002e3584443937f14b52b6e8d98a45002e221c1dc839d15b6345c52484a10a324874785857f1a322b8c2d693a30c4201e444288230ff2320498c8d0f094a50b256dca45002e221c98e888524e22b6c52b921d1e16347c6af4adb948a4c7444288230dda4b8c9488883231a291438f91b30a32005c90e857f15b616b42528d4307e215d426a8b84a5c7291498e888510461bb49488f0b243a2bca8d9d4a5148a005c1dc83bd1aa6344c6ab86ed263a22144119291243a355268fd3dd15e129161da83b91a16005c693888714964ca4299853115ca4dfc694401786aa005c1da8c652822221c1da801714964b8c0f8807b294a348c51d8d1f0772342c0bd8a450a324da43284a4582ca2dda00bd2e303e2005c3f7c57f148906e618c915d0571005e97181f1110e0f641da80170aae15a40dc87ee900f042c79947ef9476198439c87ef01ae0a1c18d8fc8802f4b8c0f8801703ba13fc9944017a5c60d540f8888706ae0244a528a3b07720ef440380172366003404e83fd280146cea2880fe802f005c67091b302e15146a52800b07fa024467080d3100e50067ad8f331e92070c528cb7b07e22dfa403d43513e627ac28e8a50887b201c21e4a519492296c50089eb14a6293ca2e8a5102f61c7c37681af098615dca00544f835e149c1f880b902ca2062a1ac07b00f22afa971c3db25c5507e1c88ad0a5c74b8c1da888714962ddc3308cbd016e3f1c32f80d6a8230d5c57252e386ae4b8a9c1cae328222bd28f6cd1b170e47b46b152e386b2221c1da83b9077a4b8c9c18d1b170e358c57a91ed87b20d548f68c74a7074e0c571941195223eb45795391949228047d68a58a7070f641aa86610cbe1ed49c18ccb16d232ec8f68c5ea5c70e7468a8d5d14aa356c577871f02f60d546378f6b27221df28dad2e31f9b0fa449f4d4f86b23552443d41f282207b41de88871aba1be496891bf1a9e14ac6b094371aae351470f8b86910f50440f683b5077a221c69286f9237e34843478d271af719c485a488786b21c7ca0f941103da0ee41ce88871a2a356c1ec817b263a14a444283370faa444c1aa8c6f04964252443d1bf0df21c7ca0f81ed07720e7456d93a1110e220c8c692d10a5650dc6a98d411f9a2e0a56dc3bd0d1e0ee468c8d4d1af64b44795851515b5221e1ce93a1110a221c411880f286e50b48da94e31a1d50b6a718d10a83f50441ab81ed076a0ef45728af515de1be4575921d237e15fc5798af1286e16b4574847b21dd4b8e29692e2a823507c1ab81ed076a0ef41ce835907b20d54a278521285a50445bb8b8716aa1c7c3138336a82315cca0891ed18ca214c63a541195ca19841c89410a3db1e1441b9095104649c48f6542d8a421ba4a28942d0ae650d43c2883710a64254411927123da31d2a1ad435157d51466938c6523de2ddaa16cb87170650b45aa544f95e634a46b18da1170950d65728af515e250b638f92aca83f0ee4a0f942586b23462a0fc35707722b8c1de8d1b076a342c38f839d2742222492b878516e9191610486010c89506e021808ea833161458d41e183761ca41da81e1070e273ca4b5411a8220baca4b9419199a2da405a8cbd263a222492b878515a150661ab9411816a2da417b8ccd197e15cc1ad9405199652d44d18ad0a80b0d7417b5281a5a213fc94053f98786555a9d9c621066d4d5e1d3817b25423f443be52e780f2149c6618198a4c70b3c1d3846325cd43f60bd86e9074e43f4a6746e78e461b9a8f8c407090e19c4a5193b29fb701e431084a1252221c44398bf124024d5a6c3d10f10d243c24eac0dd22ed0c1636683049057135c26a85e3105524ae0b2928489c305b4270482f82fa514c88944eb83863efa231d239101219c42478d8684eb120c49541c981be0b3c0e484f108c509ce7ed84eb1105097e1208fbb102209d412f82731f823edc799882f23e22752023c04724c605c29fbc3a917393f360b286508a8b07bc7e645418a821ddc2a2943aa7e712d478253f18a8a1dda663c1ad198e4b62942c52725094a3e1e2928e902b207c40a9502a7a7037c244840702ee4f4c9505181a3024a829f7c17720f94fae2be9286a79b149c03c93cca7c7165c05a53e182ca01e43289507298d4b5e8c491f91db617b4027936d096218ca929d25325c91cae37892d70e561d2a40bc07d102d415682a825120e54f5e1279054973b06b428e8b9ca7ab148c985c17b26154b8e49f86d10b0617cc97153cf8472394437d928aa79708e471782370b96002c8c853c7804200940e08c7aa6031b742c184e3100250c49808320a77f1afc88b4f2980fa059479453bd87b600629ddc1f928f946f603c91bca77306b49ea4ad7a94a2b5c8c453a98a4a1502996c485265919ae32086ad0cd5465e2b58723232d4e9e045801501a1397e0ab8e5ea3f71acc8fd4269808609a29d2c0452861415e14d82a320ad4e5e14d9086a71f0a6c8415383a6ee4df67e39095052e421a9bbc29101ad352e0bb85290c42128403c8d4b25414dbe0fa8082a6b301e4250862107ae1f9c3fc927126af1094950535383de48c299dc17b267548b61d48dd488cb1e6c4458797101e)))) (q (q (ReplayFast.packedGroup 6 0x52940b888cd11e622541f880791eb52336466922b14a523361f49036915b244c45681f1281922be44b858f06d6256c0e388af03f2034480888cd0afe4f1a466c7190e4624ac4668e9711ea294c03c8274919b23c44a289cc915f06d40e3889712b6004c0128a3b294a05c45fd82bb05d60b9c45788cd02ee40f40b288f1241622525fdd03f00260094a5281711476071c4ad83e90042006c76e80fd01162fec44a8891115a294c81bc3f102ca40da76ed03f038e008400d84b51db940fe0098a3b038e008481f80d3096a225c17080130042006c1aa808f020a054a8c1c177230524ae49588caa21339b480950c9a2120a748645159859e0f5a86fc48d091622ca865c0d32535065e0cb89d0a187037c81350af8ce245623aec17b0eb940461f4900d8dba3b6a7d8c08b00f23e7a7d7c16520a13bd685790110ce2037c45a488b91164ca271bc96d01062422710c3e92312453c1f888f492fb07bca1b491187e2480a44bd3cd12ad222e27e94ad2515203e29981f526511e262cb81fe89eb388427a46f5a84e480a258c3e9231238dc7fb40d180260fb4010857d244e12c429594070cc603422eac0ff03c9168e28b918e86eb06d495241c186b20d7c9e688c9038226b44ad837511d91536a5693fe86eb0fa4242893f06e9119e419927a86eb26a40b28f0f1c6e19a42db41d187d224fc48a41c1a79a256c0e0837503a2437c45541d183a224440f5921c83a3163c720897706d616241f481c7036a037c0e8879b127e15fc78288ed278e26a423d87190e46130c2bb89bd0a9a119c21489b5284a26821bac36503834e444ae895b101e4f341ba81c10baa10a421a8013272200940b8858f06d6162401084c30aea48740f881f911b6034c44b81af02ca120c05c92d91f621e242d187e10e324f1a2eac53125a222ea0e0c95b279a203c1ba93910dea070446585d511751bd648a89c30bab07c476841c192b6203c9e6837527221754009802502e2163c1b583ed099200842e5801b0dea15f4a12919f011607c40e088db112e4f1c48b81650e4601e48cb89190ce23d2a37ac53125a2244a2eac5310b12004c0128021003607e499a92790aae244c4be92431e12130c28e840712f250844e643758a62244446486f5272223b44bb89a906ea26842ea88ab03de49e22eac17b284a26d4247853123790dd61b593911352130c46488ed02ca15dc0d785310dea00942ea830f002605c42c48021086a10a444588ab01a602e496c8faf06ea1e22445c5451de9203e9e6895b07d2203c49f8f0508f6403446489a9111622ac25a88ed1deb387c4da488b87d224fc4d4857502ee10a40da888b1dea1c6438f866d27fa26f2806d21d0afe0fa449f81b5038e163c1b581f9278e1c64391892b1d2e5004529857911153a5e21481b50b1215d4865888b0f264f7c45a492b885206d42c488cf1122235c86587931d2d222e0bb94c2901f4f3490e8f05101e222c25983591155222e4d081f91159203e782847b07d224fc4ad8013004a008400d880f119625f428e88f102ca430a407c1b50cbe51440bb943b0f2a49c4407942d250a059447e480f9e0a11ec2bf858f036a05dca1d879524e2037c0e3836b278e1c643918467120a24aca0844678f36222c3cb880f0ce20ebc8068466a8a3197c06f8f0508f615fc0e3858f06d6234c20393c70e46235c33894751d2d3b860c08ee0a85b0fa449f89d2a7471bc49d190dca64715fc2989322a84b14c49134a17942e42caa10c17b28424c723a0c71f0ce21d02a08c3e9127e275aa00c3e900260094010801b127e23ca9eec3c525714f361c788e0a7474ae40eb921ca7230fa436b8edaa7071ca49b4c595037631ea971cf09250f1c8c9e344e18a5e138286ec58f0a6243720f0c1ed03c11bd637a8595031a43722adc5610ab6144a91dd095049641da8f6c58324b146ce2be85a69fc705dc9e646558cba1952443c5310e2d0ee62b994b709e621f21b0c3db002f291400b83b507720ef47f183611ab2345c6938d611f5a2e0a1b0c361148a3f8c44383b507720ef456e8703247646cc9c18ae4a3671c0c1ce9287236647b2943ca4b26fe342a8d9c703274646cc9c8523b9a2a29549bf8aee9fc70d847f18a45110e0ed41dc83bd06b234a46ad8a591a32358c98e888924ae459456e8af29fc7005c91d4361948a005c1da83b9077a0d846ac8d171a4e354c7f1923b86b2357a7f1c56f10a635821b0ca45110e0ee41de83611a36296c6ae8d570946145c1ac8d631fc620dc4118d4f84fe2b6e1aa8c7486c30d8456d8887076a0ee491d8d4f284948ee251835914b1353e6a7931d06b234a26a7c88924ae3f8c6a74d1f872232ea56dc361148a0d646ad4361948a0ed41ce8d1f06c22b6c692871f066e188c1aa8c6e95b7221c1da839d15b6348c52993a3236748ec8b24adb8dca1c0c44383b9073a15bc56d871f080a128c9c84adb876a0ee4685817b28ee2dda1b0ca451a3e0ed41dc8adb1a1634946918ae50ade3dc41b08c649a3f148428d8d5095b70e749d1888924ae29144438adb1aa231e45294adb873a4e8c4428823110e0ee456d8a4913d609fc640c35b14492b6e1ce93a31112495c4428823148a0ee46408fe315b615dc5c04c8189463454577827f06b631ba56dc39d2746222492b8a450b360d5c5774a45948a221c1de91b315b6) (ReplayFast.packedGroup 6 0x23a4808898902ca15dc96686bf002600940b883e90ba2172c4ca86890ce2119a339c8e9118a40443918a3f131225cc9df9316836306c4339467580f23d02233d15b08ce454a314c511279106c60d88908885724242ca80750e060604314842b0ce614cc9a287008ce710144b2442b921210ac314c909080a005c3e6898c890b203444291f0880b2424202801712a20ed431481ed0b961744010801b01fe4ebc28893c90d26256c24281bb0b2e0fb42648ee50e5212e41c39157051619847364629876a008400d949103c203fa2efc4d11f6515360b29392880b242445c84050877160c9c14405a706255c1f684c91dca15b4202807512b610ec4ac854d0bab08744a6454d91c2256c03a852124f620dc41189a31182500c2a6835b12511536a0481c31ca510ee1f684c91dca14844e6842908fe49ec41a88051c5a10ea233c4d120a511769a5949088570f0c0dd80210036060497985d4880b1cbc9b4856d078606ec03a852112b64f243a685110cda079406e859d10662024a4383ed09923b9439783c303764f2428881e526d215b403a85210b3a20dc93893030b06008400d88f1138625e49f288cb25e603fa1f9c0df11490f8e1f8898685fb163c1f684c90afe3a8203ac07512da005c90a895083a305ec83e41b18afe4e0a071c1ef243901d603a896481c315f40f7919e80eb25b403a80e1117228dc4b740e1917225b445d81d100ea25644ad80e30dda038423f85710b1206c4291817b0b3610144198543255506c628f847f0ae2166c4198809130203747be88c081c70d1c4a640e1868e0e74071894d074e0382071c47f0ae2524490888c101ba148c2cd883310122602070c1ed12ad01d645d895912da22ec03a854d12d617442e5868912de256c338859712b611fc25b915680eb24244ad801712da22ec4df846705fa0d644a8842b00ea25bc45d89bf120220cc9da894c80eb10ac34a83e30c52148c0bb895701c209044b786750ce60ea456c85a119f233ac4198835106e22240e78eef100a1fe48e680e308be117429f81b10dd6223c4ac81990bbe01d420f83f3190d03860bb80e1139a24d42b8807d22c503860bb852307c619d433983a915b2168467c8ceb106620d441b8889039e3bbc40287f9239a038c070845f08ba14fc0d886eb2886249c44685df033201d441483f3083d18a61a988c0891b0d9446042fd85fa2562233c959137e256c33682fc88c7147ca05880908cd074645d896d08c60742215c6f12171074600d802101fa22942cb895b09720fa424681d101be408c1f4893f12ba0fc44ac41d187d2004c010891303a20fc4069842b11b5118e4b6835912ae25b445d88f31172256c452848d0b2e0fa400985d10042172c49f8bbb01a6233c31484bd0d1220f42cf883311ea271c4bc83a708c523d624688e1017239b4800483d80260084069848d139a278c48280b9107a4002314c96d11e625bc4b68597117622e446783e9127e2eec452895b091a167c41992390c52253437683a70e8518a645d896d11720fa449f8bbb12b62294246859f107e1fb441a8805106648e434a8597119e19d43398629129a0e9c91a950b0a8e1c6c4ac83e3111e177a314c013004222ec069895b114a12342cb8025003618a44bc90bf017212e4801462992b622ec4b683e9127e2eec452848d0b3e20fc3f683a72a1622ec4ac896d0026008445d80d307d224fc4ad88a5091a165c314862d0972479c4944629a00a02e447045df8c52177c21d48f3946e22e246ac17b2541233e2ca92311c82081245dc8bb12d9233603c81651e9122ee45688b9802e2542456c58525f107061f4852d0b0224c200bc1c1002e25b207bc1f92949005e470895b06d6225c00b85210ae603dc245859b106620dc8db923924e21bd445688c1117622e49f288f524c2253245dc017112e15cc4ad836b0a4203dc245859b106648e437a8583115e25ba45cc9d725324984a6a48af8b26233237ac71f278503de37a896a802f259444b8f0b0dea03dc47e889706d6004c01288d3202222e44e9817113c605944a2891703e20d0400b8d17075a412207bc95b112e03dc37a8f0b115e17442e588bb0d1240444eb86e50ce246b485a81f1122922ee44b836b117122be80888ce81ef22bc37a81c112b603dc00984cf004a22bc0b886f5112e07041b5895b0ba2172c45c8689287a22ec0b288d711aa42ba45dc62120a122e62bf858f25c503de45c88f107d250f407b931a917322e4009801b287a03dc243915509663ec444a48af9e16225a37ac6f512ca22b444b836b12b6148447088bb0cbe23044578593253200649308723073a4f1c2c188f31cae1e548db9271106649ec4bc93e5138523ce94c8521122623cc939927a915f197c1758521115e273493d8833236e242c48c81ed1257005c1f0490ba7ea23d61a08982915f197c4ac871f035e148487a8ea503da22ba45dc8bb114923ce00980250042006c94c9261122a4f9448548cda5324a1a45dc8ad1182256c24686f5115a004c00d808b00f23e7432f84b8915f25bc9768908915b0d5c44b46f5912e3c2c44b86f503f24ac237ac8af112e256c2c480d1115a22e445d88cb112206bc2bc8f0903e210a446b94a50e3e233c26183f10de922b6009801b0116034401080d3115e225c45688cd03e22422466c0130036022c1f480250042)) (q (ReplayFast.packedGroup 6 0x230c9b480fb08f219b495a48c38b0a130245dc96512d6256424b857111c20edc4ab859f106646dc3949369121245d4981894c9173255c4b582cf1149139e1d484e686630de419848b58ae64882211c5210845153628b854c916714a467648af876e22ba3c4c1c70f11135628e84d491630a7c4e445a38ae2168a455c1f11489229e0f89280910f1bc4443403180de00c226bc51d09ad2276021906684c7098c59f46eb87da1baa44acecb002d224676680168153157c05442b18562398a447c2b71cf9223605694e891173a4400b4845a3aa171c8fb45bb89e216ea41ec525134d20a629390aa904f162c42244098a36102240cc48121dd20563728fd08f93120c89d478f8ae23a4a3b2c59117f91c360be92468e0315d467346eb9932005a349c51f0c3d0a0e1d482828d13068c13c453b89324822186c731061913961e4836107a112c6a19913888cf119c25890d304964392258c247048644ca233d0ff21e6094485e42fd8426003401080a72321065e3b6876481fb42d480a845b2159035694a851124bd01d61da80f5292101560fa8a308077146c2618589080e205200bc03b002e198449c401785fa015401d88b9002e071c03a895b0042006c148819701fa03540d68ea90cbe119c25883b70a76271427288b08a77119c29d88b514820d0445344b1935a268445585210f91035606a865f11e103560cb82910026008421a80d5112a037c05d8fa8832f238432f8197138a26841db89cd14820d044bc419788fa02f41488ea9035a197c1f484b10d12160c292869313a2065c40c8fbd02ca07cc4684693817a15e4214927b1a0620d2344c0bd0af210a4394926b0d7e110440288350a4a248493d929f13a112c64d68e531dfe26a217ec0550076256c2bf865f0cc24f8c75482fd26b612d447689a1017a11f425842fd802e071c45c803b0cc24f8c32f857f00aa01d44ad8021003603f417e88f124d611f480886bf1da50bf63308ea927c6197c23382fd0a77037c7d444e5885215e423e87b11006110217ec66127c60bf40d5857f11563c2c935901111221afc52983410f1d119e05b8ed8880b15fc0e6c5ad063e14cc0fd405580aa00ec4ad8017117207341f9c66107c70e4c9f141cd8cbe23c423e81cd112a12d471041cd88fa101c17e81ab00260094010801b01be209c89d881302fa1e6c85f81cd26060ea4482405580aa259403a801712de548c0688345118101560108017038e006c45c803b020a4c0c4ad80550cbe2594083801700ea14844df85a1106646dc202405587a6071c10083f2807722e4394801700ea256c02a83e308ce0edc29d89db136a23f401d85731166437c44e84e50dfa0e9468b453b9172119c1db83e300aa005c03a895b01061a244d688ed1156148429d80df273219b40be94fb12ed1a2645c8467076e0f8c00b805500ea1744041895b0b962294247868d29f6259427283a512990fce1f9901488cf25ac4ad807507c623844b789650a423e9c419842b901248e48f843e380aa22e44ad85d10b960f8c344842b08ce1a4c6bd89048d2722e400b81c700ea256c010801b0d263c2c4de8671010603f445580df20251a4e808857f24d61afc6bd88d7257a275a233c57f136a3c2c93594a50d7e0d04386442b8ba2172c3448017038e01d44ad8021003610ac86c80fd1166037c884442b802e0f4c2e885cb0d12071c03a895b0042006c04180fd07a6020c381943d0c423bd21f1c055111506c627e928a80ab22e400b807512b606c41f1842b08ce4c0c4b2805512fe239434988a7091e0e4c0e493e30cd225e2349c8e512fe1c0c009802526de50f480888c302e218847d7897a80ab01d400b88b90856119c1f1896505fa06ac8b687951046149402a911688cf119c45c83e313b623f417e81ab085601d44f1857f002e32ac46992c10a660c7c1c984bb0ce719a49f144678ba2172c34483e300ea256c233867113be19cc00b81c700ea1c0c4ad83e90042006ca1e862122a21a4c07e88b501be40aa349c4b3202238b2339c95b00ea005c0d883e30ba2172c34484670ce2277c482870300260094a1e84870c4219cc9b7901111ae05c44eb8165209919ce00b81c712b6008400d80fd218622d2215c3e3036222e400b807512b617442e589b5135a10ac4de86890ce226d4233c703287a5232215c8ed05fa06ac2c4930312ee1ba40be842b1156203c80888c91352149420384c324d24f92215d3a928750f8e1f1801700ea06c445c842b136a278c47e93031086558468b442b87c606c42cb8017038e01d410081070a4222e44ad848b0b4220cc8db896f2606255c202d19312990f8e0d8801700ea14844ad83e3091616844198fdd12ad0f8e39d89b511fa210c4198e6d245906c600b807503620f8c470857314821b9438183550682535a1f1c8b9076e25ba08fc0b7023d06c62e885cb11720edc3448729002e0f8c0d889df0afe3c2c0fc89050e72404446b88b50d7e48cc4eb43e393b615fc78581f90e72404446988fd11661afc91989d28363005c0e3895b00260094010801b0ce2259478581f9202203f40b8902d20a6037c448889502ca294a068c94d148225ba00bc42b002e06c446288e9080a2634808898902ca004c012817112120fa481e904b03de119c06883e288cf01d40d8801712b624242158405131a19cc4ce86e5118a) (q (ReplayFast.packedGroup 6 0xdac105455f9df24b1478344f983860a5c04c827b057602c426b8ef90b661eec3b59161022a385c5b4825d057108fe14b80991d0e16cc3d987bf09f2134c73f8297060208fc11c80670482477472e44f989a639fc26bc4cb099a0ccc18744d38ac2158c13d82f9071202c41b9829701320aec13e87bb0ed63a2c0e1820b22c22db416482b904462d62253c1d9025607ea246c4cb0992512212ec25d0f8911be31f85b30d3217f43de882d0ced0fa61258ebc87bb183caaa91d486ff397c3ab87b904f90226021826d01110df68eb82fa86cb01141fe41e98c0a07a21a5c33506ed07a626584c90bd2511a0e7c4f709f1034e88d8832814b02940ec83dd1cde04c410081fb0956073a052c0d303b204c4737859107ba07ec10080a50a66169c2a9855503d21d2423792ee83d314343a38470839f0d6c17a41c18aa611c20d9c55f08e1034e0ec83dd026207ec0ec83dd068a0f3a068c3c7298a0f32052c5610a0615441ee813103b207ec10085330e924acc2d3409386fe0df2045d4ff14a900960dd9440803703440128017014a12bc45284a712b2004c1f683eb0042238406980b9003625bc341937108f207647e3401b802e009405284a712b212bc45288e10172024c4b281b312da006c4ab8ec7106a2014419923901a211ec8d88951087625741f89167043a151c91a894c8037009400b80a5095e229406884a712b2004c010801b11c2034c05c8fc703d22304045867481a306cc4b6809312ca005c01280a5094e25642b884af114a0fb41f580210036242407d8479108e19b434186af106625bc068922d1baa255c1ce83e1069607f20d9c09312ca029423d83e9127e25740128017094e25641f881b312ae3c3c1b281c08367005c012918712de0294253895907d224fc4ae83f1095e229404989650b22004c00d8ec7215220cc91c81b31212073c4a68e411182022c03c8f98839f005c1f483ed07d61bb41d391450e86076449641b3802e0fb41f580210036071c91680fb125902960498965004a06cc012888b12de024c4b280a512ae005c1f583ed08e219b423980dd0cbe25642b8848d12da14842cd88332472073c61f8f0112120e9c2ea8950891b009432f895907d224fc8f3895c838323040b288e0814b009432f8959002e0fb41f58473014a070485681270cc2400c47080bd12710706012809312ca06ce32f849112b10296452809312ca029424f90ac814b1bac0f4809312ca230445280130036127c03c808b1f39024e0498017004a0fb41f584ab08e6165c1f4865f29ea25644ae83f1229e12544528661024e02d447080bd1ff9024e00b87ef004b005c01281b312b212942be85ad002e00940d98959094a0fa41f6857d08ae0fac8ce80930b22132400d8127014a1c8c2b541b38366024c012896b002e16441f4857f0e4631ec0d581c10de24ffc7828531274624fc95c90dd0cda11ec256890912ba0e740b985750a32072c1f887930f2e463442c84d30d7e1a849de88b8838325b4246895d12d6172c2e1862f0c420fc40e0448da02200920e0c3e922a106ce049802512d6005c1f48013003648742bf92191c1e25b429586e70b5a23044ae84ad0c420fc4452808b00f23e5a049c017004a0fac1f685d10b961a2c2388891114a006c00980931182022c03c8017094a2564452801300422384069932481270094448801707d60fb42e885cb0d1611c42528959114a006c010889501f6004c0f590cb11c100964b5801712ca00940e08957012622544b780dd01ea24240e781b28127259401280170126037407a8909091a005c012809301ea242406e896512d623841af896d1086483441b84f3030b208c948409391c2024c460896b004a07044ab896509ae242400b83eb0d2620cc8db8591099245d44a68e41030a069471b409392d600940e0895712ca135c484801707da1a4c41991b707d611cc25481770126254445d88e10b0651dc4ae44d792ca005c1f683eb08e612a44ac88e109ae23041c789510876246c4ae44d7a5e60e3c4a8448d9182148c0bb939911c107060e08909004a172c2e8896b12ca005c1f683eb093a147c246868b112a25bc23880dd095225642b8946d129a238445a834b02ee2302246c96512d612740e08909004a005c1f683eb091a12a423988e101ba22d40bb817d11820d2c4a6448d92d625944ac90db106646dc46141c1804a005c07a88c8804b005c1f685d107d6172c44b88c5004a130423892990d15009644b88c50b9617444b589650d2620dc41188c901ba232c345896f004a25b43729290804b25944528693107e1dd4470883724e21fe441a918d106648e42518013004a006c246881d1182022c0e0807912ba05c40b284d71e961a64853481d802e16447208eeb129a4c744a8448d903a123208fc2c7023d232e4629299112d232694c8894918b25ac4b288970d2620cc8db8021003603ec44a88c3876e4a64930895112124fd44a6489792d6259445284a3118a25b48d2883910b2225c4a888b9002e0fb41f586210d4a19b44618470918b23147e6895c918b133c4528013004a006c47088c51182022c0b88205119923162e585d112d625944ab8693106646dc44b8951002e16441f684c907d639044a6917512123b8434584711dca1302461c96d0e5225ac23d8965234a20e442c88b9002e0fb41f580210036) (ReplayFast.packedGroup 6 0x134c7e4834107a607b400493e3126e46d470a43638dd60bac2698fc927c61ac41a0836304ee05543d9c1ed1c291e96864829521a5134e17586eb09a61e5e8668d01052a435a269c34105d60f4c1aa8c5f09a61b54004823d846a08f4a8a44d385d6197c9f186b10ca61aa41aa86a118be1da42f486eb0bb218ac304860b046a049c42484d28ed30fac1f68471002d1d5e1378e748eab0c1c8ed464f8e52193a146c0a105191d1e9d6945508e51d0e5fc822c8dd719843da86530e863bfc33082eb06aa1d1c1f0813f0dd51d1e1458a4307b6005400680a7011e052a3a1ceff0cc2194c1758a430dd60a2c05383db02a11bae39483d307c20024178831b06224adc39c46d58b061c94365873889a71b5489184d321d11b569968cf3092233a2269c29918be332c6608ad109a602d235ed3e900a51abe0d6817724a64bea350c01f1d011a462c4916e8cef0a6c7f84675852a0a847f3463f8aca24bc99b400f803a003c06c45ed98de31d46398abf192a2f8a2f5c4c7238d08d611a90948bab0054006808e8b8f0afc7aa45c38b06138a2c0c8431ad50c9615d811b021e36320d8c1b126510b6645e868480730f6416c83410b0200e485180e581ca318a01cc58106820f6416c829107a6428c48e8c6318ea4f2c1d69077064a42741898311062a40f483490b700721e8c3ee83968b030f6400c452d958a0fc4563450b86ae0d5404844f986121af2274cb951821135e0b292cf25c9134e2b88780899302dc67a44a7908620e442c8573059652dcaa487df25b512361ad8c64883f544c20f41c589a215240e24461868a342a22bc6e50803061424243e98a623c621eec62109421a920dfc28b28aa0a240df856a86fb140c274437b9db6481c8fc40258786009219ed08f1eba04547df42fb8bc2094c8af42d580162182169c5bd16d50a7e334836484fb160458d426b8bde09ac319425d892212746a0423f8b0a115a118d37f14a5082e296820b0daa1c5a080c10120ed088624e8c9e841717b42f5925883d3019c8be40e598ea0ec45f1405f874e358202dc05b01ca082c11f81e90442017c77485610a061d2410c87a50ed61e8c3ee879d0f8e3a2c0e191e91cee08c41ca836b235d08c61e983d51d4e3c340ec91af079e0dac1bd832305f63bf2110c20b1d81085e2e391d483d3082c14f8ec081cb016c02f8ee90a02140c07281e90492088410b82ad0c2a09c4715422183d2090c76041e99dae03960f480e50542088430581c3046209041bb832304fa0ccc19a8eb304ba3ad213ec32304a20ccc19a8ef71e0609761b683d506f908c61188251049e388a118ce0d04aa3af2110c1e901ca09043e28239038608c419a822084630f541a08b7884433ad41278e1883d3017c77481e9042f084c26584c90c8e17d42ec41e981ca090402f8ee9098e182c0f4825506363c8415081c3055a470c5b784d11e2107a6072824100be3ba40f482a103860c6c71482ad098e470c5b784d11c3907a6120805f1dd216f4021822d099213341098063004e0a14420834511390396120805f1dd203940f485bd0c163a1412a8e0b00860ab411641e980be3ba407282130996132412e8e0b04aa3a142f786470bb1039610984cb099239ec1288e850c16191c986405b9d16016c0e1820b00be3ba410993ad217607a4148836b07ba3b5c07283990fb6470463b8ec081cb090c1f4405b84160a840e1805b01ca090410b8e611cca093c30787c51c0d085e105823f00be3ba48f487672382090410981e9042e12343078eab04a23b3a10bc32104423aac1998e5081cb016c150820b047e017c774864d0426132c26480e523d21d9c3b491c10fba31dc755860f042e17641b585f1072a0c841ea833d1d6903963268213099613247308e650432183c10b87a30bb20dac3ee85f1072a0c841ea833d1cd5016e02f8ee9041608fc150821300b60a8473091e90ece1d540f48ebd0187092c862405b8cda090c10c879d0f4a1e7c3d5876d0ed61f0473b80970216016c87c91e901860b548ee823101ca03a43019175085212049e28460842f183c34880151c6608ea105c05f1dd23a2c15081c3055a2da2044c0150d21017e044820b0112017c10b821503d20c5414b80350132132c26682210f3a1ecc7928e1b068609f2110d129044217947904217842e09ec15d80b1057108fe01a80331cf5082e1888ec08113134c77e405f847e082c269829701320b4c77c8e7f1d8a16cc01981c30f6e1eec3aa876b2aa645848f48e171d32041c734805f01110b4e188823f852e09ec15d80b1057208fc8ef8e7a847f0aec058827b0416134c16982b9052e131c18a823f094e090c128824f1daa3b3c70881c308022dbc2688ec8894f0a5c04c84cb099a31dc62f879d06861ecc13ec30f06d609f2169c29701323be47628eb30b66090c738420b89a60a5c04c820b07a60f5411f803303860b4c77c8ef11d3216cc3dd876b22c247a408a8e691c2e068c25342d383860a5c13d82bb01620c4415c8b68847f134c14b80991cfe3a1c2d98311062a1edc73d8e892382142a105c4d3052e026411f860b041639fc7438e850b661a643d987bf05a609441888e7a84170a5c04c803323c2070c105836b09f216cc26b87bb0f663bc477b876b0f7e1a648f482d31cd209042afc3351c5d13e626584cd0abd08fe269823f09f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b2430c2c70afa0edc0918d3d1aa221846a98359024634f42bc83551aaa3354a5b8c6c90c31e1441f877524624b1c0f680dd14a602e424c811d00ee233a25ed1d909792136938930a8afb354416383b7068215f2425c149027a400a3b7c8bd1a2515f64528d5688cb15942b38384858f0d6416343e98aa6159439c42c79a462dfc16381231a7a35441f483410026294c87d8833247223321f4c2c7024634f4009929914a607f405c8fc70cc2035a163cb7f15da3544163834111850b1e0918d3d0f0a20cc8db857124c24a6400c88d311ae0e7498888bb184507de06f84070912508a091c1f7024623f447488a7286e1f7c5a5866914a6113c47a8bfe83ef23a40918a3b1da2071c78594370fbe19a4529847b094a113c9f18fc7016e2f444768bd28247197c47481f111fa15f4479884b03ee048c44841f7a5f23142091c86111d223f41db81f914a607dc0918a9d17aa2e442938079276a2132091c86110960f4c47481f711fa19a400481f914a615f447981ad02462cb457e889707d245a42508465164d048e05b82c725f222746c4807909424ed43b7812290c323a447e86690afa195c2c78904909723f4474857d0cae19a40fc81f103ee163c479843511a2212c3818c4f120a236a425c1f70cd207e4529857d0e521ce435f86570b1e212c43080791ec6241468b484b87a607dc33480090afa195c0fc8a530b1e24144848afd112e4ed431084a110aa212a484c1f914a64dfc689490587661ca497a924b0ac606fa47ec8f31a4523d605b8fc691e723cc32f8d5291db188447648db91b6308c1188c5091e723cc9f588e891e723cc1a0835911d23c241aa88f5286e142c4f98f6091eb1a541aa863703f20f6c28589f31f2a3e7c31c862107563622479cd5706b20d0434a843511a223d4479835511fa1c7c5968afd0c4214948e248fd8d2a18dca228d89195a05ec98e852700fa50fa479c8f303e20d541ed850b13e618dc7cf8f95075e18e247acb291bea361451c862306aa32a2479c1f903da2ca46fa8df724523132478cc1302ee4d8c6aa48ed953a2d2c7f18bc491d310d4472c8d11aa123860fc943691b72ca40f88ab491a306ac5bf48478a42211a2b4d45918f10ef678b8569147d06ae0d588d106ae0ef246bcd8927ea3142469cd1727ea313a464c17b1ed50ef61de81ab068223421dec1ab1a7a0ef44688d13119215cc6aa8d531ee2233a461c8c31a25232668988c90b0a1c8c97b43bd83560ef4468c38f1a610ef60d583bd06b2344c2cb8d070ae6294c2ce883724e22bb49ea88cf86aa31b2466cd13263a355a465c2e107c10ef62cb83591a0e232c68982eb0ae6167441991b7119a0ef40f683e0919b4fd460948cb9a26232657688c39b42355a0d5c1ab16fd22d61d38d12835706ac69e8d310cd20e4c662475185e21a1e521879683570d5c5bf81ab1a451936180872f0ea1103e4648d56835722d410e87291196230c57688b50b2e34f40ff8785106646dc69888cd29f60f0478f9547249606ac3268c1302ee355400d8083081e294c343943b1a8d233639485850cd21ce41c986bf19fa2ffc9db8cfa91970d1c45a48c99a6229c460948c59ed613cca5b448b8916468a461c34111691f4e06487d2918338f413c48bd876a551c3c2883724e2208c1ac8d551e3a13141aa8c6d27aa09541268a5303da0bac9e5906c91773dc41aa8bee80eb07b403a47a9874e148c36342818e3609243d48280916b348c5768b7f1a2634f42c292f91aaa518490b48a5916a229461148b59966304a452ccd72621227697c83b71bf9225e59783b7161122466fc92f91b59218632f8b2a909336b40098d988d8f20741eb853d0d8d211e63c923d22b118a6314929490831cbc1be482d99a213121bec1bb0b2a0f0c9e4837d2309104e1c7952481a70e940be841301a6210a40ed21324691f7e2bf85ac812722340494741875e1d02139c6f5085209ca3edcb991b0636046c58e1f1a2d1efe29981eb030206a2101c20321291ef624889008f77148c51544af81ea12bc23a88490ace3dd23dcc72924d61ede2ab83888f4b1ba46024757a1920a643d246eb86ae004e3308012809b38bc1bb814a8027013400980490cb60d54116467586aa223a009c6eb05d61d5c3db8341002601341aa86750cb6318432f87b91ece4f6c20d90d08f730bac09b90588f6f004c17586eb068201341aa867518c21d5c32f865b27b60a5486384170836432409d8f648eaf0d04009804d06aa19d414e801305d61bac1a0804d06aa19d4630865b0cbe1d5c33b93db08360a6488347b38016005406c47578dd60bac09b829920f119de14c8f788ceb0bac62f86770eae44dc123825321ee19d47c5475785d6094412782431f3e19d4881467785d643ac86b825504963dbc86086758276018c9ba86b6809b0d5402644d3810209e2026c341009a1bac1758fc927c60d6462f84d30f6608d2269cc5f06ee0bac3d99514809b0d540264363a2160a6c7f7423d9fd60a6c883404d8cb608b40058341046e0bac009865b045a01348e183d3047a317c18d85c3001248ec859423d85d61bac082c6750cee4432009c2eb0bd21ac411e820f04e20d8c0f6875704de053c11683590636002c0068013020a18fc39c8553125e18d21b1c2710eae055211ec6eb06820bac2698fc906c6317c11e86eb05d6) (ReplayFast.packedGroup 6 0x3bea410c08b1042220a460c3931995220e2bb8d5b0a2e167441991b71a3245d460c48219182220c46688ad0302022c97983c3275e551c06e834d0a2e15dc2ce883f0eea29646af91770cd2350a1a6c34d10424dc21fac3f51abd23360458d5a9107022c64b88828ff7101c23e87fa915b22b4460c08b115522b698188ac8c9b0f1432648ad81162bcc456808b1a32022c9a38c18915b022c45588c1115a230e8d383c3002e1cbc0dd861d0699230604588ab06fa22b245ad3c9116a2272456c8ad11810d36397834c915b022c46183c3078a22b2461c08b15e6022c46188ab0c9b063432692c69187059404584cf1a0e15dc6ad859d106e49c46768d189183022c45ecaf3183251e46ad48ad871e22b245dc57725ca488c26a48b58df6466a456cd6f161e51fc6da4629840a18a2288c51124bd22ae1c78d28914b4a2c32c92a8913b0f0c8c24897a79214461e18511275d0e2e1e181bb0715220e1c7839319c921868369091049a3d52424c38f0726198456a408b8116211e1e983930cc25012410c683002d20363428d10878f155c0ee408b86be1fa40454203871e349a045c08b0406208498184da877b0e3c585420390c2022e1e3834701160ef40b2851d0f0a51e4406408b81160ef41e9820306ba0bd21dec3d3040a0ef442343c7878e038c1e3884910c328dc26d4849a7ba211e28e8165146e14e43c2883724e20e3c6768d0a901703d48e84539871e34921e3c539078e14c440992b9073a303c5ce8ae8878f4ae41ce8347108e0f1c55c8ab310160b143348aa8878f14740b283c70f0a20dc938838f19da30844568c1c878f4ae41e98c430b0a0f1a423c34725720e740d68b9d108e16141e983c7a5f20f1a423cb2328c62bea418c38f1619208655588210a2e1eb47d34821835a2bfc1d2873c902712cc8d9480d906e49c46768c088fd34ffc369888706ba479229cc53925720f4c1a383c68a7314e43f48aaa90170f4c2bb81ff156e425428b859d107e1fb49898393154e0b6c55447e9a42a06b495c9303073a1cf6571946315dd14e695c9303073a2e740e88c0888bb0e3c605440f9aaa2bb40a9840f08ba202c17393031a2511766ab8c131062104c63683431a25103e6aa8aed0e7a103c1e181e302a60fcc6a888d1108620cc4049371279219b434185111a8e14e49d7440f83c6054c39e83f31aae354442189a30f0d078e6a981959aaa06540098153081e14cc22e880d1026294c4108c1303d6078c06e8d571a2622d48ac92630fd2351c3b992eb22ee34f2410c15300260654207845d101a14cc60981eb2431204e29981f5102612b42d74813901a204c4c88d3d1aae351c60988b52656411a409c53303ea4862406d36f14a60b3c3b88d1288bb06542078153002611741739345182511769b78a5308ba0b3c6ab862122f1117698182e6881f06542078d510ae6344c7b8835b18d901b6078806c881f0d140ca4401878611720cac1951aa508c67128278832b2bb46aa840f02a608c439e836b10160df4374817b1aae0e9c87e8195059e22145298c3f0df210021bec1bb0e5215fc2c783c325460df48c284fd0a061bec78c93729017304c209c1ad0dd205ec8b683a50825103e5768d550e7a103c3c3c21d1a25103e39e8d1302a64c0c6ab8c1310620d0c63642319aa62bb46aa840f0462103c374815302f60c8c4728579020e0b9c1b587291aa21e1424b8f7122c630140698837134606540378617073a0e4c60981bb1aae31b466288f905b62302207caed1aaa054c39e801311ca10d46a88785107e1dd42078a53059e02e44239177073a037422e820504063f1c15ac2b501ad103e6a888e50e7a103c68992c701ba03d43c3866d29f610023c3c78510662024a438d46881f004c6a888e5092e1cf40ff840f02a6004c0418c230e52129c1a18bee8edf0e3c6d5473d85ce054a139c71f0b1609ca1a4c1ef0c510b9e1c78d22857f188c7b584f321e1054e0098d3082471e1c3ff411daa3e054a009c35716fe04741a481231a7a198400993e301ae02f415f82e70cdd0afe33093e3017a004c1aa8a5313e6024479b82bf18d919be4f9866e8afb002c98743498afa0d24453811c8afb2bb46a98c13023a0d242be87290afe1ce435f921514a605dca5d8d548afb15fc1db81f927761a3c85a84019aae1dbc6a34349823a048c1e983491e1207c490e873d161236c46d786e50afa1be442484011b4d1cf60918d3d023a1cf48df8a53017207c47e380d71156232a39ec1af023a07c40918d3d0af21cf452980b91f8e4c547b0835513e51cf60f88f090df21a3c6a387df08f616242148d570e3e1dbc79588211016220c39e476f8ce2354a1a4c3491a461dbc08e83910f3719849f1476f95da04740918d3d0ede0d644788d57023a048c2be92610b2e445c35f8d5311b635549c48d128ba717342e9868c8edf15fc0fc933527761dbc3cd8def2452312a3cdc71f0b1615e4214879b27be3a94a60479b989e2064628476f8afe4eec0fc93350ede37bc6f88ded0dce51123b7c1f90afe4cd46ab81b124c20064336839d2816203440988230f36395c6898c4f29c631422becd3d14a602e403c8fc7262a3d821a4c1ad035e30b208ec11d16fd0b1e05c853a823b2bb4163857d10c235443b781230f0a20fc3ba8d3d0026294c24c80b9258e0d2406e811d00ee)) (q (ReplayFast.packedGroup 6 0x13c36890110a620e3c1f1929f0be619a438c872726da1c5c93782c1103a25c2160c3a7074625c200fd27f0a620aec16182c127c6007c109866903710ef6225893e85cf404429888bf0e8a0b9c160838f253e297438c881c85cf0e3c45442c1a4fe24fc02786d107a60b049b687170de61bbc1ae917310a10b06334835d0581082e1a387cd041648543f482e68417294ca128d3d017219841ae820a85cf1ea452986d30afe0e3c39c8dad1ad21c6416788e48417035c33741d7a72215ec378820b233e131c29885950dae0d7444392d70b9a181c0eb872a81c7038404580e30f7e0ef456e82e6877b0ef424c927f02c20e3c49f83ef068e1dbc4248af712e21e1441b87f924e246d468b84a323e620a2424c38f0ae6483c1c9884915aa2c34251893b106a4f9c3348b068edf297490789ee89330ef452981ab21f60e3c584883f0eea12640c98d130726337c3308c7d298e01dc1a88c8a877b0ef41a3838f1ad50ef642f876f071e0ef40bd83a7117a0b3c97348bd931646d46d9485f871e29a23dfc0e301c2022c1af92550f7e0f4c10292311a251efe92a83a706d6294c6a881ab21f620fc3f6950b03260d7456340e38116038c1738add10be0d1c45e927f02c21efa45fc38f14d9217e45e8d5c8f530e3c6d84787871e292a071c08b101e28dc6ab40e181c60382140c3a7117d0386070808b0f0e0a04407838f15ba2b921decadd07790a06070885f071e14e446d81938f0a20dc938883324724abc29186ed074e05ec3d4920f222648d40c9832b0332058c140485f811603843c3880f8376131c2ca8729101e23d23c3c2e70f0e0d7c576817b074e1bb46a887a90a461e144198837255e49c4197819904920d7463640e181c2022c42f8d5711eb49fc49f8825809e50c23dfc7bf1049217e045885f117b1c8c8fa485f946e0b9a1e3c473002d038607083c68f7f483c1c78d70878f022c1e387bf0dc61b442c291fc878f10d42ca8a3703761ca41e384c7101f111c49f47bf886a06ac6a843c7835637da1bcc4ff03b9056e1e385a881171efc1a283791a32203c42f815b01160f8c3308379075206b437693b502fa200c8bf8d5f06f219a46a180b909364452407c3791832217c3e687bf91ea1efc1bc88aa8f7f22f41bc87bf043a30620adc37914b2217c407815b11eb0de457993f701151efe1bc8d1882b7217c1c7837902b61efc69443c9868a0f223dfc729183205a47be81bb01e23a343df415b871e0de40ad8d28917b022c1bc88fc82b7217c045837902b62bca3dfc1f5030248bc37c80170f7d056e0ad8d1926a630623dfc07f004e05ac3df485f871e0de442f8d288bc70fc42f145578aae49da42fc37910be08741a288bc90bf0de447a89051a321984045885f22d60e9c1bc883f0fda357c989835b18e5241604583791a3223f60ad8af291eb0e4c1bc8cca90bf0de46ad408b86f2022c6b1482b859231d2410c3a71491180e05e8a4e8bc702e48b344f18036009a106d4df14b5056e1c7858b0a3a130c98b817b27ca1bb41d388bb0efa1dfc938881f07ca178c9579239231a444c106815b06550de6423835f09e20de490a83470c06345a1bcc4f1011620841af8f05243a0f4c0fd84ad0d1e487478283d303f605242568347242a0f3c1bc882b22564534165835d1ad920ae29888131a8a346c0e88af4904313c41a380e30f9a022c415885f13d6292444f88a3104120ae07187cd1056296a479c0f51ef913c62788d590116358428b857711e6305ca3683471a2d23ce479835f15e1080e10e820291e7259c4b4808b1ac220841c78d17043a349a476d46d1a1523a61e983a71c4e302239ec6ed28bd13c61af84f08c7b126ca6344f189e218f40458aab035a53ac1a3873c8c7b13c4045863d11d223b4a3c88f1868e3022476c3471a2918f66ae9479183513c6278863d071e236e1a38d0a8c7b022c46d88e9071e18f458544f1843a23b42788ae30726059468a8a491976128c3348f0f07e2343a278c21d11da2b8c476839302ca087468a8cbb22d619a4419883f1a1e20243f6835d18c60b2c43e83d702e613c41ce93af01ba03d49bc8d1091db022c46d88e9074e2bbc8b5883f0fda4c4c1ae8abe91d305940bd887d12c6257c41048db95ea05940bd887d1ab9180e04588db071e0e9c376858b09862c344c789930a3a180a46dc38f1b7520ae167838f07c648544158b1090bf15fc16786d3068e485442f88db071e1ce457b871911cb0e9c40e48dba42a209242fd215068e3c1423d82cf071e0f8c334882b11b64f846b3482b8cd24854782847b27c23692412c38f16211d161d383a314b91b16376867128bd18f68b5883f0fda0e9c989835d1585109e24d851900f618941f894c72642109a035c5130c2201aa301d3e502f64c5c3be877f24e222ec9579239103e46342f1832b2226056e30186b90a3a162c2bb84c310561b1438e885f0e8a1f1c31e82ff02b62092410c58b098605ec28e86ed27ca1df440f83a7255e444c301931706561ae43bf918d247215dc410923491b70e9c46bccc327c9234e3288da4915b0e9c57141038dda162ca15817d0205208638e882a811722b41a2882101160f8c46b88d31a31235e3308d5e91a7208404588ad1c1e07ac0fa8a59059e1dc460c48d18c4a109a467c51919ed110e2688442919b07ac9a848838d9a) (q (ReplayFast.packedGroup 6 0x1a5400f86ff032a017c0c88aab02ca1024607423387e6017c60b81918f9a0642106c34318c90746243820c8323064437c808b0dfe007c20781d1071e08cc173862126d6121469042e784660afe1c783f31a4d08ce37f801f081e022c0e8816503221be41f9935304661884204839326d64f8c24286691a7508ce3e48d1683a3064437c83f301162bc4372929110461bc20c8c19103a21bfc00f840f07e60f8c04581650cd2295c2048a4e83231bfc00f840f011607441c7816507e61b947ed8079032249343bf8763231a21d41f1825b21e210441d28d17043a19a46d1420d8c4210aa0e8c4db07e6022c37f801f081e146c10e81d113ee27b431083a7234246aa0e8c21d07e61bfc00f840f05ce022c28d91a1115a1c9c68b84431649017e2bf805f25820fcc0e8820d003e1bfc0f18aab277e0712106cc1b03a30e3c02f81ef07e6007c1068723147e4fe4373808b03de50dc37f801f03c651145868d1703a2368a106c05f03de1be437f801f07e6078c261808b041a36ec5888da90c42387c2c48487080e36943ae84b329a235c2106c21d00be1be437f801f07e6078c1738d4515ea07443ed405f871e083402f82330f9a302a119c38f0dfe007c20791170d7e0714572420d80be1b8a0e2c5770ede022a081d54722e5017e02f820d0cc2040c0e288cd07f22862106d3e3041a0b0c1628a191142295c0ebc3c30699040e02f81030aee022c33091a102ca1d1435f9117038b075c6b0405f80be0d141f1805f26060f4c33081c5073a087492581fb14460d0c33482f5055e4bfc6a241c58cc2017c981808b043a2af45118c5b07ae1f9c1a1882324e20afc5fa405f87c6017c0818729011619840e2839d2686551c60d911725461d3433486bf0df61904a7b8917121a244a0e2c05f0116040c28d81c514b6233488b8a1b0d7e08ca0e2c05f0116040c28d81c5119a445c35f8c0904671ba48d441c580be040c68d86610aee022c28d857f0dd246a41eb87e50cd21e2c4028d45017208cc22081c5087d08ce299847b09361cc42d4405f87c608cc08185770116198430081650e8a1afc88b8a5b011605942bb87450d7e19a488b8d450cc2346c05c857727ca05ec02f877f09ae126ca44460195ea0df4555423387e608cc0818577011618040b2874511ae1afc88b8a648c0327ec1be89e68467040c1f185770116146c1eb86010fca1f9c2a48805104608cc0b2874511ae1afc88b8d1a846719840458233269e1afc88b86691672351405c849b088118061eb87e724e218040b28079032118063f388230fca20143c586610116146c119934f0d7e445c3348b391a8a02e496c849b09a210fa119cb0306fa2ab2081c6ff003e1d04207405d8e7a1b7c300925d10461b9428d870b0e1e040c361824b07ce017432287af0465110e05c83a70aee022c28d86e523520f5c3f187e524721e2c40292350a96151c22192d88f93022c28d86e5074e4f940bd877d0ec6205445d887508221c3a3dfc08b0a361ec60b293088f53243457d476f82ca1d1691284f325991d0637f87cd18251cc60f58c5a885719c4352842b10a91cae68b93031ac11c9e31091aa8dff55640b786dd0af614ac92c82e728611bc62428aea8ddf01e403d8ac28907120c66346df876220ba36bc1ad0f910fd61fa8d368d8b1da4779467f89061ec227cd2db01150e2e397838a85f700bc17d44d58e6213e212dc57709a9019e033825a8cf71784458455980262eba054c559015119ce421808a803f1c0c00f466f8cfe19ec34180170bb116ee27785ba8b9b133c7b44531894220f20e4c481039113b6167935884af01bc12b44e1875e13b224cc00b046d0e864a383a1021e201a1fcc2cf182d0e9629493568217042c7a343838d0a497a1bdc3830e810b9e1c986728583164437f8b5a84173bfc207408b8116198400f88c083574b7435a888a81c71b7c1fc84e08117022c00f81e31dfe22aa00fc01f01c606ac1af83d32645075e1678a5a8357038c0d581d70af6391a0ebc1ab01c6007c36b91f902de3b6c29883d3294a07ec409943083570d1c1af808b003e038c2bf81ab071e22420d5c1ab07a648740fd8f05095a48543f4838f1ad236c43628da6835714c41e9921d03f6204c69e8f05095a308c6278ab5189605ec29387e918a61bb441340e3908e007c045834701c6075c0d5835d041649fc0b08add058229c457883a90ae629c42738add07a60e4c17b866905ce4c4c56042e789ce0ea46e09313092e2b12160c1ad0ae60b041d2920f10f22b3c9898b388583520c581420ba4fe058456e820b05820b9c5568be50f0a0b2c95342e78ae60f4c9078aa707264c4c17b87eb0cd2495c9748ab284172b7493f816111d2082a160cd17241e2ae2105cc29241e2af20d5c0e303ae06ac2b98c130416345c6fd84911b81082e2b981ab092e167c41991b722ea344a0ebc723253e0d7c95c839d01c615cc0d5835d03ae06b42b9931110f22cac9898ac683af313c5f78ab5092e4c4c91e935e81c70d1c0718d51182a527c0d68add06ba075c57f8b312ad22b220ebc1ad02ee521466940e38e464a7c6a840e1859e1dc200fc08b01c2038c10586d1127e0d1c00f94250be60dea00fd25503ae4044173801f05820ef41c7899a877b49fc49f804f0da240447828531077a4db438b86f30fa24a7a160d27f127e) (ReplayFast.packedGroup 6 0x5214637933f1ab101fe02e8c14804f017460a801780be005c01380e100fe022c339883710461484a2686bf0ae621ec39d83d31496079c2ab83c926b9038603f808b0ae621ec07083a708c103860458673107e1fb42b9887b2a16123203fc16b00fe0e741d390a5043a292203fc16b01c206ec0458673106e208c290944d0dca1c3c2ee883324724abc2b9887b07a630fc9d083930d3217f438c871d0e363a341ad821d02d20bdc03f866118e101fe00d818104aa092c0ac81e7245e3df403f8e2f1ea10566451889f02b229220b5c0e107aa038416182c9011619cc41992392742151c56e835b0ce620d440283d305ee31b433485e318d103860c084f9073a0e9c1c990a5275e03741a28821058e031e1738cba804f0e4c00b805f068a017429c80e10116060402e81bb02d2006c05a896114aa079c91788f31efa060c6a4835b004e031c6378e2f02d608a481782bb05c607446ac40e181c203fe02e838f043a3492070c35b15ba017468a83d305ee017408380e100ba354422182be802f0e4c07f801700be0e3c1a2808b0ae632f468586611a4e3dc4246401780be0d1407f805f002e4bcc1a682a71492022c2b98a571ee23202153c3d325e6017420084dd014e03740dd872f078623e49a88673107e1dd41538d1722ee066c173c6691a1d0a9e1e982e7011619cc41b88230a421ba438786170cd20e9415d82cf05920a9c63843a5811619cc41f87750ae60e947b8917706b631a21d2cd41127a14ea1a6c1bb0e5e0f0c30e834c854f088c34440178376017c0c083d302d21ca456e8e8d054e296c0f388f3030648bc00b802700fe05ac1ad82f70cd2031c11486bc854f017c15380fe85cf0d6c17b42a7999a0a9c1ad882a854f0d6c339883f0fda060463a950b073a19a49d78d4501ba0b1a07fc0ff00ba49f46ae40ff81fe017429c40ff80be017407f92f31ab903fe02e8d1501fe017c153835b07a6017420080dd00be022c00f8d59016a29546378add03c6146c13f88710ee645dc15fc6691a7d0a9e02e8d5c81ff01746ae896103ad0386a7e8a5480bf553407f808b01c21b9415f805f0ae652dcaa541918ce2122a07fc08b01c20afc02f8673106648e44568c3f09f21a6421140e189b6064457a872f011601741e980ff03fe0a9c86c80e115de27ac25184a72a950386153808b00ba0f4c07f81ff21b203843d6867281c3017457f80e113e90a9e55580ff843a1374142872f03763a3401283c30d2a022c47c830700be15cc3398837104603fc57185210dd23dc4387801b157e185c11181c585b6134a07fc4dd050a009402e83d3040a10048d080d5252a14140c580ff08d611b477289f1211e0a9c7df8313038640e20c8c3a5032207143398833236e2bd4981875e838b01743308b30832306441d2419587de170a0c8c1910cc22ae20c8caf10e5206ec74681d715e9017e577805d8116007c1e986ff00be16340d6819126de103c261851b0aee065402e8177071e1efc5ce81c50d5e4fdc45d877d0f060f5435f86c107c646dc42c91170cd24e6c6a2843708721f8435186a70c761c8430c8705109e207c22f867880bb0e3c04583d300be06449b78ae500be1bfc00f808b07a606449b7840f05ce01740ca83e30afe1ca4aae83d326de19a439c86bf2a961ea2173c3e30116065437f801f07a6017c0c8936f081e0b9c1fc91170cd21afc1c7890d160d0b9e04581950dfe007c1e9805f03224dbc207851b0cd249b435f82e70f524c0c4868d44832b0f8c37f801f01160f4c02f819126de103c1f983a9173a06541d243f3832a1bfc00f808b07a6017c0c8936f081e0fcc0b2838f0f7e07143bf86bf07c6463488b866911a50fce1f983e287f30f4c02f808b03224dbc57a43f3832a022c1e9805f03224dbc1d2c661106106561f186ff003e022c1e9805f03224dbc207819507522e7415fc66115e106561f186611ac2198404586ff003e0f4c02f819126de103c28d9303222e345c35f82e683230e941a1805f03220afc045955d07521a5400f86ff032a2e741d28345157d0e960c8805f01160afc34a801f0dfe065402e83a9173a5574631835b15c50afe02f819107521bfc00f83f303c62e7402e8d17068a2bc202ec4c30752022c0d6873d0e1a32943b8863b0d760172119c5770af234f20e4c4ab080906460c8878703921a5400f86ff032a022c28d819100be071c1e982cf0ee208cc391840508f60e3c1f191170d7e199c32c8ccf25161d2c336839d0d46215442b91b7104650a427987068467064437141c9857e06460c881c92606296a0c8c1c90116064434a801f0dfe065428d805f0466445c35f8a4905cf505c04542338392064434a801f0dfe065402f8a65268e1dc44fd82cb06b628d20e4c19103920f8c9818695003e1bfc0ca8233068a2bd20e4c19105ce0f8c88b86db110619a402f82cf0ee2006c4a58d0f114a072440642e780be064416787711a3508ce02f86af017219a46a2419183220fcc52b419183224c0c1f98d608323064402f86ff0116007c1f981e31a2e146c37491750ee21e5416488230e161afc88b835b196d06461f9872b00be0fcc37f801f081e4d1c578405f85ce14cc045823300be06442bf83a5132207d42d484ad09d2303a1d2c2e70466017c0c8808b0dca4a4443a87ed143245641a288e885cf0f8c334808b0466)))) (q (q (ReplayFast.packedGroup 6 0x14a4a2146cf9af2005c5c946c396a6005c62046c196e62b7c6d08cd88d7b31249fa8d808a7f0eb4571453d987a005c5a644e78fc6139c8db92390a7e14f475846bb83fe428a357c62314711636268908c87170854109838b130901c60e380708a63128403c88230ff249c48e785308aeb005c68641f78aaa07da068c0d126e115261f885750b1900ee0bd86e9007510f640d85490879048e03e852702465502085c10b1e811aae1238f768b1b101c7734541836a2e6a247c4070a4a16340be86e90a824eaa141cc3505050dd61ba91b9091d1a8e00b8b76891f123c3674689933e005c47746799876005c5a5467394ce005c502464d9562020c58e4649835a30aa322c0c71a71176e7aa909104a64162141c2830f9635fa141c2830bb518ee1d692ac8c3b507413f46198a4a4eca1bdc37b27bd176e2ed8c1e8c2b1ba499946018ce22a6a2fec01705960b3c4ff4307802e0c1a2f6c01716f5179600b8b828bc7005c5a045c98586122a2d9c017170d162608981191e6115de08b8fa48a9b005c5c2454b87522d022a3c40f0ab114ee03d807d13f114e600b8b548a3705dc2919398856b113c15a440986721022289c647055a17d43a143eb87d623da27ccde1002e2f72274c94f1bd611f46f943ed83c62f42173c49d05cd0fae00b89aa830f061c94b43c787d60fb41e344a98c8e12a43da44db802a48da234c4691119134e15685e90c8e084c316862b24de08b42ec86c9001a135414344a98e5206fa220c4410c29129e91f928a891b199c452445d88ba4b52145c291051505d605082ab02e9122e5268481802e280202ec05d170511b6507801714e50196030806488c334cc22fc01717010afea1a82bf13d508e611b8239002a3a0a17bc2f71705036e446809301b5117698190ba85130a4414440c1812e0302221c5030ac21d22220c4fb0e2d10ee08380fa818300ac0848e0529e2030212fc09904be0312215c2b70276035a209c02f17ce0bea15ac1410569104635593ec88130cec28942698bea0acc13443f984e60ae21f9c24114590f8e1f88a52879327fc03c8a8e817f025c08480be874b370c1f88dd2811302249ba439387263f5c5d483a717110e4e5cd8bb7075a2e2a1c7cb7916ee0e7c5ba438396f20c1e5bb83a3170d0bde5bc82cf14010bce7258b8685cf121c2498de681cf065c07341c5838a357215fc07d14490a9e2a58caa851f2d3c3108b50850b0fc45e142738c8e172406dc0db051d097e8e585b2845f3eac7de84d11f8908366cf80831855080e4f08c3683cb0a4417941df807e4e9a0e8c249218107163388d48834312a421695431635064e00b80b7017a29ba0c1c3b1194905ae00b8d2e82b32be46be936f14bd03fe3128f5e81c315e42408272818f34d43388d2e8117005c68e407f8efe4a1202fd31d2676221202ec0171a69009e00b8d38803f2b9c00bc3d3003e017400b818f004e022c0e3817703fe0e4c17b807f28f24c4443e840f07aa05840e1858300be4a3412f8fc50bca2042045c08b004e05aa045c07f0726022c013932e81170e4c0dd8673106e49c40d08027002e063c00f808b0e5e193465d93e5081e1374a2a85ea81170dac0138017199a064c10e8cba80ff0e4c05a802780fe022c00b818f003e009c1c79479081e160c0708661018e26bc69340e1802e063c00f807f004e51e4207838f14e23bfc6954027804e031c070845c804f038422e801f00ba022c03f805f0aae19cc41b857301c2009c00b818f1dfe0d0c97a840f073a05949b584f90f7609542f6407f802e01fc02e818f07a603840ff808b0106198452a8d4b1ab101fe03f80e1804e087407080ff05960e3c10640ff804e198410140e180ba009c070805f07a6155c10e818d002e063c27c839d03be07941028127026246bc7f882b903860c6482240e181fe009a063d303004f0e3c013405f802e063c00f86bf0dba15342074027802e022c0c7801f00be19840638673106e009c68b80e1081e18849b540e18b0626ba013c673106e49c441187230522005c0458529031e017400f83d3241e485c013920527ca13140b086bf073a185c2ee840f00de170c3348583239250c4946800b06d252a413c82bb05b608140e1825e818f006c02f86610e46005c0458529031e017400f8d251a2a25846ac86e902f6104c60a83c309ba06ec01280c7050a23e4183840f27ca2e343c1876318de1dcc43a86690446481469f8617038a01741e98a5513aa1002063c43b1106131c2c191730cd2199c37d83830c91017e045805f018e346c3728661065a345a063c673106e49c400b818f003e064c9f2820b1a55017e00b818f00ba007c6ae8d251a2a1f241054027802e19cc41b92710116131403785291046481430b817b0dd220cc957818f003e0f4c27c832f057608bc7c68368802f017c1ad805f068a009c3398833236e005c8ba808b18c60e4c1c78d0b0e52038468b955d1a36056406340e18cc232ea00bc38f002e0384605805f06b6009c0458573002e060c3728be3296e305a0c1c05f068a009c0458573002e0f4c60d839305ee305c0c18f7117c5060e3978027002e022c5f284a7092e19a4610416b87262fda070c0e107a60e4c33082f682b3125c2534027804e03861ad805e804f017c1a280270726017c1e982f715ba198402e808b28ce06b400f81e30a36) (ReplayFast.packedGroup 6 0x145c26185730b0e0594988817727364bec12d837106da05741c88179006e025c1f287e1086e452c3b38753139619a44a4416ba5da2bd2090c3590026038c0908c5d157a316c0b283b906aa2fd2090c35901c615cc60b8c192a120d545f1411f81c62aaa074c19701d1038e07184eb05f2005c013838b03ae16da071c11f0c8a0be40138597003e16dc979840101ba1cbc0dd84eb002e0e2c0b4802509ba0c2444e88b5032a05ac34280e301f1047e013801f002e165c17c843f0b6e4bcc20081e3024215cc28b859d107e1dd432280dd0bfe047c33485cb1b8905ae00b88b9058e2682090c0270b6e1914251843f03c6145c2b9859b106e208c09093c90dc23cba090c2f9004e165c00f85b725e6100421f81e3002e037432284a30a2e15cc2cd883f0eea0fd4090807b06b63272063c8b509b9009e01385b70c8a031c0b58575093e147c2b9859f106e208c41a801f0a5e131c0dd818105f2165400b8955003634b405c84df0e521afc36c86d10d9617ac69b842f269e17641608d0c8aeb131c2168ee482d719140b585730a3e167441b87f9087e15d22e5c0b907e21e3a2bac01f05f2005c6988d370aea34b225fc5cb0ba21a2c3b4416b8cbe005c17c8645018e16dc00f85850e5206ec24f85730a3e06040b58765258e4ebc336839d1f461bb4686416b8ae6167441f877505f20374334811f802e32fc08f8d34818f031c56e801e818f0be400b85730c8a041c3eb859f106a201469880c702d6005c4888d2c818f197c2cb8645020e12fc17c80170fae1cec34780c722ad137e29784df23da05841f793c08d8301ec468464585f2007c00b85b70c8a16dc21f80170ae60be410e8d37003e34bc4838d0d106e208c569416b85f205aa322c8f31499009e17c80268b6f005c17c84eb1a3915d6433953e89d713ac17c86610b6d13ae00f835b09d61c0c00b82f90aea17fc2cb863729b645542db8669098115d627582f9003e1c0c00b81e706b654d2275c2f9002e34dc21fc35f003d0fe62cc849d0c4a556a1dfd54520790be61ab801e84fb3d8484a81151f8d09763cb82a505e10656263827c81af161440585011635007e00f821d0c8a1e1441b92710012035c77f86d5081d035e00f86450012203c393821d0ae9007e0048017003e3472045d4e10641007e00f808b01ae00242cb81af077e19143c2883724e20be410286c1032a22cc9f2921702c2103c35f85c30cd2198412e84c1062e13aa0cac785106a20142918017136e26e453a83f9081e1b7494186691bc2371c2518941017205840ca843e8d831e1441b801712ee25d46be8a5f07f2103c2c192830a62345a1fcc785106e49c441a878b02ca4b64334871885f319143c2883724e2208c41992af003e022c06b80090d821c3420786dd0b0619a41fc817b11661ba478e84c502c2185c037880106420da417c82db287209e21fcc0d7077e022c004801f035e1914386840f0dba198439186690b06131c2918595002e35cc1fc8d168d830efc39186450a4606bc00f808b01ae00242ca8017136e26e439084c70dba160c94186691bc2371c1fcc4970d820da411182db07f11c8600b8d7d02f651dc20746c1816221bc94643bf803e022c06b80090d8219843c288371046005c1df8de31afe538c6f246c18116002400f8573002e2c7457c8853163d007e0458009003e15cc00b83430e41082e0958204811700241a386450116005c105927f133205841df920f1afd0efe00b8da11a19082e00b8863002e483c68640d78d82035c00483bf0c8a1c3410543bf877e1cca393c01728fe34c2390cc670f0234da38cc01727ca35ca386c785106e49c436ac01727ca3432360c6450f0a20dc93880d7101e002400b86c102f64b9469846c1802e002406b821d1a191916004801e81af002400b8cbf0722022a004c3550012198432240098c8a0d0400480d718be4a643758ae119b6291c291878524e64c2a004c34106b2191400b80d70d8206ec1da87291dfe0e1c0049491139e0f82360c5730d8219e4a5a883724e21b5400993e519751b5632f86d5260205844598cba81af1914375870d03760ed432f872901ae0e141c3831103360bf41ef82f08e1b1914375834106b215cc33c8719296a20dc93883910e191b063608ce48e330d641c88d288e1b292c382cd2918ca23246854679a83e2b92322d29900e9173657b8b0f1ee22b0a2a4c6950c89097e14b825e8a331464a7743c7878e21da274c0172a510b9e23e8548817f0b9c274402b805602fa215c44f085516ee009867887cf0f9c2dd45bd8b7a45ea213c2cd084d078621a85cc830b1e140c2883683231c146de407580ea06441a08d170e1a07841a08d171ac23684693470da95e295a37fccc90722349a0c8caf100eb1bfc03a81908de329b41c88a4683231e1441b92710ae606443788a5b118a2b6a378c70306820d54378419186b2064203ac6ff06b201d237fc3590dfe2bca383d3e502ca0ee464247059ae23dc464946f18ae61e1441b882329c61bc20c8c57314b20d0468c8d7506aa31ca03ac57306aa0d0403a8d1b1ac63dc463a40758f0a20cc2b986f11b4201d46948f7118c901d60f6836100ea524406e81911a9a542463546ff8ae60d041aa8ae31ee22afa378cd192a12318a0c5ce2f046e062c9d740d18e460342273c3a909cd1b8e9ca931c8dbf)) (q (ReplayFast.packedGroup 6 0x284c5cc8aa502fa49220e2d49b2255064650982cd17bd02fe05f8b7481b7036c6da418ba63a14a4072c84d1109036e58593d91b6502fe5bb83ad170d013618d89b28083010484a4021a12210bc6ad40018682000200ac1f907c10026880824d22a900060008357002a1ca41db83550dba0c54009949301ca123c5aa400186b2005400486eb05be1ca41aa8001063619a4010857f03f24eec1f093290b5a18dc32c84f701b60ae409d8068804300241aa8015062a1b7418d831d0d9a1afc16f80210cd21bac16f83b707c211941c0819102060abc05f804d024235640e88e511c5e21940c584790389062e80381c320a5013602681d108f638bc0a740698bb610fc7a7825520c501365c293d117022eec603401586ae01a493585830afe0f6c1d983b500120edc1aa8015009a0c4415687b8809b004c1d982df03160ddc7338237009a338420184be83170b7c11a406986820d64034926b29420ab495b858307d2002437583b7032207e40f981ed2a8e19a41aa8309062645cc00a801303f20b7c0c580bf86ee0514095863708ce102c05f418b83a2399c11b800b07fa12c428b859a80d30e2c004401598de1744275400980120f6417086690b960c5436d8e3b070100261ac834106ae00043948355001215fc334926b253e0c7418a831b002600541ed850b27d254547b090a9207a0f240b2852c802b198445383b70cd21ca42328381070a0abc2b1801501ca2d5482481c31fe900561f089b31ca20ddc7338e2f10ca01a423c85a514ee455489a82551f390026004872906aa2d5494f85d080130d041aa800906360054010c3db046a0ddca8a401580120c5436e86bf06b20d041ab8729076e0e1433081bb0026008421b812115de05941b88c1480130d641a0835700021ca41aa926b253e1544004853700d1002600483db0b3e0c4411a40098e524a7c394801503760e14188831306820d540c583570026198414f8041001203ee52a82cd1ab101062ff8b82802b19a41ac834106ae0d540fe88cb002a01042328381055a26cc72883771cce38bc8ec84bd087e02fc83040418b060c4c18884e313661264a18401586ae07f44658729002a19a41ac834106aa199c020838103720c4416a857d046e26ca020c66706ae07f446587290eaa0054334835906820d5415682af05aa05c4670804101f628040908a5485ab004c0fe858706ee399c11b82d5097d161e00981fd205e008421bca01152210dca3893548aeb40c4125903a83a3161c2ba924103a10a7e2ba829f096117fe1668a008ba3048463745cba67249aa2cfc7b9055a08d22cdcfa11f3213447a645878aea3dbc1218f768aeb3e2c92090d681f703ec8ae83a08adf27a45ce8a14891f2f8c5ce8abe81bf037c2474517849e0954875430386063daa275cb67151e2cf46598b5689bf316c55e8c291aea288a010c4df1ab500560108014858f092c7a84015802a003400e82c689bf04845c244bfa0be10fe2ed8251049e3d7a21bcb9317ae2a7c9bd8a0c885f188c6ac43f58ade52da1ddd0b307be44da1dccab7151a2ae48f78aa687170b7c1f0437198024afa163d54724c90b0659d8b031ee22ce20ebc52302ee4d34a4c41978a4605dc6ce94988323225409984be82d72374a69415d832236ea090c0130a2e15cc090859d03ae05ac0ca815d076e05e61ab8af482bb05ac0eb834102f219840d680130a2e15cc2ce8833236e05740cb93f51a3d05762b9815d0581075e1a080130a2e15cc090859d106605e432f816b276a172c68741858b3a20cc0c28eb7276a35ba0c2cc330dc6309a0bcc11f076e004c28b8573068205ac0bc80130a2e15cc2ce816b06b2047c1db8341106e208c0eb818528da353a0c2cd1b00260d641ab8184832f498400c839d058d047e1ab81210026145c2b9859d023e06b40ca819724c200641ce946315c5047e090837106aa0d64009811f0a2e15cc2ce883724e2038c0b2948b0cd20e2c62343718026145c2b981210b3a0dc40ca8678871731144628bea86e3038c5fb839118150b1ea318d0a858323b4695419795ea4bb45724195906e49c441a878b106646dc0d6816502ee4e6c3e192fa8243004c0908359032a0d5c1a08197076e29248b5883724e2145c2b9946d27ca27ea0cac6eb0329075e6b18f731a31065e0718a2101c6279c0b28785106e0d0493888b3143506561ab812106b2065c1a08013032a45ac41b927106aa075ca3c82c1076e2ce2160c57305823dc41db8ace85830edc3838b0283af075c0be947715e5075e8b5883724e2145c3d88b00832b0d5c1a0801301c615cc16082c706aa06541db81d6858f0edc62d42c181c60edc61441d79ee22fd20cac0e30329065e1ac816b06ae0d0400985171ee6345c0c2c5171ee6346457186e5030905ae1ab80130682038c0b54195a8fe2aea0bccd1728da3582090c17902421bac525417986ae05e40d7812100261bac0ca926100320e74988946313d9065637592ed0cc21bc20bcc12101c61bac50c412186ae0654090801302f206b49308019073a4c44a318af6832b0d5c0bc801322d620cc8db93f5024200641ce9311077505e6090801301c649840b5caab02ca483c6044121824234ac0908d2706ae04841ac8d290dca0614572415d87223332090c3570242004c0b5916b106e49c441a918d0f1620cc8db92ed035e) (q (ReplayFast.packedGroup 6 0xd641ab800116ee008421f804117064c7444492570d5e52c43348bc08083007c1ac86eb17be2f8413f887324ae52c43348bc280732e049308723003e1bac5aa8359253e004c5ba8b8517061ba41fa4021886e2a9200fc355003e00841a08c62803f0d54020801f00423c2c2bf804d06b201dc01c852b2312556480692d102c2112c05f817b01b60eb403a805f17e501d60d78e5727721e4c294878b146601d465040db99722fd429483ab277102fe5678acd16be2a9a01cc077008201340d7801f1e1600840008013017e05ec0b280db075a1bb407281f125a21f7c01c84ff262e4b9435f877d0cc2155c95786690cb2077419584bb23fe0dcca1781b9206503965ce817b0ade135c3348bea81b728d426b8669194502fe78580bf03e200e449540bf959e1c7c0c18aa680ef007c2bf8f0b008200843918669277a445c0d88661115e4a7c3ef86bf0db61b3400984bb262e0b62026c00100423192020c35500422d5200fc66106aa007c010804116aa0d041ac8c8318fe289c68b8843024220dc2c185308083007c010800100820d640268077195e4dfc658407782f615cc983404d945228bc2db8de91429010600f8021000227fc5ac8b6116c6148c8b2856910662cf491c9299263a2d9a00fc021000201041aa835706820d6456589e915922b0c5608acd003e14842b48aa680830d541ab8a8e80431984026802106b20d04120800101b6010405f807701f603946b78d17023e03fc613411f875e05e49ef40e581f60134020802101b602fc03b83590002061408f8c591b7207c41d680e4823f008402680db008202fc03b818501f6090400082cd03220d6461983ad0c6e142c31c811e830b0ec4a158179973a1e540099271267a556207dc04106b20d0412080fb1a2e0b343118637077503ee010804d01b6010405f8077000220b49bd8d27075a305c0f880e586c2142c7ac4075a5b2135c03a40bf86b20d041ab8241000202fc59b8b0f16020b341d680e515764b4410f850b0a760612072c00106ae0d6458783410f4e2c0205fc34106ae000405f8d1715ee1c7c29f80fa817f0d5c12080bf0e3e0eb407d87a715724b4410f850b0c4e01ec07240fb859a188c19b851526520f7c0e240bf86b20d041ab824100022c3431180bf155e4b4410f850b07b502fe00081ad076207f2020c0db00420104026835906820d5c120800101f605e45358a8714c60eb405f8a2125a2087c285853b0c4a039205fca630a4e02fa0bcc0010682008402680db02f229241ab834106b203ec29486e5008209040bd80bf046e07c496887df294a11ec10f80130a161abc313807d1e5213d453c84a514f905e60008a4a81f727dc4f789ed13f2188c38f83ad263a0cdc44485150f324b44a15823681b70084020804d06b20d04120800101b603ec03b81791c06364c6de818b18ba03fe0f892d1043e142c07f418b82f646049fa4179804201040bc83411a3505e600083410042013402080db01f605e403b818b032307c42858f60831701dc262877d236e4fd43c1877318b60b34334863d0d7905e603b8dbb1ae20b3426287830ee619a431e8da481f70084020817881b701041ac834106ae09044fd8a8b14ca2a240bd852919e2188c05f8a2303e24b443ef94a508f6087c009850b00fa13d47948a7f094a29ea05fc5092772494403ac1612ab2004a026c66100420d641a0835704820004020804d00ea02fc03b8b7701b62e5c5ee83ad059a03ec5a892d1043e142c0c2c625023f3e4c1ec8f8681f70b3403b835923060dd40098bcb2312556480684a51049036e1a080da81cb0d847c940db83162dd205fcaa315262a5455083ad0e3e188c19b851525a207ca03aca0508162792026c02100820d641a08357048200045098ba917c22a945ef819100ee07443118b5325a2087c2858f8707b202fc7c9404186b20d041ab824100324f3c88b83d900990086330804106b20d041ab8001004203ec08f807501b6061416a8d8f00ee039498e85151a0e22142c186dd24e24cf492d42d58a52039468a418586b20d0400085b70ae6148c0c286e50769036e06d8a8315021abc53040db8b6e4bb411b4075876e1b9403a80db00ee16dc2b981d706e101d61db82e100ea29a208fc35906820d5c1208c03023e1c7c16a8aff16622ccc1d686230a4a0cda16ac5b725da0ee455d411f96162c342b985cc81f70004020802106b20d041ab80fb023e01dc16a85b70ae6075c26f42d59c0236449a48dfe823f2a141c58a8a81f72cec59c8b3513f60ecc581402186b2090400c8723277a18c41ec929f023e03ec0104041800219841ac834106ae01041f0842f086e102c21f80e5172e2e4c16a8d16887f148c2948bd8886f1c7c54f8aa315262a84290863a885f2f6c5098be117be0b569e882d48817283c50886af1405010600c93bd07b201021f4c0011a490f865d18a05174a2a545c4852327aa49cc63c43db8dde3e7a1e4c92522790ede6de8d6f1b7229ac6da84a30b6e15cc6e08c32876b3eb416a8d1687671ba416a438b951233c48f7437185aa30c2181c86910e64ed492b858085c329a45368a5d1482287216ac5210c464c9c63c429fa4e24a82072c0e5263908de50d89e714421abc50f41fd84824d843ca92710e0a2b920f9c1f316862d4c4fe8a8d263a51c418141f383a248a43d38a9283a3) (ReplayFast.packedGroup 6 0x421a090c257002e048228bc0171731142e00b8aa4873319b4173421988521c02017c02f04310e5e1cc8017072d14261928d8d02123fb2193c32717650d866cd8017174501b61b0806d09e10f9e1f389c1176113d698280c9019a0d82275ce5905423bb2271c6dd0ef50a461aa8162824312742438bc6804f1a9c49185a0802b2e0c02e8015004e305c02e835700ba0054000839102420d0468b8291196629045869255166d0a4602e801500020e442b981210682345c59c8dbb2932495441b8e031046500c1aa8cb6851b0a4414644df8522193a05acfcb0169000600080b48117022c05a41df8522077a254c29109510996148826489af0a447394239852208e2208c2910821011e14880468207040c05a43b7876e02d2269c2910e85003e148800e898b0a4435044bf85221eca25ec2910e8d0b4e14882d2837f0a440df44b1852221121d5c3ab016902ce14880b2894f0a448fd449985224fb2247c2910cd51236148945488cf0a443da44458522173a138c29104e110de1488e74885f0a449d6419b8522066a194c2910651102e14891c285bf0a4416f43f5852246621f4c65901690ade15b80b485670acc05a4225844a02d2114c22901690aae15580b4855f0abc05a42ad855a02d2154c2a901690f9e1488b708447088c05a422d852208b2176c29105d90bbe14882ee85c70b8c05a42dd85ba02d21f0c6630169036614880d887b7199c05a43d18cba02d215cc2b901690b6e16d80b48197032c05a43b18cd202d2193c38d174900565c18d591e160c9c90a883b114e49b41a0840f0d7e345c98b8b3915722cdc0d683b125a60052193c0010dfd0a1e0f18bd10c422f4a0c1c18305420a5479a42219f020a6c7a041839e6e0a6c7bc416380020c9c000800d0336058c188831b0f71058e000831923860c6c2e180b502c600340248287002608841ef822f053641fc81984d12109058e000832681f348a40d681770a521b942c583b103064ed492e94532772150c38e871b10d2058c3bb870b0e1e17741f3401b803603e21e2c01b09a50eee00d84a68343006c0d041038036040a1dcc01b0b790ede00d848c876b006c3e943b3803618fa1d7c01b24dd0eae00d86548717006c9984081803602021bac01b25050dc600d94f686c3006c9c2433f803649d2197c01b23c50cae00d86848607006c99b42f980361b22170c01b25510b7e00d8cee85b3006c8ca42d5803645ea166c01b0bb10b065218f7e852f0a547b2427f80020bc405a425b986e005c5a342578bf637342438dda844312c41108297046f40242ef8ffc8443449c82184d1223d04068518101213907f68348299210d07ce789807483e33ae475d856a83db005c47f418d8dfa084410a83c5031a0cfa0eec01711bd075e00b890283a3084c10784451f9202d2039c01b042601ca0e2c39d0e961bf419841b98cc202d20c8c4171f25062e1579366821f043c08d8be8816b2da400b8cbf06b22da405a8b6903164f8c00b8e15197d062e5b48017237506161b583d0816b038c05a41798dd23cba0aecdc3002e2ef208fc017177104566cf8017174d042e4d8801711f503fe7cf8245220503ee00b8b8521b22d0207bc53918cd03be12b8f9c81cb3d047e982532009036e2b981d6817f0a6c88240b79f760a747da4077816e180a03ad0571f71017e8c6878b25f628f412d404d9406038c53040418dca1ba468d40398a524b82010d5010216043c08a8fa8803f05ec80e401993fa280c5098a41142100569a7941d26c100061aa8359003e006407b8013000200545b28f0b0afe1bac4708acd277632d46508e1f194d0056000801f003203dc00982df004200e40b2857f0dd6005447093bb073a2e741b08beb0c721fec5f6403981ee004c37588e127d218dc332931b16b9008607b81f91e161bac47093e90a5a2b2c31b89328003007c00c834100420b7c00a800109c9008637581f926521f7c10f84f70afe0d042c782df00021c8c88b93cf063609cc2dc813b057100661ac803918de00e46ad80390032007c375802106ae01041a08c0103da0b7c026805f1662276c4ec8d1702f60eb451c931d110a1f54197836119fe08a4077405f95de1abc68a404d807200646ae402180720064010801f0dd600041ab804d0682017c62b8c55184a1abc55b405f803e1bac000804d06824e2c02f922915dd017e59a8dff1b2214a430e8e56809b36dc6d98c2f16161b9431185290e1e0d04181404187d200e600c802100020be41ac80390082324490f8bf28083007c00c80210dd60be41ac803900020d5c4218833236e48e40208341009a2fd498e8be4809b15cc43693b0808304842c18ac3135e323a01cc021003e006437582f900020d5c0208341009a00e47a1805f18ba368455d405fa7ea1e54938805f166e148ca21405f8ae64bb411082c0809b36f46198b0f196635ba020c01f004200641ab86eb05f200041a085730082013468b805f2a1230a202fc57325da1e04581404d8ae61e444298c5b1bd20b02020c57302ba52d43728833296e46dc618942b1a2d00e66c992ed184d006601089990242004c00c839d25320d5c5778b9d182900861a08039003e1bac000835706b200845b08ba317ae2e4c5ed8a9f0d5e2f62010cb75003e1bac01c835906ae00040108b5916ce2a3c5b286651471008600f86eb0072))))) (q (q (q (ReplayFast.packedGroup 6 0xa3e08586d30762161497c87390aae1c8c2e58453127e1e5c1af834706b20ee427a82a48243048402e4257802e038c6e6410b87621e5c2e2865f0762095c0858fd5089e04f4a1b83eb093a0a6212bc5c50cae197c1d88585064e1ca439c83711faa166c22784490b8604f414c8ee5286e095c90d81210029095e14c904104ae048400b84f901060a3a193c5c50cbe0ec419385bd286d0c9e1f38fd5089e04f414c85cd093a0c9a2e6c01701c60e4410645cb9faa0ec22e2c65f076207943cb45c3819a265c28081a08b7f1e5c1d845bd827a3f520fcc1f9036106a629981a889b30c1c26c41ed83da26da056cfd5033602ac233848d0b0a1ca411782a31cb602b22dbcffd0536447a2d5d12505364012283c0130a0d16961ba83e308323e0414a8f8a8b3f0dd41f18417226e0a5489243e3a2620a5488f4375a26a0a5489141638cbe058c1f191a706ea005c2cf43759412224c505837507760e6452943e3949a005c1f1459f82c629322c4cdbf14de30dc9e98b12886f10dc155457d8cbe4ddc0e8833e83f350dc92792b103f115be2d3813f0b5515a62548104853343a414c912286b30d641ae82ec85b30b641c081bb079d0c961928b548527421c8348293212914e609c82ec8a5b35640718bb2861f00d429640c1861e030226bc2a30499135626a82cc875b0a848024393a2620a847fe42838c42345a0c8c2830726005c07185391bbe0eb41b040ed81da3e448a0841b228d03b60768f8f083a450a076c419032103ae1368264800b03ac00280ec86c716fc26b429d853a0a841b1427f9c6a0a8474a40bf817e09fa112c22504f1158607185588a832a5c0718b1889a334cc0718b78897f12fc0d78648897f15045a244458ae21e9212dc53d092e096a21ecbd3002e375a1f1c09314250f6620d9154879702e42bc88cf0ca20fc421e43b9842a00440118320857309cc15c42eb891212846e7423d8c820b820c9c23d05d502ee0c98a0701762eaa1c4d0e90546400a1abc2e10e910a9615283cb050615a4870434185463962126d0eb218209347b7427b82824dda0b8c17105420a8c75740138026099c447401384ce131c3bd85630ac20c64188831b0566144c774838904f60d0400b84c705360e447248e3109a2004c6cc427b8ac6131c3bd856104f60e24263829b1c9238c472a8e4309a20dcc5d043558d6211521a0ce8903863952192cb8305962de2189c013162e005c54e430f81760f8a11ec2a1047902fe2c480be85d708f414a8fe0853b15f47f2427f8b123fa2056ce590951003e14880ad07be003a117cec11d8615aa007c00f04fd05c671f829d1c7102b61ab80ad00020bac3238e9f0be617c422a800f08ce066c77f800d003a004c0b8822e815b0bac323800f00020ee432d800d015a02ac187889b06261cd439b856f0ad50c4e1758647077202ac006865b061e003c000832507b2119ca40926b1dfe0c4c2e2822f00250c9617586470772003432d830f001e02dc000430f80020d5411642eb8002003c172d3971f8d04063008aa4801f290c000800f26ee0bac33a8796801f003c00086750d0d003e00082d3088a4ddc25f83d907be0b94521823b0682003c1c094a1062a49aa007c001001e0c3c0804297864a0a7414b8f668b373ba414c8ec08b130a8414a8fde8b0f107420c8ff88a0f141c254456f9d1e0a8c71a422fa0be0a8c1174499a1020a64830425da71e420c7e08299111e418a0fcc5f10931058e0fc80010ade0d542bf926b02c609720fcc1f90d6a1f7a2b7c1f90636197c00092b10fbe4ddc2b785818d6a07222b7d3290fde15fc32f888d0ade1cd405581ce83f307e432f800126ee0f7c14882f08afb0a547f7456f8c8e0ee22b4c299223113867a982991e9d0e9e1d386c6810348bc0c3808084174b1c105923088831bcc22044058a962de21e9c4a10d81037e24480de876705ec40b43298b820eca0c6c18d065100f601e952c87730a2c00042f385e600521d9c0110771072608282b8836b0f5489a4093802e28049f980170cbe024c24084b52312178c9f48a5103de42a2049c0930a9a15bc1d481c7002e12d48c48055153a22dc32f8a990e760f4c2bf831f0cb64fa427d83f1228a453c23e8a9b0ad20ecc33e83cd0e720dc47228567125d024e2a6856f038e005c4f28093140a1c7c0da84e10cbe005c50483d315ba072452986911415024e2a6856f002e279432f8a090752071c1e9865f0b1e15fc56e81c9080a4fa43cd8a5326ee0fc435a91451e2a024a2b7c3d3276e48a435f856f24da19ca2b7c6e50752443c43490f10c2e15f432582bb0b1612d435b866d187e22144448799082a15ba049c093020915f60bb83a9221e54c22aac5550f6d15de03c8b14864b19dc7b3432182e20c82088c5530c3504360888f9d064a0432186c3cf06360c322b4c569014e066c0dc456f82ee14a49f89340821b04347a2454b802e152c5c3456989560c7c23a84fb097a1e6a2a8d133083644b229bd01b0836407a088c1110a6d0c061808368816f154415080b68aa302dc15190588a873d447aa82431e9d11d623b847509f651ca29dc32f07110c9629d83251f3914fe5da80e31bb914ee19285888a7335e40718b8a8a13438c20d8f6c822744cc89784191f0d0436089810d1e6d044608885088a6f363408d85768a5b2f9c8af41018202) (ReplayFast.packedGroup 6 0x37e2c781b90afe12a206bc4ab01ae049409b85af022216b206bc4ab01ae068c96540d78cbe4c52001d0691ec206f41298003216503562288447068208ba05dc0011a5d02de52180b68107160475f40538002014c190408186be0172039c001173e005c6cb406da16642b420b90a880bb1534245403b8076212c9b2403ba12a42b40a08fc6804b266400091a70522006c01d806d03f6017401289a507d501361ad80f6804b00040b1865f04661fa4012843d1a7a037c13a8d7700f60d3c07b40258002058c32f802500990176000805c80db00048d3865f05221fa400d8055081e01b461b8073187101b600080550cbe01b40398689067d01ce000805500e60594463833e80e711f410c406d8002469c32f8dbf27de2c5201dd2b10002006c01d805d921e0faa01dc00102c6469c32f8291007636fc6e580b907e20784854844d1f8d00ee00081630522197c11987e90076375c0128dc68077101c1488163035a197c119801b01be4f4c01d82750dae120c012806f02e605840d48312807700040b191a70cbe16246b989dd0dfa07da012c0b90cfe0fc440194e680470004041401b8e464a7c011803b0e4628fc0128023003601740368621001d01b600080170e061b9c292838d07624fa48a887a1240a21cc92b806d02ba2efc5dd859880db0fc43de8bce80bb008c1dc4053874a0fc42b040238002266488b80250fd215fc3e6927d0e46164c01181ef0df207e44be9557243206c41f485f709ee13ec27f85d30d1a48bc30784330ad606dc0ed805301020da2029d22f00da032c114831d00a5008e00080730fd21f344cc8547222e17c4012857f0dce1c8c00d836b149a017401180bb0762195c23385c503ca0b84366928b05aa183c082888f03be08c205dc00105d615fc3e687230b2612ec18f85ad09ee13f4951928b03aa19b42b583590866136c7ce405d8002231c475805d289e1a22011d1170be215fc39186cd065606c49b881d5004501ce4cc800100360dac93e8017004a1fa406b838f0f9a1b9c03984c3222e1c8c01287e901ae15fc37387cd24fa006c2c98525002e1afc05d862105062bc4374934f02f621a4439944b24022f2446a86f9090102ee1b58f2504e60c548928373227d01ce00b83ed17220a1c1898f271e461d74276840714a61be45e24025803600948df81b90f9a0e3400091170d7e06e40b187e91332197c05d85471d46013634483ea8077035c1dc402593320af4071801b0076009422185588077197c00d84430641009622180250cda1a0c1738256804b000407188eb0775006e08a834d022a0df40008461022a0d3408a804d078600ec06b870300360094918949101aa037407a866d2956003c3108017065a428427786e907aa1d845c74025804a006e2cb81150786551c01d80170242124424e801b177d00960008115009a4bcc01d80d70b2e009426e8703120220dc41182f702f24b1c0c6830104160c2c07a80f1026201cca5592df044905e600b800f02f22dd217bc901106e208c41988090786551c2928017282a144437086f70df6037407a813302560cb43878bc91f3a10549bc82d5177d0136000803b01ae165c08a8525002e0d341a48a0f0c42127448082f7106e20e44118859240a1a94a95804c869300ec06b8001002e0bdc763883910b220dc41185250bca18841ee92050cda4a3c5ba41158d4600ee0008363149a0d245cd80e306c21fa40f786f924fa445c08a8e0f294a50dc6cb8d650d7e2c142a3803b1b290d261a483b886c710041b188cd0771095e000825717590d8e000810706c6230c314436380024c0c1e184d106c60df495c853e89a300041be854086c7139c268837d06c5139e0008b8b06fa0004a578bb089a30004310807901c60df479686ce8917000469b440180023472194c0010d463472192c001064906ee000848a81af005c06b8b85002e1fa45c040d7802e13442738b84803700041e181bb0e5e035ca0c84010a061334265874f00360ca419544e7802e28dc5bb44d1802e2e1400b84d127ba2dd2268c51f08860004391839f002e1b4c39c856d0b3a20fc3f683d706ba0c92224c35d01ed110e1c681b888474a9c9c043eb837206ac2be41b5836a45221f3c00103c9081600082048603000418043cb82ca0f2a180c301004903de00080f687bf424c2c69034877300042684363800214b214bc75718c2107414b427d8002041c102827c86b3000403c857705ce2c4a193c0011a190bbe00082ee864300045d580e302b904860008120857b000423040198642006416282bd00290066000801908c10c8600b8321170200660dc8018864300042e442bd8372000415e807106b603da100c00107520f5c43f84e702fa1b3a00cc001038e16cc00c82010f120c9c16d8320864f000400a85b32aba03da190c3a9002a071c1a7832108461a7434c8dd923490c8600083cf2255006600085b307524354a918015002e071c0418321212a45642fe8019069e27aa190c3a921aa0aec1eb429180022de20f6c0010a9e041432385850e6a13ac0df410b838638d202ec001041e084c08540238b26110c3a4864305c100460008723042a0044011820f03da0d7c369929f0641003e02e80018522000400781fd148602b2152ce31054639ea146c36305190a3e891829b200507f614781fd07610a3e14783df0b7d)) (q (ReplayFast.packedGroup 6 0x6e2808ede8023393415181f08003011c0128017003a006c00081070022015447b88e301a6236202ac1ab008f009400e801b0002041c02382bd0152005c15d805500ba034c1008b9880ab152c1af82e0808f00042f180258002035c0238024802300440d54047843206aa012c01b00aa011c01240558036000405482e30522197c0ed81e5017a08c4851813d1fe9011e11880a4804b05f400d80010152007414881ad03961e548db92711066009402e88430579009632f801d05d203dc000835f0d6a0ecc0fd81a9031a124484f401d896a015400d82e91e0a02fa00dc2e901ee000417181070036197c02a8279096a022c00e92b1068e050c09e93e9004a005c0498d4516a62f5414281cd154a05dc09140258a8e0a4416c80bd07e23ce47fb807d08fa070200ec00126061ab4068401b80020b8c34a801b26060d1c02e80d1060a196c012866f002e0e34473401b868a006c00082e303f60e441a3805d002e000417182d5041a008c77f865f0b76077c0b280bd207a011c7e3401b85d203dc00082e30d661ad403a801d0816144c00d835303f601b200ec0750d66000417382e901ee0b8c00e8143219e033c072401d85c6000403a8fd50d6a1ab4109801d01660d1c02e802301fa01ca03ac6b50d660ba4171813d05ea223c521849904ba1074270400185d2000407b813d028604c417186b300ea119c28992c70472039626b80e480eb1acc1718001028604f40a485ab051e1074110401b80ba189c2d5400185c60ba400086ad0d661ad4257801b00ea0bd409480f709c21264076825304b903b6805906508b602ea03ac01b000201d4171401b8d6a000417180b3148604e2000c2e9111e0b8c0a682e90d66273c00080f706be006a000c311029a0b8c17486b3139e03dc000834700370174313825c80030c6c096813505c60ba420586b3003617d44e786ad041e38bc05f8545088200040c884e501d9053635a8269029904e60a6812d02720b8c17481f303023f542ea819a83e73b8c0f942ed9e8e409420d902a81772df400b80ba859b1ad41f341d385e6005c16641b7836e005c5e341c5948607f20dec14f085e1ada0a5c14b074206ea0bcc88f052505ae16c84910579043688b86bf07ae1f9c41186210e1101ce0de801716910096981800f004a1bf494981d3021a01ca012c00f004a1bf4007928b0cda49f432f817102d6118c175416b801e49f432f82ed02e207140bc85210ae205aa0e2c00f24fa197c4cc82ed02e208cc15e852102d7071c37e927b08fe20cc40493030e464a2c0e2816a852f0d7402e423da22e17c4951823d26e1075614b8495177e005c0ea41a99532005c0d441cd979a005c0e642d98bda05c213bc277017d000600082d885eb000429c41918002064212dc00104b50bb600084be85d7000429e41c5800207120aec00102b90b9e000840481a3000406842e180021aea16fc0010d8501c6000807085ab000432642cd8002152214bc00108d9033e00080ce841b0004106428b80020e3a143c0010705080e000820282b300040ac428380020cc213cc00115ad09ce00090ec84af00042a742318002389a117c0011cf108960008952843300044aa420b80020bb20ffc00105e907ee00081fe83f300040fd41f78002231a0f2c0011afd07860008dbe83bf000461b41db800235ca0eac0011b89074e0008bac83a300046e541cd800237420e0c001162906f60008c38836f00046e641a980022c4a0c6c001163106260008af88307000458f417980022ec20b9c001137505c60008d2c82c70004699412780022b9a078c0011689037e0008c3a81af000460640bf80020da2054c001079d02960008d388117000425580a50d5203c423a808b03b2469c1e681b90e520c7c05984fb08e2159c722408b8afe029435484ab0b4e13ec23885670aca022c1c384ab0b4e13dc06f408b8002029435484ab0b4e13ec23884310ace159427b939d01e211d435991a70b1e09cc05486f901e6049c26c81d1039202fc114808b09e102a62c784ab014a169c27b86a909f611c42b282730d66197c0dc93770209029600091a70956197c06b918927d202a43568475139e03c409880a502c603b42bf85a7273a073427d853303a611c42b2838707060c1c2078ae702823654086c391037103c62d785ad09f60702054c57f0002035c0af80a909561adc8d385a709f603c40b8810d061a0f32086c171095616b405480d70cbe1be40ec8163021a4ddc15b41718956035c35b85a709f606e425e829682bf0844107812481e31a04320815e815312ac35b86810c82197c06b918927d203b4054857f0b4e4e7427d853301e2551c0afc3ab059a12f42fa829681e30004255865f2312469c26c8383060e1be42078ae7149a05044cf838a815315fc25586b70b5a169c27d84ff01e202a4a4e84728153132c2eb85c10d02197c2c780a903a60c0c2b54141892a0f2a078c0010956197c06b918927d203b48d384d901e20c241c0408b80020c6418d83110312057c04541258b72045613c80f68223060c20d819281af035c0dc84ab0cbe0454092820f04d21adc320868102220b7a092c1250d5a07240b880de824b12ac0924115895617d408a812588ea1adc4e78fd4822b17d408a401d8c8e0a2c059800d003a1b1208ac6ad0ea1044610787250afe0dc439c40f18996) (q (ReplayFast.packedGroup 6 0x20dc95788230c2a4e3478e4107820e12e2097c107098104b60838ff28257041c0ff4129820e0812090c10703f1047e0aa81ba823b05440dd4117896606ea089c4ad0375044609981ba821f04fc0dd410b829206ea084c13d0375041609881ba8207050c0dd40ff896a06ea07ec12f037503ee0a281ba810b02140dd40f583de06ea079c2db037503c607981ba81db03d40dd40cb819606ea072c1e70375036609581ba800300040dd40198032017206ac17926f9034628e8194819b0a3415540c980120fa2060c009037102f600483da815b062400b8a928157070400b8a9a8147142c0c140a18a2e079204fc1f7002e22da04ec1d702e5024e0ee8218810f00241db401380263e72038c24d01fe094c3554053868603da024c01701ad011e2038621270d00fe04381ba80774efc486402380120ec200dc009020500560a781ba8023074c00a400984ae02f452180230022002400d81c526ed0046004801105e100867aa833d022e3eea004c01b007e05d401f803b08aa00fc00d81bb002200240f680210e72029c1fa403f8022041400d801126ee113c22985a48077197c00d937704ae02f200dc03b003609bc01f401b8022006c029875080370c5c00d8137027e004452185a4807f00443a8403b80760c5c00d803b026e004409f803f052a011c02480710832290c890407194864472024c137052a0b02023c137052a011c20b841d14863dea023c137027e290c590403f822600fc2a88f84807f105c20e8f82807700441788011007600fc02384b50cbe06f48e480490539011e01f803b0022003c02384b308aa01c414e404780223c148c4805d0ef61884023403f8076163c008801b001205142d384f70ad100ee01d801b03f6165405e403b8bea004456e80ab0ef600fc1c9841b007501c68e484550221012605684170325011e02382a10225011e03885871e7900fe1d6913680773e2c1508f408037028401f80c9033600fc0508453003604ec008803b03f900fe050801b007e062c011c09300221e5a00dc0a1008e008c00d40478182131200dc0a1062e004400d844f0b49006e00d80a1002203640248292803700443cb80a10192011c1698011023a027c04e80a30012223c2fa8257191a10441818643039e15bc00d4047802204740508317008d0286008800901424df413f84a8817b004400484eb0ad102ae0438264814300442d8408388960ff2011c0a10335004e8aa841b229d004601180010416099c01180010026020c52186b50021020e32f93770105008e01180ab044e0bba055c0230bea099c11640238046004c7ea82b50531008e52180090a0e002426f848d033602ac2338647139e0f9c17780130022052412b81bf0bd61414771835b00460d7407d402399c60a941ae805d0216008c0784011833602ac26f848d001207c400882a31c9e12a2056c0ad00e20a6c59040ad9ffe0a6c8904013802602b432f83e6815b004c0dd8077002606ec24484950942075404580ac8027004c000800f09260b62056c11f03c1004e00980ad00021ca405e800e815b11ec8d9943709f604c48ce80d4802711ec00480e50026158c2ae8567015a50dc8c4813d280e08fc02880d0815b03040008009015a03340078121034202f624e92fc815b11ec11f84e30159004e07280c108f603542c894190fe210b42668013076a02f411f40e580121ce206ac001001e121c05d40d1895207f2060c20f042607f205ec73501a900262c280090afe05aa03bc49f092a0572029c513020900ee138859e8013002401d80b100ee014c05e85f501d502f617886b5028e0f9a03bc009007602c42c1858527f617cc1788fd50d6a38ea029c03b05460024058805305e23f547b789cf2032042466e81ba80a700ec15080090162161403b80530d620d54169826b020901de2db91310d6a1152029c03b0542014c7c5841b226d014e2fa803b001202c42c286b51c76099c105814905c9002601d80b10b0616141508389051e44d49fd82690bea191c12c8455139e453c7ce848f094e440400090290012455c03b80c0807700ec05e80d101ca15fc2c185850806014c8a740e58b0a15fc2c1827b1486100c02983e281a3161405e93770076160ca0780d1027e09ec2c280e504561d42072c5850b06503c9bb83e30f2e080c4478023052d03468a78a4305320dd4158826907b23e7205ec57f017a03447f98fc681a300ec2bf83b8817b02f42c1858520060414178835527f617d48028ffd083603ac7a040cf88363d0201dc585007606ec9bb82c31fe2161401d9377059a400a038cff71e76106c7ff403b80e200ec00085830b0a1d449fd822b06ea04fc21580478d62011a038c03b019e000400b85830b0a17b45bf94090b46058435f8070819f15fc22f403b801e0b1401d40bd857600ea038c5830b0a0bc49fd823680ab165c67581770a46063c0cc810f037601c402e8055001e0b2c22440b380de052a048c1f503750156369805503720d741af809080ab06e4000875101660414329865b041e0ebc1e287170a6a0152059c35d111d01561ae865b0ca606e414484d303360d1c02a85d504720492048c091041606ec07b8205057e171a054c49510ce1ffc3ba84c90371024e136888e80eb09841a540558bd218ac17c83af09a9011e50b8f60804b4254856869d21650076304860508ed) (ReplayFast.packedGroup 6 0x18c2038069085203fc007921d00ba1884292847b003e005c03682df03062b740f184c30a320d143fa815904e605f4a25406d8ce2011a008c05900c601a407f800f243a044c23d818f1c3e103c2959219002101a602c8063022e0b62031c017004605c402c8063001e124c8564011817610a4007805900224874023805c803f016400f80f5243a007c02c806900ba149407f800f0c42044c08b847b002e05c405d85790852101c3fb83ef07e240340a94069803e016407a87de80cb03d42d4855301da11cc287815a803f008c032801f0073005c0938153028205c200fc01f0d7e00dc250802300ca00e402c852b0af6496c76d816107de005c093832702e205ec9f3807e803f00e40328023003e247c02c401f8466005c093815302ca005c093832702a601e400f4067802e049a032c35b00b207ac01b869501ee04ac0104039868e00e202fc695025500e602e8345002e049c294809300b249f410e80a506521c7c3728067068603dc02f81532ab205bc060800f0c4600e419b886910e60e7491c92010dea250c05d806501da0f1a02fc1af002e0294372871f0b160024060800f007221ac02f83b102e1019e02c801702c20594aac815280cb06bc02c8017022e044c0b880e10175018e07f87de80c30d1c02e405b86be049a02cc01700b603dc02c835b024d016e00b816300b2049c00b8345064e00dc2b98f710101016615e805901ee01f400b80e301b6035a02cc2bd031e038c0fd80170012035c988805902a63bfc1a1828280b306b43c288350f16059406892fb01e602c42b9851b032e0374059404386d602d2016c00905590096012939f215a00b4007849d057900b600483e1004a4e7c85680770002008400480f707a218b403683ff019600b2012c025006f03040074033811602ea012c05d215a00243ef8033004a42cc31180f7004603cc251849b02b900ce8568037216a1a6c0199094806f1a542f486050c5d00ce34a84a10c6e0024079402d823e02141ff40218482018c01b806f00ce00b4010824920e2046c447811e804300b401b806700de09044478020805b010c02d8329006e00cc0338319206a00b4031906d00b20824032907904820354358888f043e3eec04c8061211215540ab82290636424c92d8e5f01061f3c84683e50eb1018601b831100cd016e032803700ce0c44a4a4043806600dc03383190482018c12490310d62223c7db81c3064900de1208037111e018201bc03300d201940e4803704820c6402d86370e2a010a034c037001e090403180691eaa0b2c18c8f49111e3ccc0e18290806f09040318075006e01a4447808c806f01d403182350482019406a8033111e1aa41f0889900ca42548438fc7215a42d48548319087200dc1df825e80eb1ac4019406580ca01d47b0408d9e663d5408f81191eb901d6031907704924252010c021023d01a62a1806780ce0914124905880cf018c9eb906c80cb019c030c0630469010e0218065033e0184047406584ae010c2f786070c6a1c4c1af8065011d016e74a805b1c69019e961803280c700cc03a8063048200cc033814b086e0c4403440758c1609043e2406984c604f2033c3f30065018e12080330c161f14a8a40338066019c046905500c6019c0348033011a415403a80670066023482a813f02790236125824320c5018e03380690482018c04682af027e01d409d80af013632240538e2f23aa119491886130b6a10ec07e8470815f090409f806700d2018c037803302760f5404d949108ca0ddc3e2821b29f6184c173813908f214540d380bb01ae049c64d8177033204743c1927108f62fc441b931924ce04d415e409b86520db4066408d816e019e1208311011a223c2fa806701aa12c4075814a80cf0904156813d00ce02bc04d408d80660c44046831b018a090444785f5063203ac2ba82ad0286092c7e09083213202641b9837e828741bc7db906b0d72055c04c81c306e60bfc3e787c70ed61f648b082c90729031683a824b216102360468255058d023683982491ebd00ce848808d10c241b412390590636424c120851301aa41e44478fbb06320c4404c9035211252540ab80330386397c3e7876b0eb603140b38435099e0d941ef408da122090409f908902860c8c19a8339027a422c1b6832922e2144c034905900c6086ca7d80b706da0abc7dd82e7006a070c89490350f3a0c743e3808d2125050e12083771c5e01a4447814a827f0904199831106ee01a2057c211056e052c03180430a760cbc2b280af09e205a4047409b8136421c1b98328827b49141c083288137033483d9089065249142af900f01aa0e6c04d860f0c16426c84c846f0e760cd427240cd819a085c8ff40cd8652033409f9099027a01d484b413f85ae033607b90891eae052c12780cd20b504f61ce924500120aa41ce924506d604f41b690891d363a6419d8339068603dc035825504a23d5c82d8063034e506a09ec39d05060bf498f413ba1424174128908a82730cec19983350672156c74e813b0812158c74c8385027104ee1178e9b02730db4194413780fa1a4c24e8625106e1fe49388425102d04d6313862500ba003c07f939e8263148c007817b0262066493888370c3d04c61cf800f0262108c24b813380460b62098c00f00de148c1cf8009002e0aec192822300460b64a5882971066)))) (q (q (ReplayFast.packedGroup 6 0x24154812508ba023a001c00306b6008c1af800380a6000c075844880a7000c071805c800701640018063022e000c02c807900a6017402f86e500e9017e09a805c80a715fc3f4805300ba01c4006810c80b3000c08b805f01ee0d7402e807900b2022c1eb87e7104643c41a1804080b304341ce80590479017e06b800300be1fa4051809d02760ef403b851d068e0284985878317e20fc40a440d787461c7c03c811707ae1f8c91c873f09e60a7c3f3405f8482008e02e80f70232045c062805f226d000e08b82bd01f2000c07b802300ba009e08c80268047008c09487030101009e29080268007000c011c2bd01f2008c856403781b600da057c0af006d011e023803681ab035c01b40238046035401b40d1806e008c068403b807600da036c06d006d04de09b8036819b033401b415380460fea063c0c7006d0316062803680bf017c01b415180464e92086c10d006d003e0078036829f00dc011825a814b029401b409b813600da013c027006d05361fc803682930f4c01b40b7816e00da0a3cdc9006d05161bd8036811f023c01b41438c3200da0a0c457006d04fe140803680e3008c038413da57600da09dc0231a8904e62428036826b3f6c01b41318d3e00da097c693006d04b638880368257243401b4127a53a00da028c051006d048640c8036823f0cb401b411d90b600da025c04b006d046e34c80368233188c01b4117859e00da085c2cb006d041e249803682031a7401b40ff8d2e00da07cc4a3006d03ae312803681c7188401b40e1893a00da06fc037093604ca037d02903b206d201fc52100de00fc3de849101ee20dc31387f92512301206ec0232861010e021801481b71a5470940af8d2a02ba06bc6950c65035634a812e81a31a5425b40cd8d2a04c200dc01b0651031e34a862e818b1a5431b40c186d64c7a052c695014902e61b582b8816f0ca434a80c6811f1a54756408986d60222046c36b0119022e1b5808a80e3210419440518d2a18c2025c69525bd012690e805c808b14dc7a24029912e0ca2007c48700910036274805a801748c4194400386b604a2000c0510002000c087810b0fe6003422585f307f6072477f931e8007112c00180b7025e0f441fd4003800602dc0008129025a06042ca8051098e14bc3f9800b07ee04bc358800f024a18448be834f0171003e16e80f7017218440384003816e00040d181288003112c06680c100a21fcc014804b008a1ac400180010be60fec26790951f8e40f483490b31ec219ec04787a3000e1de403f400380a2003c3f9804b019a1ac4022800b01a2017406280c1016e041c2c8800301aa052c13e81250be64c7c0bf818107f648c429781e881ab0b74a0980f6800710ec0a582dd000603da066c7f3089602dc25b8591008a012c00785f305520fec066814b098e1ca42c184690ad61b742ab400f81a20174292847b00a20fbc3f9804b0b02072400782bb0c421a9c42e88570ffa208c20f40d1889603042f9927f07f502e605c80f6819b4c7c062c00d0fe5030602787f2817308ec03840b7889617cc1ff83fb009e5562028c0510bf2008c1ff40b587860ca2010c1fb004102ce0fd802481630f0419440af8e461fa4a79401180223412054c0111c11029e008830e814b0044192409b8022040204cc011087d023e008841280570044015408d80220a2a045c011050d021600890be810700448f4407f8022059a03ec01116e901ee0088bc480f30044548407780222f5203ac011170d01a60088bda80cf00445bf405b80222d0202cc2150426551c194805906de0db48884059842a084caa383c90651012624e81b68073168415e403380220a4200fcf05021e487200bc09113b90046033835b0022016c00f80f7002e008456e8120802f016c01c8017006605b40934033857603dc008804900b60164684805d110200cc095801080b7007c00b80d70046016c02e801100b2005c03480f700f60b6413a8075011602a40e84075801e109c0f1406986b6019e01c806680b700e400b805a80c7485419440398022063c03184350072005c00f80d70022018c05c857900b206b40bb80691a1205848c5928480d3004400f818f024201642bd8063028201e40348075001e0174298878d25b20584aac407580b2005c04594a503a101a6008801f00b2005c13a94a501bd018e0088059002e01249e98069001e022c0314069802201249e9801f031e048402c8017094242b405d84a502e1014e98183288023008c0298059002e01a40b880110c2e189400780ff0002462435b839902a50046008805300d201640488017024e007c06b8177004605c423e807500ba01f42938f292632054c3ff8d090ec64b2203ac07d0a4e189c97886de80d3014c203802300b200440488017024e05c42938579085211f403a815300d21fdc1f7900c80d3005c07b807502a601640088091003e0d7402e862100d2003a03ac017004605c402c80110122049c00f93ef01ad014e02c80110122005c093807500a5018e32f81e080a7018c02c80170176054c08980590116003c00b801f01ae05dc05282251e0a017437280f9171a014c193407580b202ec089918880d309e402c4049803e0122031c01f002e1c8c94f80d700b21fa406081e3222e1afc95e401180b2018c08980bb00b2005c00880691c1e049a034c01100b2) (ReplayFast.packedGroup 6 0x3c006801f057a01d400b852300be01f2001c01100060024010800d001e017400d80f701e6088c0118019000e02cc85690e900de00147ce827701c64552002c009001a003c020802f0f3a1e8c3b687dd000a0e5c022811f00d1001e00b800900ba006c07b82230132003c000800720d242a401e87a30fba00ac1cb40078012005c11180f3001a003c020810f0392001c878887324ae00e2011c009226a425486b80010222043c898902100463fc200dc021001e090405f400f857a0384007805d068603dc00f8026801f005c15e813706a203da006c0110019000e23d8003001d00360048021004a0174391800d01e603dc0288119017e28fc0fd90b2801b009402e800d01ee014401d400d86861c8c00d839d011a00343a680b7005211ac001401b8042005c00d803503f6425415e805500b5006e39192a30e9a183437b802b003500d605a802b802e0af4035807c804b4ae41ce835d002e029415e80e100cd00860c7801780f2009401080110afe005a010c02b057a060400880e5006a03b4a178421030e159c023835f001204bc41c8859106e208c28f8021002a004402e803f01c648140a580cb009a012c336813080970044025834f01090136010801101ee031400f814d02be19b402584f0808f00240108011057603cc0a380f6806b005400880e5006900ae175804d0042007c0a34025804a01e404082bd068a004402b807c804b00440128533006600aa012c0250022013c089802b0122012405d814100e900ae00a80250146026c055802b00a6011c03080ac809f005401280110afe000c2d48f050122017405180ab005601b2012c0110afe005c04f80c90e4602f41ab866d0fd2017488b86bf002a013c098831310ae14ac01240338226000a006c00d006500fe01f813280df01bc019406b819a00ca033c4230065015602a8032803300640194065824604ca02fc3a700650166099813f0065015e069803280a704f4099404f825604ca022c121026500ee08e8032806f0fc4099402b885204ca010c5710265007e0858032803b0e8c0194013875200ca001c033000604cc0108107003a004c89a401d8266041c00f805d01c645542f4801c804b04cc083812c803f007c076805a804300840768105006e007c0a790ac804304cc01281090206002407980f7003e116408380eb004247947ff8f9b204e015c015809701cd008600480f301ee00940818591009e11dc27d850f0a1a01ac01d8477009e1644010403b8266041c15980ee806f007c021805a8043143c27d85e9006d007e099801f0022002407980f7020e03ac8aa8011003e002407980210bd2014a010c1330022007c08381052159007e00f8059003e03dc0e38f0506be008200fc133020e017c0228011003e01748568091007601d4019805d01c60ea43728d8700f100ee099803b2312019a02fc1c700be02ca022c011038e164402281c9000e02f403280710266041c8568f1b016645541b3819d034a181c0634071814a04cc083913480cb04cc08380652159007600e80c680cb00440488045017a072400380331e0a01740e3807900ca02bc2a58075054e050a032c133020e4552022c133008a00240328f050446016607b80c500b1019609981c703f6041c02f80a52269017e099810706ce0d3c02e80e3057a111403e4059826600cc083810b01d644ca029c01d01a9013e28081b2809703c42064045820e42b2021c0ed0086159c089861b00c9010e08980ed06f2019201ac0d1215900c688b87df03621afc23d866d024d00b638f81428047179c0114015820e04ca009c35d014900460018032800f002415780530022046c01885e104a2001c01180132006401c0008ffd040e1e743cf87ab0f82030c00a8fd91fea023c30780b123a6033a009c013001200c42f0801104a2001c01182af005a0aa439a87371cb2396c05c4013806a002401885e1002209440038023055e014c8f580130f3a1e7c3d587c1018600547ec8ff5066a022201ac009006217840088251000e008c15790088047025c053401587aa0b42009c0090bc202a408d900100023fec00980fb08363cfa009c11b1f85001e009800701f603f480a40138012001c000861705da0024008803104a2046c01682a90c2e011408890b4800f010c029861700260044018811b00120abc1548015009619ec3d187790bc209440538007006a014c30b85f301ba054c02784cf004601fc827404b80120abc029861700464002021c053008640a2018c02d00a600c4874404381b242b2018c03101f600b483440318022046c00482af005a0aa430b80eb00860004284804500b2012c22c8f6f083600c47e790170106025c02b80e880b3185c09240458e5a0452021c01102360024157802d0552014c30b80150046439a008c009005a0aa486b8009055e004415480531fda010c79b80fb1f75010e00482a900220abc0298fed0002106c7f5401180120abc01682a900a601640088f8505f61e8c3ee8043072d0046004801100120aa40008097008a406c088908c808b025c30b800905520164000841b008a04447aa405980120aa40a8805300be025404b8059007a1e8c3ee80c1072d017e00480118bc2004202cd12d01fa406a029c101082e0024154805302a244c2029c009055e0aa408080ff08f6185c06f8015004610747c44023805a)) (q (ReplayFast.packedGroup 2 0x18a003c003002e002c0028009000e017478287e900020b7c0e6893f02ee01dc01b80650891001e0718015000e01d2005c0110066000a003c003222e1afc09380930cda021a002c003002203d402480e3006201d4008800301ea01240218005001601f402c80ba800b00740164003800a03dc1ae8002800b) (q (ReplayFast.packedGroup 1 0x14003805d000201cc02c88f0800300240058003000a01747828001127e001c39d8013001a01ec01b914500c60d1c0c2400d8006005c003805d028a) (ReplayFast.packedGroup 0 0x2c0028017000e000407186e521e221a4411813900e6004c88740018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33599 : (runProg 6 (evenMask 217) (s33599,get4 s33599 0) p33599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h87 h90 h92 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7024,(R u1 Z4 1)⟩,⟨(R Z827 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1781 u100 100),Z5217,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u49 Z2588 49),Z5867,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,Z3881,(R Z7326 u16 16),Z173⟩,⟨(R Z1065 u23 23),Z4894,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2052,Z5359,Z2052,Z2052⟩,⟨Z2819,Z6204,Z2819,Z2819⟩⟩,⟨⟨(R Z350 u87 87),(R Z4180 u78 78),(R (R Z7556 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R u90 Z1281 90),Z4999,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2232 107),Z5500,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3047,Z6608,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),Z4504,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1513 u94 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2360 109),Z5686,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3434,(R (R Z6817 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z7117 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z908 u26 26),Z4781,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u36 Z1859 36),Z5250,(R u36 Z1859 36),(R u36 Z1859 36)⟩,⟨(R u36 Z2645 36),Z6009,(R u36 Z2645 36),(R u36 Z2645 36)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3994 u23 23) u87 87),(R Z7372 u16 16),(R u65 Z226 65)⟩,⟨(R u30 Z1109 30),(R Z4917 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u36 Z2068 36),Z5394,(R u36 Z2068 36),(R u36 Z2068 36)⟩,⟨(R Z2863 u54 54),(R Z6272 u16 16),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R Z378 u16 16),Z4268,Z7618,(R Z378 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5029,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z5535 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3127 u62 62),Z6682,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨(R u92 Z603 92),Z4560,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1575,(R Z5142 u78 78),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),Z5716,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3491,(R (R Z6883 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7219,(R u65 Z63 65)⟩,⟨Z989,Z4808,Z989,Z989⟩,⟨(R Z1967 u54 54),Z5276,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6056,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z269,(R (R Z4068 u23 23) u87 87),(R (R Z7410 u64 64) u128 128),Z269⟩,⟨Z1214,Z4940,Z1214,Z1214⟩,⟨(R Z2101 u100 100),(R (R Z5423 u23 23) u87 87),(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨Z2949,(R (R Z6346 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z395,Z4338,Z7797,Z395⟩,⟨(R u92 (R u90 Z1440 90) 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2306 45),(R (R Z5562 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u64 64),(R (R Z6730 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4626,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1611,(R Z5169 u78 78),Z1611,Z1611⟩,⟨(R u113 Z2508 113),Z5762,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,(R Z6927 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7301 u16 16),(R u65 Z116 65)⟩,⟨(R u92 Z1023 92),Z4844,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2017,Z5324,Z2017,Z2017⟩,⟨(R u126 (R u118 Z2775 118) 126),Z6110,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z315,(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7467 u64 64) u128 128),Z315⟩,⟨Z1242,Z4965,Z1242,Z1242⟩,⟨Z2205,Z5459,Z2205,Z2205⟩,⟨Z2999,Z6428,Z2999,Z2999⟩⟩,⟨⟨Z459,(R (R Z4402 u23 23) u87 87),Z459,Z459⟩,⟨(R u92 Z1456 92),(R Z5083 u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 Z2323 109),(R (R Z5583 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z774,Z4712,Z774,Z774⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5191 u78 78),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2526 49),Z5783,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,Z6964,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R Z7036 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 (R u36 Z1792 36) 43),(R (R Z5223 u23 23) u87 87),(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R u113 Z2604 113),Z5960,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z3885,(R Z7332 u16 16),Z188⟩,⟨(R Z1090 u87 87),Z4900,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u36 Z2056 36),Z5365,(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨Z2834,Z6226,Z2834,Z2834⟩⟩,⟨⟨Z354,(R (R Z4200 u23 23) u87 87),Z7572,Z354⟩,⟨(R u90 Z1287 90),Z5006,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2236 107),Z5507,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6620,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4532,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1517 u94 94),(R Z5127 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5695,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,Z6826,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7162 u64 64) u128 128),Z35⟩,⟨(R u90 Z926 90),Z4788,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u45 Z1892 45),Z5257,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2650,Z6022,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z233 65),Z4006,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u118 Z1125 118),Z4922,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2079,Z5403,Z2079,Z2079⟩,⟨(R u118 Z2867 118),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z382,Z4292,Z7662,Z382⟩,⟨(R Z1382 u28 28),Z5042,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2252 43),(R (R Z5539 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z6688 u64 64) u128 128),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z613,Z4568,Z613,Z613⟩,⟨Z1582,(R Z5147 u78 78),Z1582,Z1582⟩,⟨Z2483,Z5737,Z2483,Z2483⟩,⟨Z3500,(R (R Z6900 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R (R Z7271 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z995,(R (R Z4814 u23 23) u87 87),Z995,Z995⟩,⟨(R u118 Z1979 118),Z5291,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u113 Z2718 113),Z6074,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,Z4084,Z7417,Z277⟩,⟨Z1218,Z4947,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5427 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2973 126),Z6374,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z399,Z4365,(R (R Z7807 u64 64) u128 128),Z399⟩,⟨(R u92 Z1444 92),(R Z5066 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2310 45),(R (R Z5567 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3258 u128 128),(R Z6748 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4640,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1620 u87 87),(R Z5174 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2512 113),Z5767,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3555,Z6933,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1027,Z4854,Z1027,Z1027⟩,⟨Z2026,(R (R Z5332 u23 23) u87 87),Z2026,Z2026⟩,⟨(R u126 (R u118 Z2780 118) 126),Z6126,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4148 u78 78),(R (R Z7478 u64 64) u128 128),(R Z323 u23 23)⟩,⟨Z1246,(R (R Z4971 u23 23) u87 87),Z1246,Z1246⟩,⟨(R u43 Z2214 43),Z5481,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),(R (R Z6446 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4407 u23 23) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 Z1464 92),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u109 Z2327 109),Z5657,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3376,Z6786,Z3376,Z3376⟩⟩,⟨⟨Z809,Z4735,Z809,Z809⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5198,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5819,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3617,Z6974,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R Z7063 u16 16),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z1840 36),(R (R Z5228 u23 23) u87 87),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3976,(R Z7338 u16 16),(R Z192 u100 100)⟩,⟨Z1095,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨(R u36 Z2060 36),Z5370,(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨(R Z2838 u87 87),(R Z6236 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z360,Z4216,(R (R Z7587 u64 64) u128 128),Z360⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5011,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2240 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6634,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4538,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1527 30),(R Z5132 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5701,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3460,Z6857,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7174 u16 16),(R u1 Z39 1)⟩,⟨(R Z957 u23 23),Z4795,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),Z5264,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z6034,Z2676,Z2676⟩⟩,⟨⟨Z247,Z4032,(R Z7390 u16 16),Z247⟩,⟨Z1133,Z4927,Z1133,Z1133⟩,⟨Z2089,Z5409,Z2089,Z2089⟩,⟨(R u118 Z2878 118),Z6304,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z387,Z4302,(R (R Z7672 u64 64) u128 128),Z387⟩,⟨(R u92 Z1387 92),Z5047,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2274 107),(R (R Z5545 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3150 109),Z6713,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4574,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1591,(R Z5152 u78 78),Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z5742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3512,Z6911,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R (R Z7286 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1002,(R (R Z4819 u23 23) u87 87),Z1002,Z1002⟩,⟨(R u118 Z1986 118),Z5300,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u113 Z2726 113),Z6084,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4104,Z7427,(R Z294 u78 78)⟩,⟨(R Z1222 u23 23),(R (R Z4952 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,Z5446,Z2175,Z2175⟩,⟨(R u126 Z2984 126),Z6384,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z403,(R (R Z4380 u23 23) u87 87),(R (R Z7826 u64 64) u128 128),Z403⟩,⟨(R u92 Z1448 92),(R Z5070 u78 78),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2314 109),(R (R Z5572 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R Z6765 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z750,Z4676,Z750,Z750⟩,⟨(R Z1624 u87 87),(R Z5179 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2516 113),Z5773,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3561,Z6940,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3862,(R Z7314 u16 16),(R u36 Z150 36)⟩,⟨Z1031,Z4861,Z1031,Z1031⟩,⟨Z2043,(R (R Z5336 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2795,Z6148,Z2795,Z2795⟩⟩,⟨⟨Z331,(R Z4160 u78 78),Z7496,Z331⟩,⟨(R Z1250 u87 87),(R (R Z4975 u23 23) u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2223 43),Z5487,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3031 107),Z6502,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4470,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1470 30),(R Z5097 u78 78),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2331 45),Z5662,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,Z6794,Z3394,Z3394⟩⟩,⟨⟨Z813,Z4743,Z813,Z813⟩,⟨(R u36 Z1742 36),Z5204,(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5842,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3637,(R (R Z6981 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7081 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z904 u26 26),(R (R Z4770 u23 23) u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u36 Z1850 36),(R (R Z5232 u23 23) u87 87),(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨Z2633,Z5998,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z200 1),Z3988,(R Z7348 u16 16),(R u1 Z200 1)⟩,⟨(R u30 Z1100 30),(R Z4913 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2064,Z5377,Z2064,Z2064⟩,⟨Z2847,(R Z6250 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z369,Z4252,(R (R Z7611 u64 64) u128 128),Z369⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5016,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 (R u36 Z2244 36) 43),(R (R Z5529 u23 23) u87 87),(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3105,Z6664,Z3105,Z3105⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4544,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u30 (R Z1544 u26 26) 30) u62 62),(R Z5137 u78 78),(R (R u30 (R Z1544 u26 26) 30) u62 62),(R (R u30 (R Z1544 u26 26) 30) u62 62)⟩,⟨(R Z2456 u64 64),Z5711,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,(R (R Z6868 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7182 u16 16),(R u1 Z43 1)⟩,⟨(R Z984 u87 87),Z4801,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1956,Z5270,Z1956,Z1956⟩,⟨(R Z2680 u100 100),Z6042,(R Z2680 u100 100),(R Z2680 u100 100)⟩⟩,⟨⟨Z262,(R Z4052 u78 78),Z7398,Z262⟩,⟨(R Z1142 u94 94),Z4933,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2097 u100 100),Z5416,(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨(R u49 Z2902 49),Z6326,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z391,(R (R Z4316 u23 23) u87 87),(R (R Z7687 u64 64) u128 128),Z391⟩,⟨(R u92 Z1394 92),Z5053,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2298 45),(R (R Z5550 u23 23) u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6724,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4580,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1604,(R Z5165 u78 78),Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z5747,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3522,(R Z6919 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7295 u16 16),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z4823 u23 23) u87 87),Z1016,Z1016⟩,⟨Z1996,Z5307,Z1996,Z1996⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (R Z6098 u64 64) u128 128),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4122 u78 78),Z7436,(R Z298 u78 78)⟩,⟨Z1238,Z4960,Z1238,Z1238⟩,⟨Z2201,Z5451,Z2201,Z2201⟩,⟨(R u126 Z2989 126),(R (R Z6400 u64 64) u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4392 u23 23) u87 87),(R (R Z7847 u64 64) u128 128),(R u1 Z420 1)⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z5077 u78 78),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u109 Z2319 109),(R (R Z5577 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z6771 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨(R u92 Z1656 92),(R Z5184 u78 78),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2521 113),Z5778,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3598,(R (R Z6958 u64 64) u128 128),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3868,(R Z7320 u16 16),(R u36 Z159 36)⟩,⟨Z1038,Z4879,Z1038,Z1038⟩,⟨Z2048,Z5353,Z2048,Z2048⟩,⟨(R Z2813 u23 23),(R (R Z6168 u64 64) u128 128),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z344,(R Z4172 u78 78),Z7517,Z344⟩,⟨Z1254,Z4992,Z1254,Z1254⟩,⟨(R u107 Z2227 107),Z5494,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),Z6522,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4484,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1477,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1477,Z1477⟩,⟨(R u45 Z2338 45),Z5667,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩,⟨⟨Z823,Z4748,Z823,Z823⟩,⟨Z1777,Z5210,Z1777,Z1777⟩,⟨(R u113 Z2558 113),Z5857,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3654,Z7017,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R Z7026 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z828,(R Z4756 u78 78),Z828,Z828⟩,⟨Z1782,Z5218,Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z5870,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z178,Z3882,(R Z7327 u16 16),Z178⟩,⟨Z1067,Z4895,Z1067,Z1067⟩,⟨Z2053,Z5360,Z2053,Z2053⟩,⟨Z2821,Z6208,Z2821,Z2821⟩⟩,⟨⟨(R Z351 u87 87),(R Z4186 u78 78),(R (R Z7560 u64 64) u128 128),(R Z351 u87 87)⟩,⟨(R u90 Z1283 90),Z5001,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2233 107),Z5502,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,Z6610,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),Z4512,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1514 u94 94),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5692,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3436,Z6822,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z7152,(R u65 Z31 65)⟩,⟨(R u90 Z920 90),Z4783,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u36 Z1861 36),Z5252,(R u36 Z1861 36),(R u36 Z1861 36)⟩,⟨Z2646,Z6010,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3995 u23 23) u87 87),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u30 Z1112 30),(R Z4918 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2069,Z5396,Z2069,Z2069⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z6284 u16 16),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4270,(R (R Z7622 u64 64) u128 128),(R Z379 u16 16)⟩,⟨Z1360,Z5031,Z1360,Z1360⟩,⟨(R u43 Z2249 43),(R (R Z5536 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z6685 u64 64) u128 128),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u92 Z608 92),Z4561,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1576,(R Z5143 u78 78),Z1576,Z1576⟩,⟨Z2476,Z5728,Z2476,Z2476⟩,⟨Z3493,(R Z6885 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R (R Z7226 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z990,Z4809,Z990,Z990⟩,⟨(R Z1968 u54 54),Z5287,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6058,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z270,Z4076,Z7411,Z270⟩,⟨Z1215,Z4941,Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5424 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2960,(R (R Z6348 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z396,Z4340,Z7798,Z396⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5061 u78 78),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u45 Z2307 45),(R (R Z5563 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3236 u64 64),(R Z6732 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u30 Z688 30),Z4628,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1614,(R Z5171 u78 78),Z1614,Z1614⟩,⟨(R u113 Z2509 113),Z5763,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3547,(R Z6929 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7302 u16 16),(R u65 Z117 65)⟩,⟨(R u92 Z1024 92),Z4846,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2018,(R (R Z5328 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u118 Z2776 118),Z6112,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z318,(R Z4142 u78 78),Z7471,Z318⟩,⟨Z1243,(R (R Z4967 u23 23) u87 87),Z1243,Z1243⟩,⟨Z2206,Z5460,Z2206,Z2206⟩,⟨(R u43 Z3002 43),Z6432,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z460,(R (R Z4403 u23 23) u87 87),Z460,Z460⟩,⟨(R u92 Z1457 92),(R Z5084 u78 78),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2324 109),(R (R Z5585 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,Z6779,Z3339,Z3339⟩⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨Z1678,(R (R Z5194 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2530 49),Z5785,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,Z6965,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7053 u16 16),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z5962,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3886,(R Z7335 u16 16),(R Z189 u100 100)⟩,⟨(R Z1091 u87 87),Z4902,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2057,Z5367,Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R (R Z6230 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z356,Z4206,Z7573,Z356⟩,⟨Z1292,Z5007,Z1292,Z1292⟩,⟨(R u107 Z2237 107),(R (R Z5521 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6624,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4534,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,(R Z5128 u78 78),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5697,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,(R (R Z6828 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z7166 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u90 Z927 90),Z4789,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1913,Z5258,Z1913,Z1913⟩,⟨Z2659,(R (R Z6026 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z237 65),Z4012,(R Z7383 u16 16),(R u65 Z237 65)⟩,⟨Z1127,(R (R Z4923 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2083,Z5404,Z2083,Z2083⟩,⟨(R u118 Z2869 118),Z6294,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z384,Z4294,(R (R Z7666 u64 64) u128 128),Z384⟩,⟨(R Z1383 u28 28),Z5043,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2269 107),(R (R Z5541 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),(R (R Z6705 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨Z1584,(R Z5149 u78 78),Z1584,Z1584⟩,⟨(R Z2484 u128 128),Z5738,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3501,(R Z6901 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R (R Z7277 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z996,(R (R Z4815 u23 23) u87 87),Z996,Z996⟩,⟨(R u118 Z1981 118),Z5292,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u113 Z2719 113),Z6076,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4092,Z7418,Z285⟩,⟨Z1219,Z4948,Z1219,Z1219⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5428 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),Z6376,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z400,(R (R Z4374 u23 23) u87 87),(R (R Z7811 u64 64) u128 128),Z400⟩,⟨(R u92 Z1445 92),(R Z5067 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2311 45),(R (R Z5568 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3260 u128 128),Z6761,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4645,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1621,(R Z5175 u78 78),Z1621,Z1621⟩,⟨(R u113 Z2513 113),Z5768,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3557,Z6934,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R Z7307 u16 16),(R u65 Z130 65)⟩,⟨Z1028,Z4856,Z1028,Z1028⟩,⟨Z2032,(R (R Z5333 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u118 Z2783 118),Z6138,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4150 u78 78),(R (R Z7482 u64 64) u128 128),(R Z324 u23 23)⟩,⟨Z1247,(R (R Z4972 u23 23) u87 87),Z1247,Z1247⟩,⟨(R u43 Z2216 43),Z5483,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3011 43),(R (R Z6448 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4408 u23 23) u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1466,(R Z5090 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2328 109),Z5658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3378,Z6788,Z3378,Z3378⟩⟩,⟨⟨Z810,(R (R Z4737 u23 23) u87 87),Z810,Z810⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5200,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z5828,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,Z6975,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R Z7065 u16 16),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u36 Z1843 36),(R (R Z5229 u23 23) u87 87),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2617 113),Z5976,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z193 u100 100),(R Z3978 u78 78),(R Z7341 u16 16),(R Z193 u100 100)⟩,⟨Z1096,(R Z4909 u78 78),Z1096,Z1096⟩,⟨(R u36 Z2061 36),Z5372,(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨(R Z2839 u87 87),(R Z6244 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,Z4224,Z7605,Z363⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5013,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2241 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u92 Z3087 92),Z6648,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z587 u16 16),Z4539,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1533 30),(R Z5133 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5706,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3462,Z6858,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7175 u16 16),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),Z4796,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,Z5265,Z1939,Z1939⟩,⟨(R Z2677 u100 100),Z6036,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z249,Z4036,(R (R (R Z7391 u16 16) u64 64) u128 128),Z249⟩,⟨(R u118 Z1134 118),Z4929,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2090,Z5411,Z2090,Z2090⟩,⟨(R u118 Z2879 118),Z6306,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z388,Z4304,Z7673,Z388⟩,⟨(R u92 Z1388 92),Z5048,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2275 107),(R (R Z5546 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),(R Z6715 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4575,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1599,(R Z5153 u78 78),Z1599,Z1599⟩,⟨(R u49 Z2491 49),Z5743,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3517,(R (R Z6916 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R (R Z7291 u64 64) u128 128),Z87⟩,⟨Z1005,(R (R Z4820 u23 23) u87 87),Z1005,Z1005⟩,⟨(R u118 Z1988 118),Z5302,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6092,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4108,Z7428,(R Z295 u78 78)⟩,⟨(R Z1223 u23 23),Z4954,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2176,Z5447,Z2176,Z2176⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6392,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z404,(R (R Z4381 u23 23) u87 87),(R (R Z7831 u64 64) u128 128),Z404⟩,⟨(R u92 Z1449 92),(R Z5072 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u109 Z2315 109),(R (R Z5573 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R Z6766 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z752,Z4680,Z752,Z752⟩,⟨Z1625,(R Z5180 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2517 113),Z5774,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R (R Z6945 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3863,(R Z7315 u16 16),Z152⟩,⟨(R u92 Z1032 92),Z4864,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2044,(R (R Z5337 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2801,Z6152,Z2801,Z2801⟩⟩,⟨⟨Z333,(R Z4166 u78 78),Z7506,Z333⟩,⟨(R Z1251 u87 87),(R (R Z4976 u23 23) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2224 43),Z5489,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),Z6504,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨(R u30 Z1471 30),(R Z5099 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2333 45),Z5664,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3395,Z6795,Z3395,Z3395⟩⟩,⟨⟨Z820,Z4745,Z820,Z820⟩,⟨(R u36 Z1743 36),Z5205,(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5843,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3639,Z7011,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,Z7111,(R u65 Z27 65)⟩,⟨(R Z905 u26 26),Z4772,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u36 Z1853 36),(R (R Z5234 u23 23) u87 87),(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨(R u36 Z2636 36),Z6000,(R u36 Z2636 36),(R u36 Z2636 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3990,(R Z7350 u16 16),(R u1 Z206 1)⟩,⟨(R u30 Z1103 30),(R Z4914 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2065,Z5378,Z2065,Z2065⟩,⟨Z2850,(R Z6252 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z372,(R (R Z4257 u23 23) u87 87),Z7612,Z372⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5017,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2245 43),(R (R Z5531 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3117 45),(R (R Z6670 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4550,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u30 (R Z1545 u26 26) 30) u62 62),(R Z5138 u78 78),(R (R u30 (R Z1545 u26 26) 30) u62 62),(R (R u30 (R Z1545 u26 26) 30) u62 62)⟩,⟨(R Z2457 u16 16),Z5712,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,Z6869,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7183 u16 16),(R u1 Z44 1)⟩,⟨(R Z985 u87 87),Z4802,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1964 u54 54),Z5271,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u49 Z2692 49),Z6044,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z263,Z4056,Z7399,Z263⟩,⟨Z1201,Z4934,Z1201,Z1201⟩,⟨(R Z2098 u100 100),(R (R Z5419 u23 23) u87 87),(R Z2098 u100 100),(R Z2098 u100 100)⟩,⟨(R u49 Z2911 49),Z6328,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z392,Z4321,Z7707,Z392⟩,⟨(R u92 Z1395 92),Z5055,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2299 45),(R (R Z5559 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z6725,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z660 109),Z4586,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1605,(R Z5166 u78 78),Z1605,Z1605⟩,⟨(R u49 Z2505 49),Z5749,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3524,(R Z6920 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R Z7296 u16 16),(R u1 Z100 1)⟩,⟨(R u92 Z1017 92),(R (R Z4825 u23 23) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2006,Z5309,Z2006,Z2006⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R Z6100 u64 64) u128 128),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4124 u78 78),Z7439,(R Z299 u78 78)⟩,⟨Z1239,Z4961,Z1239,Z1239⟩,⟨Z2202,Z5453,Z2202,Z2202⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6404,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4396 u23 23) u87 87),(R (R Z7852 u64 64) u128 128),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5078 u78 78),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u109 Z2320 109),(R (R Z5578 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,(R Z6772 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z764,Z4696,Z764,Z764⟩,⟨(R u92 Z1657 92),(R Z5186 u78 78),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2522,Z5779,Z2522,Z2522⟩,⟨Z3601,Z6959,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3870,(R Z7321 u16 16),(R u36 Z160 36)⟩,⟨Z1042,Z4882,Z1042,Z1042⟩,⟨Z2049,Z5355,Z2049,Z2049⟩,⟨Z2815,Z6174,Z2815,Z2815⟩⟩,⟨⟨(R Z347 u87 87),(R Z4174 u78 78),Z7541,(R Z347 u87 87)⟩,⟨(R Z1275 u26 26),Z4994,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2228 107),Z5496,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z6524,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4492,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1503,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1503,Z1503⟩,⟨(R u109 Z2356 109),Z5668,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3418,Z6811,Z3418,Z3418⟩⟩,⟨⟨(R Z824 u78 78),Z4750,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1778 u100 100),Z5211,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨Z2575,Z5859,Z2575,Z2575⟩,⟨Z3656,Z7019,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R (R Z7030 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z829 u78 78),(R Z4757 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1784,Z5219,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z5956,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,Z3883,(R Z7330 u16 16),Z179⟩,⟨Z1076,Z4897,Z1076,Z1076⟩,⟨(R u36 Z2054 36),Z5362,(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨Z2827,Z6214,Z2827,Z2827⟩⟩,⟨⟨(R Z352 u87 87),(R Z4188 u78 78),Z7570,(R Z352 u87 87)⟩,⟨(R u90 Z1284 90),Z5002,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2234 107),Z5503,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3054,Z6612,Z3054,Z3054⟩⟩,⟨⟨(R u107 Z548 107),Z4514,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1515 u94 94),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5693,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3437,Z6823,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7157 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z921,(R (R Z4785 u23 23) u87 87),Z921,Z921⟩,⟨(R u36 Z1862 36),Z5253,(R u36 Z1862 36),(R u36 Z1862 36)⟩,⟨(R u36 Z2647 36),Z6012,(R u36 Z2647 36),(R u36 Z2647 36)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z3996 u23 23) u87 87),(R Z7377 u16 16),(R u65 Z231 65)⟩,⟨Z1122,(R Z4920 u78 78),Z1122,Z1122⟩,⟨Z2077,Z5399,Z2077,Z2077⟩,⟨(R Z2865 u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z380,Z4272,(R (R Z7626 u64 64) u128 128),Z380⟩,⟨Z1371,Z5032,Z1371,Z1371⟩,⟨(R u43 (R u36 Z2250 36) 43),(R (R Z5537 u23 23) u87 87),(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z6686 u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u92 Z610 92),Z4562,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1578,(R Z5144 u78 78),Z1578,Z1578⟩,⟨Z2479,Z5731,Z2479,Z2479⟩,⟨Z3495,Z6889,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R (R Z7237 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z992,Z4810,Z992,Z992⟩,⟨(R Z1969 u54 54),Z5288,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6070,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z272,Z4080,Z7412,Z272⟩,⟨Z1216,Z4944,Z1216,Z1216⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5425 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6358,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z397,Z4350,(R (R Z7802 u64 64) u128 128),Z397⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z5063 u78 78),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2308 45),(R (R Z5565 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3237,Z6736,Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4632,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1617,(R Z5172 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2510 113),Z5764,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3548,(R Z6930 u16 16),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R Z7304 u16 16),(R u65 Z118 65)⟩,⟨Z1025,Z4848,Z1025,Z1025⟩,⟨Z2020,(R (R Z5329 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u126 (R u118 Z2777 118) 126),Z6114,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4144 u78 78),Z7474,(R Z321 u23 23)⟩,⟨Z1244,(R (R Z4968 u23 23) u87 87),Z1244,Z1244⟩,⟨(R u43 Z2212 43),Z5461,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3005 43),Z6440,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z472,(R (R Z4404 u23 23) u87 87),Z472,Z472⟩,⟨(R u92 Z1458 92),(R Z5085 u78 78),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u109 Z2325 109),Z5653,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z6780,Z3372,Z3372⟩⟩,⟨⟨Z776,(R Z4733 u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5196,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z5787,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,Z6966,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7056 u16 16),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5225 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),Z5970,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3910,(R Z7336 u16 16),(R Z190 u100 100)⟩,⟨Z1093,(R Z4904 u78 78),Z1093,Z1093⟩,⟨Z2058,Z5368,Z2058,Z2058⟩,⟨(R Z2836 u87 87),(R (R Z6232 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z357,Z4208,(R (R Z7577 u64 64) u128 128),Z357⟩,⟨Z1293,Z5008,Z1293,Z1293⟩,⟨(R u107 Z2238 107),(R (R Z5522 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3076 u28 28),(R (R Z6626 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u107 Z557 107),Z4536,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1521 30),(R Z5130 u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5698,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3454,Z6834,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R (R Z7171 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z932,Z4793,Z932,Z932⟩,⟨(R u109 Z1918 109),Z5262,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2672,(R (R Z6028 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u118 Z1128 118),Z4925,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2084,Z5405,Z2084,Z2084⟩,⟨(R u118 Z2870 118),Z6300,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z385,Z4298,Z7667,Z385⟩,⟨(R Z1384 u28 28),Z5044,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2271 107),(R (R Z5543 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3145 109),(R (R Z6708 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4572,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1585,(R Z5150 u78 78),Z1585,Z1585⟩,⟨(R Z2485 u128 128),Z5739,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3503,Z6905,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,Z7278,(R u65 Z69 65)⟩,⟨Z999,(R (R Z4816 u23 23) u87 87),Z999,Z999⟩,⟨Z1982,Z5298,Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z6078,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4096,(R (R Z7422 u64 64) u128 128),Z286⟩,⟨Z1220,Z4949,Z1220,Z1220⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5430 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6380,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z401,(R (R Z4376 u23 23) u87 87),(R (R Z7816 u64 64) u128 128),Z401⟩,⟨(R u92 Z1446 92),(R Z5068 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2312 45),(R (R Z5569 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4648,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1622 u87 87),(R Z5177 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2514 113),Z5769,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3559,Z6935,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3860,(R Z7308 u16 16),Z139⟩,⟨(R u92 Z1029 92),Z4858,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2038,(R (R Z5334 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2787,Z6140,Z2787,Z2787⟩⟩,⟨⟨(R Z325 u23 23),(R Z4152 u78 78),Z7493,(R Z325 u23 23)⟩,⟨(R Z1248 u87 87),(R (R Z4973 u23 23) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2221 43),Z5484,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R (R Z6490 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4412 u23 23) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u30 Z1467 30),(R Z5091 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2329,Z5659,Z2329,Z2329⟩,⟨Z3382,Z6790,Z3382,Z3382⟩⟩,⟨⟨Z811,Z4739,Z811,Z811⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5201,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z5839,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z6976,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4768,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1847 36),(R (R Z5230 u23 23) u87 87),(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨Z2626,Z5980,Z2626,Z2626⟩⟩,⟨⟨Z194,(R Z3980 u78 78),(R (R (R Z7342 u16 16) u64 64) u128 128),Z194⟩,⟨(R u30 Z1097 30),(R Z4910 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u36 Z2062 36),Z5374,(R u36 Z2062 36),(R u36 Z2062 36)⟩,⟨Z2840,(R Z6246 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z365,Z4232,Z7607,Z365⟩,⟨(R u92 (R u90 Z1337 90) 92),Z5014,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2242,(R (R Z5527 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u92 Z3098 92),(R (R Z6650 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4540,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 (R Z1540 u26 26) 30),(R Z5134 u78 78),(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5709,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3463,(R (R Z6862 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7176 u16 16),(R u1 Z41 1)⟩,⟨(R Z962 u23 23),Z4798,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1943,Z5267,Z1943,Z1943⟩,⟨(R Z2678 u100 100),(R Z6038 u16 16),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨Z258,Z4048,(R (R (R Z7396 u16 16) u64 64) u128 128),Z258⟩,⟨(R u118 Z1137 118),Z4931,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2095,Z5412,Z2095,Z2095⟩,⟨(R u118 Z2882 118),Z6318,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z389,Z4312,(R (R Z7677 u64 64) u128 128),Z389⟩,⟨(R u92 Z1391 92),Z5050,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2278 107),(R (R Z5547 u23 23) u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u118 Z3189 118) 126),Z6718,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4576,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1601,(R Z5154 u78 78),Z1601,Z1601⟩,⟨(R u49 Z2492 49),Z5744,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3519,(R Z6917 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7293 u16 16),Z88⟩,⟨Z1008,(R (R Z4821 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u118 Z1989 118),Z5303,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u118 Z2764 118),Z6094,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z296,Z4112,Z7429,Z296⟩,⟨(R Z1224 u23 23),Z4955,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2177,Z5449,Z2177,Z2177⟩,⟨Z2986,Z6394,Z2986,Z2986⟩⟩,⟨⟨Z405,(R (R Z4382 u23 23) u87 87),(R (R Z7836 u64 64) u128 128),Z405⟩,⟨(R u92 (R u90 Z1450 90) 92),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u109 Z2316 109),(R (R Z5574 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3322,(R Z6767 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z753,Z4684,Z753,Z753⟩,⟨(R u30 Z1627 30),(R Z5182 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2518 113),Z5775,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z6951,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3864,(R Z7318 u16 16),(R u36 Z156 36)⟩,⟨(R u92 Z1033 92),Z4865,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2046,(R (R Z5339 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2804,Z6160,Z2804,Z2804⟩⟩,⟨⟨Z335,(R Z4168 u78 78),Z7507,Z335⟩,⟨(R Z1252 u87 87),(R (R Z4978 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2225 43),Z5491,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3035 107),Z6508,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4474,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1472 30),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u45 Z2334 45),Z5665,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,Z6801,Z3399,Z3399⟩⟩,⟨⟨Z821,Z4746,Z821,Z821⟩,⟨Z1756,Z5207,Z1756,Z1756⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5854,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3652,(R (R Z7015 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,Z7112,(R u65 Z28 65)⟩,⟨Z906,Z4773,Z906,Z906⟩,⟨(R u36 Z1856 36),Z5247,(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨(R u36 Z2640 36),Z6002,(R u36 Z2640 36),(R u36 Z2640 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3992,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u30 Z1106 30),(R Z4915 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u36 Z2066 36),Z5379,(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨Z2859,(R Z6262 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4258 u23 23) u87 87),Z7613,(R Z375 u16 16)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5018,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2246 43),(R (R Z5532 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3119 45),(R (R Z6672 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u92 Z597 92),Z4552,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1572,(R Z5140 u78 78),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),Z5713,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3488,(R (R Z6873 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z986,Z4805,Z986,Z986⟩,⟨Z1965,Z5272,Z1965,Z1965⟩,⟨(R u49 Z2693 49),Z6048,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z267,Z4058,Z7405,Z267⟩,⟨Z1212,Z4936,Z1212,Z1212⟩,⟨Z2099,(R (R Z5420 u23 23) u87 87),Z2099,Z2099⟩,⟨Z2942,Z6330,Z2942,Z2942⟩⟩,⟨⟨Z393,Z4326,(R (R Z7711 u64 64) u128 128),Z393⟩,⟨Z1397,(R Z5057 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2300 45),(R (R Z5560 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3232 u64 64),Z6726,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4588,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1608,(R Z5167 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z5751,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R Z6925 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R Z7299 u16 16),(R u1 Z104 1)⟩,⟨Z1018,Z4838,Z1018,Z1018⟩,⟨Z2012,Z5311,Z2012,Z2012⟩,⟨(R u118 Z2773 118),Z6102,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z300,(R Z4128 u78 78),(R (R Z7443 u64 64) u128 128),Z300⟩,⟨Z1240,Z4962,Z1240,Z1240⟩,⟨Z2203,Z5456,Z2203,Z2203⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6420,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z429,(R (R Z4400 u23 23) u87 87),Z429,Z429⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5080 u78 78),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 Z2321 109),(R (R Z5580 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,(R Z6773 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z772,Z4700,Z772,Z772⟩,⟨Z1659,(R Z5187 u78 78),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z5780,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3602,Z6960,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3875,(R Z7324 u16 16),(R u36 Z161 36)⟩,⟨(R Z1063 u23 23),Z4885,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u36 Z2050 36),Z5357,(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨Z2816,Z6184,Z2816,Z2816⟩⟩,⟨⟨Z348,(R Z4176 u78 78),Z7547,Z348⟩,⟨(R Z1276 u26 26),Z4996,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2229 107),Z5498,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),(R (R Z6530 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4496,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1506,Z1506⟩,⟨(R u109 Z2357 109),Z5669,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3432,Z6812,Z3432,Z3432⟩⟩,⟨⟨(R Z825 u78 78),(R Z4751 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1779 u100 100),Z5214,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u49 Z2576 49),Z5861,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3658,(R (R Z7021 u64 64) u128 128),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R (R Z7035 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5221,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u113 Z2603 113),Z5958,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z184,Z3884,(R (R (R Z7331 u16 16) u64 64) u128 128),Z184⟩,⟨(R Z1089 u87 87),Z4898,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u36 Z2055 36),Z5363,(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨Z2830,Z6222,Z2830,Z2830⟩⟩,⟨⟨Z353,Z4192,Z7571,Z353⟩,⟨(R u90 Z1286 90),Z5004,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2235 107),Z5505,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3073 u64 64),Z6618,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4524,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1516 u94 94),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5694,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3439,Z6824,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,Z7158,(R u65 Z34 65)⟩,⟨(R u90 Z923 90),Z4787,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u36 Z1863 36),Z5255,(R u36 Z1863 36),(R u36 Z1863 36)⟩,⟨(R u36 Z2648 36),Z6020,(R u36 Z2648 36),(R u36 Z2648 36)⟩⟩,⟨⟨(R u65 Z232 65),Z4004,(R Z7378 u16 16),(R u65 Z232 65)⟩,⟨Z1124,Z4921,Z1124,Z1124⟩,⟨Z2078,Z5400,Z2078,Z2078⟩,⟨(R (R Z2866 u54 54) u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z381,Z4284,(R (R Z7632 u64 64) u128 128),Z381⟩,⟨Z1374,Z5036,Z1374,Z1374⟩,⟨(R u43 (R u36 Z2251 36) 43),(R (R Z5538 u23 23) u87 87),(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z6687 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u92 Z611 92),Z4563,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1579,(R Z5145 u78 78),Z1579,Z1579⟩,⟨(R Z2482 u128 128),Z5732,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,Z7267,(R u65 Z66 65)⟩,⟨Z993,Z4812,Z993,Z993⟩,⟨(R u118 Z1975 118),Z5289,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6072,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z276,Z4082,Z7416,Z276⟩,⟨Z1217,Z4946,Z1217,Z1217⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5426 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6372,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z398,Z4352,Z7803,Z398⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z5065 u78 78),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2309 45),(R (R Z5566 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3255,(R (R Z6747 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z724,Z4636,Z724,Z724⟩,⟨(R Z1619 u87 87),(R Z5173 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2511 113),Z5765,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3553,(R (R (R Z6931 u16 16) u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7305 u16 16),(R u65 Z126 65)⟩,⟨(R u92 Z1026 92),Z4849,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2021,(R (R Z5330 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6124,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z322,(R Z4146 u78 78),Z7476,Z322⟩,⟨Z1245,(R (R Z4969 u23 23) u87 87),Z1245,Z1245⟩,⟨(R u43 Z2213 43),Z5463,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3007 43),Z6444,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4405 u23 23) u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 Z1459 92),(R Z5087 u78 78),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2326 109),Z5655,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,Z6781,Z3375,Z3375⟩⟩,⟨⟨Z808,Z4734,Z808,Z808⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5197,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),Z5818,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3616,(R (R Z6970 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7057 u16 16),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1833 u100 100),(R (R Z5227 u23 23) u87 87),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2614 113),Z5972,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z3918 u23 23) u87 87),(R Z7337 u16 16),(R Z191 u100 100)⟩,⟨(R Z1094 u87 87),(R Z4905 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2059,Z5369,Z2059,Z2059⟩,⟨(R Z2837 u87 87),(R Z6234 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z359,Z4214,Z7583,Z359⟩,⟨Z1306,Z5009,Z1306,Z1306⟩,⟨(R u107 Z2239 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z565,Z4537,Z565,Z565⟩,⟨(R u30 Z1522 30),(R Z5131 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5699,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3458,Z6856,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R Z7173 u16 16),(R u1 Z38 1)⟩,⟨Z936,Z4794,Z936,Z936⟩,⟨(R u109 Z1930 109),Z5263,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u100 100),Z6032,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨Z244,Z4028,(R Z7389 u16 16),Z244⟩,⟨(R u118 Z1131 118),Z4926,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2085,Z5408,Z2085,Z2085⟩,⟨Z2876,Z6302,Z2876,Z2876⟩⟩,⟨⟨Z386,Z4300,Z7668,Z386⟩,⟨(R Z1385 u28 28),Z5046,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2272 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3147 109),(R (R Z6712 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4573,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1588,(R Z5151 u78 78),Z1588,Z1588⟩,⟨(R Z2486 u128 128),Z5740,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3506,Z6906,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3822,Z7280,(R u65 Z70 65)⟩,⟨Z1001,(R (R Z4818 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u118 Z1985 118),Z5299,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u113 Z2725 113),Z6080,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z289,Z4100,Z7426,Z289⟩,⟨Z1221,Z4951,Z1221,Z1221⟩,⟨Z2155,Z5443,Z2155,Z2155⟩,⟨(R u126 Z2983 126),Z6382,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z402,(R (R Z4378 u23 23) u87 87),(R (R Z7822 u64 64) u128 128),Z402⟩,⟨(R u92 Z1447 92),(R Z5069 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2313 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3262 u128 128),(R Z6764 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4652,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1623 u87 87),(R Z5178 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2515 113),Z5770,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3560,Z6939,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7309 u16 16),Z141⟩,⟨(R u92 Z1030 92),Z4860,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2041,(R (R Z5335 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2789,Z6144,Z2789,Z2789⟩⟩,⟨⟨Z328,(R Z4158 u78 78),Z7494,Z328⟩,⟨(R Z1249 u87 87),(R (R Z4974 u23 23) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2222 43),Z5485,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),(R (R Z6492 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4420 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u30 Z1468 30),(R Z5096 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2330 45),Z5660,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,(R (R Z6792 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z812,Z4740,Z812,Z812⟩,⟨Z1731,Z5202,Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z5840,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,Z6977,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7075,(R u65 Z25 65)⟩,⟨Z883,Z4769,Z883,Z883⟩,⟨(R u36 Z1849 36),(R (R Z5231 u23 23) u87 87),(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨Z2628,Z5986,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3984,(R Z7345 u16 16),(R u1 Z195 1)⟩,⟨Z1098,(R Z4911 u78 78),Z1098,Z1098⟩,⟨Z2063,Z5375,Z2063,Z2063⟩,⟨Z2846,(R Z6248 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z366,Z4240,Z7610,Z366⟩,⟨(R u90 Z1343 90),Z5015,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2243 43),(R (R Z5528 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3099 u128 128),(R (R Z6652 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z589 u28 28),Z4542,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u30 (R Z1541 u26 26) 30) u62 62),(R Z5135 u78 78),(R (R u30 (R Z1541 u26 26) 30) u62 62),(R (R u30 (R Z1541 u26 26) 30) u62 62)⟩,⟨Z2435,Z5710,Z2435,Z2435⟩,⟨Z3464,Z6864,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7181 u16 16),(R u1 Z42 1)⟩,⟨(R Z983 u87 87),(R (R Z4799 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1950,Z5269,Z1950,Z1950⟩,⟨(R Z2679 u100 100),(R Z6040 u16 16),(R Z2679 u100 100),(R Z2679 u100 100)⟩⟩,⟨⟨Z261,(R Z4050 u78 78),(R (R (R Z7397 u16 16) u64 64) u128 128),Z261⟩,⟨(R u118 Z1140 118),Z4932,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2096 u100 100),Z5414,(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨(R Z2891 u128 128),Z6320,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z390,(R (R Z4314 u23 23) u87 87),(R (R Z7681 u64 64) u128 128),Z390⟩,⟨(R u92 Z1392 92),Z5051,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2294 u100 100),(R (R Z5548 u23 23) u87 87),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u126 (R u118 Z3201 118) 126),Z6719,(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4578,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,(R Z5156 u78 78),Z1602,Z1602⟩,⟨(R u49 Z2495 49),Z5746,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3521,(R Z6918 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R Z7294 u16 16),(R u1 Z89 1)⟩,⟨(R Z1014 u28 28),(R (R Z4822 u23 23) u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1991,Z5306,Z1991,Z1991⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6096,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4120,(R (R Z7433 u64 64) u128 128),(R Z297 u78 78)⟩,⟨Z1227,Z4958,Z1227,Z1227⟩,⟨Z2178,Z5450,Z2178,Z2178⟩,⟨(R u90 Z2988 90),(R (R Z6398 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4384 u23 23) u87 87),(R (R Z7841 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z5076 u78 78),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u109 Z2317 109),(R (R Z5576 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,(R Z6768 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z756,Z4692,Z756,Z756⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5183 u78 78),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z5776,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3578,Z6954,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3866,(R (R (R Z7319 u16 16) u64 64) u128 128),Z158⟩,⟨(R u92 Z1035 92),Z4876,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2047,Z5352,Z2047,Z2047⟩,⟨(R Z2809 u23 23),(R (R Z6166 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z341,(R Z4170 u78 78),(R (R Z7511 u64 64) u128 128),Z341⟩,⟨Z1253,Z4991,Z1253,Z1253⟩,⟨(R u107 Z2226 107),Z5493,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z6514,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4476,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1473 30),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u45 Z2336 45),Z5666,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3401,(R (R Z6805 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨Z822,Z4747,Z822,Z822⟩,⟨Z1775,(R (R Z5208 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z5856,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3653,Z7016,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z7113,(R u65 Z29 65)⟩,⟨(R Z907 u26 26),Z4780,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u36 Z1858 36),Z5248,(R u36 Z1858 36),(R u36 Z1858 36)⟩,⟨(R u36 Z2642 36),Z6008,(R u36 Z2642 36),(R u36 Z2642 36)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3993 u23 23) u87 87),(R Z7371 u16 16),(R u65 Z225 65)⟩,⟨Z1107,(R Z4916 u78 78),Z1107,Z1107⟩,⟨(R u36 Z2067 36),Z5381,(R u36 Z2067 36),(R u36 Z2067 36)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6264 u16 16),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4259 u23 23) u87 87),(R (R Z7617 u64 64) u128 128),(R Z377 u16 16)⟩,⟨(R u90 Z1353 90),Z5020,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 (R u36 Z2247 36) 43),(R (R Z5534 u23 23) u87 87),(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨(R u45 Z3121 45),Z6680,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u92 Z599 92),Z4558,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1573,(R Z5141 u78 78),Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),Z5714,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,(R (R Z6877 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7207,(R u65 Z62 65)⟩,⟨(R Z988 u87 87),Z4807,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1966 u54 54),Z5274,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u49 Z2694 49),Z6054,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z268,Z4060,Z7406,Z268⟩,⟨Z1213,(R (R Z4938 u23 23) u87 87),Z1213,Z1213⟩,⟨(R Z2100 u100 100),(R (R Z5421 u23 23) u87 87),(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨Z2946,Z6332,Z2946,Z2946⟩⟩,⟨⟨Z394,Z4328,(R (R Z7726 u64 64) u128 128),Z394⟩,⟨Z1412,(R Z5058 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2301 45),(R (R Z5561 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),Z6728,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4624,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,(R Z5168 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z5761,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,(R Z6926 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7300 u16 16),(R u65 Z115 65)⟩,⟨(R u92 Z1020 92),Z4839,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2015,(R (R Z5313 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z6108 u16 16),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z309,(R (R (R Z4134 u23 23) u78 78) u87 87),Z7463,Z309⟩,⟨Z1241,Z4963,Z1241,Z1241⟩,⟨Z2204,Z5458,Z2204,Z2204⟩,⟨(R u90 Z2992 90),Z6424,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z455,(R (R Z4401 u23 23) u87 87),Z455,Z455⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z5082 u78 78),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 Z2322 109),(R (R Z5581 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z6774 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z773,Z4708,Z773,Z773⟩,⟨(R u92 Z1668 92),(R Z5189 u78 78),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2525 49),Z5782,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3603,Z6963,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z172,Z3880,(R Z7325 u16 16),Z172⟩,⟨(R Z1064 u23 23),Z4888,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2051,Z5358,Z2051,Z2051⟩,⟨Z2818,Z6190,Z2818,Z2818⟩⟩,⟨⟨(R Z349 u87 87),(R Z4178 u78 78),Z7552,(R Z349 u87 87)⟩,⟨(R Z1279 u26 26),Z4997,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2230 107),Z5499,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z6604,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4500,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1507,Z1507⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5671,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3433,Z6813,Z3433,Z3433⟩⟩,⟨⟨(R Z826 u78 78),(R Z4752 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1780 u100 100),Z5216,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u49 Z2579 49),Z5865,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3660,Z7022,Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33599 ok33599)
