import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1099008059235991600) (lf 57349) (lf 57349)) (lf 62125695688745) (lf 15906709733) (lf 131952670539816)) (node (lf 96217938911367) (lf 69823216672815) (lf 62129454063665) (lf 131953878499386)) (node (lf 120958896783508) (lf 8560262142083443769480) (lf 8657838145) (lf 1071946878649925644)) (node (lf 32438747504683) (lf 9076798002143725928598) (lf 3408249) (lf 828752495148138532))) (node (node (node (lf 2617319431) (lf 9445795916415010439224) (lf 2617319431) (lf 2617319431)) (lf 135802102669479) (lf 7584161865) (lf 116559775957036)) (node (lf 14295441557) (lf 140200551866527) (lf 16443654372) (lf 123159530176596)) (node (lf 94569275629700) (lf 131405666967695) (lf 3424537) (lf 104457765781516)) (node (lf 33538124898341) (lf 14564270233) (lf 7379409281792660979736) (lf 9445498668943998795814))) (node (node (lf 92919001325703) (lf 101717107875993) (lf 15906726091) (lf 1490998)) (node (lf 6715326495144419672198) (lf 141300197728441) (lf 8657903673) (lf 747672308155727880)) (node (lf 26940786663461) (lf 7584096337) (lf 3522881) (lf 1071986461069115404)) (node (lf 103915460059301) (lf 1728667) (lf 7822320290746845429784) (lf 1098971775351783466))) (node (node (lf 13624500363) (lf 12953559227) (lf 69826572574767) (lf 1687630)) (node (lf 3959676955) (lf 15503794375) (lf 141304358985919) (lf 9445795890026731372552)) (node (lf 31339370061833) (lf 102762089264516544363790356) (lf 3424599) (lf 8707908115977032499214)) (node (lf 61026049810447) (lf 1843423) (lf 131951999451166) (lf 1062950674377408560)))) (node (node (node (node (lf 1138823) (lf 9003074055346641010738) (lf 1138823) (lf 1138823)) (lf 11216124835161333678120) (lf 16443613413) (lf 7822239234749645635624)) (node (lf 1704078) (lf 106115691405487) (lf 132507192107217) (lf 8855446067257749012544)) (node (lf 86441664369572064459407374) (lf 15772278987) (lf 141304358772929) (lf 846767993437601804)) (node (lf 102815948431499) (lf 729173) (lf 3506553) (lf 1062939679261065252))) (node (node (node (lf 11208302727) (lf 8707746012778725933118) (lf 11208302727) (lf 11208302727)) (lf 9076626847213796245654) (lf 132506789404841) (lf 116559910174766)) (node (lf 2080579607) (lf 140200551768223) (lf 2023543) (lf 139654083887216)) (node (lf 125355869642884) (lf 8781650092566125297806) (lf 3473695) (lf 130849266073612)) (node (lf 59927477723179) (lf 1007699) (lf 95667712540696) (lf 1062940778772693030))) (node (node (lf 13490004101) (lf 105565532897432) (lf 16040943787) (lf 123157785346106)) (node (lf 3825410057) (lf 140750441906360) (lf 17114816755) (lf 7010528434717234380808)) (node (lf 31339370061863) (lf 16174948559) (lf 3457353) (lf 738668407435853838)) (node (lf 129754989961386) (lf 9224371956932425629850) (lf 8265096191712208519192) (lf 9445561721537805353002))) (node (node (lf 43433863667727) (lf 1564735) (lf 132507191861423) (lf 139652204838996)) (node (lf 1532059) (lf 99135754527527676485877828) (lf 9445881521099734106334) (lf 1062927584632881164)) (node (lf 92919941079177) (lf 9003002017000365523092) (lf 3375457) (lf 9445588731040941719572)) (node (lf 96218744414351) (lf 1843297) (lf 9371846796239801221150) (lf 1062952873400696880)))) (node (node (node (node (lf 4630618117) (lf 8707718987882426777656) (lf 4630618117) (lf 4630618117)) (lf 133053122240658) (lf 16443547813) (lf 109962437656616)) (node (lf 10403094675) (lf 106115691372703) (lf 141303419347153) (lf 113263120072776)) (node (lf 999903581552459918) (lf 12249124504285802479684) (lf 1157564758318907584) (lf 846770192460890124)) (node (lf 1053937981860438154) (lf 729161) (lf 3416479) (lf 8707691955289546227748))) (node (node (node (lf 13355835527) (lf 9445777905315035807806) (lf 13355835527) (lf 13355835527)) (lf 4362543159) (lf 1080992019110461640) (lf 102266258800686)) (node (lf 10671562903) (lf 1581121) (lf 16577880247) (lf 122606552743972)) (node (lf 100616656707719) (lf 5436465225) (lf 3457327) (lf 1044936275599491084)) (node (lf 59926672416805) (lf 1827037) (lf 105563317338136) (lf 8560145025396877279270))) (node (node (lf 13490266249) (lf 94905178124558541550600218) (lf 1941613) (lf 1572928)) (node (lf 101715094446217) (lf 125908377182341) (lf 16846250171) (lf 1044909887320358920)) (node (lf 57728185999399) (lf 1080987069898670280) (lf 3359055) (lf 828740400520232974)) (node (lf 26941189349391) (lf 761941) (lf 92369580261406) (lf 8707908131370195288106))) (node (node (lf 13892706443) (lf 69823350956079) (lf 1974385) (lf 1966192)) (node (lf 12550627475) (lf 128107132035269) (lf 9408965512754617893054) (lf 747687700647411724)) (node (lf 101716168319113) (lf 103367511432038938879508502) (lf 3490145) (lf 8560036937906308562980)) (node (lf 105015105872015) (lf 1153045214564942032) (lf 139648580960286) (lf 1071961172301299760)))) (node (node (node (node (lf 11074183301) (lf 8560226100085774745656) (lf 11074183301) (lf 11074183301)) (lf 34638441930791) (lf 16040911015) (lf 102266124582956)) (node (lf 1220629) (lf 140200686117023) (lf 16577896691) (lf 139651399532616)) (node (lf 6510092319) (lf 100948774286038799349235726) (lf 3260681) (lf 1098971775351734284)) (node (lf 26941055131685) (lf 14564368585) (lf 3441023) (lf 9445588739837034741796))) (node (node (node (lf 40134926082057) (lf 9445777908613570691140) (lf 40134926082057) (lf 40134926082057)) (lf 3825541145) (lf 1080992018976014504) (lf 139649654702126)) (node (lf 12282159251) (lf 96718788228421268288241712) (lf 8658018409) (lf 8707529810309797806088)) (node (lf 1035923583082487942) (lf 62127843434569) (lf 3473719) (lf 1153024867290284044)) (node (lf 33538124849165) (lf 1810587) (lf 131951596797976) (lf 846770192460939306))) (node (node (lf 1006739467) (lf 9224227824150620029082) (lf 130307833233580) (lf 131954818023496)) (node (lf 972861642219094152) (lf 125358554259588) (lf 115457138711704186634616894) (lf 8707691939896383438856)) (node (lf 57727649128485) (lf 1728659) (lf 3375445) (lf 7231952417295469838350)) (node (lf 61027123601455) (lf 794719) (lf 109961766567966) (lf 846777889042399280))) (node (node (lf 11745353871) (lf 34638576082975) (lf 62129722695761) (lf 139650191573046)) (node (lf 12617728148) (lf 128107132035209) (lf 8658083905) (lf 846766893925957644)) (node (lf 1044928033423917192) (lf 1728663) (lf 3457393) (lf 6936741473815424745508)) (node (lf 1071961176664260750) (lf 1925351) (lf 95668786282536) (lf 1062977062656868400))))) (node (node (node (node (node (lf 1106053) (lf 1153051255569743920) (lf 1106053) (lf 1106053)) (lf 62126769446959) (lf 16443580645) (lf 1376296)) (node (lf 7600842271574514024582) (lf 69823216672799) (lf 111225898279995991730552880) (lf 109964048269376)) (node (lf 14765490324) (lf 8560262142083443753096) (lf 70926084087873) (lf 1153011673150554124)) (node (lf 10994736874783114616842) (lf 1777753) (lf 3424633) (lf 846766893926055972))) (node (node (node (lf 2617368583) (lf 9445804923614265196600) (lf 2617368583) (lf 2617368583)) (lf 7010591510958326464662) (lf 7584161833) (lf 139649520484396)) (node (lf 14295408773) (lf 105015642808479) (lf 16443654356) (lf 139652204838996)) (node (lf 125355869667493) (lf 131405532717199) (lf 3490073) (lf 107756703318028)) (node (lf 24741897609229) (lf 1008925627771322520) (lf 86871619387416) (lf 828753594659766310))) (node (node (lf 110511187370119) (lf 106115288604825) (lf 15906726059) (lf 139650191573046)) (node (lf 1253401) (lf 106115624304824) (lf 13872483031964266987576) (lf 6789149491433807593480)) (node (lf 31338833174565) (lf 62128917192777) (lf 3547567) (lf 1099008059235991564)) (node (lf 130304812884139) (lf 2056395) (lf 109961363914776) (lf 1153014971685535786))) (node (node (lf 909820593553129611) (lf 12685107373) (lf 62129856700463) (lf 139651802185806)) (node (lf 1302683) (lf 13490512007) (lf 141304358953151) (lf 78068546912268)) (node (lf 57728186064937) (lf 9003002018649834406084) (lf 3490135) (lf 765693303735009300)) (node (lf 61026049777679) (lf 1827023) (lf 1294366) (lf 1098979471933243440)))) (node (node (node (node (lf 1204359) (lf 9445795913116475555890) (lf 1204359) (lf 1204359)) (lf 102816619585683) (lf 15906676933) (lf 9371765736944066543656)) (node (lf 13959807112) (lf 106115691405471) (lf 132507192074449) (lf 123158187999296)) (node (lf 105014031999119) (lf 15772246155) (lf 141303419248833) (lf 1062940778772611084)) (node (lf 129205167038635) (lf 6510288969) (lf 3539321) (lf 1071946878650023972))) (node (node (node (lf 13355786375) (lf 9002893917958615629886) (lf 13355786375) (lf 13355786375)) (lf 9076653869361651826838) (lf 132506789388457) (lf 123156980039726)) (node (lf 3691192343) (lf 9371810785588751548590) (lf 1040503) (lf 1004392885984198664)) (node (lf 30239724216359) (lf 8781650092566125265038) (lf 3490079) (lf 134148203610124)) (node (lf 59926403964941) (lf 1007691) (lf 95667712540696) (lf 1153012772662280230))) (node (node (lf 92919001325701) (lf 101717040758936) (lf 16846250155) (lf 1523770)) (node (lf 84628054252196339615170568) (lf 1613893) (lf 17114816747) (lf 8781415865796572561416)) (node (lf 26940786663433) (lf 15101206729) (lf 3375437) (lf 8707601871202370748430)) (node (lf 129754989961380) (lf 1810525) (lf 116558433779736) (lf 8707709972986590625834))) (node (node (lf 9961448981879698046982) (lf 35738356244535) (lf 140203773255855) (lf 131956428636256)) (node (lf 10671579283) (lf 99135754527527676485877768) (lf 9445881521099733975230) (lf 765693303332175884)) (node (lf 128104447402149) (lf 729159) (lf 3408225) (lf 9445795896623801139220)) (node (lf 105015105904783) (lf 106390194929471084095537232) (lf 113260301500446) (lf 1098981670956531760)))) (node (node (node (node (lf 10000343173) (lf 8560172056890246201400) (lf 10000343173) (lf 10000343173)) (lf 133053390676114) (lf 15369543845) (lf 116559507521576)) (node (lf 12013707411) (lf 140200686117047) (lf 141303419314385) (lf 116561655005256)) (node (lf 999903581552427150) (lf 44535523106831) (lf 141303352131776) (lf 855777391849848844)) (node (lf 1053944578930204810) (lf 5973286937) (lf 3359103) (lf 8560136017098110894116))) (node (node (node (lf 11208417415) (lf 9003074061943710777406) (lf 11208417415) (lf 11208417415)) (lf 3825655849) (lf 1080992019110461608) (lf 109962840309806)) (node (lf 10268893319) (lf 4362575929) (lf 17114783927) (lf 1044957720103157796)) (node (lf 100617059360903) (lf 6510223439) (lf 3178801) (lf 1062950674377408524)) (node (lf 33538393350157) (lf 1810643) (lf 113259898847256) (lf 9003074048749571244070))) (node (node (lf 110512261243017) (lf 105016045559979) (lf 7584194605) (lf 139650862661696)) (node (lf 119307280490633) (lf 125358554284229) (lf 1144052310303654074) (lf 1062924286098276360)) (node (lf 57727112241161) (lf 696403) (lf 3440975) (lf 855761998687109134)) (node (lf 61026184060971) (lf 15101305045) (lf 92369580261406) (lf 9003074050948594499626))) (node (node (lf 10671480967) (lf 34638576148527) (lf 62129856946281) (lf 139654083887216)) (node (lf 12550627467) (lf 114912455598217) (lf 2105473) (lf 765702099425329164)) (node (lf 128104447385737) (lf 1777863) (lf 3514795) (lf 8707610890496253411364)) (node (lf 131403384938639) (lf 1892581) (lf 94569274638376) (lf 1153025966801928240)))) (node (node (node (node (lf 13221666949) (lf 8707800052675719594040) (lf 13221666949) (lf 13221666949)) (lf 34638307680295) (lf 16577781927) (lf 8855337969871575646252)) (node (lf 10268876947) (lf 105015911309471) (lf 16846332147) (lf 116562057658446)) (node (lf 6510092313) (lf 100949364644900102929465358) (lf 3195149) (lf 1153014971685486604)) (node (lf 33538393350187) (lf 14564368537) (lf 3473791) (lf 8707908128071660404772))) (node (node (node (lf 9740061028098481635332) (lf 9445795923012080205892) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11511056563710617518104) (lf 7449960491) (lf 105565330604086)) (node (lf 10671546503) (lf 106115691421881) (lf 8658002025) (lf 6125057697579801018376)) (node (lf 1035927981128999046) (lf 62128917192783) (lf 3506487) (lf 1153025966801928204)) (node (lf 59927477723173) (lf 1827019) (lf 1245208) (lf 855777391849898026))) (node (node (lf 11476787339) (lf 9224227824150619963546) (lf 131957302001836) (lf 1638472)) (node (lf 972878684850667668) (lf 1630279) (lf 115457138711704186097745982) (lf 8781505937789120135176)) (node (lf 31338833158153) (lf 1744981) (lf 3391829) (lf 8560117990604973473806)) (node (lf 34637770743847) (lf 778319) (lf 113260301500446) (lf 882806686598234160))) (node (node (lf 13892837519) (lf 69823216705583) (lf 62129722695729) (lf 109963645616186)) (node (lf 14765211796) (lf 7969930299079227113608) (lf 70927023611969) (lf 855774093314916364)) (node (lf 1044936279962468488) (lf 1826967) (lf 3482023) (lf 7010528450110397169700)) (node (lf 1071961176664227982) (lf 1990887) (lf 9371729708147047514152) (lf 1099005860212703280))))) (node (node (node (node (node (lf 1138821) (lf 1153052355081388080) (lf 1138821) (lf 1138821)) (lf 62125695672361) (lf 15638241477) (lf 139649252048936)) (node (lf 14026924169) (lf 69823216607263) (lf 111225898279994892218925104) (lf 113262583201856)) (node (lf 1302559) (lf 1663051) (lf 141304358904033) (lf 91262686642188)) (node (lf 102816082665643) (lf 6510288981) (lf 3449251) (lf 855774093315014692))) (node (node (node (lf 9597689991) (lf 8707908141265799938108) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925158) (lf 7047028777) (lf 100067235512366)) (node (lf 954846693886673028) (lf 140200551833775) (lf 134706416615636) (lf 131956428636256)) (node (lf 1026915284316102788) (lf 8781650092566125297862) (lf 3359007) (lf 127550328537100)) (node (lf 59926403964965) (lf 761931) (lf 92369177608216) (lf 855775192826642470))) (node (node (lf 10268778629) (lf 864792845495894168) (lf 16846282987) (lf 113262180548666)) (node (lf 1677893641) (lf 140750441922748) (lf 13872528069060052320312) (lf 8560036922513145774088)) (node (lf 22542605918217) (lf 14027448521) (lf 3408201) (lf 1153051255569743884)) (node (lf 103365704237220) (lf 1663131) (lf 9371846792941266337816) (lf 8560118005998136262698))) (node (node (lf 1206988890263601156) (lf 12953559213) (lf 69826438094895) (lf 123159530176596)) (node (lf 1269907) (lf 1035941177416278150) (lf 141304358887615) (lf 828740400519954444)) (node (lf 57727649128457) (lf 8117540287063797563540) (lf 3391835) (lf 8707691946493453205524)) (node (lf 91277957943850287122169894) (lf 2089183) (lf 139648580960286) (lf 1153022668266995760)))) (node (node (node (node (lf 1204363) (lf 8707709980683172020280) (lf 1204363) (lf 1204363)) (lf 102266796662930) (lf 15906676901) (lf 9371783751342576058408)) (node (lf 1704072) (lf 140200686117051) (lf 141303419347177) (lf 131954281152576)) (node (lf 999886538786652302) (lf 128656686538890) (lf 141304291786976) (lf 93461709930508)) (node (lf 837765199746654346) (lf 794713) (lf 3187075) (lf 1153011673150652452))) (node (node (node (lf 10134610055) (lf 9445615775728450175038) (lf 10134610055) (lf 10134610055)) (lf 9076653868811560468630) (lf 128108474212521) (lf 1425454)) (node (lf 3691241495) (lf 9371810785588483047582) (lf 974903) (lf 122604673695752)) (node (lf 10847144907794660253702) (lf 8781650092016033906830) (lf 3162407) (lf 140746078683148)) (node (lf 33538393350181) (lf 614427) (lf 100065759117336) (lf 8560118003799113007142))) (node (node (lf 11342651529) (lf 1531963) (lf 15772246187) (lf 139650460008506)) (node (lf 84122774184073) (lf 5704851525) (lf 17114816699) (lf 828737101985349640)) (node (lf 57727649128487) (lf 16174948553) (lf 3391821) (lf 6789149494732342476814)) (node (lf 26941189349415) (lf 6510321749) (lf 131951596797976) (lf 9445588743135569625130))) (node (node (lf 10671480971) (lf 69823350956091) (lf 9372026984762366017742) (lf 1835104)) (node (lf 10671579275) (lf 99135754527527676485861384) (lf 9445881521099197104318) (lf 81367081844748)) (node (lf 101716168335497) (lf 974919) (lf 3440993) (lf 747687701318516772)) (node (lf 131404458746027) (lf 1013431976714764496) (lf 116558836432926) (lf 1153024867290284080)))) (node (node (node (node (lf 11074084997) (lf 8707746009480191049784) (lf 11074084997) (lf 11074084997)) (lf 1499191) (lf 7047274535) (lf 102266124582956)) (node (lf 12013723795) (lf 106115691307167) (lf 1153054011731837160) (lf 123158724870216)) (node (lf 4362330137) (lf 61028197556239) (lf 3482023) (lf 882798990016725004)) (node (lf 1053944579064422538) (lf 729113) (lf 3383707) (lf 8707709969688055742500))) (node (node (node (lf 13356032135) (lf 8707800059272789360708) (lf 13356032135) (lf 13356032135)) (lf 3825655833) (lf 1049465172316979368) (lf 116559910174766)) (node (lf 12282175639) (lf 4362575921) (lf 1144050111280365750) (lf 127558314950704)) (node (lf 819750800968704134) (lf 7583965263) (lf 3211569) (lf 1044938474622779404)) (node (lf 59927477755949) (lf 1810635) (lf 116558433779736) (lf 9445795906519405789222))) (node (node (lf 7379454317793297612932) (lf 138001528627387) (lf 131957302051044) (lf 116561655005256)) (node (lf 119309428007061) (lf 116561655931012) (lf 2089087) (lf 1071931485487235080)) (node (lf 31339370061861) (lf 1745107) (lf 3457359) (lf 1062927584633159694)) (node (lf 26941189316623) (lf 1843421) (lf 95668115193886) (lf 9445795908718429044778))) (node (node (lf 11745222791) (lf 34638576148511) (lf 62129856913457) (lf 2080894)) (node (lf 12684845205) (lf 128107668971721) (lf 8658083953) (lf 90163174998028)) (node (lf 828755251310133384) (lf 2023641) (lf 3285391) (lf 765702099828031524)) (node (lf 855780147877691534) (lf 1925349) (lf 6715398561528040243240) (lf 1062957271447273520)))) (node (node (node (node (lf 13221798021) (lf 8707908139066776682552) (lf 13221798021) (lf 13221798021)) (lf 93696104730989123407757334) (lf 15503777959) (lf 109962706092076)) (node (lf 14295408787) (lf 140200551866551) (lf 16443662515) (lf 131955220676686)) (node (lf 95119098552453) (lf 100949364644900102929432590) (lf 3162383) (lf 101158828245004)) (node (lf 26941055131661) (lf 15101272265) (lf 3506559) (lf 9445795905419894161444))) (node (node (node (lf 10268778631) (lf 9445795942803289505896) (lf 10268778631) (lf 10268778631)) (lf 106115288719529) (lf 16040960235) (lf 116560447045686)) (node (lf 12282224791) (lf 141300197744829) (lf 8658001977) (lf 738665108900970504)) (node (lf 1035927981531652230) (lf 6510223433) (lf 3277113) (lf 1062957271447273484)) (node (lf 59926403915789) (lf 1826971) (lf 139648178307096) (lf 882798990016774186))) (node (node (lf 13624270987) (lf 1548349) (lf 1957999) (lf 139651399532616)) (node (lf 972878684850667656) (lf 5302198343) (lf 115457138711701987074490430) (lf 9002866866674037407752)) (node (lf 57728185999397) (lf 64327135043605) (lf 3473749) (lf 8707691943194918322190)) (node (lf 25841409253391) (lf 1040479) (lf 116558836432926) (lf 936849882931986480))) (node (node (lf 13892968591) (lf 69823216705567) (lf 62129722499121) (lf 113262180548666)) (node (lf 120958896783508) (lf 8560226109437932765320) (lf 8657969249) (lf 1044925280483049484)) (node (lf 1044936279962452104) (lf 1630359) (lf 3506545) (lf 8707628904894762926116)) (node (lf 26941189365801) (lf 1990891) (lf 109962437656616) (lf 1153049056546455600))))) (node (node (node (node (node (lf 1204357) (lf 8707691962986127622194) (lf 1204357) (lf 1204357)) (lf 11216124826914795126824) (lf 15638241445) (lf 6863008542915004121128)) (node (lf 1163400) (lf 106115691405495) (lf 141303419363565) (lf 116561118134336)) (node (lf 4228112399) (lf 647243) (lf 141304358904001) (lf 828753594659684364)) (node (lf 96218878664843) (lf 5973385289) (lf 3473785) (lf 1044925280483147812))) (node (node (node (lf 10134560903) (lf 8781713131959281877052) (lf 10134560903) (lf 10134560903)) (lf 9076653869361651925142) (lf 132506789404873) (lf 109962840309806)) (node (lf 1237015) (lf 140200551833759) (lf 16443539668) (lf 139653010145376)) (node (lf 125355601207428) (lf 8191291231262545068174) (lf 3440927) (lf 129749620228108)) (node (lf 33538124898317) (lf 1007709) (lf 7822176175558769311768) (lf 1044926379994775590))) (node (node (lf 11342520453) (lf 105565532897448) (lf 16040943819) (lf 116560715481146)) (node (lf 3825410069) (lf 140750441922744) (lf 8523833403) (lf 765686706665242632)) (node (lf 57727112241189) (lf 15101206735) (lf 3424585) (lf 1153052355081388044)) (node (lf 129753983303844) (lf 2056347) (lf 113259898847256) (lf 8707691958588081111082))) (node (node (lf 1171471) (lf 105565801365676) (lf 140203907735727) (lf 1736788)) (node (lf 1269899) (lf 57729259986953) (lf 140204578824383) (lf 846754799297871884)) (node (lf 57728185999369) (lf 9003002018649834406036) (lf 3440987) (lf 8707718968091217477652)) (node (lf 91277957943849737030778894) (lf 1826975) (lf 109961766567966) (lf 1044938474622779440)))) (node (node (node (node (lf 80273610948740) (lf 9445579743632896262200) (lf 80273610948740) (lf 80273610948740)) (lf 133053390700723) (lf 16443547845) (lf 7822320299542938452008)) (node (lf 10134659219) (lf 106115691372719) (lf 132507057856721) (lf 139650862661696)) (node (lf 999903581552459926) (lf 7315431437) (lf 141304291786944) (lf 828755793682972684)) (node (lf 1053944579064430763) (lf 6510288921) (lf 3219847) (lf 8560118002699601379364))) (node (node (node (lf 11208351879) (lf 8707908142365311565886) (lf 11208351879) (lf 11208351879)) (lf 1515577) (lf 132506789159081) (lf 6863008546213539004462)) (node (lf 10268893331) (lf 9371806279240076607646) (lf 8523800631) (lf 1044957718224109576)) (node (lf 100617059377319) (lf 1712209) (lf 3195179) (lf 846777889042399244)) (node (lf 26941055082509) (lf 104576584825608356753915930) (lf 102264782405656) (lf 8707709970787567370278))) (node (node (lf 13490135177) (lf 34638576115755) (lf 9224444023324234301610) (lf 109964048269376)) (node (lf 101715094462613) (lf 117111478853765) (lf 16846315707) (lf 855758700152225800)) (node (lf 31338833174537) (lf 16175079633) (lf 3457357) (lf 6789167509130851991566)) (node (lf 34637904994347) (lf 794717) (lf 139648178307096) (lf 8707746001783609655338))) (node (node (lf 11745222795) (lf 35738356211759) (lf 9372022478413690945710) (lf 139653010145376)) (node (lf 12550660251) (lf 114912455614601) (lf 9445881518900173848766) (lf 1062930883167813644)) (node (lf 128104447402121) (lf 581655) (lf 3473761) (lf 6789149506826970382372)) (node (lf 131403384971407) (lf 1153045214564942040) (lf 131951999451166) (lf 1062953972912341040)))) (node (node (node (node (lf 13221568645) (lf 9445615772429915291704) (lf 13221568645) (lf 13221568645)) (lf 31339772796967) (lf 15638257831) (lf 1409068)) (node (lf 7748434236364146507923) (lf 140200686117039) (lf 1153054011731804368) (lf 131954818023496)) (node (lf 6509813785) (lf 100949364644900102929465414) (lf 3514795) (lf 1062942977795899404)) (node (lf 1417261) (lf 15101272277) (lf 3408255) (lf 9445579732637779984420))) (node (node (node (lf 1122313) (lf 8707908145663846449220) (lf 1122313) (lf 1122313)) (lf 4362543129) (lf 1080992019110232232) (lf 123156980039726)) (node (lf 10671546515) (lf 4362543153) (lf 8658018421) (lf 1044936275599712312)) (node (lf 1035927981531660455) (lf 53331750412361) (lf 3359031) (lf 1062952873400696844)) (node (lf 59926672416781) (lf 2056413) (lf 123155503644696) (lf 828755793683021866))) (node (node (lf 1138699) (lf 103916399648939) (lf 131957302050988) (lf 123158724870216)) (node (lf 828746454143238280) (lf 125357748953220) (lf 115457138711704186634747998) (lf 8560117987306438590472)) (node (lf 26940786647049) (lf 1990867) (lf 3490127) (lf 1152999578522746894)) (node (lf 61026184060967) (lf 1810645) (lf 102265185058846) (lf 9445804915917683802154))) (node (node (lf 13892706439) (lf 69823216705591) (lf 70926084186217) (lf 109963377180726)) (node (lf 14832607381) (lf 119311039013001) (lf 8658083937) (lf 828752495148040204)) (node (lf 1044936279962468516) (lf 1777815) (lf 3375473) (lf 6789167521225479897124)) (node (lf 1071952929991475342) (lf 1990885) (lf 6862972514117985091624) (lf 1153029265336860720)))) (node (node (node (node (lf 882795696851320965) (lf 9445777902016500924472) (lf 882795696851320965) (lf 882795696851320965)) (lf 101717107859607) (lf 1908841) (lf 113261241024556)) (node (lf 10268876933) (lf 105015911243935) (lf 16577880243) (lf 139651802185806)) (node (lf 125905424130181) (lf 114912858267791) (lf 3408153) (lf 103358119936012)) (node (lf 59926672416811) (lf 15101272217) (lf 86871619387416) (lf 6789167522324991524902))) (node (node (node (lf 11342520455) (lf 9445804952201567518828) (lf 11342520455) (lf 11342520455)) (lf 106115288719513) (lf 16846266603) (lf 131953610063926)) (node (lf 12282159239) (lf 141300197744825) (lf 7852597305) (lf 8560027915313891016712)) (node (lf 1384489) (lf 7583965257) (lf 3391803) (lf 1062977062656868364)) (node (lf 59927477723149) (lf 1728715) (lf 7822239225953552613400) (lf 1062942977795948586))) (node (node (lf 11476885643) (lf 106115557187757) (lf 69826572574799) (lf 116562057658446)) (node (lf 972878684850651272) (lf 13893181639) (lf 115457101795695841518534718) (lf 9445588724443871952904)) (node (lf 57727112224777) (lf 102762974726248130400632900) (lf 3359063) (lf 8707709957593427836942)) (node (lf 61027123585067) (lf 778271) (lf 123155906297886) (lf 1044936275599491120))) (node (node (lf 96217938911371) (lf 34638307647519) (lf 70926084153393) (lf 116560715481146)) (node (lf 14765490330) (lf 8560262138234951729288) (lf 8657969217) (lf 1062939679260966924)) (node (lf 1400875) (lf 2023575) (lf 3375481) (lf 9445498667844487168036)) (node (lf 62125695688749) (lf 133056612319460) (lf 123156577386536) (lf 1071986461069115440))))))
set_option maxRecDepth 524288 in
private def p14138 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x135a484c2e50701240e1ea885085d715942a38371098a0bac053822f1205241e2b185889097100c43d884a8937126c2504905899a13c2481c03701b9240605a80dc91ff010405980d891fb0dd41bf80d891f70b742c148e1879a0e1419e82cd11c101de03b800e909b00bc42648f9884a230247bc07b011523d602680d691e702c4446885b111110be217834d05fa05f400d841388260b62478c0b108f923be1bf80dc91db0b2c1b0486b816221aa153c2a7021d23ae2aa859b09b9221e16683d1110e0d82457c317115e135a474c56702f9239e2b6854705d923961ea80fe91230dfc08745298aaa14a2016c02d1121156e18b83ab09ad11162ad835e86471114191830c917f08d445f48e385ba0c622aec3d510b9153e16683610622153c2ae48e186c221542b583ea918f0f4416688c706c115f62ab857c917322e418c48df87aa22ca46ec0b7001d03be08680ef0555236e1bb847c894f0dc42cc84de881f103c16b44a3894e0fdc25148d987aa0fb246bc0e311ab0f5c07d4097816e025a454c4fd1151227626384d88b2312cc275458d88420bb22c2c4490325111e00e84468b070c1c18b457b80360b5a2bac45f062d15ce20282d28acf004c00b836488c302fc0158380872713d4230436f87260dba1f1c3e3113912060a5848086330f6c18c435f86a60d7a1f5c3d907d513661ee84d882130f7c08444db87ba136a26bc3dd09ad137e1ee84de863b0f6c18e431787b60c5a18dc3db0635158e2b985628a9f15ec2a743718b0a0dc22b2c5850b0515862c885608a9b16442a6453d8aea14f228ec58d0a390ebe2b383ae8ac315941d743718ac20dc22b1c56306e1228e1ec88a291a7038c058810e89bb0f7426e48c58742231220ec3550839216e1f3885a88fb0f9c23e409786b2025a1f8c3e107e10fb61f083ec86d30d541b4436586aa0d92193c3e3064d0ca61f18328864b0f8c192432b87c60caa196c3e3065913c61f284f089d30f9427444ed87ca13b2089c3e7022504361f3810c821f0f9c08744eb87ca13aa277c3e509dd23460078889015e0362456c3d51159233e1ea83ef87c20e741f7484787ce211a466c00b01490a7e03c80ef053e04461f3811091970f9405e82a7108d23261eb80a301f522361f3888c918f156c174407380da01cc00745478b0a151a462c0b1009e03622cac4c50afe164e2ca83dd0b261362461c4c707ba09dc25784d8915b0f8445648c1846622fe25684c490ff0f9c153887e86c30d4c1b0485187c20fba30dc423084a186a41cc2cd107115de16682e88aa316542a8446187ba12ac230848309ba222c2bb45798af615e20b3c7a702ce214210ec12b043914c62bd8530844b1084175422384460dfc11248bd814202d41cd80da91770edc1dc825885370f9c14d48b980ce021a45bc04f10ad22d61f0850b115922ce42c80fa9163011401e800e90d70f9c071810d10b601b4042888901b11b1e1aa86c68a7f164429f45378b2a14da2afc86b0a6d15262ca855f06e1150e1aa85488a83150c2a048af8b3615562bd8554915b0d3c1f8484987ce0a8442448ab872222a621084c4914f0a1c452c26105850a46071829091470e2c1a183ea86af0d5c1e448a1802600f444fc85901fd01fe03f800e913b0d24195489b87ce0a2c424487386aa21ca290c5850a4122661f2829909d60f1c087489787ca0a644234895899613241ff489387ca133415084f086cf0d541b3436386aa0d8a2b8c5730ae12246171838085230f9c14880bd021d223e07180fe90b702ec42d488d81da01b4086488b8b2a164a444c09f0136003a443c2ed0ab7156c2c8854485370a6c05e88488a3f156c2c8851e910b02c406d452b8ae614aa441c5710ae61622440c0b50966089a22bc3e108ad10761cc83d706c9106e20e841b070121fe25984ea806b107401a487d880210ca43dc3fb094121e61fe84a090eb105c43a487780be0f2243ac02f027921ce1e9836690e30294437c3d701fd21b61fb83fd08b1163e20484a080cb0b8c007405980b20192079c399070100d601a813a81e303cc078800e8a37163c28d486b8b2a15fa434c1e9005e06441fc813c841314b41044867880e049a432c40d024d218e01a838090c300bc09c46db826a04dc00483f903291b562088122888300742098126887f10fc22083c88a5b14b42c685328a5f163c29746cf800a04a2365c01d08260b5a364c40702451b1e1cc854987ae0d9a24ec49d0425149622680610325116e106820f000e0fdc094445787a60e5c1f641df88ae0fd422d41d98b2a14920e7c1d9039e1b3c0ef86d4839f074c0e786da83b31b1c36581d90d91148e03083c88a2f016c22181948a2b10f4237436f8b0e162428a85170a92148c175836f0195217e2bd854890bb0f841ce834b07d9216e039847c8873124c21bc43907e610da268c3e106aa0e5c1c04481829a050435f447d81c6043223cc479090211f440e44798fbe11e43f044cf89a2133c1ff430381da003a17ec30306e60bf2223c4130251111622384450791216607280e7001d215e1d080dc90ab16442ad485381da018a2abc5170aad214636086cd02a21b42427c52b0ae6167206fc18d032203a4225844d0791035e06f837701ad21360f9813c9097100c218484981de043a423c0e3021d21161fa8843803204a2420c0930421) (ReplayFast.packedGroup 6 0x224226dc46509b50c6616e833706310c6e231833b063520661cf80da8fbb042c1634783887a11521b5c027019a22a218bc59b0b3a15542b8831706d60faa2bac45f0aea12bc47546c18142235235ec71f0f0606f43f446bb90361f7423d88188c0302841b245fd8c0210842fe46258c4a05640a681650d751896312815f028e1b02312c6250d7922e63c681b90e591ec6139812b0f61186e30d85f29153004c02a47f38156092a3e6c03f04951e763c68703036e1e7239dc7cd0fe6067439d449f893e131244ec449031d18960a9876c8b53189411a85a891171034091484d88322132437c3d3072e214201fc03f0bc6038c05588c90156216c03982bb05f9198e255889c8cbb0f3c499457f879e0cf41f5455b803200741b2454d87ae0d8a01fc03f11d902ee2298616807f02ac1cb83d310a2142c338822f047a02ac1cb83d310a21424320890f017603e4256839707a621442798457065e028c42e834705fa197433188ab060e0b742bf8551007e22e205dc22f047a02ac3208457068e02ea20fc0e901fd02ee1cb83d310a213cc22b832f01760d2c32d40bb895e22ac2bf85511116198422f82dd0ab501fe05b88d7108e038c08880a3017601fa1dbc3b70772096a1ecc41b0279040e1eb80a302050e3e1eb888e80e702dc039430388c6237217ec85910dd01ce03982e7816e044c08880bb060501d60378075001d039607380e50597011c01f800e81570b9c055866c81f303e41dc8102815724b417e80ab09e613dc33a81170bc6038c48640ab925a0e3c1ec823d045e23dc3338353079a190425680ab022e24d42f185690ad615b42a8888b0a9215342b2892f05b622fc4548377083e196c1a0893100a20d1417f8661010e0b2c1838067062211cc18d4935925a0e3c499c34107d523de47b866692370d2449948f791ee15b42b2856911160d4c496838f07b208f432084ad015622fc2a4891b126a0ddc4978882926b045c49a85e2923719c448d82dd0692198249ac2db083e24c432d82dd0cc224ce03d808892630144180492f9136225c32588c30ce923de1e6892d071e0fac19781170bc60ccc19e86610cb6014447b492d848616ea495c4c70b2524a61bb837d05fd249e13a864c924313dc2e740b781d602dc087490d89da03ea483c34d0119025e075809681fb038c07e48dd860e0c6a44cc0bb11b915d619f830705ba15d2448c079022120b61a383f08b830e241c885c08dbb142436e482b852a01e408946dd89da21441ba8377113115ce48384c489db0ee41db829911220fbe14c84ea85cf0bf41ea8929045e0bf441689270cce24ac25183d107aa0fbc428837512420aec07d83c709d6196c16682e70bc609d436e890d057613b42b988308dbb1084261c8ad0ce10b9e1c48353095a0d7c2ac88550b02130c2f183df015a09d42a4882b05ce0b5400b86dc92570f5420e864a92530b04081431d863a0422416c3d501c603f4160882c924f08f4320492187aa040a20ec0e904c203f217ec2fd083a178c476c2430cda1de608b85ba85fb0bf428483d510a20e0c1f783f10132199c32d88b50ef210843384779865e0d1c49086608a430d1c041441d84860bf420e800d0532038c088889706fe02dc05280190a4213c411e864b0c821de430b44f1831a064c0f784cb899613c23bcc29900f218b413981810ef61eec0d787128a4309940e281cb01fe145c1db81ef09e10bf617e852107aa2432290c2fd047a10741218099045e199c325867907120d4c33a86410b760f7446180ab0b2e166442a85650a420dc426280cb05b6107c01b82e70cb60e7417f83d111d919e625684ab0cf10bf620e864b047a090c04c8915045e1724333866d06a60f641e68641095a16ec0558675098e09dc46185930b2e166419788550aca14841b88361098a032c17382cb083e00dc17e865a83431de449381a10f7206e43864927833206bc0d68710834306840d1871e8ef31de43c186f5034e1dd23bcc9270de606cc3bc4927833a066c37c408f811e0302466c0031199249600c8923882204a2006c005001a02922e4c38d0b91248616e88c68a9f006c16c408b80fa022a23bc3d1060e231c23b854e894f0b7425345c987120e542e444a5882212922c9c59307d519ae335867389fa13dc339466b8cd613d4337491f859a0d8220ec24301d2098407f83d5123e1074162491f8516247633689178b76220e08b85e2883b090c074826101fe0f5420e8917013208f415f850d1176210404983fb014a000c0098019110619b4470808d12370d3432d48838d4216d4043808d022e124c2ee817900f204f224fc88307d51076121826101d208f414684cd083a096c4208093093e0fdc1fe80a509d613c400280130032141c22a81cb032207bc0434917922e13cc13082c4923300140c84917851a24441ea89158cda244e27b8674922303a413080fe921f0b04428490d8cea13dc27a866d121722d4338482d90a20aec1bb810e89db0b0415d84ed06ba20b2297c52f0a691da61e383b701f513b616082bb0ed1014e0298241016a215a20ec0e904b10b3e16780a30839119e23384ec8b27164c2b44869882e04f22a9c3870a9d14a602d8868863b14a418e44d7825e05da12cc4cd04b10ea61cf890285af102c16b42eb88420e4425583dd060e0b7422f83170aa61554175859b0752)) (q (ReplayFast.packedGroup 6 0x253440e8731061e204a0b7c671086e021411680bb105e041c3b04053816a037401b8053025e05bc33880bb0c4e0e544178279050a19321cac4210cb50dbe11582230962084a178c04f120d0b3e167804307ae22ca176c2c1118d0816311866d040a16ea11cc42112e1007617982f102fa007420942059216157423883d505da10dc102848104720b24162822f04d20dbc1ca861108461ff4100863305120a5c33d84450d310e56210883886df11c421b861306de108c14b87fd040218d211cc55d05da0f542848239045e0dbc32d822f08d612ac33a436f872a184c34986a3084600e419f84ab12e213141b7867f0132107211cc55d040a120423882ed086e0b0c23c826909ba184434c8423047211143ef867b04020a2431944dd88420b34063881289030b5400d80f888f308142ae84810d250816238855d05da10dc1ea826104ca1ae44b2847907e22144356832f06ea137415d82050c3a0b5400d876909d6187a102c6130c42108c10287fc89bb207c3f2847b104111e6176896508e21ae413282610aba10dc28482c112ee11e435d82d5068e006c00b861908a61372176c55d08e202ac4ba82ed059224c435c86670c3b196c16680bb10750bb62ae80ab12ea11c41ea850912ee0b0c13482ed0d261a64222867b114e1ef4144867703be1874319823512d11116255835301520e541ef80e1098e13642cb85990b3a11141b8852b060a0c1c16d81090d22019c1a3832685db157405589750a1225dc24082cd07a20cfc33a84ab05da031e06380c9110d120619f8421058609a41ea86a30d3619fc3de82890c42120431a469b867e0b0c13480a901c2131c2c384d90d3616741a3852b0212019c044497788e2098413286b9057a196c33382cd0cea192c05d827d105125d616a82d30d96005c202817c89d3122427443af86e20eba4b9c2350c81242e1ea890a92e312ac263827d0b2925be00c812692db07ac28b496b8032103235ac18108a61ad24b4c45303fe1f82269c3f507ee134a049c0930425259e0d787368c470f5c33689110c45259611c860292c71b2c4974961893212841f984b492bf04d409b8033083525761cb8873081e1122311c86f0a12142c3388457065e15741a3861f8c96198433a85870cb5186631186190c3a161c30f495b80c2065235cc26503bd182635c84dc8b4f169c11c82350c11183e211860e851b0b24161828d0a1908b623884230bf904ce099822c92b300fc16446438b7a08d4321495785260b1a4aac44308a9254e200843112a30fe422a494f85260b122dfc50b0591169e2d382330b7d21e61fa88788db30f54132841e8b1f1b642c746b9818e032435c494d8f3605543fc40b9844608ac05c82128ecb08143fc46d987ee0ff422a44dd8eca031436c433387aa22d218bc3070666119418b84dc9297110c0c7436f884a0dba217c051085d10362068128929302ac0bd49418a0e0b2203bc261128101c6038807684b7062412d49418a0e2502208c411024d1b1e1eb83698d8e0da24a3c3d707910ca6234807d0651251614985070589250e02d81fa92830a34162493f84ca03e249ec265039524ee13d85928cc709f4331493980f611f246ac3d70f791e0e20884a089971e0c2658454918f028407c4895813203e21b4c6cb06d1217e2558831898e0cf42c9480f8736217a31fc5b9046a18fa06dc22f01ba036c33380370132221a3e7c0a10dbe159c06c47bd81d2098c07f46278c52221c31340a3813a028c0074587860e0b742c3442b885210ac44a479981ce03fa376c7c7097e1f4a36fc6010736103c42f42b78e560d7437642b5856a06dc0ce87ce856b1fd40d587bc81170d24045415f8dbe20c40af879885670ad415982b70fd90ad63f282b5101d0c0618082fb080a0b62222c35307a21582174c44505d1221e19f8421110d090605a804d04820372021c0b30086036245fc0a101f522be022803d11bd217e050854288d70cfc23545878956131c22f88ae88d70f4416682ed872a22ac21085810b0e215442f8361018a0bb2195c07d08d60caa151c0bd0546211a1b9c34707da0dcc1bb8327078a0432451c3d1123d14b60a6852c8d7711e435d44f180b613c2191c3b50645221e1c3888691370e1c463482d82ba235240cc395117d09b627c826c8d5b0f5441640cd879a1ab2013c027019917061ca85c0854f02f415345798162226a224c397089109b6263826d09b115be11f80b51031136625584d8890b228c1a1856f0af21212079c35501e50c8e02e8322926f0c1c18c489181c6224249ac0e3103524ce13281c892630994164425984c203a414682588c030f5c300492f872e0f4c1b14625852e0b1a240c1ff07250516312814509021dc40ab86c48c030e6c300492d8e3a1ccc0cf870e828b18943688787028a1e9a487c28905891ad60ff87be8d5b0e141f5444987a60d920f7c05b089207ba355c6ab0d591ace20b81368d5f101c0b9801502491aae35586af02ae1aca355c1590d551ac614782c28d5b1ac4356815f0d691aae0b286aa921b106409b48f7805e04d2476c029027123ae01481348d4f140435348dd8832218246bc423040208cc3ef48d582b2057c36640cd819a023a297c05b03d2064221dc2f30d95060e21d81d3040e14bc0c1452d804614b20f7c1ef032114b620a81d5040e14b4096481b852a) (q (ReplayFast.packedGroup 6 0x29e170804f059e02ac06b842f10ae02cc05780a70c4202341a281d883e305d40f881e9058e132c0e341d9871a0234197808700ce035c1f486ab0e620c0c132809f10b203fc1618075079609a41f5856903b2154408483ad01c218c4340831b0cf90c0e1c6806704ca027c42c80ff00ea0f2c1f585690aa20c0a170c04f07420b840598761810e24fc132809f09062342355c4fd0ce10b8602783a101b2027c17045d5809e0cac2bc819485c30b3c02783a105c2109c1b382ff05c6099446880870907016c2d84427809e0e8406c893d1266026c04385d500b60192170c2e1080e100449e42e1809e0e8406c82cf0a9e049c24182e105fe109c100893c8997132c2864483809e0e8406c82cf0a9e099404d82f1010e16c4219805b09050b5e02783a106fa24a416b8432893f0e3424f413792be04dc20b86aa8bab1104093840705fd0c0e2ea85e10606176a398c25f05191be60be8177005204f235ec00905f91aee1c4838d0cc91ade00a88668bfb17f4469465980b606322fec299122617f2326c8f5009a210c0ba45fd85321934337422d845a17f421286588d37038405682750211189e31381cb12da0712313c01910ca049c0e483f500b607ac0ca45958c4e1652274c18f1286064a06ec0d701ba027c1bc837b016613a233dc09f01f119de284886e8cbf08fc45e40fd91a603f415d88848c9b13dc336461183821842096c02303aa04b231ec02902d2015231dc7810f1e05343b7463581c60442313c6270c6a06b44b346358c4e1c9c0dc86bc8c4f06ec0de81b10e3d165631385950dea06fc35e4595836a1652313c7890dfe06cc3ca462388362422225c44b031d188605888568c3f12b4119821c86e71f34124407b80f60dcc1da83b9064e0df40864435880210d230ec23f116d1866201805308691846129818c8c1f001c00282570382064c1fe82128c0303a443845b78fe60922181c33506050c8e1e2832288cf0a5c2334477870e228a021c3a100851136226895a85d70cd41754339867211da17ec10305f90d661ac80a48b63072443281c48b2b06dc37c458d880e210a233c50708cd08d611a85b08b0308dc2de42df868a0b7a2b9c2cd0b1913a642c83c8899f1244274410181d204021abc3ff099e0d5a277c4b3052613ba29fc075010d1216210848488d7213c0844317879e0c5a207c37511dd102e21188c0818f031c23542518a7e09421b3c40b05b10d961b2840f06cd158625585948a870064090452380de021a195c087011a0d1404142df85be0caa26ec0190821131603e846907c5114600b8650886300dc04c80d6843b02b413f821c8727102c2048362863b0ce416e806906390e46026808c86df141c4ab431d84f2118c18e42fb88a224b40d581b70f6d0be6023808685e70cfc1c94025811202340378025001d0b5e1a682fa85a30e4447c42a5830a0712123c2f90cf508c602680dd02fa05d4059886884570cc447d412f825e12cc152822a82f30d2c22b40178232005a06dc231046e16b2020c0170082194200bc0db06de19b41cf83d507da15cc00b822f046218f430080a105e615da00bc5730a4619b41ea836f073e010412384c50ac2180436f80a110e622fc16b86cb0006005c16880f900a603a4218826702f2021c0e381e90279091e2b9852301b60dbc336839f07aa0fb41d4804107be091c26284390aee0d1c33885430d6e18f432a865f095a02b41c884dc8aef180436f80a1002e035a179c2f301ad15ce262836f0cda0e7c1ea80b50f9e158606d86668a871084307452386de19b41afc39f07aa0d3c1f642ed859a0d7a06dc0db06de19b41cf83d507da0ea402082ec81b70104328866d06de0ea4282839f07aa0fb406d838906a60f7c3208671095a08c4056834b068e196c330842109bb0b742b940db8cda0dbc1d4850507120d6c1cf83d507da0cbc05a86710696196c06d8393013222bc06c44c58aba19b21afc38907a20d7a080c26302010a76259829d12090b4e20582d28907019417f42cf873602841674305860a15821b7c04106dd11e619f857686df0dbc2dd4445889a0c3220ec4211031104e1ea87bc872b0e5c4394235846a18ea1c9c3d10842247c44d885506da1604455436f822a194217cc2cd0cfd0b5e2c783630a86006c16b42ed869e143a120c5051159037e29180de840b1004218405d88420cfc241405387e621ea025c1150b6d0106102866d07520f5402082c1083e0ea402082ed048608bc1ea850b0a122174338822d00960e2433a89710c95012e33486550c8e0e444b8404187aa24441ea885d0752012c05080410a16017404f805307aa2282100c3f312a101761d4850b0082012c050809f00a6017207ac1450c05014e16a843704ca1ae40908671045a180c05d8394809722bc06b404187aa012c02980f50082027c44f40f580a6012c02ec39f01ba02cc04f83d50f322342029c04d0096014c1cf80dd01660de407a83a904ca027c28483d507c2021c444805d00de0f24269812902df05d443a817c80970e7c06b88ff0096237a029c3d5122205bc1cf83a907aa0fb4284850b0ade014c05a823f01ba00dc04c88bd065e0b0c134828f0ce2180c42e84230c4e08041c9867482df0e7c1204053813e026c04c823f117a02d406e8265057a1ae41b78053024219c40b782f305f202ec3018423072b) (ReplayFast.packedGroup 6 0x8c61b28362833306640d7871a84271e343e181a30e59069610981a5037a08c20d2c6f5034a1c32139c7030f1a06743bf4251898e038413e86630e76165c0bf825082d705ac3644147860e051a0d8c79d036206bc3a24161883623b2093c01901260fdc093400b801616420adc15b0bea17dc13b85fa82b7056c13d82730c15056e30382810c19011602280d682af055c0ad81610f0d055e3ef81570f1d0c9e026864d02ea101c0bd4325864a0c9c22e806708d6137a218c0730833038c46441538862054a109c3350f121efc0d1872682730fc40d581bd0eed02e6497857b0729002e26484cd096602e427784190272002c05f8212842f085c2d644858f06258a23fc8c1088b157c30f4405847a135a097c23d025d100e202840306c5105605a861c846f08dc2dd43c183d619620e0c1ed0382094c44e43bf82ee02dc2f9412d882a04b21d2c1c50be50816247820483530f041d980fe8337066c39b41a7834e0e9438681a90e3d0e960df81ab0f71069e39387bf034e1fa217dc2fb125a06743e3433985f61f8219ac335035e06dc0ce877c866b0cd437f81990e2d0cd60cf81b10de50c8e36584dd06c50c261aa894681df03bc18484f70d150c2627c80ee85e7194427f867085d7199c166865a856f0adc3914227874a089c3c0819d0eed089e0d781a30f6d04ee1bf813a82a70cfc0a9414f89ea053a0a5c2dd029507ce1e8822682270a64089416785620c22021c47f0085059600a863c82c70efc191406180c211120aec1e910c20fe4297415989ea0baa0a9c3890ae505461c482f2829f0cd42c3414b870e0ce20a4c4fd0909051e1e88552828707cc46e41418282050c0b3816302c21b120a1c1410d861e8c0b287ac828305040a1814b029a1b5a0a1c1410d9a054c3ef4141829205440a786d0816f050405b863b029205443c34141828205640aa815d0f4d05063b7876d02c61dc205bc141028e050a040c0b70996003c0c6808105cd0f261f383c906f2043a265c00500b60b9a1edc12302420fd4002819281db19640c680ed0221078e13281e300f219620f1c63504ca07e414a894b031e19640c6889d07ea00140f1812907b5078e30b84cb036206f4382872903c61b8a265c4cb0f521ffc0f18754899706bc38581d70e810f6e1ed84d90996185a26cc76d0f16078c3a444cb836e1bc40eb870087b71e243b981d50e950bb61c4835307b60b7417644c18b2a17ca25ec89306fe2122241c2891149118e255838d098e13dc49d436f847e0dba224c07911e110ce2248925125d0c76070831c885f0a64163440f881e1e143bd819d0df510b60b986b6884f0124046440f881e06bc0d187ba881f1c840cc871287e31bdc38781a50e650fbe3ef84bd0ff50eae26087e2849f1f1c127880681970e1c0658476874b1c7437b81990e1d0d1613285be853f0d1407d41fb89ee18e20fcc2950c5907d61f38079053e206c41581f5078203b41bb837f023a0fe420c819303f107d603c829f103607d40fd80ed0b090cee211833b093d0e8614083168457166c2aa822a8287050c3ef437d847e24021b3c39f0a16240a02ec2dd0662080c231805d0afa160a154c2a911210bb62a4855905d90d962ad892286971eb43ad81dd0f890ba64318622844f0e1c166833105ba0ba2109c213044d05663d681590f450c8604680870642020a1a2c01b05a90cde130890e80ff0a5403f4113822604441bf83c707dd032e28f80ca86370f541f8431987360d8a184c4ff08a10c061808476860713fc02042a5809a021a07ec8f301620c2444b8675054a19b4058830901fa234c44b857905220c0c152847d00ce09a4196831b07160c6432285fd0cf220c218cc26906310cb61e68666863313dc1c68337065a0c642a885550ad2166c1f583a709b10cb61c684ab07560e942c9430986120c6e462865a86130c6c18180b108fa019c071838b01f60f2c19e830907d615a42a889370cc10c6e152866c81fb0f5c050839b01f90c262808650860702c449c43018ab21544115427189f609c418b42ff87520ab428742f58cee14242db82c685cb0b3c36f42e3876e107a09ac02f03d204d2170c4fd0d190b662ec82cd0bb90b5e02085e0857f22c429f42ad8752142427982a5054f11442f142a5873e21ac100425b80821772118c1ab0ee9086e177802b05c9076e12781db043618ba078c0f104b5087e11f88a6842321fc1e382a684030e7c46c41f1817a211a0ecc56706c906460c88289032504ee1bb821f023b00d409d8033070103be353865281d703bc15640d985ea10da059c23f0d61029e075810c80f70d1c03d406f86120cb2021c47508f620fa00ec04f07420b3c00e8243014e15e412f8043058a0a241788087015e0cac00180310166109c037836705fd02be00284828087010c053825f003a0afc45d87bc8087029c12f801d048608fc167804f0742047402180d9015e08441fb83fb07fa0b5c22082d9038a0a9400285d4823b013c167801d04860bc411f83a110820fdc1fd84330a9e0bfc1718760814f24fc00e8243019e013c0438265013e026c21385b100ea145a00ec04f0742215c059801d0ec101be100887c803b013c42b80b506fa029c16783a1003a08c408e8301069619b200ec04f01ae0b3c2178857016602bc2078087011a01bc1a5801d125210b40f8811d001d)))) (q (q (ReplayFast.packedGroup 6 0x7c4287422784020214478407b89e607c422885e309aa07c4287807b0aba089c279834f05c201e4098c65b0c5a1984098864a844f03f40f8829b04c6038c1ea80950492036c0ac825301f6004c30b82fb044d07c615e809509e60fa412781598c6a0214173415592e616ea04ac09502b1047634786870d0604743424095812a0bdc27983e9057a0984284827702aa09bc0f882d684ef0fa415c864303e209da15cc3e911a609de02085f082ab0fa40aa81f1049d05562ae89730b76190410088d304ee0d1c0aa426f8c7e234c16b424f8082178a11cc39f1201025604a815982b21942098c4c70261032e09a8144807300e4065409589e60bdc15e82c10a1219c4003826f04ca09842ae8239126a0a4442380ed012a1ae405d8281049e185211cc5c10c9619d42f182390cb509be33880d7014209841cf809f06fa234c132855d05aa1ae405d881510220b643208277124d093e127881084d7216c44680a282b3056415882f705fd01762ae83e900ba0c320acc2b105ee143c1ea84f3046e16ec33883191196157415481590407080c320415981c6133415084bd0792056431a420384ba196c20e858b0a8209ac15c82030c5909ae135826f0c610c6615882a680bb01ec15485c30b8e01742d5430d8b9a0c0c2d142f7869e0232173c3d5108e0ddc1f642e187aa236c1f6420d87e60fe422c40eb85ce03ac17b82aa812b02541064121824604841fa891880170a4c005417982f20b8427f868a85ef062444c42e18a060b8217ac89908f90bbe17782f707010ba61f9846e82f30ba4280817883931a3427c86a8833707240cd861685d30b8434441fb83f618da165c5950396185a13dc1970241095e06888a88457065c2234223803203e2110c19703bd086e02085a083bb150c07c41db869a02220e6c3f512dd06f602085de8377110c2268877032906e63b381b906ba20a20dcc7d3101220cc0ed87b283430e6c22383650631054e0a98476826309ec0984193837a200a0bcc4ff0d49058e283842e82770de409d415d878213c2060c293018105661dd816280bb13fc02e4157855a0bd20aac6610aea196a098c4650456136a08ec45f0601029e0438853008e0b2c44c80a681eb0b74198889a81d3092414040df86920ca2060c23f110102e625783a080ab023424881ca80a70384263827d064900a6056831c800f05e41cb83d301820774003401b803600a43c981bf0df900a60dd81bd0e69006e39f879b03722092003c17907a622d4060886f072e006c01480050ace021c003805300aa077c2ca861680ab072c05c81c480a70f4c160805304be073443c81c703d20652029c43703be05740d285f30c36055c36886d702aa1afa003c3d3072e00a42b38087000e006c0bc88b5018210dc33b886f028a015416082bd01be077c1df81a501d2095c02940e983de21e427440df90de0af4160867704be1274029c22300a501560d08055039602e61c9895480ab077c260402982f2257400d80c102b219dc01480b906d60154015896109a102e6014817900360f4c45a80c10cee014e21b839706aa0f840298961023a03d2014c17900360f4c45a8457068e0d541f080290172073443c8053093624f430b80df02620c340748356817305e400d80c102b20e5c1aa83e100aa118425884a0805305e400d80c102b2115c1a3886f07a622d433b83f307ea10242368029003610241f9817907a622d4060843708ae0d1c33b839706aa0f8449e861703260a1c13082210c05006e00d867707a605e405c839707260f8449e86171222064e1fa835509a604c406fc0e70a46037c0d241318326069200dc457068e19dc1e988b502f202e41f983f508da0e5c1c98363072a006c060815910de00a602a8029127a185c2ca81a5057a098427440c182f20f4c45a803f0646030410d817d02f61b2c219813104ca0bf210dc0c102f20f4c45a832306d210140e6803f06aa0f84453893d01ca185c0d2844b01bd03060bc839707a600fc45a83230696257433b8457068e21bc1aa83e1018202141b4817704360ba40138635057a223a174c2e9083612d210dc39707a60d2c4ae835507c20fdc1fd80b904361be44b0838100fe009a1b4c17907a61b2c219826501ca03fa060c179072e0f4c01f88b506460d2c4ae815908ae0d1c1aa83e102fa05ec3658485086624bc24c82e9013a0994019888f018105661e988b50ce205e433b8457068e19d4330839702b2196a1a5c55b11d10886161814502760ba411083b886470f4c1cb884b080602e20eec55b064610441b441d188a61d920e6c3970b1e0e4c05c41a183420e920d1c34b03461d3c3cf852d0f6d068e0d1875103ba1e8a0d1c1cd03a21d3209cc1390f8e0fc40d18790899317fc27b86048773126425a420982b6103a0eac24311e9053647b88eb010d04b60a681d5041204b20d7c3b50772018a0d6c1ad035e1c740da8732835f06fc0d987e0835b1f6439781b71019069e0d388b9035a06cc38141a78e721e5c0d787ec8337069c26484cb033a066a265c4c90f9606cc38b44c9836a06dc0cf871085f316942ff81170ba10a8e0908015010d07d615181f500f20be219ac1210a8601120d2c3350349017e0c6865900be043213bc2770506175a235c763036e1baa206c7c10e3206dc3e94339831e06341fa86ce85f71034140c2fb0671) (q (ReplayFast.packedGroup 6 0x21c2d881871161009e0138003127e0f5407f83c5078e00a4048855d000e02fc16180a50032004c49e819312a605f2014c3d5073e228406e40278052000c16182c90a1a138c272829705260f9405f893f035201441eb81030d7a027407f802700560394043808d00e20d42015c627032616c404488a9032a0d44015806e804f02741cc806501e6028c013802d010d014606180290352000c16182c90a1a138c14b829307ca02fc279893f0b9223340068665011e035402883a3070219c41a082db0cba15b42a38083006e089432a4083810e023418f8082818700a40d4800305860b2428684e3052e0a4c1f280bf127e0264279835b119a003404780d500a2040433881550185040600182c9005213cc3bc81bc80a3014419540d58c4e064c04482ef115100a649f809b0006007433d82c30592143414b8293017e035415280710c96178c33086710c5a196c014864081ab10dc33886030c5a235c32040bf8006104c14640af87de12ec1d540a989560e3424f83a70ac1015644a84768073000c4a040258d5619b2001c265000600941c780aa804b0354001c03f00aa000c199802505f1000e132893f0006090c33d809b01a200e42d88087011a0b140578491057e06540e6893c807324fc132800301a2064a012c5e3045e0154199893f013204fc05f813304ca00942dd80030152045c0de86a109e600e416286950c4e076a05fc23f0201009613281a9127e000c1eb81030d7a027407f85b1077a0f1c05f893d03760a3c1628491004904ce09f824b0203099449f813f000619ec00e809b01a216c4043808d032602bc09a82c508720afc0a281cd03290156132805501fa0a441c785b681ab0a4407e824a80ab015413280d5020213cc4a7866a8203035402a823f01b316ec44181bc81ab24fc1328055047a08fc00183e9000e0f542ae800d119a03fc21b885904ae00640c98087011a0714162852103d213cc0a280410ba502fe04e823d088210444b7800f024e15341fa80bf06ea06541478132819f045c3244055807e015412540c382a2179a02ac24304ca000c49f867b003a026c06885b10326021c02d8135045a10dc320864b0c060afc3d8862c806304ac018400980121eaa018c7a50db6243447b87bb0fe207843a940098db6243447b87c3100a07843ab40038db219b412f81b10006061414483b7020216c400c81c48007000c1488579019d000e12f8031050e08fc001893f0f7a0b1417183d7117614340c488cd0416003c009801900a9000e12f8031050e08fc2668259053a0024105893f0c02000c0098320806300c406180cf8362092a018c641026e178c05687bd07660ec412f893f036208bc06c84c9124207ec335867b003a033c06880d5013609fc09585b1011a021c0bf8189065e0d24033800f033200c41c084a9043a14ec29c852b0aae14c408481e7075a1194471869881b306c430181b104961ef41c683cb07660ec412f893f036208bc33d801d019e034406a85b1011a021c0c4832f11120fac01885690ada0e0429b85650952087406c41378362097c12c893f00ee21041fb896f031503c647581368013002400280f08393111420541b191aa02aa0c5c1c50396062c22a419989ee1a7a0c9c627010d05661a18421093d055e1c3847881b7036c11a413b86f604ea06fc05d01f1022e14a81f480fb090c19340358116037c262807d08d20134292803503ed043e1c380ad095e0d4c1ee810f094d053e0d8879d03261cb20a5c53d0a3104be109819904e504761a68426821f02b41a980e1070e0b741b883af0a4e0c5434d40d98bf20b44319407b8d661e8a03cc52903c5017602e82650c2e0174132814f03be01e433b826100f6233c1d480d90d5a043c2e685c70b86052c2e5410f80f601e402e86770d5a199c0a7807b00ba233c1f480790dba178c02080a904c209940ef80d9021e196c0a58660821f1a5c08e869c81b30ea42dd86dd0bc602a436e86770bc60f7c33884530d5a240c1c183770636233c1f48041097612dc330810f0d2619fc18e862d052e055c09780d903a2184a087c35307a20bac087865a829f090403c4139849208d409c414b884207ca08ec11d03e504c612480db0271017602e8650823b12e4176405d826201ec45683a900f2017408e83190263056403d83a900f20844124855d07aa038c14f88ad05e6194403d855d02b20ea406d82eb102d047627f81150bdd0436396810d1005043e18382dd066215242a58310821b0c3c3fb407980f201ec13088cf115a1ab433a86710cb619840a7864a80f301ec1138079054d03a64028747033a1f5a03cc0e307aa01ec48180fb01321ab4456839d072e0ea403c80e9040607c40e4814b0d4503a634785810d461a640a886a880f301ec456807909ea072203cc0e307aa01ec48180fb01321ab4456839d072e01e408e868c80f3038c03d890306ee043403c86ad115a043c1ce83a9046e04c4131829b04a6185c0ef80e8844f22b40e484ff09ea1a3a101c68309f21a620f8c69d09ea1a7a0acc07b10dd02561a3883480f707c432881f100f60564137809505fe080a04ac15900f60254113805d049d09be17f85b880bb01742e6420382ce168a0acc1150bc609bc04a81590aba01ec0f884f30a1e0aa446582a10186036c101426f80f619c2127c24f00f701ec2828674849f) (ReplayFast.packedGroup 6 0xb0405d8049033a1bb2024c6710d72013400280438006185c0ff8049057a000c130804f06720f6c0418916800b000c30b80bb10061d140ce87d50006200c0288043107a101c216816b0b1a1b2409486e10f6a1dac01f80050c1e031441082c701ae202c308828f042d014600181c103de0b1c01f82a2809b009433886b900120132027c261000618d41488078809b09840018617029e0af40d2805d009a014402785d7019e16ba027c00301760af43f7826100ba013c02482790bbd013e05d804f0bc5014600180ed01160202027c117020e09f413a87550b7a16b4259815c809b000c30b814f057a07fc02485bb0c5a045c44885e280930af402e862b112206f2012c05d0049011615a8714807b071c30b40338006063c0f1805f07f200cc09e400d8a4a112c006818c806f046c2cf40359116066a018c3030bb500be07e85e306be006e08c866c8017098c30b4009801608bc121823f0c06190400d866d005e03f42f180310012192c03b82f10cea244c32d8283084a0142018c0fd0bc608fc32082430c06000c30b8261006a0aec325862d04ea07f4018402f8016006c336838d047e190412186030ce21aac21188c10b1215c432e401b8016090c001861700ba001c1b3855d03be199c338822d086e196c22982cd106e111c00d400b800600bc19a860301fa013c2f1862d0016190413f80370ce200f403286670712072201ec03709e60ea40124037801600bc30180030c2e013c31681fd006e13cc16480450c5a180c320812b094608cc03d80ae806f0d9c336804f0c5a00bc301800b0c8204ac07e85e304fe000c30b81fd066a0194333838508fe08cc3c087a311d620b2005c04f0c5a03f42f18415117a196c333838700160d9c1b7866d043e19d41e789130c960a1442f400b917a199c20a865b070e00bc301800b0ade035c33686ab006d002e0178415007a22f40278099013e2164016866d009213cc00586728093023c333403d882a196c45e802f0c06000c30b804f0c5a07f401e80d704720264336832d009219c405d81488093199c20a865b06de244c470402f8006185c0ea804d00de013c017817d0092105c10f8415011a0a9432c8205034900be026800303aa01bc42183f707e6013c050862d005e04f4046821f04720cbc32580930cda030419684630ce900be0ea8003009a01bc01782a480930134027809080130854463866701fa178c12680530cda0cb41c2804900ce046432880030c2e00243388069009e18b40e4860303aa013403a809182de0a9203ac24d067225ac35a406f82f616340ba4069845e090c30184ad02b2072419d865b0c5a0b7c33040098006185c10a8507058a0b2414b82430c5a180c09581fd0011019e463866700a619b407e85e300ce0464328406789e603f42f188c70cce014c3368049070a09d4056835307be000c30b86ab095a0b141648297045e090c31686030302087409581fd0a7614e429585630a621a6c16d81e500ce01a422e83e30cc1012613a867512260122029c0fd0bc609d41ea8201055a21741a386750cb619841e884c7021d013e01a80b30c82231c33380fd0bc60b0c164848304d20a5c279864b0cea230c2cb859910aa151c024866d06ce157433881530cb50126461859d0b32165c25784c7015a199c1a983df065a0e142c98371065e014c16d80490cc100d6130864b0106011401a8641047e0a3c03782c6806b01743368083008a0cb433382610c9603f42f180030122026c04f8075010e0224068804f065e196c01a862500df13cc03740358c9609d410a83850cea131c2578593021e19cc01a86608123020c02282610c960174336806f12261aac3b48466808b180c130864b01fa178c00186170cbe203c1cd83d70142068417282cf0c8201142b382750576186404380cb081d01be04186030cce03f42f1805d0cda1aec12e80030c2e02443b4803701ae23f415d82c109d6094433a4037806e013c32d842500de0b3419e88e68123199c04c809b013e01d4043804f011f238432d408383aa013404d809f0a7d01c625f880080df0e2c2bf400d86120032032c0a103aa203c1cd83d7059e0b942bb81d902060b0415d861902bd012626384af0091014e29580ad01c204241898562809302b4070830500a500e61ea805d083d00b602e88e480530f5402e888e804f04c409c401d888e08c2001c02d0cda009c001801d04ca0b2416184f30a0e16ec33a81170bc6246c14881f90cc202e4320401d803a009c00181d5009a09941648391054a124c248817b126600bc02d8888803b00b400e800304ca24fc24189350586189c0c98013123a24fc132809b005100b6013800306890076001801d04ca0b24279802d0379007600e8917005b099400182c3127e0a2c016401d84ca007449f88f300c9007600182c3004e00e4143801d127e0284313832d01120cbc334864708c618a200ec0b500060b0c1438269004e0b242798039003a0d6c1c283cd127e02640c986271142034c04483b107660cbc2488161019a24f42b5812710aa08a41b084a9009224ac123406580060b0c0138039055e0b2449f867b013605342d881891162023424981410c05014619e80a8804f0994001802705860a6416480e301fe0f54286404991c21a62016c8f310b60bf400681931152189c02482f4805703c405b4029854a))) (q (ReplayFast.packedGroup 6 0x209423a8826804b002417f4023801219c2010c08301f1001e2848006803f0f54016841f01ce019a00ec22300d1006600180090441005e00080a48017000407c40098012002c32840098006000400c82c9007e002400b8337006a069a00bc001000601140d34009800200641648009002e0ccc48a40198666002400084f30a0e006449a891b052218b41b982c304d219b433a84ab062e198200cc4f30666002406c400b805e007c00580150095002e00580190039007e017800b056214042288036803b179400285de8017002c00c801d005219ba00ec0050cd9006600782410cd9005e4a28372802b0ac4228816709e6130a009c331028d004604a8002800b22b401c802909e600141f484f300820d3c22b855d04da165c42a85e70bda11dc04c80de800b0fa402085d6800300ec00880090b76045c2f1800100090046328800f801e178c005c0fd0015003e2808016801b12ac138400b823616ea000c00101c6246c1f380030012098440d8291001603dc006800f002200540d28019091e1004046806500260d6421f401984c2038c40d8291123600241f3800300160034000800f0022005442d81a5015204f400c8497069a007405582bb1152211c088840f0086056a00ec003034a017405b802500a5006600181a50582123424881770045005600180910032027c03982bd0929004600881a500f20ba403e401181521452007c0090b6e058a005c91b01c6206c00180fb002202a40058487087a13b4237400b8006098414880e3103600cc005809710b603ec010800f023a000400882d3015204f400a801f008e0ecc02e801d00460214248847d0c6a044c0978377057600ac26440238006125c02482bd0a0e082200ec00304c20a44071881b0066002c04b885b01f60084007811d0002004416980a9027a005400f804708690056001808b002a02ac046848f02f5004600182610522038c40d80330016025c42d80fb0042003c00e83b50ed200040d28015011a129400883f507f2113c037813d09162522008c00304c20a44071881b0066002c04b885b01f60084008800e804301b40d740118006098414880e3103600cc48d81a5002a008408f885b07e604f4203822b0016002400085b702c60a040a0846f02b612542d382bd002206e2010c00304c20a44071881b0066246c0d2801d01f60ed41d980090002216c02e83e707fe01dc0378429023a005405380ab0746058c140817b07b2213408587dd09e616a40e780c9007616b42de80b90b650076130829101c6206c019891b0006000442d83f707f60ff4056813d034a08ac03b806f002a02ac046816302f611bc24982c703f2008408680e903a6075c3d0400b80f6083c05681a4800310c407186c107ae216c48d83e7020a03ec13580a306ee0dfc05e810b0112000418482550016024c03f805e801710c41eb80e301f609ac085885b0146041448d84190d820ddc1bf80bd0112000403183e706120d340018071014201d404384e109ce22a4215849480030d34051805707ae11c41e180610616002c00e8003010e22a409f802700aa00f421d817302ca036c0d1802300021c743f0830f0fb5000610385330a6a147428d800080471d643ae830f0dc900060358001004601643834027827e000c02e84710912124426782ab03ee05b406d80ef10461f240c187e4803b007405781a480170f5c130800b015e0074013408988620f5c07180fb04d6042c04440af87260192049c30900c60954049405580aa185a01ac1970069010e0cb8042801b065c0064025832e0092056c19710d900760cb801c8007000c30b40a9832e0832052c19703b902860758616813f065c2c6409d832e0ce204dc197078102560cb81908127065c2254091832e25aa047c1970d5d022e0cb888a8107065c4924081832e14a203ec197108501ee0cb845a80f3065c4224077832e04a203ac1c30c2d01c60c3861680df065c0914069832e0492033c197031901960cb845880bf065c1334055848a021c0b881c6808b065c0224035824200d2003c05f121600a4003805d0aba120419983e90006185c229833f00ca0b3402a85450842055c16e806709ea01040ef80950bd5019e00485cf00be242c02e806500aa1514210815705ba0ccc03384f30d5a07c2033c05d00aa1514210815706da031a02ac85500a9019648580070d4600a400383e909ea096a02fc0290aba1764485855d07d2010427a869880a7000c30b84c9025d01463fc80710fc1013e00181dc809b1fe43f381bf0e49012605b82c1092d01161ed80348087051409d8143041a1252015c13f005500ee02e866c804b083437c402180ba2452008c011081a01141ae846a8023067c0d582b6800b009400186710176013435c80050daa2494491803f002a035c02840058d72013400186710176001416082bd00861f843f78801002212fc3fc40118e4e000c22387f500221f84158842d02d6163436486d30f52182409f8021043200ec0a5823a80871ae40268671000a0b04024804f008610b402940438006185c0ce80bb00861f42029c0030ce202ec02686b902d61634364807d00a318242dd404f800a0b0400180bb088e1cf43a1873f085a1634377860901ae0d7436385b4809319c400186170d72013400282c101760124140804f097e1d0a027c0030c2e1ae40268671000a) (q (ReplayFast.packedGroup 4 0x42009c02306061772008c013060211cc07a400d8062008a002c0090ce200142ec801f001a00a400b400d81fa170a002c01f0232007c27f80050cae0ab400f8105022a086a002c003000a007c008800d0cad0046002801f004217a400588f30021003601285c5022a00a42f44005804e00341f48005003e1a5c18185e6804f00a4006c00d003d001600f80050019008608c801f8006193a006c6570232007c2f38449016224e4348800d0c65007e32b811b0b85005e08d86568023046c2e240078006005a000c0010565000e00080030022001c111895904f5007600088948033001c2894017801205e2003c0070002006402782ca800f001c0008019002e05c41654017800e00ac00082c3002205a400b81eb03da000c003808f00320ac400081ad003a013400f80f9010612fc39581bf0fd5007e0008003000e023c00c82b1003a0084028401d803a06dc0da87350e121b9c23d812c803b00740d980270f5e2094096875e803b1ba438587410e7e11d409640178022000c015809d00120004001802b003e0a32008c00100320b2a003c00100320b2c00380170005001e01f802b0002000c161802f000e021c046805b013600441fa801d09260a3200ec00302f60072017c02b00020b0c043800301360a1c040402b800200640cd40278fd2) (ReplayFast.packedGroup 2 0x10bc6003400a801b00190006004800b000623cc465837301c600b4003801900020032001c0e3005a002400280030a21001600780050cd9003e007800c800b0014006c0030ca100164678005063621bc1f4802300520d1c0068013003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14138 : (runProg 6 (evenMask 217) (s14138,get4 s14138 0) p14138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h70 h72 h78 h88 h90 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4461 u26 26) u62 62) u90 90) u126 126)
  have u81 := (R (R (R (R Z4462 u26 26) u62 62) u90 90) u126 126)
  have u97 := (R (R (R (R Z4464 u26 26) u62 62) u90 90) u126 126)
  have u38 := (R (R (R (R (R Z5630 u26 26) u62 62) u90 90) u102 102) u126 126)
  have u60 := (R (R (R (R (R Z5650 u26 26) u62 62) u90 90) u124 124) u126 126)
  have good : Claims4 f s14138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7683 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1208,(R u113 Z2549 113),(R (R Z5348 u26 26) u90 90)⟩,⟨Z343,Z1590,Z2859,(R (R Z5748 u62 62) u126 126)⟩,⟨(R u78 (R Z722 u70 70) 78),Z1888,(R u60 Z3283 60),(R Z6943 u70 70)⟩,⟨Z1044,(R u107 Z2241 107),Z3859,(R Z7424 u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7765,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1395,(R u60 Z2645 60),(R (R Z5497 u62 62) u126 126)⟩,⟨(R u78 Z498 78),Z1614,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z5855 u62 62) u126 126)⟩,⟨(R (R Z930 u81 81) u90 90),Z2032,Z3434,(R (R Z6974 u70 70) u88 88)⟩,⟨Z1100,(R u107 Z2277 107),Z4928,Z7500⟩⟩,⟨⟨Z175,Z1447,(R u113 Z2713 113),(R (R (R (R Z5596 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z559,Z1664,(R u60 Z3070 60),(R Z6794 u88 88)⟩,⟨Z990,(R u38 Z2063 38),Z3619,(R Z7031 u70 70)⟩,⟨Z1126,(R u109 Z2324 109),Z5023,(R Z7576 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R u78 Z1548 78),Z2796,(R (R (R (R Z5636 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u45 Z634 45),(R u107 Z1818 107),Z3241,Z6880⟩,⟨Z1006,Z2177,Z3719,Z7163⟩,⟨Z1164,(R u109 (R u107 Z2409 107) 109),(R (R Z5243 u26 26) u90 90),(R Z7648 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7728,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1226 u8 8),(R u113 Z2553 113),Z5357⟩,⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),Z1600,Z2869,Z5779⟩,⟨Z750,(R u109 Z1930 109),Z3300,(R Z6950 u70 70)⟩,⟨Z1076,(R u60 (R u43 Z2245 43) 60),Z3863,(R Z7430 u88 88)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7799,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1410,Z2661,(R (R Z5515 u26 26) u90 90)⟩,⟨(R u43 Z519 43),Z1618,Z2999,(R (R Z5871 u62 62) u126 126)⟩,⟨(R (R Z934 u81 81) u90 90),Z2046,Z3464,(R (R Z6979 u70 70) u88 88)⟩,⟨Z1104,(R u45 Z2307 45),(R (R Z4966 u26 26) u90 90),(R Z7508 u88 88)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z1462 u90 90) u124 124),(R u113 Z2720 113),(R (R Z5603 u26 26) u90 90)⟩,⟨(R u16 Z582 16),(R (R Z1677 u80 80) u88 88),(R u109 Z3143 109),Z6810⟩,⟨Z994,(R u72 Z2085 72),Z3656,(R Z7070 u88 88)⟩,⟨(R (R Z1145 u70 70) u88 88),(R u109 Z2328 109),Z5042,Z7596⟩⟩,⟨⟨Z320,Z1572,Z2823,(R (R Z5642 u26 26) u90 90)⟩,⟨(R u109 (R u78 Z654 78) 109),Z1858,Z3258,(R Z6897 u70 70)⟩,⟨Z1018,Z2206,Z3758,Z7271⟩,⟨Z1186,Z2435,Z5284,(R Z7656 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7744,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1304 u81 81) u90 90),(R u113 Z2557 113),(R (R Z5388 u62 62) u126 126)⟩,⟨(R u65 Z437 65),Z1604,Z2880,(R (R Z5800 u62 62) u126 126)⟩,⟨(R Z774 u80 80),(R u38 Z1964 38),(R Z3315 u124 124),(R Z6962 u70 70)⟩,⟨(R Z1091 u81 81),(R u60 (R u43 Z2250 43) 60),Z3875,Z7449⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7811,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u60 Z1420 60),(R Z2675 u124 124),(R (R Z5540 u62 62) u126 126)⟩,⟨(R u107 Z545 107),Z1625,(R u107 Z3041 107),(R Z6304 u88 88)⟩,⟨Z970,(R u38 Z2050 38),Z3540,(R Z6996 u70 70)⟩,⟨Z1108,(R u109 Z2313 109),(R (R Z4981 u26 26) u90 90),Z7541⟩⟩,⟨⟨(R u72 Z186 72),Z1490,Z2734,(R (R (R (R Z5615 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z605,Z1777,(R u109 Z3151 109),(R Z6824 u88 88)⟩,⟨Z998,(R Z2096 u102 102),Z3680,(R Z7108 u88 88)⟩,⟨Z1151,(R u45 (R u38 Z2334 38) 45),(R (R Z5195 u26 26) u90 90),Z7623⟩⟩,⟨⟨(R u72 Z330 72),Z1581,Z2840,(R (R (R (R Z5648 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u109 Z663 109),Z1875,Z3263,(R Z6932 u70 70)⟩,⟨Z1029,(R u43 Z2225 43),Z3762,Z7406⟩,⟨Z1191,(R Z2485 u80 80),(R (R Z5312 u62 62) u126 126),(R Z7664 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z7754,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1365,(R u113 Z2614 113),(R (R Z5462 u62 62) u126 126)⟩,⟨Z459,Z1608,(R u113 Z2921 113),(R (R Z5816 u62 62) u126 126)⟩,⟨(R u16 Z787 16),Z2018,Z3355,(R Z6969 u70 70)⟩,⟨Z1096,(R u107 Z2270 107),Z3883,Z7467⟩⟩,⟨⟨⟨Z161,Z7826,Z161,Z161⟩,(R u60 Z1433 60),(R Z2680 u124 124),(R (R Z5586 u62 62) u126 126)⟩,⟨(R u107 Z554 107),Z1647,(R u60 Z3057 60),Z6760⟩,⟨(R Z985 u81 81),Z2055,Z3577,(R Z7008 u70 70)⟩,⟨Z1112,(R u109 Z2317 109),(R (R Z4987 u26 26) u90 90),(R Z7569 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),Z1515,(R (R Z2785 u102 102) u126 126),(R (R Z5621 u26 26) u90 90)⟩,⟨(R Z613 u80 80),(R (R Z1782 u97 97) u102 102),Z3234,Z6844⟩,⟨Z1002,(R u109 (R u107 Z2141 107) 109),Z3707,Z7130⟩,⟨Z1157,(R u45 (R u43 Z2383 43) 45),(R (R Z5238 u26 26) u90 90),(R Z7643 u88 88)⟩⟩,⟨⟨(R u72 Z334 72),Z1586,Z2852,(R (R Z5707 u62 62) u126 126)⟩,⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z1882,(R u60 Z3271 60),(R Z6937 u70 70)⟩,⟨(R Z1038 u88 88),(R u107 Z2234 107),Z3829,Z7414⟩,⟨(R Z1198 u88 88),(R u113 Z2511 113),(R (R Z5338 u62 62) u126 126),(R Z7678 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7684 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1210,(R u113 Z2550 113),(R (R (R (R Z5350 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z352,Z1591,Z2865,(R (R Z5759 u62 62) u126 126)⟩,⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z1889,Z3284,(R Z6945 u70 70)⟩,⟨(R Z1065 u17 17),Z2242,Z3860,(R Z7425 u88 88)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7767,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1407,(R u60 Z2646 60),(R (R Z5508 u62 62) u126 126)⟩,⟨(R u78 Z503 78),Z1615,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z5862 u62 62) u126 126)⟩,⟨(R (R Z931 u81 81) u90 90),Z2038,Z3437,(R (R Z6975 u70 70) u88 88)⟩,⟨Z1101,(R Z2294 u124 124),(R (R Z4935 u62 62) u126 126),(R Z7502 u88 88)⟩⟩,⟨⟨Z176,Z1456,(R u113 Z2714 113),(R (R Z5597 u26 26) u90 90)⟩,⟨Z565,(R (R Z1672 u80 80) u88 88),(R u60 Z3076 60),Z6796⟩,⟨Z991,Z2066,Z3620,(R Z7032 u70 70)⟩,⟨Z1130,(R u109 Z2325 109),(R (R Z5027 u62 62) u126 126),(R Z7577 u88 88)⟩⟩,⟨⟨(R Z244 u70 70),(R u78 Z1553 78),Z2797,(R (R Z5637 u26 26) u90 90)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u107 Z1819 107),Z3244,(R (R Z6889 u70 70) u88 88)⟩,⟨Z1007,Z2202,Z3722,(R Z7215 u88 88)⟩,⟨Z1167,(R u109 (R u107 Z2419 107) 109),(R (R (R (R Z5245 u26 26) u62 62) u90 90) u126 126),(R Z7650 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7729,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1292,(R u113 Z2554 113),Z5362⟩,⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z1601,Z2872,(R (R Z5781 u62 62) u126 126)⟩,⟨Z767,(R u109 Z1936 109),Z3310,(R Z6955 u70 70)⟩,⟨Z1077,(R u43 Z2247 43),Z3864,(R Z7431 u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7801,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1411,Z2667,(R (R Z5516 u26 26) u90 90)⟩,⟨(R u43 Z522 43),Z1620,(R u60 (R u43 Z3005 43) 60),Z5972⟩,⟨Z941,Z2047,Z3465,(R (R Z6980 u70 70) u88 88)⟩,⟨Z1105,(R u45 Z2309 45),(R (R Z4977 u62 62) u126 126),(R Z7511 u88 88)⟩⟩,⟨⟨Z181,(R (R Z1463 u90 90) u124 124),(R u113 Z2725 113),(R (R (R (R Z5606 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z589,Z1731,(R u109 Z3145 109),Z6815⟩,⟨Z995,(R u72 Z2093 72),Z3671,Z7078⟩,⟨(R (R Z1147 u70 70) u88 88),Z2329,(R (R Z5045 u62 62) u126 126),Z7601⟩⟩,⟨⟨(R Z321 u8 8),Z1573,Z2833,(R (R Z5643 u26 26) u90 90)⟩,⟨(R u109 Z657 109),Z1862,Z3260,(R Z6904 u70 70)⟩,⟨Z1019,(R u43 Z2212 43),Z3759,Z7289⟩,⟨Z1188,Z2456,(R (R Z5296 u62 62) u126 126),(R Z7658 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7749,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1305 u81 81) u90 90),(R u113 Z2558 113),(R (R Z5406 u62 62) u126 126)⟩,⟨(R u65 Z440 65),Z1605,Z2883,(R (R Z5805 u62 62) u126 126)⟩,⟨(R Z775 u80 80),Z2003,(R (R Z3316 u124 124) u126 126),(R Z6963 u70 70)⟩,⟨(R Z1093 u81 81),(R u43 Z2251 43),Z3880,Z7456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7813,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u60 Z1422 60),(R Z2676 u124 124),(R (R Z5557 u62 62) u126 126)⟩,⟨(R u107 Z547 107),(R u16 Z1637 16),(R u107 Z3044 107),Z6332⟩,⟨Z979,(R u38 Z2051 38),Z3545,(R Z6997 u70 70)⟩,⟨Z1109,(R u109 Z2314 109),(R (R Z4984 u26 26) u90 90),Z7562⟩⟩,⟨⟨Z187,Z1494,(R u38 Z2750 38),(R (R Z5616 u26 26) u90 90)⟩,⟨Z606,(R (R Z1778 u97 97) u102 102),(R Z3153 u126 126),(R Z6825 u88 88)⟩,⟨Z999,(R u45 (R u43 Z2103 43) 45),Z3683,(R Z7110 u88 88)⟩,⟨Z1152,(R u109 Z2356 109),(R (R Z5206 u62 62) u126 126),Z7628⟩⟩,⟨⟨(R u72 Z331 72),Z1583,Z2841,(R (R Z5649 u26 26) u90 90)⟩,⟨(R u109 Z664 109),Z1876,Z3264,(R Z6933 u70 70)⟩,⟨Z1031,(R u107 Z2228 107),Z3763,Z7407⟩,⟨Z1193,(R u113 Z2506 113),(R (R Z5314 u26 26) u90 90),(R Z7666 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z7755,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1371,(R u113 Z2616 113),Z5477⟩,⟨(R u78 Z486 78),Z1610,(R u113 Z2924 113),(R (R Z5841 u62 62) u126 126)⟩,⟨(R u16 Z796 16),Z2020,Z3373,(R Z6970 u70 70)⟩,⟨Z1097,(R u107 Z2272 107),Z3884,Z7479⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7829,(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1434 u26 26),(R u49 Z2694 49),(R (R Z5588 u26 26) u90 90)⟩,⟨(R u107 Z556 107),Z1652,(R u60 Z3063 60),Z6779⟩,⟨(R Z986 u81 81),Z2057,Z3578,(R Z7015 u70 70)⟩,⟨Z1113,(R u109 Z2319 109),(R (R (R (R Z4989 u26 26) u62 62) u90 90) u126 126),(R Z7570 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z1516,(R (R Z2786 u102 102) u126 126),(R (R (R (R Z5623 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R Z614 u80 80),Z1784,Z3235,Z6860⟩,⟨Z1003,Z2155,Z3708,Z7132⟩,⟨Z1159,(R u45 (R u43 Z2393 43) 45),(R (R Z5240 u26 26) u90 90),(R Z7645 u88 88)⟩⟩,⟨⟨(R u72 Z335 72),Z1587,Z2853,(R (R Z5723 u62 62) u126 126)⟩,⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z1885,Z3274,(R Z6938 u70 70)⟩,⟨(R Z1040 u88 88),(R u107 Z2237 107),Z3830,Z7415⟩,⟨(R Z1199 u88 88),(R u113 Z2512 113),Z5339,(R Z7680 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7686 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1214,(R u113 Z2551 113),(R (R Z5351 u26 26) u90 90)⟩,⟨(R u72 Z386 72),Z1592,Z2866,(R (R Z5772 u62 62) u126 126)⟩,⟨Z724,Z1890,Z3298,(R (R Z6947 u70 70) u88 88)⟩,⟨Z1070,(R u43 Z2243 43),Z3861,(R Z7426 u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7787,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1408,(R u60 Z2648 60),(R (R Z5509 u26 26) u90 90)⟩,⟨(R Z509 u90 90),Z1616,(R (R Z2996 u90 90) u124 124),(R (R Z5864 u62 62) u126 126)⟩,⟨(R Z932 u81 81),Z2043,Z3460,(R (R Z6977 u70 70) u88 88)⟩,⟨Z1102,(R u45 Z2299 45),(R (R Z4939 u26 26) u90 90),(R Z7504 u88 88)⟩⟩,⟨⟨(R u72 Z178 72),(R Z1460 u90 90),(R u113 Z2718 113),(R (R Z5601 u26 26) u90 90)⟩,⟨(R u16 Z576 16),(R (R Z1675 u80 80) u88 88),(R u60 Z3077 60),Z6801⟩,⟨Z992,(R u72 Z2082 72),Z3653,(R Z7033 u70 70)⟩,⟨(R (R Z1142 u70 70) u88 88),(R u109 Z2326 109),Z5028,Z7592⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R u78 Z1559 78),Z2807,(R (R Z5638 u26 26) u90 90)⟩,⟨(R u109 (R u78 Z651 78) 109),(R Z1833 u97 97),Z3246,(R Z6891 u70 70)⟩,⟨Z1008,Z2203,Z3735,Z7253⟩,⟨Z1170,(R u109 (R u107 Z2420 107) 109),(R (R Z5246 u26 26) u90 90),(R Z7651 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7737,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1301 u81 81) u90 90),(R u113 Z2555 113),Z5372⟩,⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),Z1602,Z2877,(R (R Z5784 u62 62) u126 126)⟩,⟨(R Z772 u80 80),(R (R Z1939 u97 97) u102 102),(R (R Z3311 u124 124) u126 126),(R (R Z6959 u70 70) u88 88)⟩,⟨(R Z1089 u81 81),(R u60 (R u43 Z2248 43) 60),Z3866,(R Z7433 u88 88)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7802,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1412,Z2670,(R (R (R (R Z5519 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u43 Z531 43),Z1623,(R u60 (R u43 Z3009 43) 60),(R Z5984 u88 88)⟩,⟨(R Z959 u17 17),Z2048,Z3498,(R (R Z6981 u70 70) u88 88)⟩,⟨Z1106,(R u45 Z2310 45),(R (R Z4979 u26 26) u90 90),Z7526⟩⟩,⟨⟨(R u72 Z184 72),Z1466,(R u113 Z2726 113),(R (R Z5607 u26 26) u90 90)⟩,⟨Z593,(R u38 Z1742 38),(R u109 Z3147 109),(R Z6819 u88 88)⟩,⟨Z996,(R u72 Z2094 72),Z3672,Z7085⟩,⟨Z1149,(R u45 Z2330 45),(R (R Z5052 u62 62) u126 126),Z7611⟩⟩,⟨⟨(R u72 Z328 72),Z1576,Z2834,(R (R (R (R Z5645 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u109 Z659 109),Z1863,Z3261,(R (R Z6905 u70 70) u88 88)⟩,⟨Z1023,(R u43 Z2222 43),Z3760,(R Z7399 u88 88)⟩,⟨Z1189,(R Z2483 u80 80),(R (R Z5301 u62 62) u126 126),(R Z7659 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7750,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1360,(R u49 Z2579 49),(R (R Z5432 u26 26) u90 90)⟩,⟨(R u65 Z446 65),Z1606,(R Z2888 u88 88),(R (R Z5809 u62 62) u126 126)⟩,⟨(R u16 Z783 16),Z2012,Z3335,(R Z6964 u70 70)⟩,⟨(R Z1094 u81 81),(R u60 (R u43 Z2252 43) 60),Z3881,Z7457⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7819,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u60 Z1423 60),(R Z2678 u124 124),(R (R Z5575 u62 62) u126 126)⟩,⟨(R u107 Z548 107),(R u16 Z1639 16),(R Z3047 u124 124),(R Z6476 u88 88)⟩,⟨(R Z983 u81 81),(R u38 Z2052 38),Z3546,(R Z7004 u70 70)⟩,⟨Z1110,(R u109 Z2315 109),(R (R Z4985 u26 26) u90 90),Z7563⟩⟩,⟨⟨Z191,Z1496,(R (R Z2781 u102 102) u126 126),(R (R Z5619 u26 26) u90 90)⟩,⟨Z607,(R (R Z1779 u97 97) u102 102),Z3211,(R Z6826 u88 88)⟩,⟨Z1000,(R u109 (R u107 Z2129 107) 109),Z3684,(R Z7114 u88 88)⟩,⟨Z1154,(R u109 (R u78 Z2359 78) 109),(R (R Z5222 u26 26) u90 90),Z7629⟩⟩,⟨⟨(R u72 Z332 72),Z1584,Z2847,(R (R (R (R Z5652 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u78 Z703 78),Z1880,(R u60 Z3269 60),(R (R Z6934 u70 70) u88 88)⟩,⟨(R Z1036 u88 88),(R u107 Z2229 107),Z3823,(R Z7411 u88 88)⟩,⟨(R Z1195 u88 88),(R u113 Z2507 113),Z5328,(R Z7669 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7759,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1385,(R u113 Z2617 113),(R (R Z5479 u62 62) u126 126)⟩,⟨(R u78 Z492 78),Z1611,(R u113 Z2928 113),(R (R Z5848 u62 62) u126 126)⟩,⟨Z921,Z2021,Z3382,(R (R Z6972 u70 70) u88 88)⟩,⟨Z1098,(R u107 Z2273 107),Z3885,Z7485⟩⟩,⟨⟨⟨(R u72 Z172 72),Z7845,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1444,(R u113 Z2708 113),(R (R Z5592 u26 26) u90 90)⟩,⟨(R u107 Z557 107),Z1655,(R u60 Z3065 60),(R Z6781 u88 88)⟩,⟨(R Z988 u81 81),(R u38 Z2060 38),Z3585,(R Z7018 u70 70)⟩,⟨Z1114,(R u109 Z2321 109),(R (R Z4990 u26 26) u90 90),(R Z7571 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1519,Z2787,(R (R Z5624 u26 26) u90 90)⟩,⟨(R Z616 u80 80),(R u43 Z1789 43),Z3236,Z6861⟩,⟨Z1004,Z2175,Z3712,Z7133⟩,⟨Z1160,(R u45 (R u43 Z2394 43) 45),(R (R Z5241 u26 26) u90 90),(R Z7646 u88 88)⟩⟩,⟨⟨(R u72 Z336 72),Z1588,Z2856,(R (R Z5736 u62 62) u126 126)⟩,⟨(R (R u78 Z720 78) u80 80),Z1886,(R u60 Z3281 60),(R Z6941 u70 70)⟩,⟨(R Z1041 u88 88),(R u107 Z2239 107),Z3831,Z7419⟩,⟨Z1202,(R u113 Z2515 113),(R (R Z5343 u26 26) u90 90),(R Z7681 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7693,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1224 u8 8),(R u113 Z2552 113),Z5352⟩,⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z1599,Z2868,(R (R Z5777 u62 62) u126 126)⟩,⟨(R u16 Z732 16),(R u45 (R u38 Z1892 38) 45),Z3299,(R Z6949 u70 70)⟩,⟨Z1071,(R u43 Z2244 43),Z3862,(R Z7429 u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7791,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1409,Z2660,(R (R Z5512 u26 26) u90 90)⟩,⟨Z512,Z1617,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z5868 u62 62) u126 126)⟩,⟨(R (R Z933 u81 81) u90 90),Z2044,Z3463,(R (R Z6978 u70 70) u88 88)⟩,⟨Z1103,(R u45 Z2300 45),Z4946,(R Z7507 u88 88)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z1461 u90 90) u124 124),(R u113 Z2719 113),(R (R Z5602 u26 26) u90 90)⟩,⟨(R u16 Z577 16),(R (R Z1676 u80 80) u88 88),(R u45 Z3121 45),(R Z6806 u88 88)⟩,⟨Z993,(R u72 Z2084 72),Z3654,(R Z7035 u70 70)⟩,⟨(R (R Z1144 u70 70) u88 88),(R u109 Z2327 109),(R (R Z5040 u62 62) u126 126),Z7593⟩⟩,⟨⟨Z300,(R (R Z1567 u90 90) u126 126),Z2822,(R (R (R (R Z5641 u26 26) u62 62) u90 90) u126 126)⟩,⟨(R u109 (R u78 Z653 78) 109),Z1847,Z3252,(R Z6892 u70 70)⟩,⟨Z1009,Z2204,Z3737,Z7268⟩,⟨Z1174,(R u109 (R u107 Z2421 107) 109),(R (R Z5283 u62 62) u126 126),(R Z7655 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7740,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R (R Z1302 u81 81) u90 90),(R u113 Z2556 113),Z5384⟩,⟨(R u65 Z434 65),Z1603,Z2878,(R (R Z5788 u62 62) u126 126)⟩,⟨(R Z773 u80 80),(R u38 Z1962 38),(R (R Z3312 u124 124) u126 126),(R Z6961 u70 70)⟩,⟨(R Z1090 u81 81),(R u43 Z2249 43),Z3868,Z7448⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7808,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1413,Z2673,Z5521⟩,⟨(R u107 Z542 107),Z1624,(R u43 Z3018 43),Z6012⟩,⟨Z967,Z2049,Z3519,(R Z6992 u70 70)⟩,⟨Z1107,(R u45 Z2312 45),(R (R Z4980 u26 26) u90 90),Z7535⟩⟩,⟨⟨(R u72 Z185 72),Z1477,Z2731,(R (R Z5608 u26 26) u90 90)⟩,⟨Z594,Z1772,(R u109 Z3150 109),(R Z6821 u88 88)⟩,⟨Z997,(R u72 Z2095 72),Z3675,Z7097⟩,⟨Z1150,(R u45 (R u38 Z2331 38) 45),(R (R Z5056 u62 62) u126 126),Z7614⟩⟩,⟨⟨(R u72 Z329 72),Z1577,Z2839,(R (R Z5646 u26 26) u90 90)⟩,⟨(R u109 Z660 109),Z1870,Z3262,(R Z6913 u70 70)⟩,⟨Z1025,(R u43 Z2223 43),Z3761,Z7401⟩,⟨Z1190,(R Z2484 u80 80),(R (R Z5308 u62 62) u126 126),(R Z7663 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7753,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1362,(R u113 Z2605 113),(R (R (R (R Z5441 u26 26) u62 62) u90 90) u126 126)⟩,⟨Z455,Z1607,(R Z2891 u88 88),(R (R Z5812 u62 62) u126 126)⟩,⟨(R u16 Z784 16),Z2017,Z3337,(R Z6967 u70 70)⟩,⟨Z1095,(R u107 Z2269 107),Z3882,Z7460⟩⟩,⟨⟨⟨Z141,Z7823,Z141,Z141⟩,(R u60 Z1432 60),(R Z2679 u124 124),(R (R Z5579 u62 62) u126 126)⟩,⟨(R u107 Z551 107),(R u16 Z1642 16),(R u60 Z3053 60),Z6549⟩,⟨(R Z984 u81 81),Z2054,Z3572,(R Z7005 u70 70)⟩,⟨Z1111,(R u109 Z2316 109),(R (R Z4986 u26 26) u90 90),(R Z7568 u88 88)⟩⟩,⟨⟨Z194,Z1497,(R (R Z2784 u102 102) u126 126),(R (R Z5620 u26 26) u90 90)⟩,⟨(R Z612 u80 80),(R (R Z1780 u97 97) u102 102),Z3232,Z6843⟩,⟨Z1001,(R u109 (R u107 Z2140 107) 109),Z3686,(R Z7117 u88 88)⟩,⟨Z1155,(R u109 (R u78 Z2362 78) 109),(R (R Z5236 u26 26) u90 90),Z7631⟩⟩,⟨⟨(R u72 Z333 72),Z1585,Z2851,(R (R Z5678 u62 62) u126 126)⟩,⟨(R u78 Z716 78),Z1881,(R u60 Z3270 60),(R Z6936 u70 70)⟩,⟨(R Z1037 u88 88),(R u107 Z2230 107),Z3826,Z7413⟩,⟨(R Z1197 u88 88),(R u113 Z2508 113),Z5329,(R Z7672 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z7762,(R Z87 u70 70),(R Z87 u70 70)⟩,Z1394,Z2628,(R (R Z5492 u62 62) u126 126)⟩,⟨(R u78 Z496 78),Z1612,(R u113 Z2934 113),(R (R Z5852 u62 62) u126 126)⟩,⟨Z925,Z2029,Z3433,(R (R Z6973 u70 70) u88 88)⟩,⟨Z1099,(R u107 Z2275 107),(R (R Z4924 u26 26) u90 90),Z7491⟩⟩,⟨⟨⟨(R u72 Z173 72),Z7850,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1445,(R u113 Z2712 113),(R (R Z5594 u26 26) u90 90)⟩,⟨(R u107 Z558 107),Z1658,(R u60 Z3067 60),Z6788⟩,⟨Z989,(R u38 Z2061 38),Z3591,(R Z7027 u70 70)⟩,⟨Z1115,(R u109 Z2322 109),Z4996,(R Z7574 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),Z1547,Z2795,(R (R Z5632 u26 26) u90 90)⟩,⟨(R Z617 u80 80),(R u107 Z1815 107),Z3237,Z6862⟩,⟨Z1005,Z2176,Z3716,Z7141⟩,⟨Z1163,(R u45 (R u43 Z2395 43) 45),(R (R Z5242 u26 26) u90 90),(R Z7647 u88 88)⟩⟩,⟨⟨Z340,Z1589,Z2858,(R (R Z5741 u62 62) u126 126)⟩,⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z1887,(R u60 Z3282 60),(R Z6942 u70 70)⟩,⟨Z1042,(R u107 Z2240 107),Z3858,Z7422⟩,⟨Z1205,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5347 u26 26) u90 90),(R Z7682 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14138 ok14138)
