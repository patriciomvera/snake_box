import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s34345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833403) (lf 8707746001783609655338) (lf 57349)) (node (lf 96218610196615) (lf 927825091356721168) (lf 96218610196615) (lf 96218610196615)) (node (lf 31339772715033) (lf 7084387480700872769566) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 8781388846397831544844) (lf 16711885001) (lf 16711885001))) (node (node (lf 79791760605869319544422404) (lf 3227925) (lf 936856480001851448) (lf 79791760605869319544422404)) (node (lf 129204227498123) (lf 1144052852273938448) (lf 129204227498123) (lf 129204227498123)) (node (lf 69823216705583) (lf 7822320301741961707564) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 6493992582353198022670) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3457353) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585063) (lf 109961766567966) (lf 61027123585063) (lf 61027123585063)) (node (lf 46734412161093) (lf 950373879711924232) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772246187) (lf 81367887446036) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122774184073) (lf 3359103) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816485367955) (lf 12482871354) (lf 102816485367955) (lf 102816485367955)) (node (lf 936862535504150670) (lf 7010555456314998652936) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528305913909) (lf 1071946878650122276) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1597575) (lf 114852675792889672658288700) (lf 1062946276330897456) (lf 1597575)) (node (lf 57727112241189) (lf 16912449552) (lf 57727112241189) (lf 57727112241189)) (node (lf 94300641405253634983526424) (lf 9372062969021915398174) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2056395) (lf 8781415867995595816972) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3211559) (lf 1098986069003108412) (lf 1006739467)) (node (lf 33538124898317) (lf 6198817661073102192664) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200686117039) (lf 7084369475098456277038) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369543845) (lf 936826793187803150) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436219409) (lf 3473749) (lf 5436219409) (lf 5436219409)) (node (lf 105015105904807) (lf 116559507521576) (lf 105015105904807) (lf 105015105904807)) (node (lf 57729796874309) (lf 5460866824533992112136) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1062930884510711828) (lf 1957999) (lf 1957999))) (node (node (lf 4228112399) (lf 12080930868) (lf 4228112399) (lf 4228112399)) (node (lf 64325524299827) (lf 136352864600136) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728707) (lf 1062924286098374664) (lf 1728707) (lf 1728707)) (node (lf 136905641074869) (lf 1062939680603734052) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630814725) (lf 115457138711701987074490430) (lf 8707800048277673082928) (lf 4630814725)) (node (lf 57728185999369) (lf 810742494416699408) (lf 57728185999369) (lf 57728185999369)) (node (lf 1126004372998078618) (lf 864783492532666408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14765719760) (lf 936825693676175372) (lf 14765719760) (lf 14765719760))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 8560172060188781084734) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 7600833261072361553944) (lf 130304007577771) (lf 130304007577771)) (node (lf 9371810785588483047582) (lf 9150449850652492824628) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66527500509225) (lf 8560226076996030562318) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190675) (lf 3228009) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 7674485120582419595272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040714415) (lf 8560054952304818077732) (lf 16040714415) (lf 16040714415))) (node (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 134702322573461) (lf 139654620758136) (lf 134702322573461) (lf 134702322573461)) (node (lf 729171) (lf 8707908112678497615880) (lf 729171) (lf 729171)) (node (lf 16712130791) (lf 1062940778772791334) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 97865125298226) (lf 9597689991)) (node (lf 1044931881915957384) (lf 1135006070465789968) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11658900736126696767540) (lf 6863008545114027376684) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1876163) (lf 7674728317161321299980) (lf 1876163) (lf 1876163))) (node (node (lf 81605370723245044590043146) (lf 3195197) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 34637904994347) (lf 7379562404179991855128) (lf 34637904994347) (lf 34637904994347)) (node (lf 70922862567473) (lf 9371846814931498893376) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712016041) (lf 765693304540315668) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268893331) (lf 3228021) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783081) (lf 113261777895476) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827885064449117683724) (lf 8560027915313891016712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986469257216176) (lf 7010564478907416199204) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 99517413499013) (lf 1144021520219095098) (lf 99517413499013) (lf 99517413499013)) (node (lf 135801968418983) (lf 9371720695450234617886) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 6272559594774731063308) (lf 2023575) (lf 2023575)) (node (lf 66527500640313) (lf 801734196187250730) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 155655) (lf 16980598971) (lf 8707908131370195288106) (lf 155655)) (node (lf 127005875364007) (lf 11274616848) (lf 127005875364007) (lf 127005875364007)) (node (lf 35737953542169) (lf 7600923336363444011038) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 747674507984289804) (lf 680011) (lf 680011))) (node (node (lf 110511187370119) (lf 3408159) (lf 114357799878712) (lf 110511187370119)) (node (lf 8633913991695816810658) (lf 95667712540696) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 69823216672799) (lf 1116987273641558060) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 747675607495917582) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473615) (lf 3457357) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 136350046027806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 954873085387358340) (lf 950367282910494732) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13429788191944845590572) (lf 81372450848788) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 972861642219094152) (lf 3473791) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6863008549520194945170) (lf 138550948364346) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 8707655911099364409352) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 9002866882067200196644) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1335443) (lf 139104664527069) (lf 936845484885508144) (lf 1335443)) (node (lf 31338833174537) (lf 1116979577059786768) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638710399019) (lf 7084324435803647606824) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 792710504258076684) (lf 1810525) (lf 1810525))) (node (node (lf 10403029131) (lf 3326247) (lf 1098992666072973372) (lf 10403029131)) (node (lf 26941055082509) (lf 7600770210677578252312) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200551866551) (lf 7600923345159537033262) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047274535) (lf 936826793187835918) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (node (lf 131404458746027) (lf 95669054717996) (lf 131404458746027) (lf 131404458746027)) (node (lf 99135754527527676485877828) (lf 6493884492663606050824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503584176538450182190) (lf 747687701855387684) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 104464276209814) (lf 12483584058) (lf 104464276209814) (lf 104464276209814)) (node (lf 33538930286629) (lf 14227767372) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 7231979435594699227144) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 8560054953404329705510) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221568645) (lf 140204511772862) (lf 9003074054247129382960) (lf 13221568645)) (node (lf 128104447402149) (lf 94563100622864) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738222026805) (lf 9150485872852442087464) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 1098955282677432332) (lf 843877) (lf 843877))) (node (node (lf 94567463469188) (lf 3162419) (lf 8781713133058793504830) (lf 94567463469188)) (node (lf 97318390243469) (lf 7379481339386699038744) (lf 97318390243469) (lf 97318390243469)) (node (lf 4362592317) (lf 7379562420672666271798) (lf 4362592317) (lf 4362592317)) (node (lf 13282196222757367775272) (lf 6493992585651732906004) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136283269) (lf 3178861) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189333009) (lf 109962840309806) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443769480) (lf 6272559592575707807752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960233) (lf 6567833613938326896676) (lf 16040960233) (lf 16040960233))) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (node (lf 134152566751380) (lf 6715371534432717832222) (lf 134152566751380) (lf 134152566751380)) (node (lf 679959) (lf 1098953084459974664) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 8560226090190170095654) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 3211529) (lf 1062947377185128498) (lf 10134610055)) (node (lf 58827831894059) (lf 1135012667535654928) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356244527) (lf 7600878308063751618604) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892547) (lf 8707800028486463782924) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3211583) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 9371810764144247308312) (lf 26941189316623) (lf 26941189316623)) (node (lf 96718788228421268288241712) (lf 9150512907644345892928) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 792714902304587796) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 139650057355316) (lf 12953460909) (lf 12953460909)) (node (lf 61028331806735) (lf 747672308961034248) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 855774093315080228) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113757855906) (lf 1116999922857476160) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1107989974220161190) (lf 9150368773764572102686) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 7674512144379207122956) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 1044928579018096682) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1106053) (lf 16846315707) (lf 801737494453698608) (lf 1106053)) (node (lf 8486322024707362447522) (lf 12214255632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 66524279119897) (lf 9371810767442782191646) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007643) (lf 6567806579146423091212) (lf 1007643) (lf 1007643))) (node (node (lf 110512261243017) (lf 3522847) (lf 129750962896952) (lf 110512261243017)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 106115691405495) (lf 9150539918246993887276) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443580645) (lf 792711603501269006) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175837705) (lf 3440975) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318524510351) (lf 95668786282536) (lf 97318524510351) (lf 97318524510351)) (node (lf 1630279) (lf 950356289404665892) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 1062930883168141332) (lf 16980484331) (lf 16980484331))) (node (node (lf 3959676955) (lf 1597456) (lf 3959676955) (lf 3959676955)) (node (lf 8929061901273685835922) (lf 113262583201856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 801715509052981256) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320661) (lf 8560226089090658467876) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 872488965) (lf 139105000063196) (lf 1098975073886765104) (lf 872488965)) (node (lf 26940786647049) (lf 864783491727163408) (lf 26940786647049) (lf 26940786647049)) (node (lf 94905178124558541550600218) (lf 9371729708147047514152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810645) (lf 8560081960708442816524) (lf 1810645) (lf 1810645))) (node (node (lf 11476787339) (lf 3244331) (lf 1099005860212703292) (lf 11476787339)) (node (lf 59926672416781) (lf 7822176175558769311768) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015642808479) (lf 9371846805035894243374) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638257863) (lf 1098956382189092878) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614661) (lf 7231754255613330292744) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718443) (lf 8707610890496253411364) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579601) (lf 12885450816) (lf 2080579601) (lf 2080579601)) (node (lf 64325255864357) (lf 116562057658446) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 7674728314962298044424) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 792724802472640550) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074183301) (lf 70927023841401) (lf 855781789896474674) (lf 11074183301)) (node (lf 97318121808009) (lf 1144008871808172048) (lf 97318121808009) (lf 97318121808009)) (node (lf 68723570860085) (lf 6715398563727063498796) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 936825693676208140) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3408183) (lf 1062957272789778500) (lf 1171471)) (node (lf 792728653582860428) (lf 810731500911099928) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 70922862583865) (lf 9298023804341949300790) (lf 70922862583865) (lf 70922862583865)) (node (lf 15638257833) (lf 7010501419716539875348) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416572945) (lf 136351119769646) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893197963) (lf 666607520231620616) (lf 13893197963) (lf 13893197963)) (node (lf 16040927409) (lf 7674638258362913259556) (lf 16040927409) (lf 16040927409))) (node (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638441930803) (lf 6715389548831227346974) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 6493893502061884063756) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 792726996932493354) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 127550328635448) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1117002666804314128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356211743) (lf 7084387488397454164012) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925283) (lf 9003056020057410568204) (lf 1925283) (lf 1925283))) (node (node (lf 927828394254614662) (lf 3547567) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61026184060943) (lf 9298275989428408090648) (lf 61026184060943) (lf 61026184060943)) (node (lf 12953567408) (lf 9298276011418640646208) (lf 12953567408) (lf 12953567408)) (node (lf 16040960235) (lf 9002803822876323872788) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3187075) (lf 12282159239) (lf 12282159239)) (node (lf 32439284441139) (lf 12214435894) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 747672313524437000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 1071946878650089508) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 139651063988300) (lf 1368103) (lf 1368103)) (node (lf 9076653868811560468630) (lf 810734799445983262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 6567779557548658819084) (lf 8120901657) (lf 8120901657)) (node (lf 136905708437736) (lf 936842186350624810) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1597573) (lf 70926889558077) (lf 96761050234928) (lf 1597573)) (node (lf 1384489) (lf 622608) (lf 1384489) (lf 1384489)) (node (lf 66524279021593) (lf 9371873817837565493278) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056413) (lf 7231889365801174908940) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 936856480001851452) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 116558433779736) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691372719) (lf 6862999539014284247086) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676933) (lf 801718803024461838) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 3244369) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403519221927) (lf 105564391079976) (lf 131403519221927) (lf 131403519221927)) (node (lf 15503843527) (lf 129756532932668) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 8560172037099036901396) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627475) (lf 13087473688) (lf 12550627475) (lf 12550627475)) (node (lf 31339638579221) (lf 139650862661696) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712335) (lf 1062924286098341896) (lf 1712335) (lf 1712335)) (node (lf 139104933028069) (lf 9003056033251550101540) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483134469) (lf 70927023726655) (lf 8560172052492199690288) (lf 2483134469)) (node (lf 57727112224777) (lf 954855485616750608) (lf 57727112224777) (lf 57727112224777)) (node (lf 102816351084699) (lf 9150404808059149271080) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 801717703512834060) (lf 1040479) (lf 1040479))) (node (node (lf 1155085) (lf 3375405) (lf 129750962896956) (lf 1155085)) (node (lf 59927477723149) (lf 6862963498122637312024) (lf 59927477723149) (lf 59927477723149)) (node (lf 7084410014100092207262) (lf 7084369478396991160372) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16577781927) (lf 855762003116408846) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182836929063844724740) (lf 3228003) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781442908838841073806) (lf 116559775957036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035269) (lf 630578723212591112) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911055) (lf 765702100364902436) (lf 16040911055) (lf 16040911055))) (node (node (lf 303139) (lf 1335372) (lf 303139) (lf 303139)) (node (lf 64325524299797) (lf 136353669906516) (lf 64325524299797) (lf 64325524299797)) (node (lf 8117540287063797563540) (lf 8707800026287440527368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147447) (lf 1044926379994841126) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1105927) (lf 3162371) (lf 1044932977064640562) (lf 1105927)) (node (lf 792726454291169416) (lf 1116988373152940048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 68723839311917) (lf 9150368781461153497132) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 1098955282677465100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3277113) (lf 1098992666878574672) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 9371756720948718764056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 35738222010417) (lf 900825483691229248) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241481) (lf 9002749779680795328532) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681342992) (lf 102266661453876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928820162573) (lf 6567779555349635563528) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906513073) (lf 9002803831672416895012) (lf 15906513073) (lf 15906513073))) (node (node (lf 95119098552453) (lf 864791194952532022) (lf 95119098552453) (lf 95119098552453)) (node (lf 93696104730989123407855638) (lf 7600833264370896437278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 8559928838321111941132) (lf 1728711) (lf 1728711)) (node (lf 70926621122617) (lf 8707655929791062081578) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 40134926016521) (lf 3162383) (lf 8590426168) (lf 40134926016521)) (node (lf 96218878664843) (lf 1135020364117164048) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823350956063) (lf 9150449846254446313516) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 1062926486464200716) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 3342661) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770743823) (lf 98966650126366) (lf 34637770743823) (lf 34637770743823)) (node (lf 1614019) (lf 1117009263874179148) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 7010564470111323176980) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677893641) (lf 3416479) (lf 1677893641) (lf 1677893641)) (node (lf 92487031319405306755432466) (lf 138550679928886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967695) (lf 7231889363602151653384) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 882795691481989156) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 774702701744422928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66524279136309) (lf 9297969747952281223198) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564368537) (lf 7231862344203410636812) (lf 14564368537) (lf 14564368537)) (node (lf 136905574121688) (lf 1098971775351881770) (lf 136905574121688) (lf 136905574121688)))))) (node (node (node (node (node (lf 90117) (lf 17114833147) (lf 882798994043469866) (lf 90117)) (node (lf 127005338443943) (lf 954846689523597328) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524279136297) (lf 9371783745845017919518) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564270233) (lf 9002749775282748817420) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869320014209030) (lf 3277077) (lf 1062957271447273528) (lf 79791760605869320014209030)) (node (lf 102816082649227) (lf 86871619387416) (lf 102816082649227) (lf 102816082649227)) (node (lf 69823216705567) (lf 9150485875051465343020) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 6567779558648170446862) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973577) (lf 3375437) (lf 1140973577) (lf 1140973577)) (node (lf 61026049777679) (lf 10603823134) (lf 61026049777679) (lf 61026049777679)) (node (lf 97926681079912863791333380) (lf 950349690724188172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234301610) (lf 855765297222058004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84122707067016) (lf 3383707) (lf 84122707067016) (lf 84122707067016)) (node (lf 133603213615283) (lf 113262180548666) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071971074416656526) (lf 7231916385199915925512) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727329300565) (lf 1098968476816998436) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1204363) (lf 114852675792889672121417788) (lf 96765613637680) (lf 1204363)) (node (lf 31339370061863) (lf 17046683664) (lf 31339370061863) (lf 31339370061863)) (node (lf 94300641436780481642561560) (lf 6420241649148895789096) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1663131) (lf 9002776796880513089548) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3227943) (lf 107760730013756) (lf 2885787659)) (node (lf 59927477723179) (lf 6346391613663047041048) (lf 59927477723179) (lf 59927477723179)) (node (lf 140200686117023) (lf 7084387489496965791790) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074085041038983332) (lf 1062927584633225230) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 136350717116456) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 1098959681529741332) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86441664369572064459407374) (lf 13087703092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 29140480991253) (lf 138551887888456) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 1071931485487333384) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 1071946879858491428) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9463472261) (lf 115457101795695841518534718) (lf 936845488106897456) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 819749693805658128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1126004372998013082) (lf 9150449844055423057960) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1802456) (lf 1044912086343680012) (lf 1802456) (lf 1802456))) (node (node (lf 9887797121270128132100) (lf 3244337) (lf 8707746012778725933118) (lf 9887797121270128132100)) (node (lf 95119232770189) (lf 7822194189957278826520) (lf 95119232770189) (lf 95119232770189)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 936826796409225230) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117110136283283) (lf 3260777) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622125) (lf 100067235512366) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769540) (lf 8707502788712033533960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773485231) (lf 8707628904894762926116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 1044909888931430408) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 1071947978161750054) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 8707718984583891894322) (lf 10134560903)) (node (lf 1044931881915941000) (lf 900825483422728208) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 11658900736126696718380) (lf 7084369473998944649260) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1876131) (lf 8707745985290935238668) (lf 1876131) (lf 1876131))) (node (node (lf 81605370723245044590043142) (lf 3244349) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 26941189349391) (lf 864774696439644184) (lf 26941189349391) (lf 26941189349391)) (node (lf 4362543153) (lf 1116998268757835840) (lf 4362543153) (lf 4362543153)) (node (lf 15638012073) (lf 7231889370199221420052) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671562903) (lf 3277173) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 116560312827956) (lf 11879702697) (lf 11879702697)) (node (lf 100344827939109294114947084) (lf 8707601867903835865096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723101360) (lf 9002812838871671652388) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015642742935) (lf 6862972508620426952734) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 6493920523659648335884) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 113643749955258445950943320) (lf 8707664936990316838954) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 548871) (lf 17114816755) (lf 9003074050948594499626) (lf 548871)) (node (lf 127005338427527) (lf 11543085072) (lf 127005338427527) (lf 127005338427527)) (node (lf 66524816023605) (lf 7822284265248361283614) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007699) (lf 8707610877302113878028) (lf 1007699) (lf 1007699))) (node (node (lf 92919001325701) (lf 3440927) (lf 1062977062656868408) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 98966247473176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823216607263) (lf 1144008871808434220) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 8781397854696597929998) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957263) (lf 3490125) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 138549069316126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1026930679425286276) (lf 1044951121422778380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429720636300764741676) (lf 855765297222090772) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118757524684936) (lf 3506559) (lf 118757524684936) (lf 118757524684936)) (node (lf 8929061901273753084066) (lf 139650460008506) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523156041) (lf 792708309798223880) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 8707745998485074772004) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1597587) (lf 1139548161054703836) (lf 1044931877553012784) (lf 1597587)) (node (lf 57728185999399) (lf 1134993975837704208) (lf 57728185999399) (lf 57728185999399)) (node (lf 33539064487979) (lf 774711499985092648) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 7010555458514021908492) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476770955) (lf 3457321) (lf 114357799878716) (lf 11476770955)) (node (lf 59926672416805) (lf 6420223625954293252120) (lf 59926672416805) (lf 59926672416805)) (node (lf 105015911243935) (lf 9150449847353957941294) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449927719) (lf 1044913185855340558) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 131403384971407) (lf 98967589650476) (lf 131403384971407) (lf 131403384971407)) (node (lf 99135164195684672269221896) (lf 6567671468958578475016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13503516619794991923246) (lf 747687702123823140) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 104464276209806) (lf 13087752250) (lf 104464276209806) (lf 104464276209806)) (node (lf 33538930286613) (lf 16643981388) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 7674701293364533772296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513076) (lf 792724797640802342) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 10000375941) (lf 140204511707326) (lf 1062946277673500720) (lf 10000375941)) (node (lf 97318121824393) (lf 927836086473162768) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738222026797) (lf 9298059825442386935848) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 76974404337676) (lf 876645) (lf 876645))) (node (node (lf 11543879818) (lf 3195187) (lf 8707800059272789360708) (lf 11543879818)) (node (lf 130304007577765) (lf 7600842268271616311320) (lf 130304007577765) (lf 130304007577765)) (node (lf 70922862583869) (lf 864791189114060854) (lf 70922862583869) (lf 70922862583869)) (node (lf 13282196222757233557544) (lf 6567779561946705330196) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 810731505810817156) (lf 3195245) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737416622097) (lf 11677564974) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262142083443753096) (lf 666607515668217864) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960209) (lf 792723698129174564) (lf 16040960209) (lf 16040960209))) (node (node (lf 29140078370853) (lf 17047249022) (lf 29140078370853) (lf 29140078370853)) (node (lf 1098977826827436180) (lf 7600815249972386922526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974919) (lf 6051171644292049518604) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 936839990548758566) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3227913) (lf 104457765879864) (lf 11208351879)) (node (lf 58827831861259) (lf 1144019866924613648) (lf 58827831861259) (lf 58827831861259)) (node (lf 35738356244511) (lf 7822239236948668891180) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892515) (lf 8781587004781436207116) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955783) (lf 3244351) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026184060967) (lf 7822320290746845429784) (lf 61026184060967) (lf 61026184060967)) (node (lf 12953567408) (lf 9371873836529263165504) (lf 12953567408) (lf 12953567408)) (node (lf 7449976939) (lf 7231916391796985692180) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159251) (lf 3424633) (lf 12282159251) (lf 12282159251)) (node (lf 12953460905) (lf 102266795671606) (lf 12953460905) (lf 12953460905)) (node (lf 61028197523471) (lf 7674593206973476683784) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679219) (lf 936838887815708708) (lf 7852679219) (lf 7852679219))) (node (node (lf 8412490009117514285188) (lf 1135014321366990912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1107989974220161174) (lf 9297942726354516951070) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 6125057699778824273932) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 1062942977796014122) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 801737494722134064) (lf 1138821)) (node (lf 8486285992611741450374) (lf 12482723856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35737953443865) (lf 9371846796239801221150) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608356753915930) (lf 765688906225369100) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 756688309476966532) (lf 3178789) (lf 1062953972912341052) (lf 756688309476966532)) (node (lf 26941055131685) (lf 109961363914776) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691405487) (lf 9298276000423524368428) (lf 106115691405487) (lf 106115691405487)) (node (lf 15638241477) (lf 792711603769704462) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3457359) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221931) (lf 98967321215016) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302198343) (lf 116009483075620) (lf 5302198343) (lf 5302198343)) (node (lf 15906726061) (lf 1071938082557100052) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671579283) (lf 98959536447504) (lf 10671579283) (lf 10671579283)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 74770817679368) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905641320629) (lf 8707800041680603316260) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2483101701) (lf 1139548161054703836) (lf 96765613670448) (lf 2483101701)) (node (lf 57727649128485) (lf 900812289282998288) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911276715) (lf 6715425583125804515368) (lf 105015911276715) (lf 105015911276715)) (node (lf 2072797) (lf 8707655913298387664908) (lf 2072797) (lf 2072797))) (node (node (lf 13624270987) (lf 3260715) (lf 127551939608636) (lf 13624270987)) (node (lf 33538124849165) (lf 9150341748868272947224) (lf 33538124849165) (lf 33538124849165)) (node (lf 140200551833775) (lf 9150512897748741242926) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638257831) (lf 78073915998222) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 131404458745999) (lf 109962706092076) (lf 131404458745999) (lf 131404458745999)) (node (lf 110514274869385) (lf 7674476113383164837896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 747687706687225892) (lf 16040943823) (lf 16040943823))) (node (node (lf 4362330137) (lf 13087801408) (lf 4362330137) (lf 4362330137)) (node (lf 64325255864341) (lf 136353267253326) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 8707745983091911983112) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040562678857908) (lf 801731997163995174) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221666949) (lf 70927023841345) (lf 1098976173398360114) (lf 13221666949)) (node (lf 128104984289445) (lf 810743593928343568) (lf 128104984289445) (lf 128104984289445)) (node (lf 68723570860077) (lf 6862972516317008347180) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 1044912086343712780) (lf 942183) (lf 942183))) (node (node (lf 43431850270731) (lf 3424567) (lf 1098986069808808004) (lf 43431850270731)) (node (lf 1062946280693907620) (lf 7822230218754297856024) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362592305) (lf 9371810780636921724982) (lf 4362592305) (lf 4362592305)) (node (lf 136904835915977) (lf 7231862348601457147924) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087049461892) (lf 3211631) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 91880723694654925561987088) (lf 138550143057966) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1053955576127045770) (lf 6125057697579801018376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040730801) (lf 8560081973902582349860) (lf 16040730801) (lf 16040730801))) (node (node (lf 88255274414891845003001860) (lf 94568939356204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 639588116658765836) (lf 1777863) (lf 1777863)) (node (lf 70926621139049) (lf 7231916403891613597738) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 1122313) (lf 3195149) (lf 129749620326456) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1135017065582231568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823350956087) (lf 7379535393577343860780) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990851) (lf 1044912087954685964) (lf 1990851) (lf 1990851))) (node (node (lf 927837190347636870) (lf 3178821) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 34637770743847) (lf 92369580261406) (lf 34637770743847) (lf 34637770743847)) (node (lf 12953567408) (lf 9372062987713613070400) (lf 12953567408) (lf 12953567408)) (node (lf 16846266603) (lf 792714906867990548) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 113261912113206) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 6494019600652427411464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 1098968476816965668) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 1144052856904466556) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953558581) (lf 7600869293167915466782) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777877) (lf 738667308461096972) (lf 1777877) (lf 1777877)) (node (lf 136905708437720) (lf 1044928579018129450) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1138823) (lf 70926889492541) (lf 855780690384846896) (lf 1138823)) (node (lf 26940786663461) (lf 13825064976) (lf 26940786663461) (lf 26940786663461)) (node (lf 94298575369917379513745432) (lf 9150539910550412492830) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810587) (lf 7674611223571009454092) (lf 1810587) (lf 1810587))) (node (node (lf 900812294652502150) (lf 3309861) (lf 1044942872669356092) (lf 900812294652502150)) (node (lf 33538124898341) (lf 136349643374616) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691372703) (lf 7084360467899201519662) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676901) (lf 8781451897892126474254) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473609) (lf 3375445) (lf 3288473609) (lf 3288473609)) (node (lf 105015240155279) (lf 109962437656616) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165191) (lf 129749620613180) (lf 13893165191) (lf 13893165191)) (node (lf 16980484269) (lf 8781532965983954173972) (lf 16980484269) (lf 16980484269))) (node (node (lf 12550627467) (lf 878304192119652376) (lf 12550627467) (lf 12550627467)) (node (lf 64325255864371) (lf 13422395464) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712329) (lf 882780298319200264) (lf 1712329) (lf 1712329)) (node (lf 139104933028053) (lf 1044925282094219300) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630618117) (lf 115457138711704186634747998) (lf 8707746005082144538672) (lf 4630618117)) (node (lf 31339370061833) (lf 1116985074618007568) (lf 31339370061833) (lf 31339370061833)) (node (lf 138001260109995) (lf 9371765736944066543656) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 76969840934924) (lf 778271) (lf 778271))) (node (node (lf 42334217707533) (lf 3457327) (lf 130850474541116) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 7084324427007554584600) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9371810785588751548590) (lf 9150404814656219037748) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15503777959) (lf 7674728318260832927758) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 3309923) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715651726) (lf 136350985551916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 6493893499862860808200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 765702100633337892) (lf 16040911023) (lf 16040911023))) (node (node (lf 319523) (lf 1597516) (lf 319523) (lf 319523)) (node (lf 64324987297813) (lf 138552693194836) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 8781587002582412951560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800631) (lf 1062940778772758566) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1062947375842558002) (lf 1006706695)) (node (lf 1044931881915957412) (lf 1135002771930857488) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 76974404370444) (lf 1892581) (lf 1892581))) (node (node (lf 43433863553039) (lf 3391803) (lf 9003074085033454960744) (lf 43433863553039)) (node (lf 1062946280693858444) (lf 7084369463003828371480) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4362575929) (lf 7600959383852160712768) (lf 4362575929) (lf 4362575929)) (node (lf 15638241449) (lf 738671711339446292) (lf 15638241449) (lf 15638241449))) (node (node (lf 3691192343) (lf 3482023) (lf 3691192343) (lf 3691192343)) (node (lf 11215908654132681310224) (lf 105565196386356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 59928551661581) (lf 738665109437841416) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638077617) (lf 792723702961012772) (lf 15638077617) (lf 15638077617))) (node (node (lf 125905692598437) (lf 900827140340645946) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015642841255) (lf 7822194193255813709854) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 8707502790911056789516) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 8781442906086034505770) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 40134926082057) (lf 3293455) (lf 1062953972912341048) (lf 40134926082057)) (node (lf 129204361732267) (lf 1117009263874179088) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638576148511) (lf 9371810775139363586092) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315726437) (lf 1098955283483230220) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3375433) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585067) (lf 100066161770526) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630403) (lf 9298276019115222040654) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 7231925398996240449556) (lf 16040943819) (lf 16040943819))) (node (node (lf 3825410069) (lf 3441021) (lf 3825410069) (lf 3825410069)) (node (lf 102816619602099) (lf 139650191573046) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 7674611221371986198536) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415253) (lf 936838887815741476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811120682653817520134) (lf 864774695634010128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35737953558569) (lf 6863008537417445982238) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777865) (lf 7674584201973245181964) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 93467078787114) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 155653) (lf 16980599027) (lf 8707800044979138199594) (lf 155653)) (node (lf 127005875314855) (lf 1116976278524854288) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524279136281) (lf 7379562407478526738462) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 738667313292935180) (lf 16711884953) (lf 16711884953))) (node (node (lf 79791760605869320014209028) (lf 3277079) (lf 107760730013752) (lf 79791760605869320014209028)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (node (lf 34638307647519) (lf 9298059827641410191404) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 738668408241160206) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854089) (lf 3391821) (lf 26939175854089) (lf 26939175854089)) (node (lf 61027123585039) (lf 113260301500446) (lf 61027123585039) (lf 61027123585039)) (node (lf 97926681115943859833552900) (lf 950356287794053132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 1062930883168108564) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 3408255) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 133603213631667) (lf 116560715481146) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416623758) (lf 7674638242969750470664) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727329169461) (lf 90168543903780) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335435) (lf 114852565098911132447113276) (lf 855780690384879664) (lf 1335435)) (node (lf 26940786663433) (lf 774706000279355408) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531963) (lf 6641602578033813061672) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 765688911057207308) (lf 2056347) (lf 2056347))) (node (node (lf 2885804043) (lf 3260711) (lf 1044949469739221052) (lf 2885804043)) (node (lf 59926403964941) (lf 6420178589958019465240) (lf 59926403964941) (lf 59926403964941)) (node (lf 105015911309487) (lf 9371783754641110941742) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 1071934784022183950) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3359063) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 138549740404776) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 6124949611188743929864) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291535) (lf 6272640672762163413028) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 105014031999119) (lf 12215148598) (lf 105014031999119) (lf 105014031999119)) (node (lf 64324987412517) (lf 139651399532616) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 1098953083654209544) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 1098968477622763556) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000343173) (lf 140204578824383) (lf 8707908134668730171440) (lf 10000343173)) (node (lf 97318121824421) (lf 864785690750451728) (lf 97318121824421) (lf 97318121824421)) (node (lf 1126002723126591642) (lf 9298023796645367906344) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1802448) (lf 1062926485121597452) (lf 1802448) (lf 1802448))) (node (node (lf 94567463469188) (lf 3309873) (lf 8560226103384309628990) (lf 94567463469188)) (node (lf 130303739125925) (lf 9150359763266782461976) (lf 130303739125925) (lf 130303739125925)) (node (lf 35738356260921) (lf 7084387493895012302902) (lf 35738356260921) (lf 35738356260921)) (node (lf 13282128667113555558440) (lf 8707908115977032499214) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190661) (lf 3309929) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941189365777) (lf 102266258800686) (lf 26941189365777) (lf 26941189365777)) (node (lf 7969930299079227113608) (lf 9002650693891923230728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452463) (lf 8781415881189735350308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1400995) (lf 16644595832) (lf 1400995) (lf 1400995)) (node (lf 99517749035156) (lf 6420223629252828135454) (lf 99517749035156) (lf 99517749035156)) (node (lf 680007) (lf 9003074032256896827400) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 1098969576328626214) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 8560172053591711318066) (lf 11208302727)) (node (lf 1400875) (lf 927847081589604368) (lf 1400875) (lf 1400875)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 882782501369053196) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3277117) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060971) (lf 9150449835259330035736) (lf 61026184060971) (lf 61026184060971)) (node (lf 70922862534705) (lf 1135012667535753280) (lf 70922862534705) (lf 70922862534705)) (node (lf 136904835670185) (lf 6567833605142233874452) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 12953460911) (lf 136351522422836) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114897932) (lf 738665114269679624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857454665904) (lf 801730902215770148) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 125906229436549) (lf 107215269232704) (lf 125906229436549) (lf 125906229436549)) (node (lf 135802505322663) (lf 7084333437505344225310) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 666609714423037964) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 93462515351594) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 1062942979138617386) (lf 155659)) (node (lf 127005875298439) (lf 11677319184) (lf 127005875298439) (lf 127005875298439)) (node (lf 31339638497305) (lf 9150449838557864919070) (lf 31339638497305) (lf 31339638497305)) (node (lf 679963) (lf 747674512547692556) (lf 679963) (lf 679963))) (node (node (lf 110511187370117) (lf 3473695) (lf 1071986461069115448) (lf 110511187370117)) (node (lf 8633913990596238000266) (lf 100065759117336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 96111964126363120197550110) (lf 7822347323339725979692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778560549) (lf 765690006005432334) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3359055) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524510375) (lf 139648580960286) (lf 97318524510375) (lf 97318524510375)) (node (lf 8412670170696942895236) (lf 78073916186638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110016824868412175078228012) (lf 936830091722719252) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118757524668552) (lf 1335312) (lf 118757524668552) (lf 118757524668552)) (node (lf 8929043885775664726162) (lf 109964048269376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 801715504489578504) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676557187076642734132) (lf 8781532974780047196196) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 7158066364012550996100) (lf 139105000128748) (lf 1062946276330930224) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 783718697226534928) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576115755) (lf 6715398561528040243240) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 7231916387398939181068) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624254603) (lf 3162411) (lf 1062977062656868412) (lf 13624254603)) (node (lf 33538393350157) (lf 6715371531134182948888) (lf 33538393350157) (lf 33538393350157)) (node (lf 140200551866543) (lf 9298023799943902789678) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040927463) (lf 1062927584633257998) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (node (lf 105015105872015) (lf 100067101294636) (lf 105015105872015) (lf 105015105872015)) (node (lf 99135754527527676485877768) (lf 630578718380752904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503584176538449985582) (lf 7674593222366639472676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 104464276177038) (lf 12885426211) (lf 104464276177038) (lf 104464276177038)) (node (lf 64325524332597) (lf 16912449612) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762089264516544363790356) (lf 8560145008904202862600) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618382004) (lf 792724797909237798) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 11074117765) (lf 140204243271870) (lf 1098975074692530224) (lf 11074117765)) (node (lf 128104984289447) (lf 1116987273641295888) (lf 128104984289447) (lf 128104984289447)) (node (lf 68723839311931) (lf 9371873823335123632168) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 855760899175579660) (lf 942181) (lf 942181))) (node (node (lf 94567463469188) (lf 3227955) (lf 936856483223175236) (lf 94567463469188)) (node (lf 130304007577741) (lf 6715425574329711493144) (lf 130304007577741) (lf 130304007577741)) (node (lf 35738356228145) (lf 7600923349557583544374) (lf 35738356228145) (lf 35738356228145)) (node (lf 16712016103) (lf 738671706507608084) (lf 16712016103) (lf 16712016103))) (node (node (lf 954846693886673028) (lf 3244397) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 26941055115281) (lf 113261375242286) (lf 26941055115281) (lf 26941055115281)) (node (lf 5302231115) (lf 7674512142180183867400) (lf 5302231115) (lf 5302231115)) (node (lf 16040960177) (lf 792723698397610020) (lf 16040960177) (lf 16040960177))) (node (node (lf 88253503491431971867082756) (lf 878301994438541356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 134152566636692) (lf 9371702681051725103134) (lf 134152566636692) (lf 134152566636692)) (node (lf 974871) (lf 6124958620587021942796) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 1062940780115361830) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 107756703416376) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 109956263641104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823350956091) (lf 9150404810258172526636) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 936825696897597452) (lf 1990891) (lf 1990891))) (node (node (lf 113811198828687) (lf 3350935) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 9150485864056349065240) (lf 34637904994319) (lf 34637904994319)) (node (lf 12953567408) (lf 9150539929242110165056) (lf 12953567408) (lf 12953567408)) (node (lf 7315742763) (lf 8560081965106489327636) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 105565330604086) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100949364644900102929465414) (lf 8560036922513145774088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896947) (lf 1044925280483213348) (lf 7986896947) (lf 7986896947))) (node (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1107986125593821334) (lf 9371729702649489375262) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 6272631652368769122316) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 855777391849996330) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 7231925414389403238448) (lf 1204357)) (node (lf 8486322021408760414342) (lf 12885426192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66524816023593) (lf 9150512888952648220702) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810643) (lf 765688906493804556) (lf 1810643) (lf 1810643))) (node (node (lf 900803497552822404) (lf 3195173) (lf 1098982770468175932) (lf 900803497552822404)) (node (lf 33538393350187) (lf 10201169944) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691405471) (lf 9372062976718496792620) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241445) (lf 7674638246268285353998) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473613) (lf 3539279) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155303) (lf 100066832859176) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893181639) (lf 116010288382000) (lf 13893181639) (lf 13893181639)) (node (lf 139104127639725) (lf 1098959680723976212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671579275) (lf 107214866432016) (lf 10671579275) (lf 10671579275)) (node (lf 33538930286643) (lf 136352327729216) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027448521) (lf 936823494652919816) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 8707908128071660404772) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 139104597410012) (lf 7674701315354766327856) (lf 4630585349)) (node (lf 31338833158153) (lf 92364077334544) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015911211163) (lf 7084369471799921393704) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353237) (lf 9002803818478277361676) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476885643) (lf 3309867) (lf 1071986461069115452) (lf 11476885643)) (node (lf 59927477723173) (lf 9297915701458217795608) (lf 59927477723173) (lf 59927477723173)) (node (lf 140200551833759) (lf 9298086850338686091310) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911047) (lf 8560145012202737745934) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074117) (lf 3514795) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010555477762724118670) (lf 11543347244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455614601) (lf 8559919828922833928200) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943791) (lf 6494019616045590200356) (lf 16040943791) (lf 16040943791))) (node (node (lf 4362330129) (lf 13423108168) (lf 4362330129) (lf 4362330129)) (node (lf 33538661720085) (lf 138552290541646) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 882780302345797640) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 91263492096038) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 70927023808577) (lf 97865125265458) (lf 13221798021)) (node (lf 128104447385737) (lf 864786790262095888) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738221977645) (lf 7084333445201925619756) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 1062926485121630220) (lf 942187) (lf 942187))) (node (node (lf 43431850270727) (lf 3178809) (lf 8707908152260916215888) (lf 43431850270727)) (node (lf 8707655931444491223180) (lf 9150395792063801491480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 70922862583857) (lf 9298023806540972556346) (lf 70922862583857) (lf 70922862583857)) (node (lf 136904835915945) (lf 7674584206371291693076) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 954862087250813060) (lf 3244399) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11215908654132681343016) (lf 139649654702126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59928820162629) (lf 6272631650169745866760) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709713) (lf 8707655926492527198244) (lf 15906709713) (lf 15906709713))) (node (node (lf 88255274414894044026257412) (lf 878300895061114926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638441930791) (lf 7379472335485979164702) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 639588116927201292) (lf 2023641) (lf 2023641)) (node (lf 70926621139001) (lf 7674638261661448142890) (lf 70926621139001) (lf 70926621139001)))) (node (node (node (lf 22541666230281) (lf 3244301) (lf 130849266171960) (lf 22541666230281)) (node (lf 90068884532267569981440010) (lf 113254932774928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356146207) (lf 837764093791649836) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990819) (lf 8781713105571002810380) (lf 1990819) (lf 1990819))) (node (node (lf 927837191354310794) (lf 3195205) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 25841409253391) (lf 94568603549726) (lf 25841409253391) (lf 25841409253391)) (node (lf 1581232) (lf 9372081002112122585152) (lf 1581232) (lf 1581232)) (node (lf 15906726091) (lf 801722101290909716) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (node (lf 92487031319406406334308386) (lf 116560447045686) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644899552838074382) (lf 765686707202113544) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 90168543871012) (lf 16846315699) (lf 16846315699))) (node (node (lf 88858040197222780681601030) (lf 10200743952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 31339772813353) (lf 7822230222052832739358) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 738667308729532428) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521933528) (lf 1062942977796046890) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204359) (lf 68727329366077) (lf 936845484885475376) (lf 1204359)) (node (lf 31338833174565) (lf 14227767312) (lf 31338833174565) (lf 31338833174565)) (node (lf 94300641436780481776877608) (lf 9298113863140357341214) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403))) (node (node (lf 900812294652502148) (lf 3326245) (lf 1062957271447273532) (lf 900812294652502148)) (node (lf 24741897609229) (lf 138548666662936) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200686117047) (lf 810743595539005486) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443547845) (lf 78069352562702) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435957257) (lf 3391829) (lf 5435957257) (lf 5435957257)) (node (lf 131404458762415) (lf 11274911784) (lf 131404458762415) (lf 131404458762415)) (node (lf 8486430125394151096454) (lf 8590614588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127590573) (lf 9002893894868871446548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 837756402512576650) (lf 13087522846) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33538661834789) (lf 113263120072776) (lf 33538661834789) (lf 33538661834789)) (node (lf 696403) (lf 936823494652952584) (lf 696403) (lf 696403)) (node (lf 139104933028021) (lf 8781713118765142343716) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 2483200005) (lf 115457138711704186634616894) (lf 882802292578353200) (lf 2483200005)) (node (lf 57728186064937) (lf 1144006672784883728) (lf 57728186064937) (lf 57728186064937)) (node (lf 855786745484361882) (lf 7084387486198430908456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832836817) (lf 855760899175546892) (lf 14832836817) (lf 14832836817))) (node (node (lf 9887652990688889487364) (lf 3522863) (lf 134149009473596) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 7379472332187444281368) (lf 97318390292645) (lf 97318390292645)) (node (lf 9371810785588751548574) (lf 837768491838160948) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9076870068535266164902) (lf 8560172033800502018062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981059645083369476) (lf 3178857) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8781505959783715618958) (lf 138550008840236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502109321) (lf 639585917635510280) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718415) (lf 7231889378995314442276) (lf 17114718415) (lf 17114718415))) (node (node (lf 352291) (lf 13825761358) (lf 352291) (lf 352291)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 9002947931467330224136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130803) (lf 882796790993616934) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 1071954575231516722) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 98961147199504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11658630518499585720364) (lf 7084360466799689891884) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1925349) (lf 7674701295563557027852) (lf 1925349) (lf 1925349))) (node (node (lf 43433863667727) (lf 3522875) (lf 1062977063999078504) (lf 43433863667727)) (node (lf 1433647) (lf 9150404799263056248856) (lf 1433647) (lf 1433647)) (node (lf 70922862567481) (lf 9150485886046581620800) (lf 70922862567481) (lf 70922862567481)) (node (lf 136904835899561) (lf 747678906030800916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3691241495) (lf 3178869) (lf 3691241495) (lf 3691241495)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947140) (lf 738665109706276872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857723298000) (lf 801730897383931940) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 99517145063557) (lf 107214866579514) (lf 99517145063557) (lf 99517145063557)) (node (lf 105015642841239) (lf 9150359766565317345310) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 639588121490604044) (lf 2023623) (lf 2023623)) (node (lf 70926621024313) (lf 9002803834970951778346) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 79790579942186610048679940) (lf 3326223) (lf 1098982770468175928) (lf 79790579942186610048679940)) (node (lf 102815948431499) (lf 1135043453861691408) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823216705591) (lf 900814488574951468) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 666610814203101198) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973581) (lf 3408201) (lf 1140973581) (lf 1140973581)) (node (lf 61026049810447) (lf 102265185058846) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663171) (lf 950336496316022792) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 9002812830075578630164) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 3506557) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617462112403) (lf 105565599039546) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532684431) (lf 792708304966385672) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 1044925280483246116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88859811120685952352403462) (lf 900803493189845008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 2040025) (lf 8560027917512914272268) (lf 2040025) (lf 2040025)) (node (lf 8523849851) (lf 8560145027595900534826) (lf 8523849851) (lf 8523849851)))))) (node (node (node (node (node (lf 90119) (lf 16980599019) (lf 936842189572014122) (lf 90119)) (node (lf 100617059360903) (lf 10603446288) (lf 100617059360903) (lf 100617059360903)) (node (lf 35737953542185) (lf 864777994974527518) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 747674507715854348) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3359007) (lf 1062963868517138488) (lf 92919001325703)) (node (lf 6862972516324592599178) (lf 94568200896536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216672815) (lf 927836086473424940) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 3440973) (lf 44531361898505) (lf 44531361898505)) (node (lf 91276186993368266130636814) (lf 116558836432926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1026937276696404162) (lf 116007872462860) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68726792233005) (lf 1098959680723943444) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118757524684948) (lf 3441023) (lf 118757524684948) (lf 118757524684948)) (node (lf 133603213598867) (lf 136351925076026) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071970524325265550) (lf 8560081958509419560968) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 112434676557187077582389300) (lf 8707718976887310499876) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1597579) (lf 139105067245805) (lf 882802288551755824) (lf 1597579)) (node (lf 57727649128487) (lf 864777994168942608) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638710399027) (lf 6862963506918730334248) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126020867216195738) (lf 792710503989641228) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 9597722763) (lf 3309863) (lf 1062963868517138492) (lf 9597722763)) (node (lf 33538393350181) (lf 7084261376612771282968) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309471) (lf 7379562416274619760686) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449944167) (lf 882783596854083598) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904783) (lf 139649252048936) (lf 105015105904783) (lf 105015105904783)) (node (lf 57729796874249) (lf 6272523563778688778248) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 6494001601647080685604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87421510402190) (lf 13087719478) (lf 87421510402190) (lf 87421510402190)) (node (lf 64324987412501) (lf 13825065036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 74775381114888) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 765703200144965670) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074084997) (lf 140204511772910) (lf 1044931879163985968) (lf 11074084997)) (node (lf 92919941079177) (lf 900814488306286608) (lf 92919941079177) (lf 92919941079177)) (node (lf 9224227823600260169882) (lf 7822320299542938452008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1769680) (lf 1071933684510556172) (lf 1769680) (lf 1769680))) (node (node (lf 9463480452) (lf 3326257) (lf 936853184688291902) (lf 9463480452)) (node (lf 130303739125901) (lf 9297933715856727310360) (lf 130303739125901) (lf 130303739125901)) (node (lf 35738356260913) (lf 9371783759039157452854) (lf 35738356260913) (lf 35738356260913)) (node (lf 108807751456828358694338600) (lf 9003056021156922195982) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136316053) (lf 3342697) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 105564793733166) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560226109437932765320) (lf 639585922467348488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9372022478413690945710) (lf 765702105196740644) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 134152566751396) (lf 6641584558137745408030) (lf 134152566751396) (lf 134152566751396)) (node (lf 974931) (lf 1062924287440945160) (lf 974931) (lf 974931)) (node (lf 16577880247) (lf 91268055531558) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 8781532982476628590642) (lf 13355786375)) (node (lf 32438747504683) (lf 1116998268757737488) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356244535) (lf 819749695282135084) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 8560226075896518934540) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955787) (lf 3162431) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994343) (lf 9298023787849274884120) (lf 34637904994343) (lf 34637904994343)) (node (lf 8657575993) (lf 1144019866924712000) (lf 8657575993) (lf 8657575993)) (node (lf 9150634525732254580904) (lf 792714902036152340) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12282175639) (lf 3375481) (lf 12282175639) (lf 12282175639)) (node (lf 11879686313) (lf 138550545711156) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 6494001586253917896712) (lf 1695823) (lf 1695823)) (node (lf 129757943038128) (lf 90163980468260) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855784546461073558) (lf 7379481342685233922078) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 666609714691473420) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 936842186350592042) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816699) (lf 1098971776157646890) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 12080021520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 66524279119913) (lf 9298023791147809767454) (lf 66524279119913) (lf 66524279119913)) (node (lf 614427) (lf 6494019602851450667020) (lf 614427) (lf 614427))) (node (node (lf 110512261111941) (lf 3490079) (lf 1099008059235991608) (lf 110512261111941)) (node (lf 8633913991695749628042) (lf 102264782405656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 96114251527134608856891438) (lf 9150512896649229615148) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15906709733) (lf 8560054940210190172174) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957193) (lf 3408207) (lf 1140957193) (lf 1140957193)) (node (lf 105015240155307) (lf 94569274638376) (lf 105015240155307) (lf 105015240155307)) (node (lf 1026937276495052932) (lf 116008007237646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788191944442740780) (lf 1044916484390223892) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1269787) (lf 548880) (lf 1269787) (lf 1269787)) (node (lf 8929061900174174208146) (lf 12885524544) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 7674647250169005228040) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028083) (lf 882795695508586532) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1089541) (lf 139105000128732) (lf 1071953475719888944) (lf 1089541)) (node (lf 31339370061861) (lf 819747494782369808) (lf 31339370061861) (lf 31339370061861)) (node (lf 94905178124558541550665754) (lf 7379481348182792060968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 7674638245168773726220) (lf 8389369933) (lf 8389369933))) (node (node (lf 10403045515) (lf 3195179) (lf 1071984262045827132) (lf 10403045515)) (node (lf 59927477755949) (lf 7084306412609045069848) (lf 59927477755949) (lf 59927477755949)) (node (lf 140200551866527) (lf 9371810776238875213870) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577798375) (lf 1071934784022216718) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 102266124582956) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485861384) (lf 630578718649188360) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503584176538181550126) (lf 8560036937906308562980) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 855771350710796430) (lf 12886237248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339638464533) (lf 17046683724) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 855758704581525512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 8560081975002093977638) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13221601413) (lf 1148555360443678910) (lf 97860561862706) (lf 13221601413)) (node (lf 128104447402121) (lf 1135001672419213328) (lf 128104447402121) (lf 128104447402121)) (node (lf 33539064504365) (lf 6641611587432091074604) (lf 33539064504365) (lf 33539064504365)) (node (lf 827427) (lf 882782497342455820) (lf 827427) (lf 827427))) (node (node (lf 11543879812) (lf 3277107) (lf 8781713136357328388164) (lf 11543879812)) (node (lf 130303739076749) (lf 7084360455804573614104) (lf 130303739076749) (lf 130303739076749)) (node (lf 4362592313) (lf 9150449851752004452406) (lf 4362592313) (lf 4362592313)) (node (lf 15638257865) (lf 738671706776043540) (lf 15638257865) (lf 15638257865))) (node (node (lf 954862087250813074) (lf 3260781) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416605713) (lf 116559910174766) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772278987) (lf 8707529810309797806088) (lf 15772278987) (lf 15772278987)) (node (lf 16040927441) (lf 7231916400593078714404) (lf 16040927441) (lf 16040927441))) (node (node (lf 88255274414894044227608610) (lf 878304193461829676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1499191) (lf 6420241643651337650206) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 6272532573176966791180) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372063017957968363702) (lf 792726996664057898) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 114354578489400) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 954873077803057168) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356211759) (lf 9297978762848117375020) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925315) (lf 8707908114877520871436) (lf 1925315) (lf 1925315))) (node (node (lf 783713206178758790) (lf 3375425) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61027123601455) (lf 9298059816646293913624) (lf 61027123601455) (lf 61027123601455)) (node (lf 1581246) (lf 9298113881832055013440) (lf 1581246) (lf 1581246)) (node (lf 7449960491) (lf 8707655917696434176020) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 3473785) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8707610875103090622472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 1062939679261130788) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 136352529055820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1107989974220062870) (lf 7379508364282998194206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 6493992581253686394892) (lf 5973286937) (lf 5973286937)) (node (lf 1121531563521933528) (lf 882798990016872490) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1335429) (lf 70926889558125) (lf 8560090987698906873904) (lf 1335429)) (node (lf 8486322024707295297670) (lf 13422362640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66524816023577) (lf 9298086841542593069086) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810635) (lf 7010528436916257636364) (lf 1810635) (lf 1810635))) (node (node (lf 900812293645844612) (lf 3227941) (lf 104462195081276) (lf 900812293645844612)) (node (lf 26941055131661) (lf 113259898847256) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200686117051) (lf 6715425586424339398702) (lf 140200686117051) (lf 140200686117051)) (node (lf 16443613413) (lf 792711608333107214) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957261) (lf 3211601) (lf 5435957261) (lf 5435957261)) (node (lf 97318524477583) (lf 102265856147496) (lf 97318524477583) (lf 97318524477583)) (node (lf 15503794375) (lf 129749620514876) (lf 15503794375) (lf 15503794375)) (node (lf 16980484325) (lf 81372450881556) (lf 16980484325) (lf 16980484325))) (node (node (lf 12550660251) (lf 10939990040) (lf 12550660251) (lf 12550660251)) (node (lf 31339638579237) (lf 138551351017536) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 1044909887320424456) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576181) (lf 8781695104366632828964) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409392645) (lf 2089087) (lf 855780694814081072) (lf 1409392645)) (node (lf 57728185999397) (lf 927833887449874448) (lf 57728185999397) (lf 57728185999397)) (node (lf 138001528610987) (lf 7600878305864728363048) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 792710508821479436) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3326251) (lf 1099008059235991612) (lf 13624500363)) (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 140200551768223) (lf 9371873826633658515502) (lf 140200551768223) (lf 140200551768223)) (node (lf 16040911015) (lf 9002866869972572291086) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 3162467) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 113261241024556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147913) (lf 8707493781512778776584) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 6567806592340562624548) (lf 17114718439) (lf 17114718439))) (node (node (lf 4362280977) (lf 13423370312) (lf 4362280977) (lf 4362280977)) (node (lf 64325524299813) (lf 139651802185806) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406084) (lf 8560226073697495678984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 936839987327336486) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7231862348606289805445) (lf 70926889590849) (lf 855781789896507442) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 927837185984806928) (lf 128104984289417) (lf 128104984289417)) (node (lf 68723839311925) (lf 7600842279266732589100) (lf 68723839311925) (lf 68723839311925)) (node (lf 942147) (lf 1071933684510588940) (lf 942147) (lf 942147))) (node (node (lf 25840603766799) (lf 3211577) (lf 1062963869859545168) (lf 25840603766799)) (node (lf 1062946280693907596) (lf 9297969744653746339864) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8657575999) (lf 9371810782835944980538) (lf 8657575999) (lf 8657575999)) (node (lf 16712016101) (lf 8560027921910960783380) (lf 16712016101) (lf 16712016101))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 100067638165556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709681) (lf 8781442902787499622436) (lf 15906709681) (lf 15906709681))) (node (node (lf 99517413531813) (lf 878304194132918326) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638307680295) (lf 774706002426953758) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 7674485122781442850828) (lf 1777815) (lf 1777815)) (node (lf 70926621122665) (lf 8560081977201117233194) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 40133852274697) (lf 3293453) (lf 134148203708472) (lf 40133852274697)) (node (lf 102816082665643) (lf 1117005965339246608) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823350956079) (lf 9150422824656682041388) (lf 69823350956079) (lf 69823350956079)) (node (lf 8929278100447367282850) (lf 9003074034455920082956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927837191354310790) (lf 3227973) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 565315) (lf 1117002666804346952) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 801722101559345172) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301653) (lf 3391869) (lf 31337759301653) (lf 31337759301653)) (node (lf 92487031301390908245950482) (lf 136351656640566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858267791) (lf 765686707470549000) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 855774093315112996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952419553314) (lf 756688302966505488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 31339772813337) (lf 9150395795362336374814) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885013) (lf 7010501415318493364236) (lf 16711885013) (lf 16711885013)) (node (lf 136905708339416) (lf 1071950177185005610) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 1335431) (lf 114852675792889672658419804) (lf 1044931877552980016) (lf 1335431)) (node (lf 22542605918217) (lf 16643981328) (lf 22542605918217) (lf 22542605918217)) (node (lf 94300641436780481776877592) (lf 9298275992726942973982) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1728667) (lf 8707628891700623392780) (lf 1728667) (lf 1728667))) (node (node (lf 1138699) (lf 3162407) (lf 1071964470836232252) (lf 1138699)) (node (lf 59926403964965) (lf 139648178307096) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691307167) (lf 9297969756748374245422) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443547813) (lf 882783596854050830) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398537) (lf 3424597) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221903) (lf 113260972589096) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646665) (lf 5239505895649074839560) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 882786899415564308) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302559) (lf 11275624488) (lf 1302559) (lf 1302559)) (node (lf 33538661834773) (lf 116561655005256) (lf 33538661834773) (lf 33538661834773)) (node (lf 1745107) (lf 1044909887320457224) (lf 1745107) (lf 1745107)) (node (lf 136905641205941) (lf 9003074047650059616292) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630683653) (lf 115457138711704186097745982) (lf 8560226095687728234544) (lf 4630683653)) (node (lf 57727649128457) (lf 783720896249823248) (lf 57727649128457) (lf 57727649128457)) (node (lf 1126004372998078634) (lf 7379562412976084877352) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14765719760) (lf 882782497342423052) (lf 14765719760) (lf 14765719760))) (node (node (lf 9887797105876965343236) (lf 3178801) (lf 7674728344649111994430) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 774702703892070424) (lf 97318390292621) (lf 97318390292621)) (node (lf 9371810785588751483038) (lf 7822284277342989189172) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1908841) (lf 8707745986390446866446) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645284720644) (lf 3211625) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 639585917903945736) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718383) (lf 7674611236765148987428) (lf 17114718383) (lf 17114718383))) (node (node (lf 417827) (lf 13826023502) (lf 417827) (lf 417827)) (node (lf 134702322573477) (lf 138555109113976) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 936823497874341896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114800375) (lf 1044926379994873894) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1098976173398392882) (lf 2617368583)) (node (lf 1044928033423917192) (lf 1116991671687872528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 95509714830349899919687724) (lf 810742496027377708) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1990885) (lf 8707718963693170966540) (lf 1990885) (lf 1990885))) (node (node (lf 81605370723237347941498886) (lf 3178813) (lf 1099008060041363564) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 9150422813661565763608) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362575921) (lf 9298059838636526469184) (lf 4362575921) (lf 4362575921)) (node (lf 16712016073) (lf 765693304271880212) (lf 16712016073) (lf 16712016073))) (node (node (lf 84022336846697872777953286) (lf 3195253) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 12080218164) (lf 11879702701) (lf 11879702701)) (node (lf 100344237589254090412032012) (lf 7674584199774221926408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723297968) (lf 801730897652367396) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 125906229469349) (lf 954870335869190202) (lf 125906229469349) (lf 125906229469349)) (node (lf 100617327796375) (lf 9297933719155262193694) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 6051198665889813790732) (lf 1630359) (lf 1630359)) (node (lf 70926620893241) (lf 792727001495896106) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 104462195081272) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 1144050653250650128) (lf 129205167038635) (lf 129205167038635)) (node (lf 34638576082975) (lf 7600959372857044434988) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 8781316789903305113614) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 3424585) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770711055) (lf 105563719991326) (lf 34637770711055) (lf 34637770711055)) (node (lf 1613893) (lf 950356287525617672) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 801722106122747924) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410057) (lf 3539325) (lf 3825410057) (lf 3825410057)) (node (lf 133602945179827) (lf 109963645616186) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071971074416656582) (lf 792708305234821128) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727597867061) (lf 1062939679261163556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100617059377319) (lf 83567984181264) (lf 100617059377319) (lf 100617059377319)) (node (lf 66524816023607) (lf 9371765731446508404766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777817) (lf 8707601870102859120652) (lf 1777817) (lf 1777817)) (node (lf 8389615675) (lf 8707718980185845383210) (lf 8389615675) (lf 8389615675)))))))
set_option maxRecDepth 524288 in
private def p34345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ec115917b1af60bdc8be836306ca30a28becc5506d6308a8bdc74d1b7621fc0e086f7061e0a2c00980b103d635041b5830318a945ce6b5887f038236748b98db704a61a548ab81eb009a1d5c8b651739b3a45a48b9517989b62aea8b9cd950fb619f411586a922e61b0a8bbc4f900aa1a8428551758b4e16a46d884f900aa1a8428651739b2a1f6c33e89371a9a24fc42f895f0f1a169c2d48db122e313e402a86a10a1d45b6699916d1b6145be4b888aca2db36e48b5c55b05722cd28b2c7d91b7d24de43f81c100a224dc6dc869b03d607bc1298393077a0f0c6db8d9d1b1e36f433e916522d320646df5163914230ae4b988ca926f014443f8d95038224dc6998c2b07260ef41e18d9d1b1e36f440e81bf0ed61a0c8b281eb0cb6197434a8db70fb61e1c4ae885b113e23248b18d6b22d20dd4212842b1af602ac1465169879e0f4410883151b55458e0df822b07a6458a8b2c76b037e45946ca4c2b926e34cc028887f1b2a07040f781e70cf21a5434f82451b6e35ac6158d7b1b7a1f6c10c80c50d52029c6a09167a246456e44f885b127a1b0a615c87f0382014433881e7126e34cc0558363051524de615893705723672615d15b1af6014443f8d9507260ef41e18d9d1b1e36f415c881d037e1dac3418c2b22ae459610c824504a635ac6db83d30fb61e1c4ae885b113e23248b1c54b001300241bb4c2b9b7a363c43f8d95038236c42ad8c2b03d609141298d6b1b6e0f4c3ed8c6719121f0c1f685d70fe930ae43f8d950382196c32e869503be36dc615822b1ad60c348b0c21322bb006c145515b81460a9449b915d1b3924de028887f1b2a07040f786a10d3e36c46de855b126e3672881c5d707dd24de1d68c5e90ff070414882cb05920af46dc8d9d1a6635ec37680a322b624dc6d886a110fe07b410c824504a635ac6ca8db70d52440c6a6916102a619ec27c85a70b6a36f440e83ad0fb61e344af885f127e1b1c28f850aa2c306f409181291b1e10ac1e98273116225941ca88cd06e5440e6ca84f91b3a04c41d5850b0a1e17d42a485df220643ac545487f926e36c435082cb1b7236741648d33057a35ec8ad80a30dda0a441c9915d1a9a21fc6c783bf1a02458243bc93310ed458627c850b0a1e17d48afc6310b7521fe01b84f9014606f4215812504e622b442d887f027a169c287515d87261bb40de83bd078636546c78dbd08561a0c40e876b04e622b4458885b10c2237c4ae88cd08be1e1c1ff8374926f0b2469982bd1af6028c1658db90dda06f46ce82910d0a156c01d89370a0a363c2158273115a216c43880c28a0b00ec27b83bd077e35346de85a90186141489ac87511ef259447b4937859234cc01d82cb1b72156c34284f71b3a0af46bd915b01461bb40de8291038224dc0f6865f0d3e36f440e870d1292253442d8861115a23dc1398505084a10ac2d48d8f226a353249bc2c91a660b2c6dc855b0d0a0af46bd86ed0522070412282531ad636546db86a9126e216c4a4870a926f36e4699855b0d0a13dc05186ed037a3674456893704e61964212842b0ed2363c1c781291a9a0eac5af515b81461bb40de829103820054017805503c201446d88d4d09ee1a142ad80c310e221d442d8861115a23dc1398505084a10ac2d48d8f1b7a45663b8838e91e70c3c14341e580a235340268d33005e005400984f70382197432f86790d2a1a6c34f81e51b6e36e46de855b0b52141447988f710b6218444f893710ea45646bd80a3054a030a8acc28b05ba0c4c188830d1b7635046b586eb0d4e017c0dd865903fa1dac1e7838d1b1d455e0e080550d4207aa8aac0a31a66027c8a9c2c922a30134062514f87a636528a6c94d2297259444b51498d0e00f40ea51478e0202dc14651459a9a450e6ca91418756367289fc69f227b1dc41c7801503dd44ee0f7869f2273365489bcdbd075a367289ac129071d274e05883410d7e274c0f7865d0d360a2c899c32b0ec144c617482eb225f35046dd80b10dfa0a2a896c70b115a25c44a4512b87120e2c00a865f03dd44a635386c2a24f34cc6a080ff1491449631885f30c81448e0de805f05ea07e2443c983110d03de2e7888b12da249a07ac0f5003603da890c771077e1eba88fc41507fe105c556511d8806106456d4a7b9b3a36fc26e8d9494bf297c53d878514f9446e02e86a903f144663b886910f51445e05886f7051d24064ad8900a22b35ac6c282df1af5444e2cf85f30bc544462fe8642a21f02ac15f80c4a21b10cc1c8866d051d442e37f828aa2131114883c813102219da879d0f3035e44160ca802c8a971aa40fd45478a96174c2a34aa989f216d434e850e8df70b7406b8aa88df31bec37c8626a207180c0c44aa9954a036c55446cb92f22472364c6cb0c921b222afc54d0abd44060e081c304bd43fe13b8442a1fb165487dc5150b0943e628a85950b0143de407884a922f1bf4147418d8c0a062a0c1c18d0bae060a21fc8f512e6245a21ec43f0c4a10f287ac6a70dde1caa879c169032606ba38ec331042d1c5638a871d0ced43c60cb81a8a1df0dc41ec50ed8be210143f34cbba1da32ec66783f7198143b65728add07e62b5265dc40907fa32ea875cd4d02f63652874c0a9015a189a338c6710cba01440f750e7837a0bec214826ea1cb04a41c650e383720742870c04b018d) (ReplayFast.packedGroup 6 0x34cc6ce91431af606f4106803f22c236128a1cd7b007e361488a82e3228601ac6a051618cae13646ca51439af600fc6c281c105ba445417282130d6e36ea8a0c01d02a544fe0e0913ea2570704895513b84921d9a106cd9d231a08340949140841b083489d8425072607048b05139a3220d5289bc971113d08361c981c1037a06fc6bd8d8f2272365489b81db1b3a0eac1d68d4d1b7a04a48ac877104fa09fc219843b0872083289bcd95072607048a18d4d00a207bc34f9136a28345046a6513ba27644e28a2c1c100aa1a840f65139a28a44e2893c55b224d45161c981c10d3e07b40289144a323230c0fb918f90c2228a4e9c1c103de1a846d8869b1b7200fc6c28d330ab6274c893513ba27646366c7918b9b2a0e546ce518989f601b42be86b50a3945ae376826ea277450c6a681c1072601448b5913a8b6716cc6ce516b9b2a450c6a68393038245ac8728771226d461e1369185915a460e42d9181917e0d52379c6f30dea189a8b5d16b1af600fc8bd8789115a216c45f8d9d052245fe10c803f1b0a45f626c83548f130a4401f87891b0945ee6bd8d85222a0b841ed8daaa2eb0dcc6d5516ba28635340948393038236748b59161a2b245828b5cd9d03b610cc21d843904fa09fc8b5877122c145ce1aa916d913e25c445f516b9b3a0e4c10691619b7a16ce1d68d94841b0704872812900a2340410684fd0c4e16cc0a9420d8cee00b41068677005a1f340b883eea2830eac6ca4c5f804609f41c7495f855a367249bc1c10d3e1dc40f78015071921fe27083548f131e241378d330dda0b3c6dc478981460a5c1364373899a0d5201fcd95126e35348a0803e83cb228407cc973115d00fe43f81c101f2091489e8d7b06e636ac18a803f03d6004410783db1b1e0794282c42b1b39079643f80f9227a35ec12283731b560c540e0803f03d6004410986b71b761bbc10783db1b1e013469980a3079e079449b8d4d10ba23346ce8861054222c4139437381f207942828372807f24dc6a6869f1b7a21fc07c824522ae1a542a391751b2a36dc3ed86790cb644f46bd81e51b6200fc27b81c10422084c02c806b1a82029462f84611b560f6c6c781250ed6003c3c4895f10b1317e1e789371a9a1a7c6de887f01f209148ab86950a8e45d46ca8db70fb619e40f283731b560f6c62f513d848a0704186912f03d6196c32e916083cb09140f2887f038206f40df8d7b1b1e0c3489781eb0cb61974108837b083d44be0088013042619941454505848a21fc0e0842508c235ec186841f050e197400981ea88c310a46ce441f861a0a220f2c87f22ae36c40e081e903ca079a1b9c93710fe03e412291571b620dcc6de8d950382118402681eb0d2a1a6c6db8db90fb6141420f8d9c98bf363c3b5885d0f1223244afc97112b9107e6a685a90d123654262881d0f1a257c42f88d721d6107a282c69b1b72196c1b98dbd01f209146ca81c1079e0854108806b05ba0c346a08d7b1b3a029415184c5103a141422f4461926e353443f80f9048a455c6d883731b7a16a43448d951b3a13148b6916908c2238c43089610f1a1f6c475c7571b6d0dce07c8245126e353443f8d9503821a7c0f581e9002601341df8d331b1e3674092842707a213141b988c910b6237c22e82b9054236e46bd86f7061a0a2a07cc0f91b3921760928372891f1bbc3768dbb05ff1d346dc42f385e60bfc6bd40f981f236ac8b98dbd0d3e21fc0e0848f084a109c6c783bf2279123e0e0887f1ad603e46d58c5f1af60bfc6ca84c507aa06ec8b58d3310ba44bc18983111b763504355805f03fa228c43088eb091e20e46df485d9ad621fc6ca80f91b560f548b98dbd0d3e06ec49b8d4d0382004c05881eb03de350410c8253077e017c6db8d8f0a96049442e512f838236ac17f828b0dee36e415c8b2885ff0b7418082ff225d45ae6b5887f1b2a03e46d583d522e636f434f81bb126e35340e0804d015607ac0f7821904a60efc6db8d8f0d5204941b988cb10be22840fb82dd0602455614586fd1b75317e43f8d9501f236ac2628d6b07aa45cc6de869f037624dc6a681c105e610a432b8d33009a07ac0f7821904a60efc6db8d8f0d5204940fb885da2c60dca32bc0a305421174282c26d034b45bc46f40f99ad606ec49b8d4d10fe36548bd8db91b3a03e46bd82a3034a00bc02680551a6636c405186850ab6317c28280c31b1e21c409283d30856216c4648372834b45cc6de917b1b3a36e407c8d7b05461bb434f8d6b037624dc6a6887f1b2a07040f783bf1b1e04941e9842b06e6233443088b122aa09ca07cd1731b7a45ec6ce869f1ad606ec49b8d4d10fe36540e0830f22d607ac0f7821904a60efc6db8d8f024a0f4c07c809f016202ac6a08d3300be00dc2a588a110be2174465800f0cae0dda07ccd4d1b1e049435481bb1a020a2c143866f0e021bf421284351b760dcc465885f114207dc2a5830300b23504016812f0bbe06942bf80f8a2d736e402680551a6645ac6d8517b9b3a45ec8b98dbd0d3e35ac43f8d9503821d5c3a68db71b7e29ec6dd822b0fba45f46bd86f7061e0a2c00980b103d635041b58303168d45f68b98dbd0d3e35ac0dd89371a9a21fc6ca81c1054234cc02681ef077e363c09283d308560dcc20e88c912e223528bdd1731b7a1a7c6b5887f1b2a29ec3ab874d1b6e)) (q (ReplayFast.packedGroup 6 0x264c09f803f04c2294e19287649327218c09f803f038244b46b582491b6e264c4e9c28b0dee1bf43b0499390c620b44e94863827e00fc16281d71326218c0588a532285218e01f82c5027e218c8a1d13b1ad527563398811005a253e0cc844090c7264c01f8d851b2a367426c82c51b7220b410681c12286245c21289d505ce36ac2198d8f1b7e206c22f88df11ca216c43188c9129e458432691978caa1c224eacd95027e076c16281d71b3a264c01f81f104c2450c37e86ad1b0a136410681c113aa326c33b91971b1e0f4c64b84910f8e0fa28cbc433070a36ac1ea8c96a2c306ec1e98374a28700fc3b14993807e36146ca8d9d09b220b409f821905ba264c19183271ad636ac89cc35522da257a4c9c2dd007e36146ca8d9d09b20b0c699813f03ae0b144168219041a350407f899306a622fc42d889f193a35ac12483250ec1327616e895f00be36ac64e81f893a7004c05589d2a2631dc46de4a53a25a0b0c699820d007e36146a080ff05d2294a896c82d041a00fc6c281c12262313a893c1bb05ba07dc0fc83d700be36ac1938d40993b1aac1948dba905b0a446ce803f1b0a0a546bd82ad105a34ca4afc2dd03760f540fb81f50d56017c6dd832b1a8125268b6835a827f00fc6c281c1027e0a444a481eb009a257c6994949827e0a4401f8d850d3636e415882991a6635ec416c04d0caf02ac066464f92e223221acc4c70852117209fc13f1b2906964168619106904fe6ce83591b7a2524699813f0cae192c32786891b62455c8a282c51af6450c0518271115a216c43880371a9a0ef48b481a4806f34cc051803f1b0a00dc64e46579b3a0d646de91690cad327608a80bc945f169c2d489618a1e36c23c6c06d0bc5195e09f869b129234cc01f8d851b3a13641ac8dbd041a07040d2878d0cae07b416283bd1af6450c6a681bd0146118c46f88e310b62184456896104e21954440cc9d0f151e3601f8d851b3a13641ac8dbd041a01540288db11a9a16a423188e310c225848b2878c834b04fc34d83590382363c0d2865703d21c3e02883c8834b06fc09f803f1b0a367426c820d058a35ec8a181a4883301c42f1413f8e1e451402a84f9007e36146ce84d906b236f46dc881d145e1a0c4a48d33041a143c8bb85a70bea04fc1de8d8f0ed61e2c4b0886111c6118a09fc5a71b7a20743418d011a9a16ec01b863508c62c9447188611102258409f84190f191c3e6ce83591b7a36e440e8683129234cc6d8855b224e218c4a7870ea24f36e41ac8dbd007e36146ce84d9103a08344728462997b255c4b14949807e36146ce84d906b236f410681c1009a195c16182cf1af6450c6dc81bd103a28bc0f689491a9a0ef46c781a588561e240d2845e9293013432b82cf06b236f45178949193b169c2d48db114bb13e42874949807e36146ce84d9009a195c16783591b7a36e440e8683058635ec37681bd2286083452e87091292253442d8861115a22044b082710f1a000c0068419027529761ac8dbd1b3a36e440e86830dda00fc6c2894b8e120d548c8894a945f00fc34a87668caf00fc0e081eb0d2a1a6c3b343798dda06f4051855b22590d666ce8657224e0b141618d3306f20d6452e8c9d04ee28ba52ec20d007e36141e183bf1a9a36546c7803709b206fc092845d11be2384471885b10be218446488c1110221741aa8401027128be6998db9041a45146d8855b19790d6632b9127058634cc1628db90d3e083401f8d85038210941ac8a2f228a07b46d880150ab645646c784271b560c9c6a080ff14b928be699803f1b0a0efc6ca8d8f09b2109c6d58327064235046b580ff04460f4c517849914610d661bc803f0cae449c16282c31b0a07041ac80b1122e0a3c6dd866510e635ac0dd86ab193a0efc6ca8d8f09b2088c8b09138993b34cc6dc820d228a36c42ad8c9c90e701ac10943599a66083401f8d851a8203fc0508a53078635346ca803709b202f41ac8873232325cc46043798cae00fc6c281c105ba0de421291951ad64644109801b00d6245c6a082f11b75465616e803f1b0a070417582e9232736ec6a080b1122d464616e803f1b0a070433286b7051e36ec05882f11a8145861e783d31ad6083c108801b0cca0a3a1bcc2dd0cae449c1618d33007e1a7c162820d1b0a07048b081ed07860efc6a68d951b1e00dc26c81bf024a117446f88e111c6216c42f8861119224fc440885d06f204e41e783d30c9a194c20084051ad61b0c108918d8d6636da8b0cd331b72083402a81e11b62156c5af51278cae1a7c106803f1b0a07048ab81e903d60f0c1df8013005e01346a68d951b1e13640df912708ba458446f82dd10b644bc4648d6b07a62172893cd331b6200fc6c281c1084a109c14682871b561bdc19391271b7145860df812508ba237c471885b10c22324440885d02720f442008dab1846309c2498c288caf1a7c106803f1b0a07046bd81bd228645840f481eb077e01346ca8d8f1b3a34cc26c842b0cad45868a18d7b037a1a7c106803f1b0a07048b08d9d05ae4634026878903da22b445883c3077e216c4308d4d1b2a363c45f88cd09b221741aa83cf07a608f46b58db70d66031c00d8214a25b44b4138518d9af61a7c01f81c108560b5c6c7804d077e07b28b0cd7b0d3e07046ce9161084a10ac6c783bf22b200540f65161859e) (ReplayFast.packedGroup 6 0xfc6ca8683222a2752522cd8500b3138c1aa4009807e365434191151ad6361432886ab1b76002402c83cf07a60f546c78dab13262386456885b117e218c4704993827e075c3418d7b037a20b410681c10f1209c421280a3014a0e2c6998d410ee20b3c1998dbd1b3a36e440e81a5193d238609f8683007e4454416821906aa361202cc13f1ad600fc6ca8683222a35ec0de882d0432361402c800703ea0d6644f885b1326367202cc13f0012075c6b586ab1b7619446ca8683007e44546bd81bd105a08646c28271115a22bc42d885f117e22840fa805900be35048ba800b0d0600fc88a820d1b0a0ccc64b84e31936126c07740099ad61aac6dd8651027e00fc6ca8683222a35ec0de882d043208346c28009009a07746998a41189e028c19982711b5622b42669182801336741ac813f007e35ac3558dbb0ca2365434191151af606f44168219041a361426c800904de09c42308007014a36ac0fa8d410666227c62a8c5110b6126c45f88d5179e0d4c440c1b10835002601f8d851b2a13641ac81c1027e098434a81ef1ad61a0c88a8d7b037a086410688ad115e216c42f88d51142106c0fa80070012363c1de90ea86b31a0c01f91151b2a19446b586ab1b7636746c284d907aa36ac6bd81bd105a0d6442d88ad04e202946a0833309ea31521acc03f1b2a070409f82610d2a07bc6b583d31b1e36741df8dbd11be2912005c00b11c2004c341803f222a35ac416813f043236146ca8d9d09b2294c456885b117e237c1a988810d5636ec1ac8d4101fe033c6994a45807e361426c882d041a45a423143598d0635ec416820d007e361419983591b55220601f8a451b1e004c0e0800b027e098434a81ef0d0620b410c8a53115a216c43883bd1a9a22046b58d7b22463504053803694a72204470809f0d0600fc88a8d6b1af606f4416813f043209b413884610ca21bbc6d5912312bb36ec1998d40910329146c7800b013e004c341803f222a35ec0de882d041a070444f88a110b6217c4ae88af04e2192c32a86ed1b721a6c0f783bd077e35346ce8dbd22d22202522c09f0d0600fc88a8d7b037a20b452288a110be22bc282826c948b027c0048683007e445452240098d0600fc88a8d6b1af606f4416813f04320834328865304e222bc458885f10c2365445088cd0011002e341803f222a35ac6bd81bd027e0864106800b1b1e24e445788b110be218445088cd14a6194c6ca800987a600240fa4a538d0600fc88a800b1b1e24e4457885f114229166b58d7b037a04fc10c914f03ed24e63418d7b037a14143c4400b813e1a0c01f91151ad635ec0de882d027e0864522800b1b720b5c37680a704e23504344c8b1231e448a005ca451b3a04fc0eb88e1013e008c341803f222a35ac6bd81bd105a08640e082cf1a66294c0fb81f922460f3c0058d4107120e3405784251022110c3b4877104da0ccc6de88b11b76218437789390cb219f43448db71b621b8c8bb4a53827e1a0c6bd81bd105a086401f8d85113e228442d885f117e22bc3c4827108521bbc6d58dbb066636546a084d9225929166ce809f0d0600fc88a8d7b037a20b409f82191b0a194413888ad10b636544c9c8bf22f923866ca813f11c2075c341803f222a35ac6bd820d1b0a264c6c783d3192e367421584d91932326c248843c932704fc47081d700461a0c01f91151ad635ec0de82191b0a07045228d9d09b2294c1c483cf03ee227c42d88bf132544e63778dba94a704fc04f8683007e44546bd81bd105a08646c28425230d291604f8683007e44546bd81bd105a194413889d5915a216c45f89931b39274e875841a932720b48bf813e91c300fc341911511c1216642c800e91c320b45944683807e36146ca868310c713646ce468390c620b401f8d85038223846d586831ad60c844c9801b015602c46998d4101fe28fc52282f11b761bf435b82890922085a4c9c8e11b561a0c6b58321027e0924431803f0382274a341c8e11b56264c4318d95105a04fc10c803f1b0a07044ea83d31b1e10cc1df8d9d232a36f4529828d0dd21bdc6dc8683103a252a529c8e11b5636544ea83d31b1e10cc8ca83cf0376218c416813f043200fc6c281c1004602ac05883911a66350433680ff05120d4c8b68c9c93ab23846d58863105a00fc6c289d5015602c46998d4101fe0ba451f8a450932290a4eac1bb11c236ac6ca882d027e086401f8d8513aa0b741938d4122e632724eac8e11b56218c416803f1b0a0704143828b0dfa36ec1758c55092231424e6c32300d60a2c332821691c344e442d889f10c63654416813f043200fc6c288e1015602c46998d4101fe0bb451f895f1ad6092452948e1a272216c44f914308ca04fc4c981df03ba218c6ca882d0432083401f8d8503820a34145842505ba257c1aa8d6b118208040ff820310be23844e683d11b1e0efc6ce8dbd22d2117a4e6c9cd005a19dc1c089d4a287365409f8219007e361437b86fd1b761d8417782491ad606ec1ea86ab03ed44e6431882d027e086401f8d85038222fc89c835505ba0bbc8aa5139905a04fc10c803f1b0a02ac0588d331a820bb4896c0ff06a5264e43181c1132644b434a81ef009a290419391391b552906699882d041a00fc6c28d4101fe290289cc13f225a09246b5899305ba36544168219007e36142669138a25b))) (q (q (ReplayFast.packedGroup 6 0x36ac262845c993702c464d51438012357c14d81b9119209b46dd80a5063e350289dc65103f944b60d0848ca25745bc44950e7802203ba64fc0091abe0acc6ce4c9b86220a2a64cd1371125325e0048d5f03720b7418e913904dd316e28b8548989f08846b54aa98252012c0a54a45907233d24a5c0091abe0acc15a894b1a652906159829b056a34cc6bd894b9b7202ac37b894a939f017c0fe494b857e0a324a0c837097524e60e386650cda085c00e839091c336ec6d588c98dde439a438c89523220d52230c1c705ba1184431c01b0046085c333839088c30b740e38863042e007403583911a8219b4171846090c70b7433286b7051e36ec1728d7a90c300246af802f008200f46d88d4d0b6a04a40a9485f8d2e00246af802f008200f46d88d4d09f216d4287485b83721a2c1db81ce8e2b22b444f826f04da194400381f888c30a3c6bd413f814600246af8dab037204fc230826c827f22c443088cd027e35ac457885f1142224c0048d5f007236ac0048d5f03721c54871864903ee0f546ca47158012357c2d9c21d1b2914162fa85e2827f224c0048d5f007236ac0e1813f1b6e1acc2828d8f0e3a1c5487185b31b620de46dc80091abe1d5c416cd85045e36522d9c3930012357c2d98dbd1b2a0ebc6a687f982521e2602985b502a51c561c980091abe19e4343868b0d1a36e46de8db10ee213e438a87b10b6a36541d78d4c8e3b1acc0e180091abe06e40ea86790d0e1a2c3468db91b7a36c43b884f90d071c4c33b4505912600246af8039037210b48c581d50c9a09ae1ba826987a23652106c3971b2904fe44980091abe00e434090e3046e365201fc071042900de0298aa880171dc48724009807e361409f8219105a1a0c6bd81bd1b2a00dc0058d9d09b200246d58429230a1e22004c03f1b0a04fc0048d951b3a1364005803703ae09246db86831af606f441682190382083469982cf1b721bb433d894b06aa207445f8dbd10b622b449c87891b1e10941ed87710715083601f8d85027e36546ce84d900161a0c6bd882d0432028c8c2800b027e00dc0eb80090d0635ec0de882d038224e43c482711b1e109437783db07120e2c6dd801d0cce0cbc10b400b8d0635ec01f800b22f6363c2828269007e1a0c005917b1b1e35ec1e781bd105a0834135865506ea232442d8d9d11be1172135c269007e1a0c005917b1b1e0f3c09f803703ae076c00482491b6e36546bd81bd105a0864106826b059e367469980a304e622b4458885b10c2235446f88cd083a117c1ba87d10fb620543b487ab1b7909ae01f813f22760022134c03f1b0a138c6ca4037801236543418d7b105a083401f8d85038200dc37686ef1b7236ec34d86b704d607bc008804d14820cc438e8c4f04d20b8462d8dab0922218c62e426b806e36543418d7b007e3614135826905c2002c6d5917b1b3a1364438426b9b3a00fc6c28d9509b2002401b86510c9604fc1248db71b2a20b410c803f1b0a0d544618dbf10c21f744a086c2806f04fc00482491b6e325c3538dbb1b3a00dc47089cf077e36ac52283db084a002c13547f18fe217543fc4c979b3a04fc00482491b6e36544168219007e361426c803711c20efc6de867d0fb6273c6d583db00160d543618c599186294e4b28940948b00241ed800b027e36541248db71b7a1f6c41681c1065e1adc62c8217003a0e443b987f0801700243418d7b007e36140e0800a939f1a0c6bd803f1b0a0b84230826a91c300dc01f8d851b2a13643418d7b1b1e10ac13582e110e236aa135c13f007e36146ca84d90d0635ec0de882d043209aa438c13f03be077400482490d0635ec416803f1b0a070416e82e505c636ec6a086b700d6085c1f288710ece20b44e780090d6e04fc0ef82491b6e36540e086f10cee36fc3ee8c770f261fc2438c49113a244241acc19b033200b201bc03f1b0a00246ca84d90d0635ec416820d0382317401b8d8f0856316c21e84910926002c6274037807e361409f8d9509b21a0c6bd81bd105a086401b8dab05c210a4135d18504dd00de00486831af620b4106803f1b0a070401b83db00170b941718dbb1a821adc035871c80131a0c01f91151ad635ec0de882d027e08641068d950012002c6c783d303ee228442f88af1196367421591610caa09ba005c13f043236546b5800b1b560f5401f8d85099a1a0c6bd81bd222a00240fb889f10b620b48c0400b807e36546c2886304d60024341803f222a35ac6bd882d027e08641068d9d006e0efc6de800b1b721bb440e89d510b6237c231403791c23172005c13f007e09843a4826b001204fc01f8d9500161a0c88a8d6b1af620b410c820d1b761bbc1ac89d510b621c4522803718b929166dd803f0d06445409f826b105a08646bd8d6b00121bbc4ea885b10e2083400588e1006f07741de8d4d018a00da4eac1bd113e22b40fc8993800e09c2470cc4f0932124c8954359807e218c6c2426b80123654341803f222a35ac6bd81bd105a04fc10c8d8504d636ec377835903f2001c470827086b320b409f8219007e0d646c2426b827e002401f8d950d0644546b58d7b037a086413583cf03ee227c42d88bf027e1a0c01f9115105a0864522426b807e1a0c88a8d7b037a27543c48a5304d6264a529c13f0d0600fc88a8d7b037a2754130882d04e21bb43a48db893ab) (ReplayFast.packedGroup 6 0x36540e39161050e0a2400d80130046009c058866d0dfa0e446a08dbb079e059c182841b21e6314c2358bce88bf36540048d5f075e0ec46a682cd1b7911760e383db0d66093418a8210859b071c352413f912e2594471845c8187030c6bd82911b3a0b046dc82bf1a6636fc0048d5f037236541d486870072075444b896511c6137440d8462827b1bbc38640c3852236746ca80091abe0ea409e8d6b043a0a0444a897311ae030c0b9813f05ee36ec6df80091abe0ea426e84230fba253209fc2911b3a36540048d5f07520874140889312e2123c38689d51b761aa44a6413d9b2a00246af8d9d07520a440e381b906ce04f411b8db70d6625842878d411b56029417c84c5085209b4456897111be04fc22f8d33059a45546dc413d9b2a00246af83a9018605cc1488281112622544b88973115a235c09e88e5062a0c6447048e5838e00246af81b912c6084400e806b0cce1adc1c88d411b76109405286ef05fa09d238ecdbb1a820f7637782fd014a09c209ecd950012357c1d483cf07b6106c2628daa801b003410b40c387ba35ac09e806b062e030c6bd82911b3a0d9c4b1400d80d6258c4728d950012357c1d482811132255c441889312e222b43338669040a1adc6dd86ef0e3a071c0048d5f03720e442128273013e0034051802d1a66012c384496391ca36540048d5f07520a044498971115a071c109820f0d6e0f6c4704961862e1acc126887291cb36540e380091abe086411b918d042504f61ee8d6b018635ec6a0813d05f20bf46d58dbb0d6e0d9c287413d818635ec05282911b2a00246af81b91b3a0ea409e8281112625c4456848f04e11e1e3a68dba850300246af81b90f0d04f66ca80091abe36741d483dd1ad604f40618d7b0522071c0dc8219046e36dc359850f1b561314214826d116222b44b28971112e237c09f828108be34cc02082cd1b6236e427c8693103a44c433b485b80be0bd40dc885b03f2192432881cf225621d242dc1b9113e22844b88973112622bc0e7864b10e91e1e0e7885b039a1a1c6de885f1b710f766ca80091abe08740618d7b0f0e23946dd8dbf052236540048d5f1b3a29ec1d483dd129b1d446db48e59b2a00246af821d052206e437782f70d561c340fb89711142224c4b988af04e2000c140878b875236723c3cdbf06d20f3c6ca80091abe087414881c709ce1e2c1fb840521d61da42128d9d0f0e36f43b883c121c91e1e42d88191132117c4ab88e48ed304a40e380091abe0e443b487711b7a3674345885b1032226465e87868f17365427380091abe08741b38aae883b36540e3841d08361f648758dbd0d4b04a41e0915887bb06e434087dd039e107444a897311ad04f61488d950012357c09e8d33059a36e46ce83dd1ad6087435283cf0f1521d605282f504e11e2e0048d5f03721a1c6ca83a9039e22544b988d709b6106c8758129009644940a646a585220f746b5813d1a660b343528db88e1b0bdc38646a58012357c0dc8d951b3a1a1c1d4821d039e22644ab88830cda071c352842507221c7609181290e111c3635589d48e1300246af8d4d007a36541d490eb02711a960048d5f037236546ce8687075208740e7889712ca238c6df8a7b1036117a1eecd950012357c09e8d331b3a0ea41668db90d0e1ba433280c31af60a440dc83dd03aa45240e7802f0006353410c81290a1e36ac262842904e622b44b888df08be20746de83c10295143e0e3831507b608421eecd9d0dd20a440048d5f0372224c4b888ad0a1e09cc21283dc8a1f19940e380a51a8201ac18b836704250f7637480091abe06e4139827108520b741ee8daa827b1ba40618d7b052236540048d5f037200e4051813d1b721bc46ce8dbb07520a044498971115a09cc13888c9084a0b7417b8dab1ad60f761ed893885030a446ca80091abe06e40ea81cd0d0208746db871d1ad504f6061800901721c1416c40c3852236540e380091abe06e416082bf1b3a36e469983a90d0e00e40ea8893112e22644b8896512ae227c4a68883229e45843868d4d0502030c1c88023002a00ac091828f027a197437485a70e16156c4b042818012357c0dc8687007236541d481d51132255c4b181c70cbe19b433987690ee20a3c6de8013103a28bc3c540c3879e0afc6998d9d0012357c0dc8291058236e434380391b2a0ea40ea889712ca21d44498971113e071c68087090026009c04f828118be030c1e6855b1b621a74287850b0cee16c435287cd0a2e15242f186b30d5a0f746b58dbb22ca36aa384c2bf1a6636746ca80091abe06e414882c11b721a1c01c83a903aa224c4b8889f22c2071c14786e90e12455640d8dbe8e1300246af81b90d0e00e46ca8d9d0752075444b8965129a1c22386cd950012357c0dc8291058236e434382bf1a6600e46ce83a903aa453c44b8965129a071c8aa83c11b7a2074386881d025200246af81b90d0e00e46ca83a903aa22644ab8963112e25944a6814d0b4e465c3c551658372087418081f6a2c300246af830d061e35ac6d5821d12bd1c360048d5f0d0e004c0298db10ab61c3437486eb051e0c4c6dd515582520a446ce82c11b720afc699914f0012357c0dc8687007236541d481d51132255c4b181c7071e45643b48dbd103a45943c3514f8012357c0dc8687007236541d481d5112e259447184250866)) (q (ReplayFast.packedGroup 6 0x340058d85038e0bbc1769192801b36540048d5f00163614212800d1b5613346ce83a9054e04fc139448f87aa1aac8b2445d8d662382211c29305c210766ce887104e50a066ce82739b2a00246af800b1b0a08bc1d48280801b10946ca80091abe002c6c2822f037210cc6bd8d9d05260ea4140889312e222b40068dbb05ca1bbc137400d9b2a00246af800b1b0a08bc6ce83a91af60a4c140889312e206e400682dd065e1c546b5400d9b2a00246af8d9d0752002c6c28d7b052608bc140889512e624fc4498971115a0034061c64b0ca21bb46dc8d950012357c0058d85045e1d246df84231b6d00360058d850012357c6bd8293038e06e4139826f014a44548bd88e4801736540048d5f0f1600246af800d1a6600e422e800b0372030c2128433193e35ec0e680a3112625c4456848f04e5030e22e81c71b3a2354140889512e6235c6df8a7b01860f3c20e40c388ba071c6ce88d5050236fc44c89571106365406187d91b7a1dc4166839102461c22061c1c71b3a235422e8281112a25cc6df88d70ed2030a211c7dd0d850f7e05a862684db0c3c37b8288801b071c136800d11aa3672061cd9521d6139c211400d838e030c005826d019e35ec0068d9c819f02ac479400d88ba09b422f8281112625c4456800b001a0c7489c83de801b033c6dc845d04da117c140889312e2002c0e384d10e9a36ec377870d1ad60f6c035800c89a3033c6dc845d04da117c140889312e222b40048d5f037235041ee8786883f071c43140cf88ba09b422f8281112625c4456800b038e00246af81b90dda0f7c067801b013e029c268827087bf00246af81b905ba0c6c13880a51a81033e06180ce84db002c2198d7b0012357c6ce829b084a36541d4845d0502224c4b888ad192e030c0dc841f04da027c05283df1a8111760058d950012357c10e82371ad611746db441f801610cc6bd80c3038e0b7420f801b014e13466a082fd05ea36ec6b586b707b6085a20fc0091abe367414d80ce87bf36540648011009603bc24a90eb030645e2067c0cd009643ac0c18a868017030c0e380091abe002c64f8d33019e0b746ce82b5053636e46bd86f701560a2a067cd9d0016327c6998dab018636540e380091abe0ea426282b5053636e46bd86f701560a2c18680cd1ad6012c10e83d50a1e274a065c0cb0026033a005cd950012357c3c5800a85e70b7418691431af5002e1ef800b06f6030c595400b85e60dac005407180d601c42c0400b85e6130c1ef84250186107c00583931b3a04fc140400b9b2a071c0048d5f0016309220fcd95038e00246af821d046e35ac6db86b306ca0842179cdab018636540e380091abe3404179841f1b3a13146318c2908020f542018237157635ac63c8db70c0a1acc1088215063201c40378dbb0bc61efc6df883918f5118e3028188883f0f7c6d580c31b2a0dec17c846318b90be66ca80090f16357a179c3df084a36ac0618d95038e00246af81b90432107c6bd82f91ad60f54179871512e2224c268837b09ba0ebc1d88d4d1b7a21840e8868d006e36c226ec0091abe06e40e781cd0d1621846de44d19b2a133c63142f98432107c6bd83df084a36540e380091abe06e41268db70d020be416e81ff063236ec377826f1162259444b81cf0726002e1d783b11a9a002c6de42f98012357c6db8681083e35ec1ef8dab0186365417c837b099e1e2c62e42f9884a36ac6ca81c70012357c0dc82f9042e1adc6dd86ef05f609bc62a8c5111620fcc4b28897039d0be66d58d9500d6350417c8c5508c713146ce441f87be36ac0618d95038e00246af843b1b3a0ea4262828118ba224c1bd897118c6227c1ea91611ad631542438c7b083636ec42783050d72238a20dc6b70dfa457410b43df9b56030c6ca81c70012117c20d821908c6097c6ce84c511aa0a044498971113e0dac63889d1085235ec8b0841f050e315449c801b002602c423f83df21e62f4a231c21908be030c6ca81c70012357c1268d6b07aa0bcc2878dbf09a2107220dc41b1b56030c6ca81c70012357c0dc8463043a08dc26e8d6b1b6e35ec4b08d4105f202946ce84c511aa10a455c826d080222bc4b988e92259118e6d580c3038e118c6bd8d9d11aa10a46134463838e36ac231894b1b39118e22f80c31b2a071c2319161113e25c444986a585023672231cc23050e0a24179801b0cca084c6b5441b88be36ac0e38d9d11aa106c2318d7b11be13760618d95038e00246af821d046e35ac6db86b309b9118e0e388d51b2a131406180091abe06e46808429184e087411b8d6b1b6e1acc4b08d4105f2029413688af12e623a423183cf2259118e61381c718c20854201801d00e201bc63b83910c0a1dcc2f1441b8d4a071c6ce88d51b2a36ac262817308be030c10c83610502224c44a897112e6227c45688d70836118c1e783d51af635ac21488c918a636ec17c88e58d6e238e6a088e180d6085a352c1c71b3a23546ca8dab098a117c0618c71085235ec352821911bf0a04449889512e225cc44f88d708c51a966ca84c50186071c46a8c71085235ec0048d5f18521a9410e82891ad6199426e48d5801229046af46a5898a00246af8c2918e208742148d6b061a35ea287c1b911aa23644b88957113e22640fb81f50c9200040e944dd861a0a1c00d821288c705cc22f8dab0186) (q (ReplayFast.packedGroup 6 0x22ce25b809d8e7e213204dc09b00220272457c633105d22b63a187450ced228e3c9879f0ced227e1bd843c912f1ffc2268820911f211c440c7310e6e19da438c605030d218e24d886182de06a242fc60506e920b630086df0fed1346268891c8f171bdc1454787930626023b9c37b07d51dae31c87bb08e620f23b4c6390f76122441e471d850a19da38ac5f70c62190a386c7bb08e60bba384c97912ed1bb648f882112da25ea352c52f0b6724742a5c97911f9143e302841c89bb25b448f44d5894e05bc87842ef8c721ff442982ef107a25dc268c9791309123640787bf092e2122230c5fd05fd117e2fe884908bb1864321441d82c6061a1ebc6ad108d0f46398884686eb059c0c343538f1e1e6433b4333926a223a17fc6330c850be64c188ee85e7059c3e583ea85df214c140c7fd104109ce0b190f084d717dc3f94269832a06a20e8c04103a1083603f81fd913e25c443341f58d761ae42f141d5901e04fe3e58848807f19f43eb86c2801b070c35d803e800b00246af80051b0a107400640c38096033202cc27b0ced003617c80c300b200146c2800d1b560b740058d8f0012357c6ca83d1045e13343528893112a25c44b988e711ae2204246413d89aa0d52061c0051b0a00346d584d31b2a00146c282dd0016363c0048d5f072e08bc1a982730d4901660058d8f001a07d46d54005801a36ac16e800b1b1e00246af81b9018636f41d2868b0ed601642168d7b06220c341898d411ad636ec02f83d70d5607f444f88a112e225cc44988cb06ee00142d981d280b3002c6c780c31b7a1dac0048d5f074a00346d582dd037204f46bd80591ad60c5c0ea8d41014a09d44588965119a09aa02cc13d1af6002c6c780c31b7a1dac0048d5f074a00346d582dd03720f5c1ba88cf12ae2294459813f1a820c7c6dd86ef0d56016209fc0a500be44ec13a413d8016363c0618dbd0ed600246af83a5001a36ac16e81b906220c341898d411ad636ec1eb805f0d560dd48b181fc818700246af813d01861a1c34088eb1b7104f6328813d1b7604fc17f413d8016363c0068dab027a07d62138d9c827b0b740048d5f037207546b586510016363c0068dab07ae1bbc6bd83111a82017c0fe88a112e6232c32a813c83ab0c3418c91391af5030e0068dab0016363c0618269001a36ac16e800b1b1e00246af81b903aa36ec1898319063e35ec6b58d41085a017c05282751162259445185b303e90756329800d1b560b740058d8f0012357c0dc86ab1ad60c3418b8d7b1a8210b4052827511622594466813d841a0dd2061c0c31b7204fc09e8dba827f00346d582dd0016363c0048d5f03720c4c18c831f1af635ac6a081d507ae017c458918f03f904f60618db9001a36ac16e800b1b1e00246af81b9027e25cc45781d51af60c441868d411ad6017c1eb813d03f907560dc842d053e45aa09fc00d1b560b744a98dbf10721ca2061c7571b6e217c0618d9c827b36fc451883912ca255439440c3801a36ac0058d8f0012357c0dc839d01860a6c6bd8311061a35046b5805f07ae08842a58c9903a5030e0058d8f0012357c1ce800d1b56109c16e81b903aa224c4b8889f115a09bc1798d7b1ad60c441eb89cf1a8101660fe800704e9003600680091abe20b400680091abe0c542d98d6a801b002c6c780091abe06e402c8d6b062a0c84197832d1b0a35ec6dd8d4105260f744588965112e003202ccd9d00b235ec0058d8f0012357c1ce829b00b235ec0048d5f0d4a216c4498d4112e20ccc09e8dba80b3002c6c780091abe0c3c1948d851b761aac893889f12e2224c20e800b1b1e00246af800d841a1a92005c0091abe06e46ca800b1b0a08bc2878281112625c444f80c31ad6016409f8dab001a35ec1938c9d1a81003609f8dab00b2030c6b5800d08be143c140889312e236540048d5f00163614117813d10b6257209fc05905ba030c6b5850f0502224c4b888ad113e36540048d5f0016361411781b907aa257c0fb81f51af619444c940598186143c1408d950012357c0058d85045e04fc88a889512e6230402c413f85de35040618d6b001a143c140889312e2254444f8d950012357c0058d85045e071c0dc813f016236ac14789170dd236ec17586ab09a207dc39484c3079e2502177c0c31ad6003422f850f0502224c4b8889f1b2a00246af800b1b0a08bc0e381b905d2216c02f8d7b03f21aac6dd8917015636fc69984e509b9030e006850f050222544b9893f112625c4456800b1b0a071c0048d5f03720bbc6d583db08c21bb449c841f08ba0a3c6a08d7b014a0f7413880c31b751bb61778dab0a1e0a044498971115a00246af81b906420cbc196871d1af51176035845d04c6083a287c00b1b0a00246af841d854e3672177cd9500163614266800d08be00246af822f038e06e417782dd083a35ec1918d4109ba34cc2118db90d0e0aac1aa8273039d13766ca80091abe002c6c2822f09b9108e37b80ab058e0a3220ec2ef05ba36540058d85099a00246af822f05261072177cd950016361426680091abe08bc09f84231af504fe6ca800b1b0a13340048d5f045e04fc2688d4105de02ac69984dd855203fc140827306a50bbe0068d950012357c0058d85045e071c17744d1801a36540048d5f0016361411781c701620bbe1438291083909ce8c88894827f) (ReplayFast.packedGroup 6 0x1f2c25a884ea393018404a51c7895e470a8e2c095003a052a8e1c80f109147064c3815b124d46fe489888ca37b1f1c1bf8776a3770a0c221452d8b9e240429651b98cee46de2a787330afd46d64898570a3671ff43db883a887710ec31351b1808a02528d7c023029546b629785b38b6616aa8d5c0430192006c04a46f98df215ec2a951a98a2615ba8d3c0490a1146962fe863ea34725742b651a18a0216b48cfc55d233b2424490519b82f236628ccc57312ba20fa89dc62b0a0244ec2d646138c26262a8cbc5f305fd46560b4802ca3271edc8c8c7fd107946360d381970975462e49786c2a30f1a7428547b38c6619123d6c7b30cbe1eb28c2c5fd0c8d460e2a6856ea2c71a04871514f82d204ba897c9251235447635b8216a23703442b7510d900220f24e6c6930a1525e64bc87e29307015435081ee92f3172c29449739006211a4b8d163108d25b62a6856c92d70dec1f3496580a6142a4adc1ff07cd2566349850692af011402485b882e305c44a8c0670bc5251e2ae856d121a240a475c16f11d50de61528378927706c45484935838e4432499c3b9229d074634681d091e307144e640cf857e033a136c1c504d921d60dd88748837071420d485d882a44720dfc1bf10b9140e116911a86ef07148974271837e0dda0fcc1bb03f107de0dd81f6837b06f4138426f837a09ba13ac1bd04e913de27b8502839f06e40e7456f8c6e15ba2d7c59d0b5d16ae2ce85aa907b18e441e41a38c76068a41fc639107d20ee31c883a908718e442145758c6e15d22b9c6370ae515b631b856c8ae318dc2b841d38372074a0e6c1b90399237647888dc8c2724d43094885926a2212435c96510d523d64b988f4912b25cc44a490992b62422455c95b1155249e4b68926926325b44b5492992f224a2482c979120924ae4c1892a91db23b44ac492f91da251a47cc8ed11f121ee499887a90db24cc436415f92ae057a46cc95711b1220e4ab888290b325c442c492d92e2254243cc97110f1196649d86588c2724c4309492b925a184a494c92f0c25173e49485ce924f249c2e748859256173a0afc88502bd07ee0dd81fa871f10cc144866d050e008c1c7518182c606a2420c639108143b63dc90eca2ff18146df48c9838e23221eec1bd07b9326e0e28c9a90e7070c4395117838a445a890c69f224145660e39158a27f0efc89f4937877e24da885c1c52215245e0e2891683df07040f741ed838207b2283c4f90a0d143627c850c8eef168c3bb412f8b4a04ba0f4c1c103d107ae0e081ea83cf07040f342158386085210bc1c3042d0a1e0e282868427070c109421183860842107c1c3041d16fe2cf85be8b73167c2dc45bd8b3e16f22a9c4fd0aa5142627c85088a1713e4285451d89f61472147c1c5051d0a260e28288851b0714146428b838a0a2a6afc0091abd0e3e0e3838e8723071c1c8438d838e0e321c4c1c707110e2e0e3838aa1cb071c872517d82ce0632628c4a718a1233e3e288ce884707142114961838625828a3c1c5228d44f615e913ca2f705bc25881ae8a2f145c2f151798c021b7c3f75175832e12ac0d5516b93a21f9a8b4c0430125459625a8bce87af1f241eb51638f461e5444051619006363a8afc7111325457635786e6906b1c5c3d28834a2ab17840c3514f87660eec7b351498c2e19024bec6012271242e4be89351215248e491897c8a97144c2af852b0a9624128a1c167031144ee2d98528a273166c323513192d21f8a611c147184523ce0e088f2a25b04c40c342f985f213a2895c807100a19da47fc96d11fd449e38b87110ced44563198962a1e7200c4c0c4b718c11fa63f48967130618e44c0883ca1df200431c847d0f7620f2875c073031936fe3e187f69b7b1e743f84dbb88061ee43f44d8f896a04fa6c2c0b90ac535ee48688fa8b5b16742d64d6b8a2614b22ddc5f70b7534060e083c6993f1efc3f94865878e327c1e4400f801e24cc43242f389520bca65ec809095a318264fc05103d532762ef8184924724d44914c9780da03ca486c983121931ee404879d105d1e2e0e2878a98f318cc638c5ff0c8516ee2cf85ba98c71b042f680790a26163c2964c618e7e212a62fc5d70bc21fca62ec7c10d9a1fba179c37b05e5315625782728b771e6c2dd48bd91e222f245dc95b117525de3f383e987d225da629cabb0fcd050e0a48143005931460b78c29832e06ba613c36509d90fa64bc896887cf0f9c2f083e8984b1ffc3bf84511041308e0b385f9030d2f4e2ce877d0b5d075625481d4979f186c4304abb8d9625a253dc7b705dd2906301818691a310bc46888db92f2236a517c59d0a0216aa4eac7fd0ed1274e02180c88e871d0c4c949d18f0e259a4e7c513124b260c49285ce93271f143e4867692c7166c4afc5fb0c7d25764c4891392b6244a4aac7a70c6a20ba4a9c77f0fcd25363dc83f921dd252e2f081a8928312bc878491f8f861fca48ec711100e20aa479c69503d123ae24d88eb00c206b2475c49b10c609a40c9802c91d3018404b48e7892a43c22ddc6350b7523962cf915e91a706540d3489191e222421ecc3d912da234a471c7c10f7a19da470c809105d0be617c898091bf1cf42bf48d78946212431281a891ab20344058676919f168c4058776919b203c257884e9197167c2dd45b78b3e16da464c1290711))))) (q (q (q (ReplayFast.packedGroup 6 0x4c56052924ca627029c07853118162245a987c7f70fe61b34451530d8d8a4c2e49788a8a613018407853078d6e21ca982c03903994c0e30287f6a6030eac1d78f82a5ff08cc11c8d7ca26b0f1c2da83c4817f00ec27b9135017d453601990e28e171bdc1608c9a8d0f1a1c97e914d0e154bf601c90e2a5f714ec8bb524d8dde0b941ab924d03794be6195828aa2db0ba41ab916d03f13bd697c8ef5076a3d7297cc39f073a3b3297bc727107d4bd62f0884710921adc19783e3042d0e363b8838ca557010c95552f38bee18d43cd85b68a331ce428c857ea32721448c952f18a7e1a4c024850ca33b179c8ce52ef824e02bc01652ed82de126c0d652eb9c523d3415b902ca5d30a2414780ab05b54b9e02486930a7e142a8a8c2c322a14b9616292b6a5c70c4c14552e19ada3db479782291ac135b6970821d046a35b2970cd97043e3ee295ec6990d3a06926b3cd670466089c11f8d529acf4af411c82211acd4af695e8d56a1cf3d6c1598e369c6b3d641598e349fc3439c0634f37802a031a71cce111efa394c154902a9c23384471882a71bf9384615982ad1ea537c66f88e391fc20acc7084e3985360a7471c4df19e6e3d7c1508df0a5bf4b7c7bd829d1ca14b7e150829b1bf53cfe7f88e1b05663cfa96ec3cd02520e42962d2dd258a385414f8df4a58b0a9496252dd9caa3dfc14e8ff4a5b74b6c15082b31e854b6e70f829b1bfd4b6611081cea5af0a948534fa99f7e3cbc14d8fa8a5ab004c011814ca5a7004400e814ca5a34b449698fff0542397a969c2a30572385a968d0931fda0a9472652cf8d3607aa966ce3b0fba396a965c69f03d14b2650980bb17014b1e7bd8e51055240a2962c2b71e754b0e02681e6818b005c06252c186264afe37e8288a57b08b479352bb84a2079a95cc02302a54ade34d81e8a56b012c0a952b38c624ac62f98642a55f39643eb8e52a21b1edc88646098c12249a073c0eb01ce00b2956c04f2557029c06352a98156031a953c7670af21d7a952c05100aa16e2951c2671fe925c64188971105d4a864468913111618ec06c8513124e18242b75231a462110294fc5f30c6216dc465805302954a7630c861b08854a6e10186bca533004406345518aa200b294bc5850b06177c31181ae8deb1bd42a952958bea1522949c28b0dfa1bdc3b15291890e468a947c04b009e16e28d1c7270a2615348d1884292e3200c8af8970a20b1cec19c416d82d206b40d5816d22094a364c9884ca4c70134931528b814e03ca3a1c8490e86212a944c6c5250f24bc44e4193832e06aa0b4c19302d206a28a7c193229d23460c884510ffe2342942c49503554a0e362807f10da2512940c043018d15c62a68570a4ff1c6c418527d84ee10f28cac80908811dd63ba838c929b05b48ca48d186e211ec468894ca4f71ee43db8b7aa4f349e432185d50bae235a93cc61b0c32128c4a584a3109143b68768646939f18dc4e752778e7e1d7a296c6370a2614b22e7c9010b9d44e62fd9138929b05744a6522ba456068a8cec62b0a0246724a6c47b1299474e3dc91d2a4eb1c1c41152738bae190a7eecfdd1fbe1f5c7eb526da4da49d49398fd10566383a93ac29305520a9c70a527385360a74714526da4da3d346f782a11e6949b69368ded055a3cea938c29305560a9c7fa526f85360a7c816526d852e0a546fa526b80a249a634f81eea4cf1c6c16946af8d621abc2f152338d2248ca932c71b0191498e34d82cf03dd495e56b925717f1498628085aca4bf248c14050c38e0e14048614cf98c5a18bc67c4a618f02298292ec7fd22d620f292dc441221610f292cc0130515495e0d88a60a4ab14048ff52538b321912928c49321fd493e13f8676a3a717a43be862d23a543b62eb81a893a343b44e890ee87b31eec1ec8986a49b03e4460524b8a2a165c2a45249a442150a923c7a503494916390875e9d73121406b8eb882ab1f0c416414f82aa00540a75243880a2f42920c77d0fcd48fe30086df0a8548f61c2837b0f6148ee0098094a473126427652378bfa247a8d0c5e7234148d6058802c91e302c447852338d1e0692918c0b1221548be3ac863ea45b16643a08764a45746fc2b95229a4460692913c7710f5d4896055828aa4471d5c3f852218092297290fc69f0f5148761b584eca437125c90cc73f21ed485e1b2849309d91b7636e87f0a42b140484c52138bc206ba103c207005948463fb880d10161ab43488676a41f235442347738bae17542488772a41b01340f7520b83fe096a904c28508853bce81e85a91de5481e34c850aa40b065407381a68a3b14742f152038bfe061a900c0d9235146762d5919d0ac947fe315855f233a16aa55dc5ab15761f8a495c7ff125547f60ae89d50f7647ee493898692ff1a7428348dd91ba25fa8fcc165012d47de1fc87e6a3eb203c42751f38bba15228f8c5150afd47be0b3818aa2bf1c5c8af51ed8a9a24aa8f5c04f0a1136f63708dbca3d3144c4b651e78c0a479637087f6a3c71b843f851e1835e03a607280e9005936ee3608dbaa3bf17843fb51dd8f7e211a8edc3850eed32762e98c9ca3231eec8c85119878a44641e651d98bc2062a8ebc1630315475625a81a88d4b140431586a50b59474e62985aea3a3013c28551b5a36a26222b6c56d12ba20ea8e7c0a7019147360248094a397) (ReplayFast.packedGroup 6 0x508623f88dc8fcf1ee41ff87e6a83f15342d953d78c5e4f5a9e9c1bb00ba08323f5c80327a61faa46ec7ff0c5e2372a0ec9131241506e33186750f55506602693e8a82f41dc1da8f729deb3bd47b3904f07463c02a0ac1f50429504e33486730f9e4f22a08c06101dd2ac6250809c94072ac403c8a02a81f1bdc147540d8a12141c8bb80490d26098aa05c74b108d502695e8506a80f01440f6540580a24faa96ed2dd078d500e05380eea803083c108806f03e94ffe2f988e5230e4dca9fec53b12ae142a9fac0b7051d181e37b828c8acb07040e282d08ac3158430385649e0b4fd47825055873e4152808d019073e40424e6c53913992f4e2f48bd2a7f71a6c0f653f980c2024a8cdc7fd233504fe24e813ea7ef197433687a8a7eb05ec0bf8d4ea7e705ec78853f1809e29729cec7cb1099466e9ce91929e0b466c782492b8c7624aa9f7c72701b615c29f6c6f705114fae34d81eea7d31a7c0f653e78d2e1ea275cc0f51d714f964018830a7c709dc19d53e184ee0cda9efc49721ed13b624e84ec91bb4f5c229826711b94f5e3ff93d6a207175488153dd892e13ba9e5d3cb2011237646e8430a7b7120c88653d9893a13ba103c33d040e0cea9ebc45324e94f5624b91c2a7a7457c41845638e0e02ec2b153d184121af28fbc7b923ed4f3e12593cd80ca025a9b8c1c10789331e2ea85d726e12ffe238846b198d2fee5fd8bff1805492e22b877f1041418e008801301dd3ffe2fd924a9fc712944b5481f87d2207a661c6d10db6235265fcf5524de3f62215d00b216e0a6c7cf442988521dfc3be8cbe8853330c3c08cee884f109c7ff90630856424a213c4291fea109c7f14429885a10a482d53cb9fd61f6c80553c989f616842f15047a08e1d5482553c7861e0c341f7412f870204ba8aac65d0cca1b9a097c161025d40962ea9154a047071c0e183eca037406c26d84e32065406e81184df20f1132626484db099e138c81244c98992406c26f906a8993134c264901897ff11ac5ff49a58a9215143498a5c8fd7200c39f8846885f261446d842e8fcb166c32045b38b3a18ac49445299382270c0164085934e269401640838b6614a2000c083000202122e1c7e50b861faa9e2c7b70c5e1dfc22b82eea78721049e0c95d0ae124ae0c8892aa77f0f341e2877107214eee236844d27754ef625590f0a4e706ac0d6861b24e545ae3be85e90f6e11e49dd919309b645aa9ddc7b70c561df417753b98bf6165432053b78c5e1404629446788da119c5bd53b582de12c40d652618c5649825ffc46708da2ffa343c2b70d0d1a962f386a4a277179c89d534183864d02994c47326514bfe11b92fea5b31a0496c530187664c02937c29324dd24ee0da893aa75f21549d7536f8d3a4dba9b6c7fd26d94bd603792f4a5c71bf497151518156454295dc0472575327e2fe8c9ea3ab05bc8ea41d183720742067c1c5019d09b6160826c88370c9420d53b382c6239a9b9c5f326e549ae1e1926aa76318cc8d253af900211b49d453ada22644942cd9188a757059c90153a98f6e20f22a8c5850b06146c2a853a78f921f1446a8881109514162cf850498a71df462985aa8df3189c05986f892ef1edc4bb8280928f15344a353a5832e069a9d1c5a109f618143df85e2a74341cc71d855b20d94e7e3ce81a4a11f423c9cf83ad076e3dba9cfd073216e0ec47bf508fa11e3e7c1d490b68ddb1e1437685aea73b2614384881ea73717cc31885b6a7331284279539789f219cc33085f90b7216dc0a387aaa72b09440f553938c4a20c29c8c63318e24b7e4cc81b113213cfe96f8f3ea71f348c697829b1a4d4e360e492c5056a4b6a21ac4350c4d46762c8919ca7174ba41695389901220c29c3c1371e0d4e161b584f4a7070da427a53818b4213ec9bbc7cb26ed4dfe2c5921491bf13f427d88dea47f13e427d923ea6fb094c432537b84a64d529bcc6050b4213ec3e1937782ce178a6b6c16f07dd279e4f2850113cd359e6b38d6d26ee3db411d8d60a6ef35b47a953758e421afc3af53738c6216e29b8c1ff094a0fba9b7c5b50a194db6429876aa42312b48e14c578bfa1efc64f884d2422212251fca3f18ae035c5254a3f81ba036451f52f981621bf497c536b8022006c0645369809e4d9e34c8a5ca6cb1cec39a8676a6c715a466653618d66091434a81eb0022084a679ccf30e4e33a29afc2870512004c9ac4c1781b6305a8b6c7770ced140e02f916c837706ec281535d80ca024a9adc66505154b3e02692cea6b319740f5535781560a1a9aac69526a701340f553518dde09ba9a7c6b304214d3634a82552697011c0f5533b849e4cea9a4c92d12794d1e2b48a64a65709ec13c9341265608529a2cb75170a11f45de53438a82025a9a0c669041600b299fc6b30429081e13c8206a64f4c9c6084cc58906331299ec64d04e10de63428378a6771acc99cc06504294cde035820e99af122c66b4ca99952036452a53358ad243d2999c045012d4cc60328212a65f01941074c3b8d66084a5e6c0fb00b601f25e4cbc9179a121461d4bc98916121c5e4532d99324c6a5fdc47908e611b45fd532b804219da994c48908fa300298bc05d262d4c9e23d8cd6a64b1adc109532387aa07da990c05d03f54c7e37781bca63b1a9c362531b80be0c0c98b531982fe01f298bc6ab03f1)) (q (ReplayFast.packedGroup 6 0x25a1d3c3a720be53441db839d1df90e9ea698f631f060e9c7af4f63873e0ee47b154d39d963b3c1d08ed8a9a3417c77b83a51e29417e1dd83b50746417aa67c56914e94b6e00d801301254b1696292db05720a8c6f654cd8d160eec01e81d2a99702941ee80df10f622d2a64c68103a5193e1e9864ea98f22a445b94c583f2001c0de54c3a55a4aac2a254c18c4a06baa5fc6930dcd52f63a08762a3f3061c8fc8182a7fb060c9fe91249f63087c1188fb09ecb52f4a5f8edb073e3d92a5fc3b5073a3bfaa5ecf851e2e0e8c83040c9804e006406440c5804a0312872c3c121c91eae34887ed0f5552ee00e802301e504ae1c488c902560612a5cc127033952de0c887ff294a1534a1254b58382070c12c54b381620a3a8e1c26304b6019410b4653895e065c8e190f70bc24be40d7464fa26e193c990865304e14bbe97781a891af058c3df88d6a9631814977c18b030e018402292eea95f011ca56c69503d952ae0588286a95316942cf8152a94f1dc41c554a58322057423d81a2a80f0f0ca0354a380b600c407d807ea94319fc0dd84f711ea2282975c061012a484e00980f29baf4bac6eb46f98df2484aa4fc079293b1644004532384464c8aa4dc6ff0519414ea4d8f6320be0ea4829549ba9363e0c1cb9076a9370e541ce8f72a933126c277549783e60c2a65cc7c10f7a19dc1a98cb8a92b15fc2c1851b01dd524e30287f2a92308cc97e548f80be0ba40fc548d9e963db41138f28a5d7523497582a705523952975d48d1c660acc975548d856a0adc1558e289baf52346eb8def05724baa6ebc2af1bad52367aa8dff055a3dfaa45c1f50a39522640188aea90f130c5668cbaa31b1bfc144483d86be4d943af46118b3e168c3d8460d82c64634a4243338f7e44448c286190ea6211a07bc0f7107a261c4c589270666182e30681a281ef184430580f7034552160b181aca907203c42354818a4a13daa3fc433122d3b367808f07076e3b32a3ec1b7166151ee39094468e031c0414553f587d61f349fa521fa43e0f229fac18b09d601941258212a4c3051ca164bff82ce1f0c8114bfb97fe2fea630c4a118c1476e3e391da9273179c930441f8e024fd21edc3db064210cc20f8939051d4cae0e1932aa543163c95051a38b16468a948c7bb252147f631c91fca35b179c8d6454b8b16152aa3cc3bf23eb1dc43d84cb381b2035c6594e95895a47d26ebc2b11be9311e3e087f6947328e403b8c46998f01440f74c4984060982369c6d30fed28ee6eb81111d29210651d8077189120fe02392688b9b20fc42086110b9a172c91547838f861b8466387f48ef71b7c2a346598ef61e0c32c54778042009c27d80ef0b0132e636b87f0959f32e456783f915b551ce36c9472a8eb446413154738d9e19da7efc2a11fbd487e90f83c4a8e342dc7fc8299206133562278cd482e305c404b5371838e4dc24a9c40b12a551be1a78351161d51b6371854294f3037453c546b84120cf27e4c78128913e463e5849d109936de6db8f91043e3f22218c431130951a60c888010b6546ee1ac91bb00594e9e0b08141030916fe46585bf0bea45da46dd3a7109110c646d8430a8cf04a40288152a6df014c9b7546587fe105c546546396ea14045b851d98baa4762a30c8ed11514f8e25293e288d711ac23c8b8a8fd31edc3f4545f80a2079a097c141025d11c6238847916f52ffe23c8bfea1d30dec874545d844a4c5aa28cb69026e2ef2a25c1c7038a10f2a19c5130b1614aaa17c4ad21ed4ede19d924180d608528b5c849108e1cfc25c4caf83ae09dc1694ca788fe32ba611c48b194d23964c389310fc51f968c984d128a11bb631686ec85e706cc0da944b05e650cc4c3893113ea17fc50c916b143a18c4611814711ca1f945088779142e17b43f34dbb8bd24902179c1b505e628441ff8a19256644e4a174bd38bda4eda44bc5e90c5a1df43f383e9112d248e2f68dba85e706d4a25945d184617fc1ba813114462874179862d0efa2f4c4918a12a8bb06cc0da89f484eb0bf413a545b8066074a65acbbb174614045d6412f833204ba52dccb501b2296a93ec77d112d248e4918896a1d3129493e4553a1d2154aa17d42f1439516603580eea88f1404a2391e8a8af4a3c0635455a4a61cf4a29c5990c2e18642bf85dd108d47a62c591e8a8a318b45e9544f8bfe1902a25d2b32895513658883511419512ea27944d0fa21eb45b1840b0efe512aa27cbbb289b06d450787d10f5a06d4510877d0816512e22b9076a85f17a450b942f14212b361ff840b082e2b32662c4891989511ea0e9446a8931404a234cc99992100c61f54478bd218ac2d554459c6e362c07d8e968a2f1f3428b44a98f9612a48fa54438d32141a4b4c5ed12d1510626f90a2a87f32742bf52758c5e116493a4acb81ae2b2a3d2c7a50f2e19daa1ec50121092b2e06c8acaa863153406c9430a87726244899200a87316648924abb8bd22aea6c2c7410b0525e616982d10e0a36124b4c5ab12421b2c480896912f150de3808552a86b16342af543388f2464aa18c58d0add48062c8854d240150be3dc93b6a43312b490c542d8be62392a15c5fb0a2a16542a24cb98822101465c54298be64a3c9ff52498b2a14542fd92491ffd02763e584b30139509e3e58846a84b24a444454238ef24e6a376c1370dd9) (q (ReplayFast.packedGroup 6 0x125c24e857518fe321c6468c690a0210142018ac1161e52fca06874f207115d65628c7d17ae319c63a80dd02ba15d4a524ac5958a2b1c5ef8bdb17aa32063178082958f153431b80dd02ba2b1c6428c8118e618bc2ce87ff03223ad6a1294a4958f144c30591e8958b3194a238c6a957f49e441b955d17ba323c06e84f32272119424b849d1906322463b8c6d0a26162c0c8815d24550bb69cc8b28827f49e441b955d0e7a1cfc07a813f256652fc89c874f01962cec1768a3f15e90bb63ee82ed1bb225fc08a8ebd148e28742808a48827f49e439e872129be20dcaae9139027e13cc24e8abf24850bb63ee87d91d8d04fe09f82e1a5662b0a09fd279106e557409f9533149904fe39f8b2924f21cf407a88372aba1f742028a430f9604fc24e926f0c3219143a782e105c60bb47fe42e19d6a0b847474a439486490a55fd563158e2b1455e8abf15821df4a235565a9be20dcaae8ac7158a2af455f8ac1102e511aa6fc2ff0baa18cca6f8644aac72cec2028a42a4872f749218aa2aac331e4505955f836e2a1aa45c1c30382096a97ac5992309106697a84192915020e2f385010b16144c041555d8bfa46143218619167e1efc8ee874f0fed556e892942d2736014c4e65559862252aaaabd1e70dc20d8c65c87110e6a1d7aaaac16707da124416650e58ee24392aa9c6190e0555460b3818b29ba4cc20b2c1650315553e3e086cd0fed1c7638e833aa6fb4df41e3554d8f3a48a28e2c0452389552e05390e0aa93140459a5481806a52027dcc7310e053eae7dc82331f55252e7668d6891671cfc25b88b31296212aaa3c3652731551630c9110aa873eb474982f51fa1152e280854aa3e3014c284494b8c4a252a2cbc59723e1550655b815d154554fe34887a92a7b199c3734a438362290aa9dc1b1143953ae31594eaaa734adc96581a4aa6f06c450555358c3204faa99c1b117b91a1e2ac8686aa6306dc50549718c6a200c4b8552f8b32321aa96d49501e92b46568870715ad4c362c08746a6171a4c8e851678d5208ac8b3431986324c92891c6a90d8a4c2c891487d8d5615a406f872b11da21f247cc425072106ee11686a90a4a1a1498681ba8c9f049432741fb80ba1aa411681fa90df23e44378080aa570204a94c86f125e1b12a93c6a91d754e560239394aa4b17743f74a6d8aae044c53655238cda1ec2a90cba901762872a8fca1f01762eaaa8ec66d0e3d546e4fa80bb152954668ab85bcaa2f0c5ca2c55158bf616548a491f0aa1b543449c51cba3aa18948e5456181761c1c2b055138a26163c2b951998e4e46622b1c54d0ac549763be87b724b910762ff841caa2312ac139550f900a46f2a86c91b121a47a221dc439087531ee3198c7aaa17010c04a95098036031aa83c58f2351210e3938842aa0b1efc8e348cb8286232aa81c183204a150498152558bda1df492a550181160622a7fc4810e4e20044214c9782c6325aa03c69f280d117e3df845ea98b071c0e183e6a90319fca40515b832e203c25784429e5b1aac37782f7298921d689b916f2246194443a4ec19d823cb41168db69d83072411c8db69d77456c0fc4a7b9d8235042928eba911b18b43be8a7a8c1320541794575911a244c445863b0a2603743048574a92f0d24a4b54fda4da0b4459854e786f612444b594e7087953ee8a386f707be0a32678c26304c2077410091ba815302a40634c1b803e00940794bf998362fe2223c1c7038a111a60fc163034d068e23d85ed01b2064495081a2983b306c5fb4bf999e22fe260dcc1d183e1e1460d4c1d8efe1e0460e49e78cda0e424f1c9e713c553e608180fd1a5153de29280be99e31df45fa4cc182ca25422a9c5530c4d29861528f3494bf297c5308a1c885310a46788ced0f0a3302a2dc68b28b553d60e181c5067153ce69d810f1ba129863be8a6082e345f40b38871008a1f0c2ff911123ce25f430a8170a4df07548c692bf108d3cee79d927124de3f4279dcf4d1efe0a6479d54f1a0f23e1410e8fc6a9df00541c85417892a126c1c84f5d9eba1f743ec90b09ebb42f43ed90b29d9b08d41148f2a92673b344999416874b0edc7ae43a18742414a1cdc3a507360ec47af43a59ece0e9482754ed84a623caa75c591235b14048d652478e2e491a8c4c6050f7e058c63886150c32186c2f191dd2312069a8dac1632749223e39380db236a20ea41ac8030c66522441888350f2e457c44754e98f860faaa3ac08b028a0774a3a54e7878e13ae89e84eaa9cb12441bd843d12d60c34275523d8f8612440b383eb0c0a247c8bf86912479538e1268c3aa9c3127c61354df9006502c41854b1a96206b2a6ec499184d536e09f94d98c3231c2977c599297d10be1b8842f21dd482e8af874d12e520fe1b181ff241620fc13051658e364e7a448cd8f0c4a4752305c63b1222245449388910c15325e2ff92ef290915de2ff816f0f9612d48ea9165290a09a430f86410bc615dc64b54d78c665356322875909e94ffe318895727fd2bae34787f094df0a2c249828c8d131a2443a4a3986461acc4394a03940628e403d807514dd280e5018aeaa9a7155429184f6a97f17fc32353f18ad2164a996c69327e1145e0b386030a2d0036006821500de178a82fc53f297d3d8e99681d294af04342b48a568a5b167429642f390ae0bca77ec01b0026) (ReplayFast.packedGroup 6 0x24ac637c9031236157440b85aa98db319c4df8c6d13311c363c2870c98db4de46368163003200ac013802108c2272c4e4808518d244448c2936d137626dc30d85891312153428981a71226446a4f9c8010ffe27ca636c163274531ae480943298d3166c91f4c67836e26420a5c4f9003200ac9b9939b0f42052a5edc7c317b51bb62f584570dd9319640e855c98c3058c0138021277a03cc9d24c2f8f42249a5f0c5f90b712f7e00c802b2756539c0a94bdd8c624e5a493c5f9124d2f6e2fe93c897b30954a574bd78c0a480c2f08183230a13d43fb950304ae47e25eac7c302de4f225e8c0d9196d1cbe30d93928e5b1cb4328872e967b39243ee8e708d071c643414873862e21ca31fc6330c7d21f6375887c95930ec4a2d4001823a149c0004ac78d3e51e2562cd7f1587042469f4ac1814e4a649454aab96922d2c2808b4e8d4b004490945cf80c23bf4079452da27214b40b18c71240617fc30d818b034e01849c293328adf144c280854d286635ec2b7452da56644e424d849f094614b423082ff0c66494c2f28a0d15122d445aa8b4316922d2c5a7927b169a18e40ad80770a02167428985cf286514b624f8a0d2566126c24f84a308ca14b45448b5316a22d0c2f88405158114b68c2852d0eb613d2296c49f2272444430d85fd230a16643528aab0a5a553c30c8617092a1fdc2f081a7183613d41b487530eb22ca406594ab271a1c0c96292cb0d3e07ac00c88a2955717f4aa791110c36126c24f88fb0dc20dac13085e1042e01ac0d3452d893e44e42fe91850b321624959849b23c61fc43f986bf0f6a14b45618aab00ee30ba296ca8916862d245a78b4d02b617bc2964ac380ea01e45644ac196aa2afc5a748659a02219255fc85124b92af655e8f0102fe352a55ec17b02f2364a55cc5ff03152ade26a8481165d2a8e4c4891323d1291e17f85d711cd15d659e8575148e1184319813f18f25584598927905fe2a8c0ac92b30bae17944739253150e2ce459b8b3f165e056c2ce86370a2647ec8774aa38f761ee464a4a47948e2cb22bacb3d18f22bd42ba8a0a94a3087480f4a4f8f2e543a526c4b1192d291e59e863318e2291a525c7592711291e5238a869493140481e4a47948e54dc57a4a47aa6252645984a438f8623ea51fc7c323c9289600981ee93f31f1c1c283ea924f051c2de48fb8bfa4792445c7a128591f7e4bf85070d261fc20c6c163012206323eaca51036a2f822d7c0ed22e915d60d88a868ae71664323413f827e056689c8b32827f15cc3198159027e2cfc4288b3c8ae715cc9298b368ae7144c0ac85ed027e15d42d78a0b0b1e01dc29588fb121a06c43ea8b3115ea538459480db0ae615bc393854d19151f5650581b70b5f04fc5438b3f02b2214463c8b3c8aeb4acc2ba415982b22cec23085fd12fa55742d78b310c864614a70861b0b1216645948863166a2ccc59e8b37165a1ff494847d38f76121c8d146a581364bac37091df034d16be4298b3c82b32cec57a8b3502b2282a176d55b0fe105660d8897d166605648c28599166d0566aae86390a261534900890f122206d459892b302b251a459c4159aaba18e45438b2f08c24acc91e8b39165a16742f387bb02ba249a09fd4df027e2cc41768857167904fe0ac9455027d05662d79139148d04fe2d79279144a147c2d7813f24f2056463892b30c32287452482e118c2140407a8a3f1d3d0566352863b0a260bb42f685af29be4acc52789f9143a29240ac859d0c561df404194490fa644ba352ca4b0b5f0bb409f92790b5e44e4a2a86a50bda1f7c39f8b2901ea222c3ea85af28aa1f7c39f9279027e44e435282ed0bda2ca407a888b147e1c842c78ea103621d2c9598ac32aca3a8a445c72117b22a8c289858f01b601dc2b98ea11a7a24443a591ab11fe2f5c7518dd30ab650ca3efc5af28aa1a94176927929be3e443ef8bdf17b22f4455186370a261ee40ad85ed25662f6c5eb859d0efa221e492891b28911f7e7c893df05da16bca2a86a50bda49e43ea80d903622adc55c95410f724a84a5247d583622b02352d2790b5e44e45ea81b1157916be09f927918e24acca5f91390c3216641708c6116662bd407a8a3f1d3e15d6aa48b3885db20dcaae8b3a85c347c48d38182827f04fca6f836b161e4acc89c82e10fba1f6420182ed1f222afc6378c6b18ca319c6408c6885db04fc1b58b0f05c2100c93c88372aba1d4ca5f86452a6a290a170d13906ca2ca41b58b0f24f220dcaae8bdd149a320c644807901ae164417087530e7a52fc07a809b1a810b8641b955d256632442ce927917ba18eca6f8c9319f232249ef8f91157e31dc63694b7191d04fe09f82e124f220dcaae8bdd27be31dc0c894df19261ffc31d8f9118da4acc55f93991922322467c8c8f165216742a680dd1d690b8617687d90fba04fc7c893df24f20b8463892b322722afc30c8629108e40948ec81310aea31946358c67010631a22bac07305ba52fc2c487df0fb21f7459c85af1236248444389010aea35ac352952e8aeb2f546398a3f29490b863ef87d51f224f7c93c88372aba44e4921863b157e290c2ba815d080a037455e8ab9294a144c44589270b3a0b82521ca43156d2afea2992528aeb31a42028ac0827f1c8409f873d0e7e2ca455f87df0fb21f543ee927929be4acc279913908ca)))) (q (q (ReplayFast.packedGroup 6 0x313607f8c3785e20d5a5e5cc37189a12245e5450381fe140a75ec2eb1d793a6e5968b3f09122bd253cc2271d350b9e173932285a30b4409f8a788cfb096c4df8b0e8b271a9c33e823d0b253af611183d303ef1aac0fb4eb584460f4c0fb4ea5847a0d5274fc2e5263d3a6e354948e9d1701249b34e4985d65172646c525191937b630a85d1245d378e2268b2e9b7305fc5e64db18c2a174432145938fb61b0a27bc5d10c4d10fe27b843f0b2523de08388f690fb040443e48f78aaa23da6bdc6ab263635aea30872a9a8315a469ed31b114e21ec06f4cf9852a3952155c2ab19f2383c1518e2899f30ae41528fd0855738cc7ec82a120590a4e14982a905620a5c7a14293855637fc1498e1e85570a641558dec99df0a4493583a48b6f45dca0385b6998b1a9c01982390a4e4a248714cb78b22113484c4caf83c60b62517c5e7145d325630b857e990b321473290cd0ab24342536c52314d9321664290d70aae39e2642c5550ab639b253fc0b101dd24ce2c88db0897329f44298a7e886f12e4a1384be874324cc21b93011d9e0ec478a439b99be1404677433f867e0e6c829433f87420cfa21bc93326020ea41d68ed883cb1bbc17b931703ca06f221ac437086921f602f887c92332464380836d0b06165c03080b12956026c9d980ee92334be418992e30e0243e477e431984960c6247bcc850a4623dc48c93f090fb0c0c050887c94f313d480d94fc94b7296c06b8a7899271df4a244c918a4a36e2647c2fd2995295e1788a56991b00d4a504c538c5a314a5e6c0311799158e3178562810718ac0414c8b901a3ee2644c5f327fd321e3e5926e990b1a14a694c8385525242564c2351591320642891b28f571dbc3d54329865251fa63fc63324a52f7e27e8bde98eb0b249bd4c73859e4b3a636c0b7286d1c0605b870091bf237c0424207a9ea081a629c5e918a5254e42b895298d321448cd4c6790ae492a630c62b23412f7ea3b808497bb18cc93f4bd78c6250a25eac479198920ee41d8a5192ba544a4f9c043239d27c640891da8633019418c49ed809e4da494a920686630cc498349e19eea3db43eb8f7293bf072c6ad8f6d045a3ca24eecef3209926fe4ee89bf291a088c1158f5293bb27747d5822f046e3eba4eecf291e4e08f479749bf8436088452849b38cba548a4d3c1c50026009c058816c934707a40f3865d00260a324ced4ab050e06540d545638b1a158a493c603011a06122d0c32b26210bce58981f316ad06b61ae8cae810b267404285a1035a26fc17992df137627243e880190ce600ac013866100422f7449387a90a522f7c4d387b902ba221c89c89b6910f17a42ce86370a26221a493c4f90ef21dfc3be89a3124e270a179c9b3133a16840d682f31391276e6f38de3054e377a4ced3910b412336319880924fd1686042899d032e233401380211366168494248cd919a319a4ebc7590c8d26ae42889ec919b26740d687d102c602144d585ff119926ae4ce8c550109265630d8c708b7316dc1e185b8919b1354a094821904223324a0d1c7104317844a041ad835a26744ca89c51042186c30c808525be0064337802726f2485c9c1828b230a13d45eb84450eb643943f8499b8b1246124cad1111389208663a89b2810b02144d5470d8c5a115c38641ad835a02144d58c6118cd06b64e289b30e2a49e400c85fd18d22f5404289bf0ce600ac01089f113ba26544f089d70722276c4ef81ad0bce266c04a882093e3009c010814b092a309c0794999847a08dc6ab466986be4f8a0d6d3790cd206b24c8c7bf2421052e0cb9284810b052c04289c48b43538407940858b424acc89c89bb138631c430d94bf256631e44df854d0b1202140a589f3133a26dc4e48c73190117c642889f08b4326642d08019004202544df85f1137620869598019004e031c27c802b004226dc29489910a02162c03b8d3101fa15ba140cc8724f902166428c831366052c14085fb09f2006401584fb004e00842d080850b3644545ee87b90a86272429486bf089a18b42f487ff10ae1df441042818502168627c801909f600842fd8c6d0b3631fa140c5a109f6180c9bb89cb222a272414089ba990f0fa46dd4c8582962712641c9b3029626dc6418c7918cf319c4cc4c83937626444e284f900422724226885719024dcc5ee91b1133201dc6d34c819392271427c86730cc2270c3d485010efa434a140d3af130a1c2442a84f9003200ac0138021089a4eec3178281284614a263fc0930a8931f63db91a298ef4dcc935939a90432084384913098db13e427d85fb0b3651b2444c4b51b1e05bca604669937e19bc0138669004214b424f80db0e4e1d1c07982171d363a941e98e8a874b4e34962433fa0a60cfc1d2839a867f414c1d6839a842b085419f41ad804e00840b194e101e606b22d9c6050f86217caa89555123d052e63689b3137626fc0a58c710c3627cc63b8c7926f226744e481910a9a18dc00c802b004e00843ff85b31112264406c94a5010931de95980190056009c010852893e7009c010918102c6127c07981a68297006401580270042052c29492df133a26fc63689b3230a16242fe82ff1376266400c802b09f2009c010927917aa27cc04289cb08fa31a44c88095136e140403b92910a5a36a2636cc6d133a31d60da899098e718bc2ce85010bce) (ReplayFast.packedGroup 6 0x1bf435a8746a363161c04247e3903a1f8a83fc0ed0109203e237907e8df3203c0cb84af238e1be487b490b82ce4f1a475c5ff23de23ac02293aa8b73158c48592748b6f16e42db4f959f2a46c47be82b91bf946c615a82b71ca53e567378f95056642b28cccc6d086916e68bb85b88b7f122c06e91988b6f4a942db93e90b7d3ee62ff8fb8a35f117c5ad51ab809a52b233ec4570cf9117e22f8b66a0a308847da47818f022a427c1ce5b21720a947fd435386a6069217acfe505ea3a72556cf8308120fcc5564f83986a0fdc5574f039e063da41d190509eb3186c2224e359eb238d415382a91cb138d671a90309eb33e0c7ac82ad1c05418676483b91eb13bfe32f953c8ddb3bfc1ca86ec9dff41841d58efea2f31c5c97988e300a645e490351a180ba1aa4941519b8ba6175435e4fd3a04e38b41508fd2a3231f747f25131849244c28b6d16d1ff60ab4712516d852e0a5472d51318d6649027aacee7066d3d0e43d88c48c931924325872a9e7713ec27e857f010932fe79d8cbf1eaa0a541578f429eab3d541518f34997f3cec93882b5197d253e4a791311c4e0abc722513185720ab4810494fa03238ec158907287030e044a744238156108c897d49b1061274e05589d2a23f02ac146511ba1ce15fa87cc5d32a49439e97c87410e021602517c62b145d43969f6918d1061404680890e7054e0ab470250119cb63e1415490329dcf1d0404293648053005c014814d26e13b7e31b941e9c3f3b7c70f8ee69dbf404470fce1f07560e648094e1f9dd20e547724cf98c42146489542ab85563b7c70f829719f1387e76f8ff5055a387a76fc2af05620a6470a40cd80460332174c2e91f4d352634a869b254d32e6302954f06a632e4a49485f803a00440a942cd8c0a247c0b3885f059a53a20b6c0e902d92986530817902f635d2530cd4902fe3b7a149c29314c1435e14394ab1c6702d40d34e0f808e091c0f34a2585120a1c32e8a249bdf1f0c62f83ee825b04b40ce4a619c6637bc15b8a609bdf37bc14f8e0e819b005406646af8d5e1b9a78ac01325713be634f920c9da33b4478a8ef89da30e5c1cc8ed0a12b011c0f35053893613ca74ac341023e041451d47458e8a1f2474a4f378a724dba3b9c77302ce25ac1bd93f4979b21b45e64f0b83ea4cc2616c0231e6d2f2695981528eeb10f43ba8442876341ac7bb8bc907620ebc84a82cd1e152f268358f77072e415a550c995230127de4fb9053154127de5e4905313ed2f260d88a84978b2f245e28c2ca0a72bcc0d88a088eef0e0c3bb501fa03e08d411d8f52a03f407c1188f6ca09b036c8cc4ffd82c652c48c04fd98bfe475a7dcc163030938ce1498f551fb20a747194faf85161c04144819b0c4d3eae58a841516ed2b76658911f08260fec56e46f98bb61be27c8c49509dd25969cd896528593d8619580610af23c1e05880f2996332c4557911f156532c66588c35080a310a658c3fd223e30e2609c7510ea615225f3cc1308ee11e45f34c13996211d460941fd80fa07f498b4ef38d0208e487141bd8dde0bdc0de4eb7845a0bdc468c03127a50ca60e2832922d922b62ea845c901b202c40688ad251922066d28da7102e36823eac80b101a2204946477fa39e004494544a38faa35a224ed2b3029d11fe00991ae87173bcc30c8c710716444454d438b9de6203c1c5861918e22a3c54592791506128c40187d10efe2344546849d013a515454489f501ea1bec23f8eb725661eb21c5c38b1de653645484ef3aa8a3bcc1c58b5b24f22be40d88a0e9de73bcc93c880325661eb40b9814f1e0e3d842088b069ec31044a9d4f07961206c450f4ef389460e2c401880f0c322df422892b102e6053c7798781826e2e4a208c411026e1e0478347ed8fda247a793c0db16a5128e40184a3071613bc5cb44a39006536454e838b172e128c58581b114413c561d78f609de71eb42148f14959b005404b438b90060e2c5b394d9101e0e2c779845f1e4e215c56690789e4f0e2c30c911116c93bce31291d52a8a0e2c5b2860915f13aee33d86eb0d864d243944de380be1aa41748eba8fdb1a443fb46ed87323c5a1c5c7ed08ae378c40787ed2a8a1bb4405862523aa0e2c5c38f2716ed378e42b840b20f11bb6aa287ed0ff6186463892b30dda18240d98a9a8ddb2c245418b0710ae1bb23eac7d51f7d315e02894ac93233eb4181902e90e31a6c34b83a08fdb203c401867d10162e243f6838b16f20fcc77947ed9006189430c91d5161606cc6388a9c8fab08e4795467d88922e2222fc44d16b10bbe177845f02ce2ffc5ed8a4d0faa12cc62b445f898619f43df899108be444425b861922d519f659f82ef8cfa2c3c6f187790aea04fc52188fb12fa1ed45968b35166611cc8c8862f05de261422b86cb165628bc3d08b388cfb3e44302954f12fa08646f18575027e4acc638918510e2062c30a86170c32166493580452666021400e801f198201940a988a30fda1cd433e94f113ae11343818285165d3e4609f85e1260646143ad901a9bc7282c0da81590a3e378c8c48af49bc706d48f18f911bc6544457a4de38aea378ca378b0f07f615d409f8b3f08e60be48c84f91965a3dce302891e9e5f06d457a4f2787e61134779c371209d3b6625591e09d8f0c9ca554c31864652aa5e2cc3109122f120fbc2eb03ed)) (q (ReplayFast.packedGroup 6 0x153e0b1854e8dff1bfca5949fb93f62b8403c8aae94cb4ac465480d701ba2992958ca271812036c5f252a796462afc59252a1975a2afc5d5529995362a7c55f8a9ca52b4a4450d80dd14194a4606b80d916994a365818b010a022c1a944c50116fd4a165d7850117494a0e14e8e5a88d711ac5be8483173149fe51180bb175d49f65a38b7d09022e6293acb950efa2e4a938c1b1153524ee49d8aff140e06dc541493b927628540d989f4a4df269c303525da6e617cc31893fca4ab38ec7b3829d1fc9494671d924f9ece0adc8394f33844a3cca925d09503ce01440c152438cbe5472920cf7f072e416a61fcf811cae0a747fb4bd18e0e39e2531c0d717a128c661f8a3100f6298a61fc07700ea30fa644d107191148fe2408aa2a47b1c9c2c680db2785218e24d94c510c548be06d891ca4574acc0d1521ba0320aa47b3521382820df48a752119afe03ec749520b8dde017435582f7240707e4a308728a3f31f6c81551eda40e0b6a5e6cbcd113547962ad90b8a3c304c47dc507f8962531483f51dfa19a47ac73651c5a34e47c47dc507fa90a41fc64b51b984063d522a7c54f18e132269278442983b4714644447f8be618c494780c708fe2f5a5fcc04f018d0a063168280885f2004217490b97f230722a8cf3b0aa119f63e1890a88bf19f422f4add89862b7247bc03511ed1fb63e187ec9de718b48dc464f8732193a55fc5e9157d20460198ef28eef20443bb4c838d02320a5c9c1a31725273602789cca3af1cdc398873d010a19da678d4b519e146eea2591ba81ef18e407b428190ae0a02217c47d085d46e642b927c8c9f08a432751b185fa4cd2760c0731d8146a62c5925497f31f445fc516b8c6217cc16d82d30156515a3e6c7cd22d51c76773946b0e3907d60fa8f54a2f3166c2a3516b8bba1f1c8dc51018ad235ee1818d7a8c17182c48e4cb381fe351a60ac98318ed2ffe3e2916a97d312dc3a1494d99662fa406d8c14888f253422341af82de1f2c25a8d8f239618949d681ae86d31c9c1b442cd8e6609fc166491d8a9a2ffa46fc7210ec520ae905875911bd203627d84fd23611d0e40687428c6b1e6c2dd8635123a20248bc882a985f44ac5ee47f58c0a1e840a38c2f030640943fa471d9dce1c7276cc27722012ffe2c591a897b7058c5ed8bff149936162cc80ed22923612465c5f70f42232a466c7271199111e0cb84ab088e3b623fad2e70fe92a8e3938aa325ed47562c08084866b070c0e28334a37f153c320456f8bce162c2b751a38c32190231bc63723d9460e471930ea2831f043de868282af055c9de50ff832e12ac87f48618962218289dc5130b1624348c150238bfe4e040b387cb204612d464b5101a76e4f82844c5130b1644ea7fec1452a013ae6145801303d535b63e584b51ad938ce8b690329323264474949c3909a212c2f094c09383471c25785e1185123ae0218efd018d237648b85a11c65233606d94968fa70b4c8d582d68a3b00740b0851c8ee70b4ca0c82d6803f007c00b80952201171e30f81a68a9f186c0d3452d896e2a82279d20501d600b224bc815119a15d2246d3c119010da606d951283470da40d18b070b8e4ecc5c289c313823ff424d88d7177a2dd43dd8801092d0da62e3848d1772171c0d18b0727662e143ff836916ea1ee424bc5c703462c1c9d98ba924f244e45de9345154252fc5cf852d0b32468c5d8448d98f22eea1b4c5c703462c1c4e188ea8347171c63c81a2859b153c38141a38b8e2ea45dd81a3059a123491e8bbd16ea1ff489c92f5242e2e7c5d887d3169d0b3616681a317762ee442893dd17790b361668b7517760da45de89d51312244c50e85c7175244e4a5f91df173d0da61668b75034628740cf849724364f7c5a7873d1d710b360d185c70ee613ca0d1ca1d17522e140d182cd16ea44e497a8b9f1762036490091bf29490b365c281a3059a171a0d1ca1d17762ee41b48b7502ba1ee446e8851177a44e4a2a8b9f03462ec246ecbbb06d22dd423d8191175242245d49547270623721b4cbb91776171c1b4885129b62ef21b4cba917760da4844d1d7130a1c249eb938316710da60c88bbb175202741b48b4f28422ce246ecb4f11ba2ce263ec7c707d513ce89c85ff09224eac27991ef148f0dac0229141012d24a695482d290c74de47fe45c79752475493c8bbd22722e7c2e38197148e052c26a88e7177603445ba85d70ffa190c32386190b12166450e8bb10a9a1f4c8d48b4f121e494448285631671171e8ea9139173e49e45de8ba9170a20048f08b4f0902171c5dd846118fe31f22e3cba923aa44e45cf9279177a28742c88a990c5e171c5d8859924a64bd430d8bb910c621445ba84052111171e5d491d522722e7c93c8bbd170a20048f08b4f090228742c886390a9a036c3e991a323522dd42e3890f10c6063c4944c7d977231f45d851e1a9c247568ea8b06a3bf48042cc8bb0a3bb029c94c80f0a3b70044a8451d98b2a191a311c6210afd13b62c8800486d30da427646218c42188c2204a518fe21ef43d848dba9fe1c9c06d8a508ee7539424887728fab1f5446d48eb8936531447551d5a3aa28728ebcbbd27b62ee28eac1b11531456683c8f170dda0ecc8ac90bc859b45fc37086052a9e0b328d9c4b50faa363a2d9c38b23b90b362d982cc8e8f1a5434f87f48d6b) (q (ReplayFast.packedGroup 6 0x470697c819282db05a40b65149a6522ff281ad149143d38ae2ff91ee9b0311e42398afa8e4b1c1c634465981fa15ba2a5c62b0a9518e631c87bb23824db2007c00f0e4a19624a9d0351c56044c6c043e98ffa1edc1f48952a93318bc5d45493821a046468f549182263742a46c85d196152168928a98a8ff11e457b5319957e4c628a4c1b516112bb650f81b715351616576858499e7299c66e859119c532ae5c88a150b1a2e3a576c5830ba64522559ccf3195529c6538807500f22bb2538ca7100f62812420c841156525de316877d0bd225da98cd125143943f64369318946728cc87e8a36a8f3147c37352e5862e03d4a8b80b30afd3bde77b92e4a8ef1f74a8f546d8cb651b2a37c69b059e1c7aa36c6650e3d517637b82c50d363ae2746ce8d053a3a126bbcd771a5d21266ae8d4b07463632422c5a31016211442453f1a8ba045c9f84845908a2b12a2ece51021e3672972d0a51b3a149484c4d779aee0a746ae4d15a5ca3454a2e546b80ce150aa34c2971ca1518616f8a0c8f2317dc3c887eea3ab13ec27e91d4a5cb4b946ea545d9d2604048144faf8dee3ebc9f652e59c520434728523b803648ea3bbc2c50d1e1bdc0e286e10d9a238c97281eb0cee228c00987770c0d345608c80ff1d51344e6898d150552341a7d7c8091f5d516e6cf822920e151666f38e4f0b5239629d6d3ad1afe38a40899028a2bf457c4b94aeb8d2e2baa7becf7d1ca60a747f94fed9eee3fb414e8e4ca7a70adc72d538da71a40ac80c82411afd08ce1198f4d1afe08e48155379a6f24f4c6bf54578492150402393cca8a74b34729441b8cb6197420d8212a86f50dc8394517808e01949ae8517012d51361209072a89308dc839521199824842a23c3030dd6480a4a4c2eb12923922a1bc17d1e212b163138435016a245a561cac3158950b602e9202a7a74f4c8144ac39586040c749530388c6178498152d79fe24b5c7284db990da36e2a14c11d214d1dfe18f85790efd2546031895085bf0b7caa1487d90fa3a72a12ca6900f2337a9c9d3931afe08a480c5393844a4e4a9cec05d27394d669ac8dd5020634baa11d395269a4f8aa10c22920e5507e7048e3b045234ba92cc1e903ce197492c5419848208b47da53f1823a34ba9f1c69f0fe14f7e6bb8da1054a34ba067d22527be033c9ef93e29d9b0874839429f9fca41cc14f8f6692973b344a58fb49d9b4fc410f8ecd1ecd4fc66ae821d1b254fa69f493f120e208747be4f5f80d64a2a77bcef72136149c6cd4ef78a42148c6cf42f585ea3ed21ccc3971ebe0e647674397872e0ebc77b53f1a7e24fa2a09d4131efa35741208f66a827504c11a82371b3d504e83882391b254fc611582211ecd4d6607e810f1a7d4bf664d906326b1083e108820f0cb600440f552878d521a04361928725f9128e9f884a2a81b3ab46ea82b71d094ffe15b8e4ca6b7083c108801b26b54ff6423948323194fd687b918d10954fc69f88221045a35725f5ca5b17d54fc67be8d9f043e3efa9f4cfbf1e5608dc7da53e3a936212a9f0d0a71ef60adc728530d8be616da540ca8110ae214c5e04a81977e21545e144b9a61a12e442b8855150119ee05080fb0cf54f5e35486c2a423484471453d3820e3a4a9e3ca9f00ee2e929e0c1c123050d1e9e3944d06960d1c50453ada7824eb29e4d275288d4f1e5a38b19069228529e1d275172d485695987ae85130a4414451c78b224852643c73d010a1cdc398899306521f5220dc01b05151066643841a85d31cf404287370e62475c4c988d50b461062171c0f5238e168216fc2e31d1a0b7c74442e385c60ba29e0c11f02223942986ca6b14d22144533441f8b421bf420f930c9d333a1474c83a31cf94de69bc8d9d021a34fa8e1c25b0d6e470a9aec04726b94e5e57b92911419480e35592028f1b03c49cb878ca77b176c30e8846a73b00c403f44b389664e72907c5d30baa1af4907537b81624dea76ecfc51f7a16a476e4539a2e214e489253b79ca2429c2ad9098a75b34bc08c80089983330469780ff1a7d4e9629190a0998304140888dd48c0b025c04d860519814e8e2fe87f6a7331bac880539780d203c29c9c2231b25482e7468eaf24163a229c8d16f1e594e369c68d9f047641c29c6c23f047a364a561c11b158508ce1198d5d047e3df2119c2330462367a090c121214d4e0635386ab1f7d316662c83548a17147c285537b864651629bcc11f020a3aa26b5c6ab1ad64c5a9bbc10506ad4d960e8909ca69300cc8a6889b10da017498cc11d2631489618986fd2449037e02d810701bd489615f9224a68b095c359830d2661093e1278a38a687088c83c533580ca093c9914955a2e225544c153338a7245da991c04326854c7e16f86a90d8a24bca634c37820a30da988d52929450b2e34d82cb27294c3e110930790ea224c0e840bf8226155c05f467b8cf6156ca7b51d18d324742980ca170a022872975d4bf01354b9e5048a8500ee2c6a971ca19163a01e45cd4c678b3203c2611ca530d9130166028c2319c10fa61f48c66a5bf1b2c51752cf821e369a94cd29915314b162d48a02a573043c2b7447d896e49ca233c47d08ce2e2c2398b6a88fb2df45cc847d16d94ac60db8a9ea4fb036c5c851e5a4fa47668ec846908ee2e2a8eccb4508da2d52654d0a323ca396a557c5fb23b1) (ReplayFast.packedGroup 6 0xb6616c83a501950bbe1778be3194a11e465142ef85de11d466b42ef980611dc600418d911a136c55f41598efa27420abcf69076e41f209fc48308624432065c1571416032c59d81591e1215d459a862d0efa2cc409f85910a0225a4360871d09e9032e97a80ca82af032c0ab9455167d055e2ba8a0b031a2cbc236844d0b5e2cec177815716510bbe0c68b2f08da15d422685af167620dc2618a0b027e0b741a582ef290d16be2ba888d1e110bbe521836d2065063606594a515ea4bd42ba8b3b1e1206342d78b28831b17a431683e916560b7423b92311dde2afa065ca0b031a2cc40658f2e82af0bbcaaf40cb966e0564289818d166215d40658b2911664acc59f8b390b3a179c59a85bf16761edc3be93bb110e055c59745bf8aea0bbc8888a870c3618e44308b2c831b032c59494e101962ca459b8a0b2a8e05642898af501b215d409f8b3f031a2cec78485ed0b3a47f41b292391659063659f815915ea130c09f871529ba3b2c5968e9b0bce0574a5040cb81962a1c2df8b3f14165264505927928f9032e2df8b3f05ba2cdc09f85750196063493c8c550aee2cec5988b2f165a225c78440cb966e282c06d82dd15ea03d40da8a0b027e4acc0ac8ecb01962cd495c8ddc8b7f2cdc50585bf0b1e05622dfc5750ffa05645058863150e1c9c06d813f0a2620ec2df87b715ea063459d48638e4e036c09f886302b2163c41d813f03622bd443185cb0f76413455b8b2c90c71ff42ba418d9416036c09f8f5b16624ecc46b8863165e2cfc59688010e4e1eec877883b13122ccc45d818d119a2c3a7adcf5b14153ec62e5888e9eb704fc2ba81590a3e163c2899189167e11dc3fe904c888f0a0c2234f09a5662ce2765c1a316610a6615782991fe63fe43ed8fe49d8308ac9eb4ea1889e11545be4db79b6e03fc0868e409b6f3a8408c8dd2989f3b046db8c4f1abd122e5a38b9909162bfa743cecb1b960ae47434ecb856a0acc6ed4de19bc216a470c4d6d8572412a67cca611e0a0a8c55e47858efa1e145b245bd9bae4d5c65f4397877e16f21cacef5072e0eac1ca8eca99134e5c94880db16092f7e2cc8bdf19f1203680c87dd20551bb640686ed1911121e243923c996751146598105022237726a3c1b11515311e19f88c907411b5636a8c46991341547844a5194a21fda634c77d18d131468838359005a11041c38c8882cb021c0b24a018f7a1b84a459141107a1d7c0ed832f04b51b4e1e68129078d18063e086010da50cc66b684a906623142472c7b70efa23948c949ff8cba076c9c543499b1604246a3424383e60d2412149fda8f62c7a041c9fd1402020c4ff4f33804a005c06385649b8b2d540f98b7a9b77206c6e2421b843636ec7d88f329ae304a45e44d658bf6269210dcdbb1aca086c6b84dbb9b163ec47ad481fa54e2c9a244c7b70ffa21443be881f1b750f660ae848907b22752a72c3cd29ca0f222dec3bd22ee16f2a72c3bd2a312b3630c83d683c70ac4814405985b60b5c0f18058803b007456642cd8d060b34a7253758522032a844d50d26ea4222680c1c71a0124a649482da8b8f4cdc2e39400a9d334e472582411ce5539e0e38663038219d43d483c6a9cb076c33b48438f76121c42151eda2ee47b2a43c4bb212d48c62539230a38312bc8e05231832e227c628837b246131f61bf8c7ca7171c649c54e7b9c961f6c73d535d9eba41e28e0c8212382456a986c65329c946b631591aca50f088494340bf8a4602fa75dc6a71d75251e2c5894690bb104c42e4acfa90e2b3a4bbc85112ed033e15f80ce902718c4986439787520e5a20cc325083114e629c9176859b204c1664f5f862e3d7a3c8c7bd0f214566123935c8e3b2c3c1b58b30866b0cd438e43298dfa0ca2406c39322b1081e40682068a3b169428e51a1845a4682466c4871199234611688d09bc7089c6f140e981da0214074520990264822777c3ff16591ade35b876497cb11b45f246dd8f3e1b72455ceef207616a482444f382c6453c49384f28487100c49186c100f225bc4558242a9cb4afc86b85e127f9033e05580cea9b706d457c54d9836e2a5aa58c1b715153eae71b94b12095251e280862b128d2f567d583fb07fe2c8a3dfc7bf22222f548c286190e9e211a89dd13b1205534e54a94cb98f22eb2a63d12503455316a5792e700f22a4aa60c95928861d9a204c40915160fcc5464f1f826e3c7a2a5c5e70a9516ee09885bb0f0152de2f380790a9552d605d8d38a4bf18bc92f42ed8f420bb2659ccb31a7136d66da8d390ab6371a5e8c0bb17a152c62ad903c88130ff42048b56a95f05cc03a92e6a95b1ff44008b88928f144c4a3525f8a02179c3c2925f0b5552660d88af4a3ff324c8d4891b121a03f448e5113952614048ff8c7f152d2fee0c88b7c97ab1efc9d1495797f62f5246dc7b711b50256316949880cf17cc4ab809500c6019c88950f1836e2a72665c5df21e131066658401188152960da8a0aa94704c420e54a18f7603da65dc0d917f92b3e5678cba90bb05cc42e8401199d49c650f927116114ca65b38bbf07f22de291fc801247d4c9e99394f929e54c9e08d8109022a347a5f2c48309022f928f7c111023e3972553caa709122b6a6becd7d022a046c6964431900210c25eacbd5264e334a8a4cc0f091233425eacbd5229135f66be810f1c4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c614888f0985f0a4464d40c38522030a608c29122ad3016148914686ef0a441bb4c03852244fa49bc291126d273e148910a8ce30a4433842cf859e032a0ecc1d9019507860f080ca83df0a440f742c38586032a164c2c901950b1e16380ca858b0b1406542bd857a032a160c2c101950afe15f80ca84f709ec065427f84fe032a13cc2790195075e0eb80ca83d30a440f441eb852207aa0f3c29103cd0db6148836c850f0a4414347138e26032a1b3c36701950d7e1af80ca8e3f0a4438f428d85220a32145c29105150b6e16d80ca85ab0b5406541db83b6032a38cc71901950d761ae80ca84ef09dc065427d84fa032a3cdc633271113763cd92f3257a259202cc059019505d62c585010c5616742a5855f1206241c4e784dd02ea24e2600c491113d2bc6021804b286e368256fc2911fa24d5c9f68a251bad172e2c6923d0b964132469c1631ffa061c0b2814101d2234c0164abd855e39ba502ce771cde1f5c73c489795be114c5784841873e3d222e8c5d1055a0a5469346f38c0e44ba2f2ce3105423f5a2e8cd29054235ca275ca711081127e83987db2159126644b8fdd054651c48fc9018862b516c76e419da4d61a7c9a58182810707049c1863305fe1ecca9c84ef09ea17442e985d50eb6020c24f8493063a0c5435e819d034a20c440387a4833b54e40e0869b03d62ab40098015105e067437987a481071ecc31982ff0baa1d6c2e993832a72020c0e0820f248e1d643a988310d7a2ab2041d4d709de13ac9c181a525961a7c9a9926b2696060c3d381a303d61e743bc80cb0932126c9af863312c6418c92985e5157a4d64a8d8a05259a020a2f2c1832706032c2f2896b9e0a0a8c53045e58f66162417f85e5102a4e0c06594d32a36444a1f3c3e722060ef41ba44eb9802124444f84eb12d530069c1953897d344dc9c845bf81f616fa09fc191027d111e37e8676803300642234be78032314202cc01900b1280600c8a00859b006416640e78032039a279c01909e505b600c816c8eef00643bb4be38032457a59fc01927812cee00c920e967300648c147cd80321f3259bc01917d118d600c8634866b006419a4b35803230ba599c0192281232e00c88ca949b0064526435380320d4a598c01919712cbe00c91b291c70064471432980320ca23eac0190fa91d0e00c87428d0700643414b2d8032449a4b8c01912e12cae00c95569653006464b4b0f803233c23d2c0190f4920d600c883495eb00648dd483d803220f256dc01928e51fae00c87ea956f0064661435980320d62556c0192255228e00c88a2828700640a149938032264a46ac01911a92a1e00c9106941700648844677803219da016c019005927be33a8ffb1c4a0acc7a349eb8a9a28bc2808707233d27a60bf907293cb2e8455f8ba293c718b463449dd852a4f2a44bd045112e40824e8c2b91ede3cc41148d6293970ad44e58d99043a35ba4e5c235043e3eea4e4c9c9056a34dc11a8e449393348c6f582291be527161158dea937708dc1108e06936f26dc11b9050936f3cac1158f668cdf19bc9f049aba14a0ae4733466f8cde0ad415c8dfa9353411481582b91c61268619082128b7b41847a6440fa70616f406543f587ea103c667496988b611545cb440d856a0ae46f943b1955a0fd4203840d15b50eb6585870716050ea65f28ca71821055e1d88157075a0ea47c448cd88b6115462248638d2e47d241dcaeb14a11eee3dd8b1907ea2db23ddc40707e62c523d8cbe718091c7600c954f0d051c6e7a282b31c4119d633a829b250519d67c282a11c0919ce3398f851c0a0ae47d046738ce64f4c85c4673856a0acc73c466f9f260acc734466182f237922f8c17b02fe34822dfc52511a115967eb8e1d055a3fca2aac71b019514a693380ca89fb1f2c0e181c7096a05bc1f844498eb20b6217cc8550892102c17c93ae89f707140e38465087a11b44d444879342121c0e381c109f60cfa243c1c1038e2684243833e87330e541cc44fb8cea198ca0d87150f6113e60e281c10aca49b406542d385a632fc06544878cea198c230921488571eec24343a58032071491a40c9a56e079c02682aa810b20248c6402b85663d02013d2dd10ca53bc0f5402196ee2e1c8778bc080330064a1c80848033032404294550e3a26ec4b480850b323cec390945510c616fc00c802b004e00844e289b71376272c2aa8528819320ec21589eb2706032c042801909fa19bc27d86610b32446c38f80c905560e941b581ea8857233421584f9010a166479d87410ce616fc330883b0f5219bc01389e52706032c145871f217a403c15190de89f310ac04294550b7e17c44f7442b8ce616fc330883b0f52021400c84fd0cde13ec27c94550b3226ac9c180cb0e3e446c383900b085642dc14a81eb06d641224d5c5bf135627a22aacc8109a3134464944f992d202142cc86730b7e198441d87a909f219bc86990d90aaa437c38f938313c525a604285991e76475427c86612856492495587491909235e23b9192919b20ec2df80190056009c01089c9138a1df429448978fb64122431c83b13910b5e16b8e32907731fc042471d8b7e271442a89ca89c73eac4ee8ba889bf1c7426f84e320e51c7681684db204116fe97a80848b5f459406545758a4236b216bd16d1fbe38da155c2ab05ae032a218c3910791) (ReplayFast.packedGroup 6 0x2d523f2c853149113ce27985d30ae51c362cc858489e71664890858088eb11d423b8b0c8503207c59041f398fe4bd4311859928aa2a0487882810bfe058c8df8641224a481430b861b230211940f984f311ba445c2cb9127238a1c341838a2317162ebc5d29285196d1c3650e8b8517522e7c2268591276d13ce23280eb02c617fc0e284d5086613cc5a78bbd16ea2ea446b93c5130e2d8c498812f074a05147fe89271642248c5cf44f3a4f6058c1838b7b07fe474c629813109e64a12183d12d0fc907ce2cc85ff0c82186c8c0846502c646fc07580d1224a188ca2a826516a22f0450f8bb906962d0c26a8b7726da1c344c48b65117604bc18383a503e63ff45914b438b3244945dc8bab143e17fc320861702c6188c5c388dd089a165c5d091c5238d0a0657690f128aa188c2cc8281141a27d4511841708ee4c62140d0f10c462d0c14081b715110a06311945523b2166489f912f082e0a0289fd455256144be55f81b729092d0e87894550c46166426a9465224a2d0c9588477036e4a625a1cb4f16aa2d0c2398abea1e3288497790f0a1ff28545c78b8d163213b603c84ec8fd3285c5048a1f144628842f686c10ffa1fa2794d2a1175d1ab64f28ba4800b28ec002910b0d5a34ea311c5990e82188c2c24a3ba1fe28ea6a9d2e1136e354c4e5822d04823ca26a9c9cb25c2356c1158d528c470c44311912f22821bdc3a0913f0d1e48b28a0d3751bad44fe2cc876318fe1c7a897c0ed21a61664a5f893aa257428c8558e5b14da369a4b3cb0b12ce2c1a893c5990bfe190495590e10c2e50fa890c61724a53f2e5108a1f1446278c50e4623862202c43a085990c461d8c303c6070589188e2cc8741062231a41938277050a3f2c38f863f276220243199439105e174c89086229f9716643a083110ec53a5673482af1c5d31a634d8c6884eb1bbc05282749a1f029c035802c99fb01741068e4895f30d6422249778d5a3a54004488d99fa189a356ce952925111e356844685032a3c4468a8d07fe1ee414092b3153122363048a8308d2215c4bb8469089a2a7c46b888d13122a6448991250b32166c54b8a9306d227d24bbc4b503aa425c2268a8e92cf17fc3be85e90b4e215c20a8219140e25dc57d87b90fce314c140896715fa1e1c9b68b0d28aa486458280f519122c0c9468af71a1e16342cd81f328023f2a4bbca0710ae25dc586945503aa027407a8c8915fa113475949778c5a17a43db8977157e0fa4140845908ee2be457e8d6f15ed447e2c590cc9e073a845ac844b16b5030608b80c09cbb3cfc1878e5c9da33b44781511b8d3e294204cc51f013110fe290803b0cfe155c21f51139326520a427c8d5109d365629285211b2940fe1178d86a073151c81f8e31207229b46c3510b821a040469450ff820e43fa51dca3b023e5242884c3a905dd441e1c58d8e907f407c41f82391e9520fe11f901e8e8f1d5452841f58e3207d434141ef808e1d1c0f74783907e1e0a4a3c721128d422637b871e905b1c9c06d83088bd747a44a3890f102e4b7a0bcc5eb0c5615bc280891d02f250742d64605905a010c3024c618a9a31843829088a2072a2c0db8a0ea1ff3a5451d80fb1c5d102634a8edd1d360aaa1fbc40915222d6c1fb8b6ca1b31bf41455003832e12ac8ca4c698d2a1d8235ec6bd0ced1bce3798b7d08a62e5a1e1c3c3158e453a379c45908962e22372c67f0a4a468214ed0031cca0a747c745f7a97a31a21cbc5f70f4243641e483cd0dca0e5a148c2910de50676148819ca1d30a4488f408585220212013c291004d439e14891c08e3b0a4492140cb8e3a032a064c2910191439614892c297cf2f9c06549ff93fe032a500ca0101953cce79980ca859b0b3406549299252032a86cc29129c9435e148924aa1a74e0c06550a5a3da032a84ac29128d941f6148930ca0c30a4492c441b8522106a82ac29125f941461489422a0970a449fa4faf85223eba824c29127f9274e14889d2a08b0a449a5502185224d4a3bfc2910efd083e148820ea01f0a449ad4419852210624aac29112a93f7e148945e998f0a446634fdd852249ba60ac291182919a633480ca9db33b640654b35966a032a7ebd16b01952cce59980ca9fa343fc065478b85221e2a75cc2911d711f4e3e980ca8ee71dcc0654fab85224252062c29101893e86148936a9f270a4487344238522108a7c4c29121c93d6e148911a98ef0a4463b4ef985223be2512c29114493cee14890d69c1f0a4470749f3852227ca066c29101992676148899c9e630a44a7d4f2f85225562763c2911d8d30c61488c30995f32bc065491985222462303c2910c0d268e14889a28d071a0c06548f3852223ca784c2912a713c16148939493070a444c14eef85224df24bcc97901953b7614894ec9d970a449654e9b85224832537c29114dd20fe148883e8ca70a443294e338522526a710c291231920f641e80ca9bcb0a44a55470185221c026d6c29124d135ce148925a835b06b40654d6fa1d2032a5eecbdd0195349e14893ea99e30a44a024cd785224fb232bc2910cad081e10380ca999f0a449b04cc385224d3265fc29126a932e699580ca994f0a449af4ca585224b02651c291257d326e14892f8992f0a448e74c9385224aea640c291256d31a6148929298a30a44935438f85220e3a432c29110c9)) (q (ReplayFast.packedGroup 6 0xcac17142e983860ba219ac4a506690fa66808eee835b44e42ce84130b1a06b41f49375069e02ec7368e371cb61d64514844b22e2399465a879b0ad90fa60d691390b3a0d7c2af83e9288240f21f4c01f0bfe44e417f8cb4835b007c89c859d082616e41af855f11b6510489c84130b3a007c2dc835f11b60fa45cf835116363ccc0d687b516fe11b49dd9097174228048f341ad973e205426384d908ae11344f28b5d0ada479c59981ac91b7157c819903d089a15b43dad511036a4a322b6d2891709157ea21917123d60b6a27dc5011206246c6328a2e87d3144c209859d0b720d7c7998095102a15342c6801f06a2032c590856d177217b41f48b6303ae51d4494870509f6240c4ba8979104609dc2268b8489f724343c39201232613ec58340cb8b1a14040658111020a44ec2af456d8dc2479c3da8b33248a15b200fd1390b3a104c42a85fd11b61e3c54c8a9515262a5c2c884610a262a743fe85b912422a2400f8a778236032a490c4772099007e54a890906be007c819845715152426a62809b1b160d7c9ba94b491b74bd442ad1390b3a104c46d859901de1e3c54c8a95152614042c891df219a02e4a2188548e831664076874091b744e4209890911b606dc54c8a95152647fc54d48db921244e42ce8413124229dc3c78a9515262a7454d8a8f0b1a18ac2f685012812236c9d790a3151226144c3844b120a23fc1af855f2866044481e49218826248453bc1b71531248648491390b3a104c3c78a9515262a7431994091012140453b8c84921353642094855a2e20b622ced13925662154429859d174211845d1459d90aa20dc2ce8a4908c22eaa2cec855106e1674540878f18f22a6a3c7c1b708251676429859d08c22eea31cc92109ba31aa2d7c5fd0c7e1e742d78b43034a4dd43ac84f88b3b104c42981b708c22a7497a8bb5036a2c2c2a7816301a243ac2b744dd9242242448d890d0a0218aca1a80fb1239104e5ba841310a6118451044139962166c50b898d14322dd43c789f50826288426e9409168628743ce8501141e053c78f44139962166c50b878f13ea17bc2cc8a1b0a2628645ba85fd256628742ce85010c72284451f87df1412104c842478f931a2dd42fe954f154628843198b430f1e1e6452c4aa39962166c50b8599143628645ba87fd196e283c3fa8a1d0fbe140484290a3098a136422c8aa3207a0d7c5064cb796ea115c83c840707e628245218a10996346145ba4c858a02447a62ec5011761314e34d86950eb9311685184db21092fae7948ba896eb2dd450c8a07143e21545f589f5082e31145109115142e4acc50e940928791d063a08584988b2fac4fa841710aa1edc50c8c17a2724acc50b8bd314392fae2ff8c7918e22a840b18a210c6211941838a1c96eb287c0d989f50bfe182417f8a20968717f445781a518ba2ab64028b2c94ef2f74418834f0eb240f252ccb2d0dbb2ab441840cb8ade03fc2a5401f8dc21b748f18793003e032c41e4a2986be1d6433942db9bae0b6a4a6c35f03fe29a47aa868303b60b4a06ec94d14ee28a406e8a5895cb18647ac44fb88ca13ec5944add8d822822565cf2717692176a468add10ba32c2562d27d168d217642e8ae4954b38ec83781131b2529a6333865b06c646e2518ca3117d528ee1558cf124d928c652d8c168df71bec5658aa493f70e849b987ac92ef0e8419f814f02524a7a499cb2508ae2c6246ed4e7090d1ade35986b6917736641518d74913f28c44fd429f853e227c79c82b51fd5227e14d82a31edd220604d906d1b2641dc9628f00903f129444f47e591021f946dd8dc88fcb206440e8dc68f9b339c2c88ce0882331fc97a8410885333942c88cde88230fb4a1c80ef0b325154a5f814f17261eb42148b9916b61e047918b9510a2104457346ad856a380a2bdcdb71c4e3a44080901c8aa318c48d244d18b3252fc26844f380c20e92268c93b07db188c2cc88bb21a50e6e3838a18859b337c672839b14d23114a128932803b43ec00e8550858328ec0048977103d07ce5c78b8d142a527c58c40ef8b32191416682c109e6188c2cc81f3016203bc03691b729660a2c034937b20c6504446e945508ea130c0e28617292a1d4449486950a7250ac2bd87e5098210cc3e683ec859b0b04279862303e602c4831941111ba515423a8fff059a18c428492f50af618c47ff8c7f28aa40d40da8b0d16162c0c5838b0109a2464a2bdcc7f0b3251545118a211432214c64242cd89e602c40f9862328223ffc160859901de01b48db94b3051631fc83188dd28aa11d40e291a5168624a43b090a50e7215ec35681db059a2a1c2d18ac5206a1f9451089538c12281a3f2c953069647bc5a4949d16951ab623a84c310260d1c81c8b750fca1ab4360949f17552d0e2cc91a509e602c40f9862328223ffc077806d236e0a2c9bd8c7f28aa0d9c15e912516862dd65928af316ab18245914b4388ea313c3f286ad0b2206d458146ad97422e7c20a86ac8fcb2a0450f84150fd10b0631184f3016216640f980ef00da46dc145937b18fe504416082c50fca54b430b86448fcb130c2cc94550e923ffc12e8d67224a53041a38b27164a2c7458d87e5164129265d78853175922ee38088bb1eb5249e3568b9e91bb13cc31181f301623f8246bc5811177174c323481fa21634ea23ac47528fe) (ReplayFast.packedGroup 6 0x242c782953f08921c721efc4f521a64dd41b5913925661f441ef953f08921e164ce896a841f13d41b5820f2912020c1ef420fa7ba13d4869937506ca0dac89c92b30fa2083c9fb953f08920a2467784f70d3e0674782871d99f2546c3c29452841f1f4495988dd27b24f7427a90d326ea0d941b591390e3a329c1078a4b13ae1d343ab869b1675292e3e88a471dfe102434a8026948f05ec3c282b905424f2a38ed0d3152e032496e866d0e3a0a2427b49e3a1a6304428394430a12197427b8013051527463d98759034901a6a7083ed00d1239e3608d86901b4dd486944f7a1a613c69ba82d888931c749f343dfa1a61ecc9ba83df0847112416843df85fe31fc31983df18da108c27888e7104e02d427b47758dee1a6c38f45e58c6613dc31f42d785ae20343ba82ad054217943ee8fce901b0b5c4069453052e46447f947758eea389c14a8e128eeb1dd43ee89cb852a38c24e4c7d122aa0b6414592d5223227ec06448f79c8a391c6e98e3f1a5a23dc720499d8ce63e543ee840d881a39141598f6e92d719cc7ca92cd0fba493a485c69f10264fdc75c47858f0a384c1518e448f0b1dd41518e6f0fba39e23bace1d0fba389233ace13053637ca2b8c6751c490f7e319836521a609b67c493891bda3eba0f3c17b0eae42e483987d9216d05ee9ae8f5d20e21f5c83b41558e0238841ef828681af0c346a9402b80563872064ca0f035a434c3ba84652566035c9c28c8111e63eac0f381e91d963f7c04190e50026197453790d70fe203242cc945527e225ac2b840c9835a434c06b93850eea43940f3801303d2197453780c921ae0d946408fdf00223eac50780f326b225ac54540d7835a434c9ba81ad22721dd40aa90d3141e13d41b2836b168205ec04d8efd265e17fca5f857313ae1d6c16c8f95050e125458980d701ea3a1c4db417b8eea06b450784f525661194869826d05b2275c3ac874d0baa17f42ff86450f663cfc0a78619022e047469088471a5a05ec2b8426d835a1dd427a836521a61c041368c9b01623b1c24a873daa5a166407a426d835a434c507877509ea09b41b2815506d6403c1c793591d0e1cf407e81031866349469583d31a5909b60d6836516821dd41b59139256611948698a0f13ae09b43ac874d0e1617f42ff93dd092a1ecca63858524ae1eb42b880d70f0a52bc6a248e78dee29ba457ce872819035e06b80db17e51dd627781ac80d3434c939899d11ce01a4783474185663a0407d8d568e7b27244e589d084d3021441840c981920b420aac1ad02aa05bc24d90d329c213549ba9053243a4bb45e7899d04d2494c32280f30eb200440f382d882ab06b40aa92b3275638ac89c8a4709e905560aa8d47141d1b963ad875505b505560d68a0f0dca2f1c5f8873d02aa1f0c2fe923717de1fdc3bc859100f21afc8d6922a8e7b44e45f792b30dca2f1c507807917ee1b045f88591035a434c05d848717ea46b42a5877912162fcc45781a529ba1c5c5ef46e5a70a06b60d68b5a8b671cf45f1457195b22b5c56a8ad113c62b4a211d0d32712108c16d43098cca0c22263cee70ebd11fe058878a88df20bc55681a486671b94543430b84424f5a184c66d14b10bce63686f505a5099e1a1844b04ce2b7a0d6ca0f29b611fc5ab84c3141e06b42ce8b5f16d20e2c4c0945516822d8423780db05e6439c9ba80bb16b23c0c6ea8e4d04ce3b1c70a42f3941e06b42ce8b69071626045a0945516c2036c5af858d069611fc5ab846f09862f745b3877510ae2d94a8285b3235e1c842b88915117a525c184830b162609940f8836705562b0416f41ad941e06b43a08b4108fe2d5c5af82f316d210ac5518b6085e72d7c23f8b57168211bc1a584c728aa2d842c680db05e6117c25790f7206e1d4c86342f388fe2d048198eb306ce4cdc19982f317aa3ed23bac38b090e1c6438987d5132612bc423940b235e1d348144741941e2d7c9ba80bb098e2d9c22c8e5a898f31e4a5841ad941e06b426191032a223c0c5af93750176396a0d6c4c716d21dd45ac880116be1d0495981ad16c11dd623f8197095609dc0b48774898f0e2c4c0447f88fe441c5b4447f9496167489c841316ba2d7c5508a8b003e307423f80771b5e34e46d384770176131c5a0835f1b15292e525913916b9292e25a8b69094e2d642588b410b3a292c5b08b6915474bd42cc9125297e2152525cb69247e2d7a2b6cfa122d1122e20991390ada292c2a6848b0b1a2a8c0d68aab1f622482551c7fb0ffa2f7465a4a4b8ada44e400f84131736163c2898a4b155624843fe94ca9497104c00f85ff14960bfc5d64a4b836a2c0c550854f2a220c6c5c0844d206515b600f85ff0ada15cc5d3456da272007c2ff857318ba2e72245d3750176396c71b8459089632d42b687b30c66292a033c63100cd05d62f7817482b321440ac4019838a006223ac47509152a5e1c98c4691cb214447249ff86ce27fa28bc517057929a697482d28dcb19ac534462d806a1b9217cc46d05f11226316848889fb13f459744478386343a16ac1c5088d00a6014848685270a4c16a4a6f94de434a168d26d05a12806680848693cb4dc424348db894a512c543844124120e1433b4845838e1dc433b47b58cbe2cfa3cdc381161d089e113931e8b73071464345178622415226cc7c510890816102851685c7))) (q (q (ReplayFast.packedGroup 6 0x18cc88a8855106a0fd451193c7117523d6456835e909b41ac83d82b51ed10fe663c83b106be0d941b18633222a026c9ba83f921fd0f1e1e380c88f33004c0f543f98eb212841fac3e91062069434f81eb1012004c71943b186c60d941d880c92a9a31e442e43b187620fce1fa840708160fcc61c43b1876248a459887990c660c221fac3f518860fe461a45878e7e0b64187840c894312842c382a505723f922c3ce1305462b62250cfeb1c8a0a84839440f8a4a24fc4a288f510da520405d939c819f00ac067422b81ba22ba067d3dd2a8e08ac25085dd24f2434c3df840f09ee30146f280cf194a161c45787cb841e0372115d3dd2a8e08aa330c4eb1a3d08ae25085d50f96176c27a864706d6434c9ba92790f7e5004653820f28aa1d6ca8f80f501ba2c8c3308dcd0456374a330cec51d560a8c74744a1a1a64dd493c9455156203d43df820f01ba00ac869951f21a6376c6ea82af054637442508dce8be317c43308d2c8df71bec4fa47db909a437c3ed90dc909b1f743ec90da89434f548698ca5109a12848244ab599763332530c45b19a90e661cc8ef48cf735fc714902d20563a4c33d9026941f36246bf881b1b1515962b28d13055a0acc68846fd94d21bf437882d292cb2bbc03c8ab48dab07140e0802b09ed184e509844d08a6434c50a445188a22df2300c0610059113e3aa8fd687db18bc637439b8052167450a41378f4e2592014c1370052298209bc61313e900a630981370736444430c861700564acc8c285fd21a60324a708f912a9e13d4014875b0ea61fc43fb88a30bc23cec381439b826e113c8698a21019200ac9ba897d140e0bb43ef8a190e0e4c0484e8e6308a60ab415982a1259240ec7c59001242e0dac1f68517252a3afa09bc44f0c26434c0158393256628740a781371442116c1cd8f10889f00ac227939f14c1113e0d284870c26434c5078633271220c45098807089e29843cc85fd06a6238c3fb86010daa1acc04d808312962822309d2b30c2629861078a1e8c27434c63c84f5297e28840158a190e0e4bd44be938506ca1d4c50d930113c6283439390ce83230644400861327b5021e043802c87f72c745c783fb16e119d602894a88b0719d41508a608acb160c68942978aca0a8414b902a95ab02ec9804a719fa60a5c1568fee94973f4c14a8e18939738744e58e5293c30baca1648979fda385c14d8df68d1f292c5d645839a0a0a9c681417b82f61c7415989e10b063e943ee8f988b071f6c3ec8f9a8923124490d82b3055a3d2a248ce271c760a9c6f9441ba0520acc7a843cb96261b4c094833f019100ae01586f721a6535c38f868f0d36203410784f50e9a0dac1b2870b0eb21c0466b841b230a160c0a5951f01ba372c6ec83cb1b990c561538df88057535c01584f484233fc4a3490288057084434d802b21a64254406836b06ca1d5c3ac82cb18222b5454581eb0a8e00441099185041e4acca63951f164629c422483151a5a17c444b4211901a0b443ac94bf05a20dac8699185041e44e4a8f8b2314e2026c9c7402ba1a642544068b2f05a20dac1b287570eb200ac86984ef092a124410889b7297e27da597d0d30d362cbc9c281ea965f2cbc59d83bf15ca535259dc051008e060c27a92231f22083c9384b2fa1a64e14640471b987e1c6c150829b1c010f2e1108b22874f0f2c1d380c8828f051c5f0499984822662589c3cd07420322587c02b28262c3c11b829b14c12c3e58782a10cea09046914b0f94c209046aa46758cea38ea52dce01056a395a518cf871cbe0acc8494a2b9462296c5154adf87d23e5411b82411a46504c15c8d6295b341cc1528e3a917722ec6c9486f8a4a520401a886e938b149c6ca9080862b0c54a0c89c495af0a7c56b8313056a41d256bc29f06263dc24e2cd9f1b2608ac6b441938622064c7ee49b7936e271415982a114c208ac79249c58cea26ec4e24ad585962a2c0c14ad39cde39141158e0a95a341cc1158fc08cdb0a3432e866d004d2ab68379087056a3daa551d0ad289a368254bce6905424012432ce8d10c92a2e34d805103d529be5378e1d05724022537c2a3054239ba531cfe920e20a8414d8e4318e63db2456d37507d1103642688ad10950fa6206925080573df401582a107d1298679c8e1305663f92525c0bb144127466ff821d1c15272673a90b505663e724cecf9f1cee0acc85b41558b3e18c40aa496b94c6306406d8bec90cb373c6e5829b1ba90fa614d8dfc87bf18cc13442298e0210d40aa420f89ea0d941b584ef08ca44e495990d313c64dd410783df13a208a41f4875b0eae52fc4e443e9a6ea1f440bd871d0f0a0ae415989d70eb23f2c2ff810f022e026c6af422987be13d4869937506ca0dac114870513ae1d5c165869b28ba079c2ff871d03d60a84a8d805114c108a627a83df13a2083c8699375256644e41b5836513c6068c27787d110ca1d443ad8eff22aa333c76e8cc30d2a1b9c32294bf07d23ae40f586b10c2e0ef40088013002a15fc67c941701e2546c4fb88f7283e08a41518de11c4508a669b82291c152196277846509ea1f44869817b148e329c21990611f22219428b865d14de3bf438e82b91f96242e07e810f1a851c7638e8e711c861f64739471d9cf61f5c59e43df89ea434c9ba836506d644e495987d107be314434f8083033a) (ReplayFast.packedGroup 6 0xd7c0b6937505b20c3c18892728503058c0d3831b230103960ca80e5034d08568a48cf482f703241c6839882db0d7c9ba828106be05b416c885507f105b6140821502da0ec403a867906be0d941b1831306220c3431182b50eae2bac34b885502f60de41f483f307aa3dac1598e4087e733ec22c8ce887d3299c22c8a7c87ab16342c7913919ed0de6186906f27d2184215ac3e90cde22ec45782b506f20f547048df5043a1c0a1eac101056e1564a678f8086f327247e08f7f0ad208745e542b5898a0ad415c8101268e272215ac4c506f20ad44e489d10ad22f2a1bccdeb1c020f549b1431da0de38ec83a907310fa3ed214dd0b7214239641bc8ff885030d7c03a869b042a05b41b28c5306264dd4322929d097908562cc875b0eb20ec403a86630cba196c1af836506c6085434f858306220c3414088a301924dd43ac87bb07d10a0614093750f090a061408b2327d211645df4281988633a46068a671aa603644e988ae842b16642cd875b0ea61d642c4816d076201d432f865b06be0d941b188ad0f9e08541f9885d019249845ea937505020fec38e87e8842b196c16e821506220c3414d83e9182236c40dd8047012e026c2ff8950853715b48a886a2842b12847d09313042905b61d8807506be0d941b18465061e0c740b684710eb6166c2cc8583115a0a6c1f9885d019249849ba8bd50502291c3f4c89f14cd11c603a835f08e21d722c1c69f09e111c634a84f085374dd425041f39f823fd47569167215905b603a835f0d3621549ba858280eb0ec40f9835f06c607a40e084cb00ea1f54187816c81af035c34788572a3d035e957903480eb07cc1af836303d60144822829b0eb60fd4265807501ae0d94608859b0b3231dc7dc88f5050211c45cb8b8f17a22852238cbd50fd211c46c0896718411fa64938beb0fd201e46da428195e62c645ea8471050123d64d38a810972227c47a80790d8234d46cf82b91b8123d65d1885119c107ce14d875b07ea132c03a80d706be0d941b182d90ce6161c1878311061a22ec457854f076212e42cc8a8103e62ad244fd51f19ba338c67494b719d907ce7ca83e90f0a0f54a8f8c43137637aa0b6c16d03e522062ea85dd0a8a4572336c6170c320f5c42644bd897a19b2426c8d5191618164c988468adb013c88744cb8eb20a6ea5f807586be0d8c1b280d710ba0ec49ba84cb0eb20a6c1af836506c615b484483f914c6304482285470c0a271444f845918962bbc03a8a728c0b34b41508d748adb449438f84490dee0fe460890451516151c44044cb85360d7c1b182dd03e60c4418683f507d2304482281bb899606ec7da90712742364c646906c899739147dd8ea32116366484180fb0c5906ee15c8d2d1c0e390c0dd8e3e853f424415c8e4a85370d7c1b283630eae1d443ad81f3038a0c3c188830d0faa0a7c8108aad109a15b414d9091211a3a8c26588390ad2188c675429b95ae0ad414d8f748adb41cc7da90751d3a1bac2b6894b22010a7e1f48c11208a23dc14f82b920f22a9425c429fa122421c6cc8113097107ce14f90210941035e0f981c90c0a23d42fe89d901ae0d7c4db84590f7e0d941b189a720f124261b283630682269c58e8909141127661b28363163217f40f981c911ea035e1af89d707d20a7c32389d301ad07ce30288f506be0d941b185fd13b2277c4be8a030382408482281eb00a207cc44f8b391a5a0ae41508d990dee35d20f9c5fd260632743ad81f294070d7caa683f507d242241fc49eba042411469749df8f7e3d9c83c897d26ea411471d8d9325c62e6405d839a8ef7166c3bd49d98c0a23d41af89b708b227642ce907893b31efc9ba8a23175e02ec71d49b7aa9a1efc5e1954d06be16749ba868f1c95269e58c859d164d0a6e40d84cb1489035e3ad87590b120d7c06b829a9337516450145a994da155c6d28d4b0b522ea2466c00921323c3496290a88c0b23d41d8899b0c09184616e831306220c3483a8e9d1f6a017c88095270dd641c43ab90728c0b0d7c1b181e901921f441b282dd05360c4c187830d134e1d643ad884d0c0a41e4839907520e24fa441c8eba8c0b0d8c1b2835f019207a44d388ad0c221d641f4875b05360c34243845514c2233414289df11c618124d3d06f1ed6072c466429b853e1d648378f6b05363f9a47ac16d06c60d943dd80c88e07382472b93991ca919b64ab92d087f72f54a8f95210d1e33241fd93c3172218ac4f541f3982215140f941a18c2e554a0b6c85506be0d941b1816d038241140f58051030621740d09111230a17f4267c6170c321d4c3818b3883430d8c1af904503d601440c18365061e0c44939893a82db21541d8835f06ca0d8c1fa82d9038a0c3c188830d115e22ec0d084cf11ea45d40d5816d134e05a49df866d051a186c0a4911127ed23d65138af3075a03f44e848bb946222ec15c82b51bed22ee9ff8f76915b1d6c3f8485590aa1d648c248558eb20d941b194bf10b90fd69ba835e87630d7c1b283630762071c0e18025002e07040e284872a9a0fd4062899f17aa37c416c89b713b20f4c3ab8fa887eb0a7c93283f887630d7c1b183b107ea48a43ce8f09115a0fd43ac93b087eb0fd43ac87b28b070fe4187906b1c7a0acc7b443f98b0649521fac35f26ea06941d883f911ea0d8c1af869f208a3b2c3d38c510306)) (q (ReplayFast.packedGroup 6 0x199c1ea44eb8f5a17f452843d58c661b720a5c3d502961a7c34d81a521a6305410780c921a6260c9c28fdf21ca068ca8f945908b62efa1eac3d5029700ac0a586d7041e434c9ba951f22721b9406486db297e13ac04d8b230396348a0a5d0d302961a8c9ba92b305b644e403a836b13c5052e959865d21a6203416d82d9185e22bc107841100ea0a24145814b00463c5406e817b0bfa1fb22c2c7592249077e130820304c6077c543879a87a3425438f88d507a1160e96b8a9705720a8c70d44039632100c5b645758aea36ac85f8525218915d62ba8da90a4e43022bac5230ae9038e62084010e0e3342070c0e1000e038a24cd03105623962229c7950f4619da20dc62118090a6616982ab204232fc34f8298855f106c869429989320abc14c89dd093d106e229841a855f51c41578295201515c67ea82a11c5d0a5e14b89ca8adb125421e453980d6500a271c3bd28cd118e6be846289af05fc4fa44cb808e349a263cd79054a34c21b6c67f06d904460888d4d02323482088c11f022237a2261c04304b9122e2ec85a30d79118e3d689f514be4e1c50e420d9b2e4bfc6ad41fb80ba08340fd441b88362e0c86992c91702284c89c8b7f25664e140d194b7162d106e97a820f170d103e5fd8afe87f300c403e40bf8d0a02fa1f8c3f105620ab485c43f19cf20abc72d43818eee0e0437086df102614e407784e307620f9e2098a2287630d4458e8b2516362c8458f862f01950e0637086df09861afc409859d0a72269c5248a23174a2f0c5de807906a253ac40b88aa8033065c25583810032110a0d6c96903590db629286a9081e1b1a149c0b1014e0a4a1b1cef905550d7e03a84c6866b01d41b6431388c6330c1e6429d8e9e2adca13429b8382071416941e7823618b20ddc2472671065620d8e2e82db01d419a40d794e2292a03ac36306be064c03a87590eae1a6c26581c119021d3406b8a4f165a0a7431f40d781ae01d40c9869b09960d7c38f86f70915035e1b1835f032601d43ac875705961a6c2658a8b18e6035c3bc81950fe205b20cac5ff228505b63bc8c110a8e44ac63b88cd02da16a484d8d9b0fae13aa0b6cc11133627aa06bc36306be064c60880750eb21d5c34d84cb18e632043a68705038231dc14080d708921c4431f829d0f49035e72c81e72a3d01d60c9807522a2065203ac075032a0c34187836306be064c0b689a307ce035c03a416d80ea035c0ca8075061a19f47f181d506be064c1b18fab1dba3b2c0f480c9032a0c34188831306ca0b7431181a512d2304463b8c530b3623d48518fc71d66369c85985bf1cb501d614d8193032a45441b1835f0ada0c341888c1106ca0b7403a816d0d3e1a5464f81ba86ff2e4c25e945885370d940ca8311276a24ea0cac29b032a1cfc0b687510e761d4c1b1835f032630440e0856d0a8e135c24586331e12293c9238a58853706543a994be832b0d7c9ba819507620d8c1af819318220d9416e8f8318ee035c04e837f1e0a330c649869f22fe491c14d437f9f0617fc6088c7707e245fc1bf869f034a0a6e14d8a8127850fc634a837f83d601448a1419587620d8c1af8193182207041b2893b09ae4dd42b689630b3617ec3bd861b03421d74629854507f206544798adb1102177c258831706fe0fc22b6cc1119860de226bc09b098a4dd49ef44c5a98a27d450b807b25cd122e1af836509ad0ec61af8365076205b4245875b098a135e4b486f3103e0322262c19303820d7c1b18633034a3c24527869f14b20a74321448b876205b41b1835f03260d943ae88f3103e1ecc3794471972e4f0c5c78b99172a025439243f990ba12821fac04d192d0e661cc83c5878a032218dc8091c65064e1fa8192853b17542e993d0852333642c68cda832b11f48bd816c83270a74189830f081a05b40ca867d0bfe064ca5f82ff150228a20cac36512760d041af8193053a188c18d8313061e10341fc816d061a0d941b1816f22f630a430d861f0c4a06544b18f310522026c484866f0de61d6c25143f98b1244941f991390b3a19cc24594431f1e428c1598e64853b064c18d835f06820b641fc874d0eb2449479f8585053a0fce5db8a230b1a2eba0c9c31b06be0d941b18b19142a2e3c05d847106260c3c186862319560fcc5cc8193076239421f9c35f07e619cc45d883914b627221f9c35f0eae1d641f98e6b10723972238c2d90e9a1d6479f858519550c6e1af8365063611c425eca1501762e3a238c35f06360c4416c8759224a0d041fc927f053b44e42ce944309160a721fcc35f06c602743df8bd507f10c6e188835f05b21d6479f831f0e360c6c2b888971072135c1b283fb28aa32aa1fdca6b19ce1f342c6951519d50ec61af836507610fce7398e05044238321d8c4b3285e0ec437943e9977e11645ca42818f864e8a06bd4bf02da0d7c1b283b124321bcc9ba852d0f7e1cfc03a836305ba1d643ad81930d3e304463b8c710c32212c1878f830536035c9e141938eb2161a0b6c16d03262654140419386be4dd403a836506c6064c608869b0d3e1a541bc87f107d2217418884a087d30b743f8885d03760c3425043d58d2a4f8a0ddc85d03750de6023809b0126166c2fd946a83270d8c0c982b5a272026a0c9c075056a1a643ac875706be4dd42a38193161e24220c9c2b502da0d7c1878192856b) (q (ReplayFast.packedGroup 6 0x48ca6483930f12423a1f4c23700720ebc0be8bcd29910f268569073046e2b246dc889a878f41cc7bf80490a764f3c7e08f63075e423c177d36f1e2109360e28ead1caa028439090a7020215a41268da105de42b421f909d009241cc11b83ad1f82092c00ec01d146d0bbe1268da11d5a3954853810101424d141e38fc0849b3ab485385691caa04040508721079242b41f4824d0a3e0bba1f4cead1caa429c080909d14da155c87d8a74849b429c11a8ead0ad21c841d68fc1049a28ca1e4c6810d4e08e42939310846b08d483943c79d9a0eb2181c05f060634f21d6c05f060635021bbc37721390ea656890ac872f50847e04381997e0b0a0fec22500ba0bac0fe437f8866416a1bbd17722e207a42824345847641ca19fc23d20e50c4e8929170860b088c83942efa24a2562176c4d3212500064f48000847f089411f8fc1147242b20ddc0470376091c32d81ea8507434c06790b90506052c10793751caa547c2d791390d1e038c90b82ed0fbe1de43cf8095213a49fc56a8aab07361ff45cd8345104a40b44ba836b121a4b8c1b48da1174e3c142cc891905b10a0e06790d32172052c10786d526ea3954a8f92c92272038c17687df0f3e1e4c84e927f07360a0c613807506be0aac81682db19863b1c6604283a1a62aac9518ca305120a1c6f290b50cca006c756830506060bc48498fc1205a0dac4d041df8e7e328a0cac499216d05b64fa83fd0826286451187bf143e1ee40b68c17144105b62098a23143227d41fe898d222a25c4a0493012109054e0a992c6824f31449ba82d10dee1a5c093871e82a7065415382ad1bf5049e628937505a21a5c01588290aca3ebc4138f310506049c00886230dea466431381970c8a03c4372815318e212720a9c04509f231443cb81450b5e077c0b6885d0921049e628937505a21bdc34b88290aca3ebc27c88271e62054c39d82830c461bd4313812726821914372919b05fd054e3d2867708a61dbc0a9814f222a188c2ff851c82ab29940aa8a2a85ab0a6c3af82d3050b1a54426414d829a487a0f7d1af08be07ba115c07304324e34406833483574dd4034415590ae03720a8c70109a2332c7ad4069834a0b6c03a806901c619cc0aa815104561d4c2cc875b21ee2a0425e81ab07d22acc72b422b82a2055433981a500d20b6c19a807505b2038c3379125050a3e543ae822b21b22a8496a8b12850b1d4437190f709722a042148cf310a20fea135c7010162326c39e415182aa054416c422b834a0b6c03a82d901c613440bd80f50fae22bc4ce8215a52a0eb20d5cf950ce64abc3eb86ad1409055616d807505b201a465182871bca38840aa8013004606ac21b854f029a2c4a0d5c2db00ea0b64144865d050e004c0aa8a5d1bca22bc0118673034a071403480e311761f5425c81ab05de0ea45f280ef12d506ae2a791d90de605341bf4151886605420c9c2870512008c4f340699626203416d807505b2038c03482871bca083c0aa817b0a9e4b52034c80d01c60b64107817b092a01a20bdc2db00ea0b6426880f50455054619f83c681c71fc49ba918501c61b5c370875b0dca0aac0f588f300a20f24219802681c7054427780e282a31b5c37087c302f60b6c16c8b1303260f2c62f8def1ee609ac1f5837729c605441bd801b050d05ee0f588f300a20f241bd802681c71b5c370817b03d623cc071870e82f71b8419a82da81c71b5c50087d50dbe1b343708cc303d623cc6088011002601441cb8409042a009c21c83830cee0b5414281a518be05ec18983811e0e06ac07142158dc20cd2071c1a501c62f1410a87b081c7114458c80e315322b8457390c315c5038e20080e319a6333465087272191114671e906b057241ea10ac1a5042a1f9403d8aa715d1102620482d885470a8c80682b91c49102634a82ab004e10241e4838303821b3445687510cee06848d240278d2a1b8447985fd004d0a8e15082a31cf1009e48f87f30f7a009a106c83f0419107603a927686db371c86890dd1cf23f343ed836c87df090486e43a18086029c300439580ca538a1b0cb8f172a3f245c9428b9dce238c94d867683df11445cb41e98baa47ca0e5c04f0cad05ee2cc85f682cb1c540e58165019221c40bd4165839605942fe8f150186275c51d41cb8396059427841cb82ca11842fe8c150396102488d87f08397305434d817b88c217f43a3918482cb11840e581e902f6052c8a8894f02ca07bc49d83f702de4ed425887c309aa30c41f741ef83d217f486b81ef18a2478a0f7c183204a07ba0b2c1e90bfa052c512836107ee07a460a817b0bfa1efc0a581650c1a10740588671051505968308165144a454424384c114fe132450a932703de011c812835928ce3c546b943618f8613540f7917d127507a60bd846126ea0b6c0e5c6f715d61c7a0bdc07502960cd423085fd222246148f1875b147e18c44d98a5105161a7c0118f1502f5052e869814b2566072c2fe8461230a4dd40f486e514a1072e06490d30396116c1b08c79041e2efa1b0c1e903964acc0a5814f12ee489c1ca41e9a1a6052c0f441cb8296434c0e581e9a70a07a20e5c1cb0056161a0e5c02b074213d486982d903960d8419f838f09dd072e86983a1041e2c8c0e5951f1be90e86015858721a6052c74d833f0742012c6b84587a566052c24387ad0f5e) (ReplayFast.packedGroup 6 0x8640008d19006600fe18b8873040a4cda019c0010432018402380970a820ea2000cf7f03720004019803f1b42018402082db02460b62020c21926465124856403f847208c410f807c806700cc16d82d3205a0a6c0dc8041007e3f0429c80450742111c6d0804b15e2046c7dc89f4808b14e40b483db2a96453a01fc03f018601146d040c380660b6c81680011efe392464c824c808b00cc0dc82db05264a02020c03f00660b4c81681b905ba0c8c1938fc12126134c8b9902d0d560b9c839403f837200cc16d82d3205a00fc19183271f82424c26989f31b42046c4a4403f9efe06e416d8395213a0104169902d1bca3e84a0184d511e2325c4e98fc115e2368408d81fc806706e409d8da10066030c72a82d9008a00fc0878f2f1caa42e4135839b21ce49fa022c6ab0d4e011201fc0c31caa00040dc8f7f007e42b44b08fc120e6060c4508895260a074484783af213a3cdc7884183a0e606e406182d901623954019813b1b423dfc990848f079e0f4c849905b126a04a4087817f030627d201fc13b1b423dfc408889d125e1a040dc80c305b202c401980010b32166c36290b901e6149401f8011213a461c85b40c3806604ec6d0800103723dfc061824d057e224c7fa8be91f8225847af8539215a061c8398da10b2a3f640bf8a92830f1494956909c81870a0c19a875b04be16647af40339efe04ec6d08033000206e416e831706223f0416c9317014e228444a824d072a030a09dc07502760b640dc806100021664945413b83720184000812386221664783400183723dfc8398001045e08dc10e807da05a011685689611f8100060dc80011b4241cc17780611efe011478889e5007a01f409d8123299a074c85b868d213a14fc9788049239a16c41d2813982c2061a091c0011b4206e47bf8f11007a0bbc853889911064fcc09183a11caa0b6c08b82571411048e7888123027104ee03e8f7f008a3c4401e81b90002368483982ef00c2429c85686810d4e53240648899113a0f34441892f0d8a147c290909d00921a7428691cd074a169c0b98123027501f67bf80451e2200f44f281b90002368483982ef214e0b6402183a1024601f485686810d4e53240648899113a0f34441892f0d8a147c29091c9213a05cc34e850d0b4e04ea03ec2d305060d0412b8893066a01f2022d073037200046d080611efe01140e690ad0496224c0e782d30506095c04b83350a7e4d920e7c0011b4201140dc82ef00c2093c1d28fc1024604a482d83d3071e40b40fb88a1039e30ac99e438f80c201141d2825701260504064424b839a42b40008da1008a06e483982ef00c244dc1a0824f074a3f04064804520e606e412583c120b6050475e93f904ae40b21a0d16f226e06e47fa82d30506258412b8fc1066a3cb2125c06114021b4c12541cd837200046d0907305de429c7bf86bf0d021a9c0e7889d125e1b0c362849f039a42da0e7cf7f039e074c01c89f31ca90bbe0308f7f072649041d784871e220114094824b874a0e8416c41cd8a3e14849b7909c80fb41cc7bf81d122c6073484e90ad211e0ebc29f82ee8003429c0dc8f7f00e600cc125902d000201f44b08fc120e6252c9a4868d0d16427485b8341039a0e4c92083af0ff23c421a0c05d1efe00cc87e889a80fb429c856868119890006125902d214e06e4390800100fa02c418887012a5a0d0472a811320e601cc7ec84d68683429c125902d000201f40dc831112c23f0402e8f7f043e00cc956909d0d1a148c839817f0102219c4349137112a123c0e9909307260e3c920407d9efe06e44b08fc1043e00cc7fa89e905ee4c5c453886d0dde0174040807d0b1e35aa000cf7f214e42b434086a70472149c362894510da0002125c24b03720d0416983c71f824dec61884d511e10f1e12581b906820b6c7bf8231214e047c0198cfd0a4642741cac04f192d092e86990a7023e08d61a081cb89be28520dccf7f1d5a06e411a902d05a60bc41258da1006608c40e590a70ad2038461b88c3117e452c4968649229903868168ead015627a48538569020a016c178872103fa01f47e0886710da21e449688c501c21cb41ad819f08f2424c1908a570e0252520e5cead046a40b41258da1020a3dfc118803300b606e416980ab072a05cc03e8869112a09340e580c3a13a41cc34681d3075e030c78843959d5a08d4816824b1b4204144f489f4849b20440e890ad139a4272125c1b9046a0b4c0559280846b06e47568f7f046a3684021824b057e3fd41ee88b12296463c1ca90a7049a3f0499a93cf215a14ec8398681213a08dc02090e2872b092c75681b9057e3fd41ee88b711da0bf437782351b4215a48d890ad00ea1cac1ca86ab1f810936766931a84974dd40dc423583723ab47bf9375057e3fd405282fd07ba22c445a914b10f62044856823503a242744e690a70ad2037a0dccead1efe0b6c16c824d0eb63dfc85694490372427485686a71efe1a0472a824b1b421494988424ba15a1a9c7bf8e5500720b6c1e3824b050641cc340833522c642e444e87dd23150f1e7bf90ad1caa00e47e0931b114222a444a892f22c641cc7bf90ad0d021e1476041b99efe42b43408e550072028416d9073046e0f1c6d080fb00b6263c1f48f11037201fc28f83c926de42da0dccf7f20e608dc72a80390372219c4348859112a))))) (q (q (q (ReplayFast.packedGroup 6 0x485a811d003b1d4c8534007800242d43a98001216a0c64a148da08003007400380010062091403e40318076237a00ec0331f8200748168031007e36844a482ed00823f0400e902d00620bac0038001008a0fd41554045864e2832020c03f1b423f0400e80310076429c00380331d5a44041d686ef000602847fa80e11ca900fe7e0801d0076001c000872119861d82018d02d0076048200ec00700fa00fc00e8da10076429c019800104a642b429380311d5a44041d6864b00064682018c03b214e00746d0800104a642b42939073007e001c01980411caa00c44688eb703f60b741808ff507a637941bf90928083001c000803f003a368412990ad0c5a427402a8c96807f00746d0803b2851007600380590001001e01d90a7000e395408b801d0002346401f8da1008e01147e08041048e45649e6902d10e6180c18b820528010116000803f1b4200cc0228251141101160038e5521a600cc81682ab05d60d5c461918f018500fe0038e550076429c019800100e600c40228fc1007e40b467e851f0a4645dc84e403f80020af401f8ff4808b00740038e55007600cc0008721008240b415e824512c20c5c4398ff5145a4cdc35d82fb25ca424c0b78045096a1c9c51e40458076429c8568001087e0dda020d0d3046900760038e550076429c01980010e423ab4050856902020c0c7e0801d1b42016c6478ff5057a40b417893771e86037a00ec1c1008e091c00e40078076429c019800105920b0c8168ff5000e3ab40869314800f0004164803b0e42001c6d08761000200ec12a8044800f0004164902d05863fd417286ef0076429c0268033023e283492683570006001c46188bf10d645bc5f4807f04de3f04293832d088e42b4213824923560df4898403b8082368401d902d0236072c01d84f480830a0c000803b205a00cc0208ff505560b9403280a701463f0435580a504aa42b48398bf9213a19fc05e8be903ae22fc49e80c91d4a102c36140bd800200ec02082ab00ca011c64b40a581463f040328061007640b40208ff50dde0aac000804711d24c8c28f853b215a427433f83f5044d028e00081c100760104155806507420184023902d006634641239159279a180c0b0853520e6505478585e3065a0f84849843d084e133461e4065807601047fa8001008e40b40198ead014a01947e0824722b24f34a2b81730a3e14ec8569073213a19fc98e893d128645bc46c8e9f0376383c14c83cf07261082032cead205a3fd417286ef006600043908d171a3607c4355948f00be0ce434488a1114a22a46618c2b01f224bc47690ad04ea43d48398729084a15ac2c98837216e31441b18c031e220e4c82d842707a6049421684bf04e2067c326876d017a448c0f985ed0fba47ec8864041814601040608fc0808300041618e55008e00ec81680331a32091c0329159279a515c301851f0a7642b484e867f263a24bc4638c4d1d5a0e940b080408183000405182c31caa00ec81680330d5603042818eac818300ec00080a3058639540619137117e40b41759073006603041b990928183030481640c3a05a0bac355907300660b9c98d90931d5a030619384df022a2952051c2650002011c01d902d198642b435380a3048e41cc7e080c11d5a030c85b8593127a44dc1738ebd2126416c2198ec6818700040238265198642b483982471f82030475680b100c20e9417586a718a236b47888393077e416c8a78eb507a629fc98488a111520c9c2b38c2b11da424c4ad872d037e13342418bfc81830bac35380330002072468b8d1b14f2017c45088a5115244dc615892f11da22fc2c990b718a236b47888393077e416c1e98125037e09c432686550eda378c98e8d7b0e521f743f08513027e02f449288851172262c15d93af01fe0d6a05ec17702bd028e01d902d014604540848e5513e63ab2051c03314110166128807c80770a0c000803b057a41cc85c915109ce12f472a403b80763fd201fc03300020b240f280a31ca900ee01d8da10066000401f8253048a41cc9c08fc102fe017417b81f9114e21b402c8103021e3ab472a80a722a501661fc8a0d1caa4dd41ae403f850600cc0008335059239540878a08807700040238251050600fc19a8e5500b200ec75640598b3623a201dc0a300020f7407e88b510ee02f401d92fb213900ce10c8059050600cc7568001007e395407e8335057a3fd417e8075141901f6141833480b341cc0008059009a40b401982190e42346411e823b044642b46d08fc10702456499d86b3279a4cc419d860302ce14dc1f285e280b340b410c800103820aac03e8da120e608f411190ad1f822f64661806522b24cec35989a12662059c63e805880fb0d148164033843200040198da100fa0304816823f055503060198da1018225841cb40c180662a8a03ec345205a31d411582c8806708640008061008e025c019803f205a0cfc856854100020864019803f205a0cfc85680458002011c9fc8061012e180c29b94c2807f0a0c19a82c8806708640008d19008a00fc72a80010066011410c8283066a0af47fa80a3214e011c03080971f8206f445a887715a242b429f909d0076155c06040458432011c9fc8061012e180c68c902d05560e940b08041060a3f02020c3231e1500ce10c8001008e018404b8541215a00cc19f902c8067) (ReplayFast.packedGroup 6 0x1cc4031806505b24dd402d4065a2e201941b3875126ea160c77b8547142e2e8c5d08857052101963b382ab04922b0416f93791419018e01c912500e600cc01f8031007651543df80cf0002018c8a8917100ca0d9c0eb8767275a1eb452f86e3142e4e948544065993643640ef809f0ca605547538dd5017e3aa2031c731006600c401d94550f7e033c02d937500bf326c0ef88af0ca6055202dc03900e600cc01f8031007651543df80cf06ce24a43b382db14d2013c3718ac113824de40aa8a171d4e148c754403980e600cc01f805b0ea60a6c02f80390832018c4ff81db03aa0b6c8ed911c80c75154636859b23ae0ba431e84d8807301cc02d805f0ea60a6c01c859b006600fc01880cf04ba45dc8a88063193648445068a15068619ea031c07304ba515463687310f7e076c0eb91d7132613641718631264e1eb452f8fc5214240c40f390b080bf1d4c14d87370b3600cc01f945505560b4c9ba8ac1185a476c02681db005a02a48eb88d5015a168c313863d15860ba4a30405b8072166c0398033007e086401d9455019e20dc000875f06ce4dd4022824522ee0164250805f00b6482c07a8fd909ce05fc548405f9c120a947d3405b80b6511c84f90af1fee1a14292912280b3033c82485d50bc241f40c5893a808b4ef401894550f7e033c16c8069209608a431893f720fa30bc0aa88ae807300fc01887bf0db61d3c3ad829b156e0a7442387c5132600e416d82d326ea30b4055827f1fae0e4487087a9074d00e601f86db05362adc42389930dd201cc0198219006200eca2a87bf019e20dc124803910423f640228ac125660aac7838de525a6075c0648acf08c501160228fc31f5a3a2417881051419011602e8045205e2644901404580ba01147579075020a139450a404585d6480a01cc0f502aa3abc74989e11d1100ce01f8031007651543df80010e7e107403a809d008a1b4436d829b0e862cdc46a8033108e00e43e2899304f64dd43729333129e31dc3d48195102e1f645df403f806200ec3df80cf00ca00fc20e8075013a01142cd80592726018c6b48fad098a08c42ff8f2b0d2a017c37340638d664cfc37391db0d2a1b9202fc45d07ad0166022859b056a23ac2ff805e807f033c3df9455007600c401f806501ea055402c8d3f00c6185c30c806b1d120894116821f1d263aac74283350ea20f5c0e082bd050901ae0318619007e515407a80cf0f7e00ec018815500b234fc032806b1d564d3c61d81d5284e006c8ed89170ea20aaa031c03f28aa03d406787bf007600c40aa80591a7e01940318eab00d7090474e406596322c8c42b8b2480c7033c01f945501ea1efc01d803102aa19143ad83471d25017e3df873f083a4ef437280470d2a025c03186ae80b300fca2a91391dfa4c2406782b5007600044758dd51d3a4acc17084e71d4e156c5c740458e7e01d43b1403f8f7e033c459803f0a9e2704444885d1d3a01146c992db01364cbc940859b1c760c74837891702020bd45064045a272131201fc8b328aa1efc06780011582011419a805f00ca01f4008806d00d601fc01f8753014213f48838059195d028642e8e3b1f6a364c838906f045a044c2ac8a34807f0114459805f28aa019403e801100da01fc3df80cf23961d7442e859b007d01fe3df80cf0ea21d6c8e5912510ba364c6b284c480fb5154459804500be01940678335158252ec60d80f31e0e02cc05782d91b6201fc30c807d07ae1d44142407f85b2456c3df93e512c6189c409838b10164b5465784fd0f5210c203ec7bf019e18643188d8f22e221746c991790989019603092db01e5017ea2a91390b9e3f62022d45511662b043df80cf05563c1c03080591fb2011202cc1d50b42472a022c85d068e406201fc4c51b2500eea2a87bf019e00ec01f8059083a01d404e89810a5a0a6c55b804480b32b0472d805900be01947838061259d01961558f8306cd017e5608e5b021e369c03080f322723bf202cce5b0002286450f8ca90ab242ac2cd8a1722ee0b6c33986e506ce2b74859403f80761efc0678eb30a9e2224022803f142a01060b68a10807f00fc0209032808b217483c404186ce4dd472d867301f609446d3403f820a03fc0868da71cb642ac2cd950a8077515401d80f51d664a546448a068077515420e8075053600ec01987d50d2a477416d403b80ea1cfc00090bb0dd6027420e8eb3007200ec7e38321081900ee03a90330e7e42ec16e883700be4d0c901403985a60aac19c91db04924cfa019c32723ba0aaa000c00105062854000841314461efc85c8a1f10ae2884018c63327c900761f38a14800f00e48b14001800e40b40188001003a4aac756401d800e04248164001803a001c8168001216a395415580ff1ec23ab2018c11b1b41007600381212059001e00090b50ea6001c72a8117214d001e00090b5000e3ab4085801c800f001c00090b50efe429c08e89f31b41001e0038fc1000242d40188da10066429c0858ead0ea242b435482c91efe00ec83982ef25b22274497803f213a429c08592ad1d5900fe34085210d8900ee00090b504421d44856403385923dfc00090b5244a3fd40198ead007600fc77e8bf9213a3b34983403f8a8214ec856930f213900ee7bf821910ea216c8398893211e0ebc0e88f11213a14ec9b7403380c20c7c2bc928a8063)) (q (ReplayFast.packedGroup 6 0x3e1481990b300a200ec59987130e32479c0508ffb000642ec39d8ee70f22053c7b28f17108a0eec85e40038d0244a449e893f22de225474f800322c5028634082c71cb6320c943889d1f8e24bc1929129217501468598f850d0201d481982d30ebe0c941958fc71bc63aca00ac01502ca121c2fe80510c62258c2db86e103b61e4441e40518bfa005403a848700a22f643af873b0e6a0d4c9f180a280a345c42fe801502ca01d4243877b014219d40a78f1510be0144063802d0556058413d82770c4602942f180af0d621472050c01502ca121c05086e103b620f43de88fa814300540b28075014202943b987d30fe102a601389a6814b00540b2848704f609dc16188e30dae02ba050c02722e21dec2fe801502ca01d40648487014209ec13b8279058602bc36b86cd07aa19dc0f785a3003a4844054832715420292057c02700ea121c3af873b065600741a981ef242102863b987d30fdd00560b2848716661c4c38c82c5256615542fe80a3014217f406488fb2a9e1fdc3f993fb108a1d5462b80150dda2b948d240a397b22942050c0a102ca0b3c03a80a327f600440098051015e3ee400e93ad18ce4842057c0a101464fec028801302ca45c43bd85fd059e121c599855500ea032405286430c2a02a400e40ab804e36746cd8d4b1a5e1e042ab8a4881534eb490885990f19029601385fd00ea361400e84c51a9635fc1d88780814705942438b3311f5028601385fd02ca0b142438b330aaa07bc05086e10fde4acc3218ac715c902860b28555228a1dec409802701921dec04f87bf0146269c050801c8147167422b8bc28143009c03c8075171e2e4c31584ed0a0216646c180cb1721027e0138b8d08ae2e8a043cd911aa20e7c6d34083876e0ed4791407d9f4a3e141dc8eda80d712ac13b83331fa1019603580650001017601381ac80830174020402b81720b6a013c02b004e13dc015802721a64dd416d807d09de0d94041849502c63cea041c02721a64dd401582db00fa0d942ff801d0ae609ac64488ae80fb00ac8699375041e01f495984ef0056009c16d90d306d644e404d8083092a126c143819325aa0e62041c02705b60dac86989f702f62b7c040c6e5230901f601390d326ea0d9416d40358fe21fdc3e088a2804f00ac0a58035101a070486982ab00fa020488891850bfa009c34f84ce810301f486993850106083c5df82af00021c1c5d5407d806a2034869806305564e146088c770346052c0418c01010224dc1de820f00fa547c5df94591032206c73b4081a1a610f42b68ae5092631c4888864512c6166404d820f01ea1f2ca8f8660806b4e14040880d0106434c27784f5061e329c1078f910a2e134401a951f01ba2efc6ed8ddd1036375201ad0d3270a203404084f509de0c3c89e8ca71f22145c268801d22723044041918520a201f43ad935918a2067401a89f7010e2b4c2f8881b0df6259468f40878572242a040c0830eea434a03fc3f11c6d01f63f8875701c501b615682b1000101ae03581e31ca101ae15c8e9480cb41041568e68804f009c3f8406385463e0a02fd007054239b202dc1b7142d01666bb810710c901168ec9108808308b4437403f88262c9a01dd375202100d6869829f006a53a415c83ef1b8d00d6869803b007e0ae46e390d121ba3f341b680350a4a0174765940701020efc79088670c9e41a201fce651cf239cc69c8e0d0d0a149401a805d0d5254aa01dd0d300760ae40bf8d388077371c1b6817d18a23c82014c80b17fd0076014801d28aa00ec88a8031142e1c1450c898d143625c45f18947143900ee01d803f0053033c0148a22807f00743df8a1e8077083c00e803b1442215c01f861303aa28440b68c5512a500fe42b9455007e284c90c81d5142205b462a8a0701ea4a54759403f805e1c1442b8d1d143218bca2a8a1b0a9a1ffc411897512f624ac4988a07007e287431881af18e2010201fc8570bd21df43f390bd14221a5c27e403b841e285201ccda31b3a34bc3758686806704bc043402f819e1efca2a803b006200fc019802f008a00e416d82d900be0d9a01cc045005e00e4019803f006200eca2a87bf019e4dd4560836712521bf402189c102aa34fa022c02f0e6e1cc4019803f006200eca2a87bf019e0704022836703b6075c0ec91d70faa264c46a80c90b46016c1558ac1185a02a42a986310f5a4ad4467805902aa12bc25a838880b70324a2a87bf019e31b426c82e30c621eb42dc88cf004609f478a83891112055402cceb11cfa0ecc74e4045805e00e4019803f006200eca2a87bf019e00049ba80450556326c0ef865302aa37541588e92808b4dd43a882511b3e364ca3b8d2e805f00e4019803f006200ec067802f008a4dd402d825100b24f7a02dc0cf007600c401f8033007200bc02293750ebe0aac12a8058808b0d9c0eb875f07162f6412488471b4635fc6c98d690f560bac27287e5195900be01c8033007e0864018803b28aa1efc000804506ce24a47eb829b0ec61d7c16d82d30022004c00a802f009e012c55b86d10db60a745608043042e366c4258847132634fc6d18d5d1ad21a1449a93f729a23d8a022d375008a0b6a01cc033007e00c43df8039224a016c3ae87630db60d9c129937500d2237416c93f722260a2202dc039224a01cc019803f006200eca2a87bf019e) (q (ReplayFast.packedGroup 6 0x2a604f80a5004e1be43198b96814b009c5be409f804e25045be89411426027c05281b70a5a2a3a052c577014706dc547409f92821efc5c3885700b62dac3dc83ff17024acc5e98b84810701e401e40818f7e0204a2a8bb28103019c02d8081170e11343ff8513143e163c0178bab0e0a1534041890f12da48bc48e872116a2034425b89c2810718bc48287090aba209427f85010ef24e6c5dc408198aa2bb2033c7bf177e31e4576405b81061efc05180811742019c02d8ba280cf028c5808081013e2dfc4da8083100643cc5a4883517ba019c01840a381460202041c0831749017622c805c813f027c0418081174a439c58080a3836a285a04fc08301022e9424b87bf013e2e8a041c08101061e3c549408398f22e8c0408083013f2e84304805a8107020c04092b3003e52fc2cc8b9d1736104c0b88b6f08562d2403a901a81071674040c027171901f62d7800280cf20ac133405b90ae4acc5808b9f0bd21df402d8a9300fa31545bf8ef312f624c43f3806680fb058c2ff8ba5060e01ae2328aa080cf22445b7405d8e0e000201fc1630bfe0c1c2328b28807b00f459387bf007e2c8a01ec027163200f4319805198e24acc00f403f963a00f488a8b1b133e5224018897117c616cc3bc89fd164100f60138b19164a00fc3df8b2310ae017401e907917aa105c542902300a100fe013805d007a2c5c5928b19164e214c0338b1f007e44e458e8b1b247e2c4403a9033076206dc3188c711509019e0138b2516322c9c429805d007a282489c8599163a42ac2c88b1a80bb009c58c806700ba06d401f405d804e019c5938b2516322bcc02e8b2309aa2c549b689891226009c5798b19007e44e458e8b1b036e2a148da92f501a2247458f405d89aa009c3e88b251632019c5938b1517aa11cc02e4067804e2c9458c87bf1646215c0338af3095e31541988b1510ba48644078b1080cf009c58c8b250f7e2d5202ecabf25662c82028caf3036a282201ec027162e2c642268b24802b010c02382da800f0b6c87482d28007001c00a8081000e000c00a807500ba014401387bf164e2c7436f8b1b0d9a1b5c064848702ca2cd44d3803f007a2c942c8925f2156113c590405180ba001c366801500ea1efc064848702ca014403e806714922eb45d7845700d501f606486df0f7e027c5d18ba510a601ae81983510825019e2438015000e1b3402e816500a21b7c985800311d601d400e807909da0d443aa8d83141e3f5c65a405d82ca009c00386df171a000c58c805d00f2285202ec027000e2e3c36f8b8d00062c64033875511d6009c02e4067804e121c00a80070d9a01445cb800316321b7c03a82d304ee07bc4758d5d141e08bc6c9405d89da2852028c0750aaa14a413d8352800f0594243800716664e8a01ec0271265001e001801500ea1efc3e882db05a6020c13c8051250208cc0544003802a1b840b28007002a01d402e803d00063d340b285fd0dc20324243855516661fbc03591250f22166c341820300ce0972035c14f10c63ba41d19012807b05942fe86e1002a121c38a8b2b1076001a001c07d00ba05942fe86e10432005406484870fa2028c00183a3007a001c2aa8b330fde01ac959886280d70b7482c868122c6227444a892f11820c2c894813d1f66417419790568007028c370805d148605942fe8015090e1f4400e80a1000e2ccc3f7849d00063c3a003c07505b60b4c3af8929064a130a001c2190192121c38c806b294e000c789874b1e1a046408f810d1bce21249558e9880071a0400191291dc224fc1638895000e379a051c6e100ea01f402e922d002a028c6fa81150039028e01387bf0192127476780a50f02028c89240a59d9e16741f98a9f1ef65144051c59b17ad0286013893a80bb009c370801500ea032424380a11d42017422a86350f062cac2dd814f01460a9c15693751bbd028e764839d076e0acc7728ef113b603341c640a1804e1b84041807d0432005403a82dd0192121c3e8855516661c4c38c81ef23ce109413b82d101421d9405980a5116245bc8a588bf10fe028c1ce83b503a202f2052c2d1014a0e741da80af017a21fc4618a53017e2aa478d8f1900063b8a05fd06520ce1a0489440bd9dd62aa480a40af8d1a074444e8895125e230443f80af0d861944353826f1fb502be7768aa9202d029605180a509c2316405740b38dc247449b485310f220a2a057c0af1f2e3d1433f826f0ca21b0a057d3511e8219fc89440a59e7a4d447c640a385a23d4c79a8f570dde1a9c13788b114a61b24361851f0cfe47447a740a1804e005403a86e1010615540f7827705a2121c59991e70e3201f410c82dd01921f443a58ee70f22053c9b480a1014616f476488631081028e01384e10f020d547698ed71daa230c2908c2281430e741da83b7014213841aa88c32296074477d91f51e39028677888631dc9020e013801500ea121c041407d804e1b8400a8075090e028403e808385a61d7c39d873506a6017413b81ee80fb009c05086e10432005403a82dd090e1f4401d855516661c4c38c81ef23ce109413b82d100fa020c7cd8f471f461bbc353826f1162294c36486c30a3e19fc8e88f8e810703241da83b72566053c7b291f51e4501f600a80c9090e1cec7738791029e3d94422808300f902863708219002a01d406484870fa2) (ReplayFast.packedGroup 6 0x29e0558c7f014d02ae030803b05b24dd4055942b00b6018401d82d300ea0b642cc8367003a476c01e80790186469430b8519042603ac3a886910e1a0684422954b073103ae77b875d189e1ccc2c889b91146032422b812e818700f440a805b004254fc3608ef70173370440d8dc2815750ac02d806100760b4c0d280a70fca02ac1b38083003902ae030803b0355029ea15806100760b6405c82d30b32029c9ba836702f9029ea2a8bc300b61664209859d175a32d42c891de80c300ec2cc92530c6618c48b880a7155e016c030801d01d6030c0868367007a527c03c80ab0fca2eb2055d2530c622abc02d8599003a0184075803b22e2029c061810d06ce00f4a4f8ba900ea185c28c86330c3618640e09455158e11140558ef70eba058439988a302ca04bc5d58baf031a2eb2055c0eb0b3200ec929863122e2029c557805b00c2030c0868367280e186c30c8633158e111434f801d007a01e430b8519038251543a886e70afe06842fe88a30bbe03240b081890156021a086c15504a60672061c0eb00c22abc02d92530c6245c43198617007651542cc80ef057a030c2688f5b04a6174c2ef85dd1dee1d743fb817b0afa30a4232819481d700740308aaf014e166492986170a3218c431986190c2a070401d82c105561d9c3b18d490162104426885a10e66326c0f080eb021a039c5f3819f078617541944061a4a6185c2cc80610b02146c0d1406180c2068e0238aaf0076166404b825504a21d9a053c59924a6185c05392ab11ad067e0e08695034619da053d253009a185c2cc80c7014e16042ef8ab9033d068e3da81d70d5d067e2cc92530c2e16042ef861b034e02820cecef70b0629bc2908527098e36ca013c02706c1065601384708053009c0144193804e103a0c5c0270805061e01384bc8307009c562417f804e10a20bec027059905ee01386f282ef009c23a416f804e255a0b6c02708cd05a6013846a82cb009c8f24161804e07ba0afc027135d05560138334829f009c603414b804e2e4209fc027181104f60138ae28277009c5b6412f804e2e3a092c0271521048e0138b968243009c5cc411f804e26c208ec0271359046601384ba822f009c5a3410b804e2bfa07fc0271819038e0138c0a808b009c607403b80761d242cc804480e321141cc403b8b3200ec3a680458c8e19142e98c948077042c01d85990eca494c30b804501f201c41319324808b009c92986330c36186430a803b0216045c02285990eca1ce43788fff00b64494a218ef728aa1a6c071946f0cee1c7c07f84bf097607bc8de81e10786007407382c081ff009c2cc912528aa03fc50594bf094e0e0c27180c907ee4bd423141178386070407c4045804e00ec7ff8599224a510c02d8575021651549298117008a134494e41178c361664876410d8bae191a085c075245903fe013844508860e1426040f99ace097401e40df87062be206bc5d10a4a035a01dc03b01be01469ba87188077166401d8719224a492407c92ef2476026c1b384f9245a1d941688739122e2a1c16885990eca48b420884d100a2470a07cc03b0e32166489292491d1615540e082cb0eca1ce434194bf004e011c892801d06f247240eb8d150af613ac0f789f107ed00ee2cc92f518fe449422486470c8a174c30b91b70afe1c7c34d874d05a200ec71c8e351f261f5c87c802081c70b1438f85550c663eba06fc599297e166489292492a1503762cc91250ece0374351924901bd038616c937506ce23aa06fc59903560d9c97540dd8b32449455791a6819f0b5c01040cd8c66125c184828e8197108c79f40c3804e0cd415e40a98122016a010c0211766028c2cc9455015100860518021033e40d2060d13900cd00860518b09004244e404080a997824494a5f801e80432c24054802116a2166c0338a1f00b60da45e040a98b12028c584802116a2245445e859b00ce287c02d8bc117560d2c28984770b3a48fc2158921105a2e1c5bb87fb04ca065c253844280a3065c253837b088100860138b9515da008429690348043009c0108633172a01445e040218042028e0138b9480432f0401080a9161100865df80a3170e113450f8bc108da2a0484b84b10042262448991391756016c06081b70a9e2a6a060c0d101da24745d940bf804e155439f809d12e643cc3f5841d00521f2430b92330cee09ec42640bd8f4a11ba059c9bf007902be3a284ad09523b62051c027172a028c5849219178202a60da841281475444576409f822a40ca033c02728aa02043df806700b62e5c5c78b91013e2db49598027172a1ee493a8b93145e221c48d815b121a2a4448e80d10a9d027e013808128aa2e445c787bf172a019c5cb805b239606bc39093c9172502060338081013e215c059409f813e02bc05e844d0146408c02d92b3238a518c85140a3813e02f422680af01522a3425a809d0146425a054c081082e027c05480bd815e019c4488b78815f019c05780b3a5662eec02d945511662eb400e8bb5159615bc0db80731fb22a72057c08107fe027c054c44d20f1028e2348a8880cf200c04f805b22c200745ee8c7900ce028c225834f28ca02a40db8996815300c441590188147009c018870529121de44018bdd003a465c25e8b93233a2e3a033c0270f7e20540338b94813f2504054809f1712284c3198c710145)))) (q (q (ReplayFast.packedGroup 6 0x740da8b0b138e2eb42a785cb01ce2ed2048c123003a06d4585809101ff44e4040409180ce048c00e81b5161604645504067824600740da8b0b138e54445c48091007a44e402d80671786167407f8a4d16f243bc4c289870d9624c449180210fea143c5dd813112722eb207fc123003a06d4585913900ce2f0c2ce9511171211b4a568091007a0d440648161080e0be4274802111de2f6c3c3876b16f103b61e780c906e22904464904e8123048c00e81b5161654445c4816301ca17fc4e3907f11a62de4064816106e203b40488a41025600046c6835d21c2041a076c123003a06d45859511138e17fc4698161019241fc5bc8b8900b6019c5e1859d21de10bc4c4818f0c1e244c60f80d101da541c5da40eb88262f0a055c27b015501c636886db00e20f2a071c07522660aaa022c077036206dc07f814f008a04fc0718659235100de768803702ad037e15682b31e9d031608d81031d2d02ee1da839f1e9235640828e828167180c02d40978a26182a045c6f7051e1e2c38c911280a3181c3cc82c480970b4461680c305a6012c0648051018a022c02194bf0b3647445e489fa80a3012c06482d1185a030c1698755224a4da495a89fa80970b448ed800b01860b4c02880bb0156025c3aa8749224a02cc35991190096037a059c337067212ac989409785a2476c00580c52a224c4c16891db05a6014405d80ab011601a402180df040602cc2cd809681bf19dc54380de818b0b4404591392a15030e16880ab00060b4c0618719017617f459c40c3a6ea0b4205dc0c51e6502ce35b910481570b4c16893750e25022e131803d00f708344cc901f207e3582034c25b0165016664890ca8067022c01940419a1614946844039800233fc156888c80034dd4000402f8b36016a000c03900b200bc020800100d21b947ca859b00b6149472782b71ef101a601c804105b2000405d807500b200bc055800b01d644941ef94bf00f501060178041017500e601780bb007201063ac810e807300bc03480ab02a2016405d859b003a016c03c8077018600e49d09071008241b2034c069017501ee03d8173a272016a03dc07b152a2a64383937f1769054605d824502a9043e3ab80aa80b301646bb93df005e02ec0aa8253021d016605d80590eae02ec02c802f021f1d64055406984a6055202cc0bb02aa000405d8d2f056e357489e821900d100be05d80590002055410c9375005e34bc15b8d5d048a01a601c8d92805f4dd405d81550432016401782d9048a00e4250402f821e4dd405d81550432007402c8151005e002c07583df00d217ec2cd85490d6a1d72034c00b0e02341c000810122ee004400980691e0e273c143897f1baa18c43138197042905461889358821f043c00e41138c66257a02cc1510d3202ec03a87590eae01640e1858528864d9c089917103d200444f785fb222a316c1e882171b7e0084086945282a34da42c280bba6ea02ea09ec3f1206502ee00e81071afe34bc1a780bb025d041e08d810f1c51016602c80ab0626128a02cc059007904068bb9207230e06aa02cc0ab06ce007402c839527e101660558367003a01d4892937522e20164089866f115e041c0808d2e82274d9c009878a80b3016406540ef8b0a510a01cc01d007200f41b3825f26ea03bc0878e53259a00844be805b22ee1494727410d830e167493f40efa6ea369c6cf8d2f0fba061c010859d0f7e49fa01cc0750eae1d6c3a88001001603ac6b48da31b3a1bac8808d3f007a2b0412980391ab903ae3ab801d0eb6449401e836704a61b8c0d5805b12fe4dd433781130a46393a070c32301bb4c9c00e40c39ad23ef42928fbe8157151c77b805a814f149402d40a385a215947d7409b97b2315c0c4408f88c20082030c5fb00b500ee4af805a801700742cc94bf0136016c0058061007650e404792db25020b6c05187512a29028e01d8061001650e404d805b0bf614542cc854324921a7406e408f8136016c2fd85150016018401d85990dc6023c2a192490d3a06ac055409b8b32147c05180ef0136461401040a38016018401d80e105a5026e28f80a302e6002c04d80610076029ca85836705b5028e005806100761664a5f80a281570d9c49440a78016018401d937505b6055412b87848147147ca85809b027a0b6c2c880ea8017043402d80a30e7250e4053862301de51542cc85730ba617f47c9841f092e002c35f8b93004204840558122801716642b985d3001600ec3b340ab812a1df43db88510155002e00580a30b32029c7c9862328aa1ce420f8497021a1ccca1c80ef038a00ec1b38411010605f43f288a30185002e0518599014e3e4c31194550e72107c24b810d287203bc030803b0abe25fc8f88367074e0074a5f94c500161f940bf410d814650e4030803b0b3214542fd942b134a304c02782da8147028c08693b900b5043605380a3032a50e42cc91a501de13445c980210c4600eca2a81210f6e048c04a810d0efa214423280ab252e1afc3608761007a0d9c0a88de4832b188c01d88310e1a202437f40a3814e1344a1c80ef007651542cc86170c3618cc2bf85970bbe016c97a80a303521194091810d8bda2e4c09088e5032a1afc360876106ce00f2075c66f06cd02ae55d8501025d029e2cc912500c200ec16c8599014e47ac02785151ac9020e00e808300b5) (ReplayFast.packedGroup 6 0x66033812f029618bc28980191206241c48688ff2402042c295807300ee3f64092403580ea02ac00185fd0dc200d2057c075003a002c033858900aa13fc01e8079015e030c13b806b089a04bc0a5862f0032240c483890d11fe480448e9433021603442f7854f024900662a6943500321572057c01d007a01e403a800b00ce162401085ed0d8214bc47e8901120a25bc05780f101f610541a885c3103a411a07dc12f02960484317854d0f6e1f8c2ae40f18042019c4288a81024102be01e80750016027439f80af00d61134097814b027618bc2a6892310361572077cd63076a353a076c1b10215015635080550a1600bc18940eb86b2282a062c0c5069103a6097858d0295039e097858d01cb002c0a5408380c217cc04140e1816617e404140dfa54a4a3c16c40dd8c6600ea06bc02f297d00960128017018e13e2067c27700d5032e26a806a814b058c07280b3014a4e9c0c28145018e03a406e40a582c603940598039008e029401640a380ea32f4003829b014502fe6b7806a816f000c03a85fd005e017c3b387650de21cec45187ef21f202dc47140bd809e2bd205bc69900fd02960a081388087010c0b38092807700bc01d406b803a01ac0db80a480d72a3c00e80b700ce01ac5c587bf00424acc5c280a5036a215c57e80bd0aee2dac1ff94a323a502f6547806b1716007405281b50a5a2bf2035c06b25662e12035c0a5151e02f401080b700ce00740da818d00d62bf205eca8f00162e0c5c0801d02e22dac0138b45014a01d42ce901a816f31e4547408b838a022a05ac63b032102c631784fa814f179c31c40a3800202fa050c30d01c102460008b34811f1dd4162408d800e0692044c00102f5021628f85068107147c28640818a3e142202dc54900b501fe2a1805a80db151402d40638a66016a02fc6df00b50166367805a80af1b6402d40518a7a016a023c08900b500e6046805a806717d402d402b8b163182013c0090036257442140098ff61ff40048066803716349f740198e0a00aa004c00117b9001e2aa8001a6ea00640008009002a06943198831100e20240038dad273e330c036894f00421f7403f83f11ada04f200cc6330002006400d86f7051a190c2fd85ff2475006e9ba800905a21a6c000804703d6132c0138dbd019d0066013800926ea13e40008633101200e402380510032006c0198af901d62382019c19b0d36011c0f5824709f21bdc05b86270bb61d2c2454019800200e42658047101200249ba84f90d3607ac0198019000200e4265802700124dd463d80ce80a300249ba8051014e0102028c80900a202d405b85e480a300e434d8001008e07ac265880900124dd427c803300331e2c00c80a0808308442b882ad052a386a01cd375001218cc05180271c72404403e80210fba1242013c75526ea00240008cc3014e054a000d3750002002431982ab04d2000400482ab05b60a6c3198831034a201418d869f14b2004c0f586d106bd00069ba91150e2e009c09b944300b600e4000801d001218cc16880a300b20104417831b016200143aa8e110a4a017c3a08d288083002427c8633004e023c596800b00720b4463680a30aca445438b81372886016c093882700ae189c79880e7016a06640a993410eaa03e2013c0010192115488a800b08c24acc0134039800200e40648455222a002c2308c15004f016c00e814b025e009c0c38b9309ba152a01cd37500a20004004806303ba445402d81010072035c14b403980c6077402881c10c66023c59691150202016c41a800b003a00246368081016202d4659808304063ebc0428039021a0102041c00904c102060048c490f15018e88a871703d6004c028801d0012016c048879d007a00841a6807911cd01460e087110e2e007400486330eaa02040318c7303d60b040088013011e2cb456d805b01220efc041847f064e0144801841b0a3203c2041c00101061742048c001003a0024319882f063600f403c85d0811f199c3cb846e81031d540e087110e2e000400e80090c66498c64080c91306331c37186d100b619dc23787711c3e044415683ab1c8238fc2918d2c80c71c4436880bc80bf000415382ad1a45016602c80df062a38b202cce4f1ef20aa48134009a6ea055406582510002094c0e080a7001201642c1882b00be043488a80ef0101016600481550196094400082530eb2128453780630fba023a004c0750c66021400487591061002603a80850196029c319800910661a7c02c898300aa1e9c52e405982aa094c076825100020244040805b05720162004c0a702aa032c128800900ea0214129870b12aa03ea065c075014e18cc1369375019503ee00e80910102016c07d8a7a81db26ac86a40eb877e36b2053c0a700b6039e00e858f0b22002c5d340a78b12044a036c9a900da2af4729409182aa09441298546810339846998e670a8e029a033c12300ce2a740db80eb0246019c54e81b301fe2c2a033c123003a06d4585816300ce02440738b8902c204145e180810f7e15dc99480ed16f104160338b530246039c5c48469003a52b42ce800b176a172c5d640918122039e073800b1769039e091801d036a2c2c26a8b7918aa2f0c2ce806716a610ac5d6409180ce2d4c091801d036a2c2c2ff8b8908d202442bb921306ea2f0c0a294ad02462f0c2ce806716a6)) (q (ReplayFast.packedGroup 6 0xc0db81b525662a2457b8b4f297e31e42a7802f00ce0344352891d0a02020448680b12145006603a80032035005e30e861f00650056001801d069e1164819400f819e00b40b3805b1299001e060800f000e000c00e800b0f7e537c0218c8901ea00840338eb325660054097810b01ce045c0a5813b17263b0c242815d0f7217a404b802e802b4acc001801d0c1206dc26d8b0315f62c1c03d87b917a6035a007c00729be019c959801d0016322400180f51d6634343ff844d012a04bc0378b9301ce052c761854d0c6e02c4017400791664acc024802900ea009439f8015000e003c3418645159a1d9200ac003003a018c9ba8018801f00bc3df802100161cfc0518067003a01d401280070e261c64302861918e2011403d40078e7e103400787bf0016012401484b300ea0094051841d05a60aac34a804d0cda031c638800700460e2c47c814c801f01d4001801d04f20c9c00b80c5058e00540634007809200a403a80250e7e211c3e48683000e0b4c16a82ab009a02b40634007809200a439f88470f9201d40128683083a4ef4636827b04f2189c302807100961a4434a83a6800705cc0058031029604bc2a6801d01d2000c0c180828007000c3df80210bda00c4097800b02960074024809d02761ee400381250a5a042c06c815d08f6025a003c003006200740d880850216034423e40038062047c08e812f0016052c00e8121004e03440c180d901a6035403a810b0a9e049402f85ef000e01f400180670c5e014c5c98501005617ac05385ab026a04cc391800e800f017c018802701a2002c0a5801d01b2042c2a7812503060484097802101e21edc003808d0e5e1de48bd813b02b6221c03f405f803a00c400580270306057c06e80b701e1009e018812102be04bc005814b003a021406e80f100be02dc08b8027050204ea042c00b0062052c097854d003a03a4041c91d010a01fe9598b92806301fc010885700ce00742ce8007006231e4958407f8b3a002c00e87bf176e01fc54f808301a203642a78b0c8107020c3df859d175e00740058bb70b1a153448e808525662ef2042c90f0d96243428085e7145e0fb43bc808d00cd020e3df859d00fe035c54f40538f42222c9cd814900a501fe0db801c80cb136c80e4029813a00a2020d465024a101409d4001800201040a9808f00c901ee0928609150501e6030807e80271094009406b81d601aa014c425005101c6212812c80df10940c9406d91b601aa034cfd100d5018e212808880b727e40354055884a0592028c66900d5013ea88806a80971094a5c4049a43201aa021c1d500d500ee8ba806a806f0d64035403584e601aa019c44300d500b6252806a8033027c72d4017802e3a5c07e8e36802f04540848ddc801b0184036400580ea004402a802d000a003402480371acd003600880050ec200b402a800d002e1aec01989ed003100ce0168005001a005c10582190022012c019805101c20262019c011000a012c0168219001a199c00b820900661ae410586bb0bc600d4049818124b900d600880051d161d82019c0550b4a167c65c8034802f01544df400d800a00b402a89bf0022012c02a80ab038619dc002802d043229742858033001a17743e3933900b500360088005001a012c52e850b0066015405581c30cee168c01685e300c601ea006c01100962974285803300aa02ac0e186770b46001401682190bbe1784037800d00b60f8c021816b05a213cc10340058022012c02a8017000a02dc2a88084800b0014008804b224a021402c400580aa00440168219002e0014025905f0122449452e803701e2086a00bc1c7038a121c89a8034800b00b410c801100961efc002866b002e51e4027803a800b004402580550156001404191a30c09013e3188a5c800b013c02480050fa900b602a80ab005a01e419b833d007a01a412c804925e213cc1e585b500e101a6016805500d101e60168011009601e4910805501f24cb4002c01100aa0b6c16882c7064e001203cc011224900b60088055006e00b4190808a806f013c02482d106460012016c079038600440258055015600f41018201011609e413b8087005a04a452e803702860322045d1250069021e58988451da20f12002c005003901e60e18011009601540558465010e00f40ff820300f205b45438fd0810f021c101803c810f11940e1801100960154055867700f200f40ff820102de09dc21e8a87070e02f416840799326213a025c6990d261d82008c011005d00d6169936905a1006605082d0802705a40854011802218cc02a8007006a4af403a850b010a004c00b85f3019a037a008c0550016007400c804b006a1c643aa850b0022004c0278049084603e4908832301e5012e00c801d001601d402980110026013c02480f326b1006600e800b00aa00641b387590eb600f403c8053009e108c636804a80a74acc040404b838a019c00880130092014c3f2869d010a167c318804b1196008436080b88097019c064816101de10ec40d80868033006400e800b00ce015401a87190e96142c04280110026013c02480530b3e18c407982f30846503c659808b087610d4078804b11160322025c0bb08ae04847688183107239fa01ac2db05a6013c9544019803a002c033858900aa13fc03a8025015e00d401085ed0032113403582770095) (q (ReplayFast.packedGroup 5 0x484006813b000643bc4c48913123a007407e81030a9601fa006c011025e002c0a58005000e0484001801d001a045c0c1801b12262624007801300aa032a009c00700220484005814b025e000c00e80090b95003e09081170e4e042c0bb85cc801b0044005814b000a00040038121025e003406593b510c22004068818f005e24744878edf00fd0036008812f001e019c317800b0296007408580d90a9a0014000815f000e000c0179201121e244448288ff0ac6005409281710042004c631800c802b007400880ec801f0044085801d05fe06c42ff8124801b003c01e40058022039c00e400180220054000800b0296004408b812f000e048400e801b12262624001800925ee1194240803502ed000600880e50032007403a8001002a001c008812102be04bc001854d003e042c06e80b701b2019c010848d0c5e1c840028013019e005ca188511001a01e401c80a9008e015c02c803700d601b41b7813b03160f6200bc01d00ea00040018007002204bc2a6801f021603640af8019016e008406e80670c5e004c0678121091a1c8400480150166243c4898905131225e44ea93a918d204ec2328167017e003c028801703da016c04d804d03ea038a009c1210f6e042c00980b50b9217042e280f6803f006400a801f130a1c2403a801102be000c06e80b7289e013c0338021014a18a461280c8803f005400380110242000ca27804f0c3643bc430813a803301d4008800b029604bc001801d224a410c53b8b9280034dd40004015802204bc00e800b029615340038121001204940019125230a06c45c9802102161edc4478117002a018406e864100ce186430d8861027601040ac84890e0e01a200ac17901fa05d2008c019003a002c0da801500124acc00f85ff297e0bfc2c4802f00ce008c5d889bd160a00fc00a92b3003e52fc017800b003200242c4802317622e9c28085ff05fe019c001801d004205c45b9936d130a24142b080110a023112011c003003a144c4904015803a06d40058019000e2edc58680db002a00848c28715005e008c5de4015800e2ebc00e81b7153e17fc17f80670c5e00640058bb701b606d45868003004a0054013802f002248bc01185ed121e24445de8709126218c40a3939b01921de461291f701962dea013c025000e00745d7800b176e163400c834b00ca40a2012c007003a06dc54f85ff05fe019c0da8b0d02c600640058bb7175e163416e800313ae01741b3803d082a009422680cb1b8a2dec2e38243005e3eda012d4bf000600bc3ad86c12165008e5d7862b0ade179c280807300ee13742d691e1153d006600c8b4b003a002c5a6858d0a9a) (ReplayFast.packedGroup 2 0x1801d000e00440978121000a0004005814b001a04ec004802f001e042ca1d8768801f0014000802f003a004409780070242000c005814b001a04ec2158117001e013c0928077007603442b7807e801f0014000802f0022002c0a5812f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34345 : (runProg 6 (evenMask 217) (s34345,get4 s34345 0) p34345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h72 h78 h92 h94 h102 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3121 45),Z7614,(R u1 Z3 1)⟩,⟨Z968,(R Z4744 u72 72),Z968,Z968⟩,⟨Z1421,Z5258,Z1421,Z1421⟩,⟨(R u107 Z2276 107),Z6943,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z165,Z3415,(R Z7748 u92 92),Z165⟩,⟨Z1078,(R Z4903 u72 72),Z1078,Z1078⟩,⟨Z1587,Z5475,Z1587,Z1587⟩,⟨(R u49 Z2526 49),Z7070,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3656,Z357,Z357⟩,⟨Z1166,(R (R Z5064 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1742,Z6006,Z1742,Z1742⟩,⟨(R u113 Z2726 113),(R (R Z7248 u92 92) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z593,Z3880,Z593,Z593⟩,⟨Z1286,(R (R (R Z5140 u14 14) u78 78) u102 102),Z1286,Z1286⟩,⟨(R Z2044 u111 111),Z6821,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2962,(R Z7458 u94 94),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3181,(R Z7648 u92 92),(R u65 Z27 65)⟩,⟨Z993,(R (R (R Z4766 u14 14) u72 72) u78 78),Z993,Z993⟩,⟨Z1437,Z5311,Z1437,Z1437⟩,⟨(R u109 Z2325 109),Z6968,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,(R Z7780 u94 94),(R u1 Z195 1)⟩,⟨Z1103,Z4921,Z1103,Z1103⟩,⟨Z1607,Z5522,Z1607,Z1607⟩,⟨(R u113 Z2558 113),(R Z7131 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3712,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1185,(R (R Z5082 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1849,Z6714,Z1849,Z1849⟩,⟨Z2787,(R Z7289 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4138 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1314,(R (R Z5162 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2988,(R Z7485 u128 128),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3236,Z7674,(R u1 Z45 1)⟩,⟨Z1009,(R Z4800 u72 72),Z1009,Z1009⟩,⟨(R Z1515 u94 94),(R Z5374 u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z6995 u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z270,Z3546,Z7798,Z270⟩,⟨Z1125,Z4959,Z1125,Z1125⟩,⟨Z1623,Z5614,Z1623,Z1623⟩,⟨Z2648,Z7158,Z2648,Z2648⟩⟩,⟨⟨Z488,Z3795,Z488,Z488⟩,⟨Z1201,(R (R Z5102 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1882,Z6742,Z1882,Z1882⟩,⟨(R u120 Z2823 120),Z7418,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4166 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1343,(R (R Z5191 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u43 Z2210 43),Z6874,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3033 107),(R Z7535 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,(R (R Z7704 u94 94) u128 128),(R u65 Z115 65)⟩,⟨(R Z1040 u92 92),(R Z4836 u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1542 u14 14),Z5443,(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u113 Z2509 113),Z7016,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z324,Z3599,Z324,Z324⟩,⟨Z1150,Z5012,Z1150,Z1150⟩,⟨Z1640,Z5760,Z1640,Z1640⟩,⟨(R u120 Z2672 120),(R Z7218 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3845,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1232,(R (R Z5120 u14 14) u78 78),Z1232,Z1232⟩,⟨Z1966,Z6788,Z1966,Z1966⟩,⟨(R u120 Z2889 120),Z7436,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z926,Z4552,Z926,Z926⟩,⟨Z1401,Z5221,Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z6904,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3072,(R Z7579 u94 94),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3141 109),Z7623,(R u1 Z9 1)⟩,⟨Z980,(R (R (R Z4752 u14 14) u72 72) u78 78),Z980,Z980⟩,⟨Z1425,Z5270,Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R Z6950 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z176,Z3462,(R (R Z7758 u92 92) u128 128),Z176⟩,⟨Z1090,(R (R Z4907 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1591,(R Z5485 u102 102),Z1591,Z1591⟩,⟨(R u49 Z2530 49),(R Z7086 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3675,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1172,(R (R Z5070 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z1779 u102 102),Z6074,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2756 u56 56),(R (R Z7256 u92 92) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z615 u92 92),Z3884,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1301,(R (R Z5146 u14 14) u78 78),Z1301,Z1301⟩,⟨Z2049,Z6825,Z2049,Z2049⟩,⟨Z2970,Z7466,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3201,(R Z7654 u94 94),(R u65 Z31 65)⟩,⟨Z997,(R Z4781 u72 72),Z997,Z997⟩,⟨Z1468,Z5317,Z1468,Z1468⟩,⟨Z2329,(R Z6973 u94 94),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z225 65),Z3506,(R Z7785 u94 94),(R u65 Z225 65)⟩,⟨Z1107,Z4930,Z1107,Z1107⟩,⟨Z1611,Z5544,Z1611,Z1611⟩,⟨(R u49 Z2579 49),(R Z7139 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1189,(R (R Z5088 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1858,Z6719,Z1858,Z1858⟩,⟨(R Z2809 u56 56),(R Z7401 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4146 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1318,(R (R (R Z5166 u14 14) u78 78) u102 102),Z1318,Z1318⟩,⟨Z2175,Z6856,Z2175,Z2175⟩,⟨Z2993,Z7496,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3260 u111 111) u128 128),Z7683,(R u65 Z65 65)⟩,⟨Z1019,(R (R Z4805 u72 72) u102 102),Z1019,Z1019⟩,⟨Z1520,Z5387,Z1520,Z1520⟩,⟨(R u49 Z2490 49),(R Z6999 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3553,Z7812,(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,Z4970,Z1133,Z1133⟩,⟨(R u16 Z1628 16),Z5663,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2653 u56 56),Z7190,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z505,Z3810,Z505,Z505⟩,⟨Z1207,(R (R Z5106 u14 14) u78 78),Z1207,Z1207⟩,⟨Z1888,Z6751,Z1888,Z1888⟩,⟨(R u120 Z2867 120),Z7423,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z883,(R (R Z4184 u14 14) u78 78),Z883,Z883⟩,⟨(R (R Z1356 u92 92) u94 94),Z5196,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2218 43),(R Z6883 u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),Z7552,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3352,(R Z7729 u128 128),(R u65 Z125 65)⟩,⟨Z1057,(R Z4866 u72 72),Z1057,Z1057⟩,⟨Z1574,Z5447,Z1574,Z1574⟩,⟨(R u113 Z2513 113),Z7023,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3608,Z343,Z343⟩,⟨Z1154,Z5020,Z1154,Z1154⟩,⟨Z1647,Z5771,Z1647,Z1647⟩,⟨Z2681,(R Z7229 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z551 107),Z3859,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u120 Z1242 120),(R (R Z5126 u14 14) u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2006,(R Z6797 u94 94),Z2006,Z2006⟩,⟨Z2893,(R Z7445 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z931,Z4580,Z931,Z931⟩,⟨(R Z1408 u92 92),Z5232,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),Z6911,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3077,(R Z7592 u92 92),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3150 109),(R Z7633 u92 92),(R u65 Z19 65)⟩,⟨Z984,(R (R (R Z4756 u14 14) u72 72) u78 78),Z984,Z984⟩,⟨Z1429,Z5276,Z1429,Z1429⟩,⟨(R u45 Z2311 45),Z6960,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z187,Z3467,(R (R Z7765 u92 92) u128 128),Z187⟩,⟨Z1095,(R (R Z4911 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1599,Z5496,Z1599,Z1599⟩,⟨(R u113 Z2550 113),(R Z7108 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z365,Z3683,Z365,Z365⟩,⟨Z1177,(R (R Z5074 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1784,Z6302,Z1784,Z1784⟩,⟨(R u120 Z2762 120),(R Z7261 u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z3980 u14 14) u72 72) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1306,(R (R Z5150 u14 14) u78 78),Z1306,Z1306⟩,⟨Z2062,(R Z6838 u128 128),Z2062,Z2062⟩,⟨Z2975,Z7474,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3208 u94 94) u128 128),(R Z7658 u94 94),(R u1 Z36 1)⟩,⟨Z1001,(R Z4789 u72 72),Z1001,Z1001⟩,⟨Z1490,Z5339,Z1490,Z1490⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6977,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3521,(R Z7789 u94 94),(R u65 Z232 65)⟩,⟨Z1111,Z4946,Z1111,Z1111⟩,⟨Z1615,Z5558,Z1615,Z1615⟩,⟨(R u113 Z2604 113),(R Z7143 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨Z1193,(R (R Z5092 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1864,Z6724,Z1864,Z1864⟩,⟨(R u120 Z2815 120),Z7407,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4151 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1322,(R (R Z5172 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2195,Z6863,Z2195,Z2195⟩,⟨Z2997,(R Z7511 u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3265,(R Z7689 u92 92),(R u65 Z69 65)⟩,⟨Z1027,(R Z4812 u72 72),Z1027,Z1027⟩,⟨Z1526,Z5419,Z1526,Z1526⟩,⟨(R u49 Z2495 49),(R Z7003 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3574,(R Z7829 u128 128),Z300⟩,⟨(R Z1142 u94 94),(R Z4983 u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1632,Z5670,Z1632,Z1632⟩,⟨(R u120 Z2661 120),Z7194,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨Z1218,(R (R Z5112 u14 14) u78 78),Z1218,Z1218⟩,⟨(R u109 Z1931 109),(R Z6763 u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2873 120),Z7428,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z906,Z4332,Z906,Z906⟩,⟨Z1361,Z5210,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z7569 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R (R Z7736 u92 92) u94 94),(R u65 Z130 65)⟩,⟨Z1065,(R Z4873 u72 72),Z1065,Z1065⟩,⟨Z1578,Z5454,Z1578,Z1578⟩,⟨(R u113 Z2517 113),Z7029,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3620,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1158,Z5054,Z1158,Z1158⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5786,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2708 113),Z7236,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3866,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1255,(R (R (R Z5130 u14 14) u78 78) u102 102),Z1255,Z1255⟩,⟨Z2020,(R Z6805 u128 128),Z2020,Z2020⟩,⟨(R u113 Z2928 113),(R Z7450 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,(R Z4648 u102 102),Z936,Z936⟩,⟨Z1412,(R Z5239 u102 102),Z1412,Z1412⟩,⟨(R u43 Z2252 43),Z6935,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7599 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3171,(R (R Z7643 u92 92) u94 94),(R u65 Z23 65)⟩,⟨Z989,(R (R (R (R Z4760 u14 14) u72 72) u78 78) u102 102),Z989,Z989⟩,⟨Z1433,Z5297,Z1433,Z1433⟩,⟨(R u109 Z2316 109),Z6964,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z191,Z3493,(R Z7776 u94 94),Z191⟩,⟨Z1099,(R (R Z4915 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1603,Z5510,Z1603,Z1603⟩,⟨(R u113 Z2554 113),(R Z7119 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z369,Z3691,Z369,Z369⟩,⟨Z1181,(R (R Z5078 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u107 Z1827 107),(R Z6586 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2773 120),Z7273,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4052 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1310,(R (R Z5156 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u120 (R u112 Z2083 112) 120),(R Z6844 u92 92),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨Z2983,Z7481,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3220,Z7668,(R u1 Z41 1)⟩,⟨Z1005,(R Z4793 u72 72),Z1005,Z1005⟩,⟨Z1509,Z5360,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6983 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z247,Z3527,(R (R Z7793 u94 94) u128 128),Z247⟩,⟨Z1115,Z4955,Z1115,Z1115⟩,⟨Z1619,Z5588,Z1619,Z1619⟩,⟨(R u113 Z2616 113),(R Z7151 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3769,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1197,(R (R Z5096 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1875,(R Z6730 u128 128),Z1875,Z1875⟩,⟨(R u120 Z2819 120),(R Z7413 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4158 u14 14) u78 78) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1326,(R (R Z5180 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2203,Z6870,Z2203,Z2203⟩,⟨(R u43 Z3009 43),(R Z7526 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z88,Z3317,(R Z7700 u94 94),Z88⟩,⟨(R Z1036 u92 92),(R Z4823 u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1534,Z5428,Z1534,Z1534⟩,⟨(R u49 Z2505 49),(R Z7007 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3585,(R Z7842 u128 128),Z309⟩,⟨(R Z1146 u94 94),Z4990,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1636,(R Z5753 u102 102),Z1636,Z1636⟩,⟨(R u120 Z2666 120),Z7200,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3825,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1225 u56 56),(R (R Z5116 u14 14) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1959,Z6782,Z1959,Z1959⟩,⟨(R u120 Z2882 120),Z7432,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z921,Z4474,Z921,Z921⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u107 Z2232 107),Z6896,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3065,Z7574,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z160,Z3382,(R (R (R Z7740 u92 92) u94 94) u128 128),Z160⟩,⟨Z1071,(R Z4887 u72 72),Z1071,Z1071⟩,⟨Z1582,Z5470,Z1582,Z1582⟩,⟨Z2522,(R Z7033 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z352,Z3641,Z352,Z352⟩,⟨Z1162,(R (R Z5060 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5825 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2718 113),Z7240,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3875,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1279,(R (R Z5136 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2032,Z6811,Z2032,Z2032⟩,⟨Z2946,(R Z7454 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z959,(R Z4736 u72 72),Z959,Z959⟩,⟨Z1417,Z5245,Z1417,Z1417⟩,⟨(R u107 Z2272 107),Z6939,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7603 u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3134 109),(R Z7617 u128 128),(R u1 Z4 1)⟩,⟨Z969,(R Z4745 u72 72),Z969,Z969⟩,⟨Z1422,Z5267,Z1422,Z1422⟩,⟨(R u107 Z2277 107),Z6944,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z166,Z3417,(R Z7750 u92 92),Z166⟩,⟨Z1082,(R (R Z4904 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1588,Z5478,Z1588,Z1588⟩,⟨(R u49 Z2527 49),Z7071,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3671,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1167,(R (R (R Z5065 u14 14) u78 78) u102 102),Z1167,Z1167⟩,⟨Z1754,Z6042,Z1754,Z1754⟩,⟨Z2731,(R Z7249 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3881,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1287,(R (R Z5141 u14 14) u78 78),Z1287,Z1287⟩,⟨(R Z2046 u111 111),Z6822,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2963,(R Z7459 u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3182,(R (R Z7651 u92 92) u128 128),(R u65 Z28 65)⟩,⟨Z994,(R (R (R Z4767 u14 14) u72 72) u78 78),Z994,Z994⟩,⟨Z1439,Z5313,Z1439,Z1439⟩,⟨(R u109 Z2326 109),Z6969,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3501,(R (R Z7781 u94 94) u128 128),(R u1 Z200 1)⟩,⟨Z1104,Z4922,Z1104,Z1104⟩,⟨Z1608,Z5532,Z1608,Z1608⟩,⟨Z2574,(R Z7133 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z406,Z3713,Z406,Z406⟩,⟨Z1186,(R (R Z5085 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1850,Z6716,Z1850,Z1850⟩,⟨Z2801,(R Z7292 u128 128),Z2801,Z2801⟩⟩,⟨⟨Z750,(R (R Z4140 u14 14) u78 78),Z750,Z750⟩,⟨Z1315,(R (R Z5163 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6853 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,(R Z7487 u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3237,(R Z7677 u128 128),(R u65 Z62 65)⟩,⟨Z1014,(R Z4801 u72 72),Z1014,Z1014⟩,⟨(R Z1516 u94 94),Z5379,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R Z6996 u92 92),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z272 u14 14),Z3547,Z7799,(R Z272 u14 14)⟩,⟨Z1127,Z4960,Z1127,Z1127⟩,⟨Z1625,Z5615,Z1625,Z1625⟩,⟨(R Z2650 u56 56),(R Z7162 u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z495,Z3797,Z495,Z495⟩,⟨Z1203,(R (R Z5103 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1884,Z6744,Z1884,Z1884⟩,⟨Z2828,Z7419,Z2828,Z2828⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4168 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1353,(R (R Z5192 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R Z6877 u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),(R Z7536 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,Z7708,(R u65 Z116 65)⟩,⟨(R Z1041 u92 92),(R Z4859 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1545 u14 14),Z5444,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u113 Z2510 113),Z7018,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z325,Z3601,Z325,Z325⟩,⟨Z1151,(R Z5013 u102 102),Z1151,Z1151⟩,⟨(R u16 Z1642 16),(R Z5765 u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u120 Z2673 120),Z7220,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3847,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u120 Z1234 120),(R (R Z5121 u14 14) u78 78),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1967,Z6789,Z1967,Z1967⟩,⟨(R (R u120 Z2890 120) u128 128),Z7442,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),Z6905,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3073,Z7584,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3143 109),Z7628,(R u1 Z11 1)⟩,⟨Z981,(R (R (R Z4753 u14 14) u72 72) u78 78),Z981,Z981⟩,⟨Z1426,Z5271,Z1426,Z1426⟩,⟨(R u45 Z2307 45),Z6955,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z181,Z3463,(R Z7759 u92 92),Z181⟩,⟨Z1091,(R (R Z4908 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1592,(R Z5487 u102 102),Z1592,Z1592⟩,⟨(R u49 Z2531 49),Z7092,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3677,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1173,(R (R Z5071 u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z1780 u102 102),Z6082,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2757 u56 56),(R Z7257 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3885,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1302,(R (R Z5147 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2050,(R Z6828 u128 128),Z2050,Z2050⟩,⟨Z2971,Z7470,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3205 u128 128),(R Z7655 u94 94),(R u65 Z32 65)⟩,⟨Z998,(R Z4782 u72 72),Z998,Z998⟩,⟨Z1471,(R Z5319 u102 102),Z1471,Z1471⟩,⟨(R u45 Z2334 45),Z6974,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3512,(R (R Z7786 u94 94) u128 128),(R u65 Z226 65)⟩,⟨Z1108,Z4938,Z1108,Z1108⟩,⟨Z1612,Z5548,Z1612,Z1612⟩,⟨(R u49 Z2588 49),(R Z7140 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1190,(R (R Z5089 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1859,Z6720,Z1859,Z1859⟩,⟨(R Z2810 u56 56),(R Z7402 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4148 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1319,(R (R (R Z5169 u14 14) u78 78) u102 102),Z1319,Z1319⟩,⟨Z2176,Z6857,Z2176,Z2176⟩,⟨Z2994,(R Z7502 u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3261 u111 111) u128 128),(R Z7684 u128 128),(R u65 Z66 65)⟩,⟨Z1021,(R Z4806 u72 72),Z1021,Z1021⟩,⟨Z1521,Z5388,Z1521,Z1521⟩,⟨(R u49 Z2491 49),(R (R Z7000 u92 92) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3555,Z7819,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1134,Z4972,Z1134,Z1134⟩,⟨Z1629,(R Z5664 u102 102),Z1629,Z1629⟩,⟨(R Z2654 u56 56),Z7191,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),Z3811,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1209,(R (R (R Z5107 u14 14) u78 78) u102 102),Z1209,Z1209⟩,⟨Z1889,(R Z6755 u94 94),Z1889,Z1889⟩,⟨(R u120 Z2869 120),(R Z7424 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z894,(R (R Z4188 u14 14) u78 78),Z894,Z894⟩,⟨(R Z1358 u94 94),Z5201,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2222 43),Z6886,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),(R Z7556 u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3353,(R (R Z7733 u92 92) u94 94),(R u65 Z126 65)⟩,⟨Z1062,(R Z4867 u72 72),Z1062,Z1062⟩,⟨Z1575,Z5448,Z1575,Z1575⟩,⟨(R u113 Z2514 113),Z7024,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z344,Z3609,Z344,Z344⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5773,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2682 49),Z7231,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3860,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u120 Z1245 120),(R (R Z5127 u14 14) u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2015,Z6800,Z2015,Z2015⟩,⟨(R u49 Z2902 49),(R Z7447 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z932,Z4584,Z932,Z932⟩,⟨(R Z1409 u92 92),Z5233,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),Z6932,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3078,(R Z7593 u92 92),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R Z7634 u94 94),(R u65 Z20 65)⟩,⟨Z985,(R (R (R Z4757 u14 14) u72 72) u78 78),Z985,Z985⟩,⟨Z1430,Z5284,Z1430,Z1430⟩,⟨(R u45 Z2312 45),(R Z6961 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3488,(R Z7772 u94 94),(R Z188 u72 72)⟩,⟨Z1096,(R (R Z4912 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1600,Z5506,Z1600,Z1600⟩,⟨(R u113 Z2551 113),(R Z7109 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3684,Z366,Z366⟩,⟨Z1178,(R (R Z5075 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u43 Z1789 43),(R Z6314 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2764 120),(R Z7262 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z3997 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1307,(R (R Z5151 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2072 u56 56),(R (R Z6839 u92 92) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2976,Z7475,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3209 u94 94),(R (R Z7659 u94 94) u128 128),(R u1 Z38 1)⟩,⟨Z1002,(R Z4790 u72 72),Z1002,Z1002⟩,⟨Z1503,Z5340,Z1503,Z1503⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6978,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3522,(R (R Z7790 u94 94) u128 128),(R u65 Z233 65)⟩,⟨Z1112,Z4949,Z1112,Z1112⟩,⟨Z1616,Z5569,Z1616,Z1616⟩,⟨(R u113 Z2605 113),(R (R Z7144 u94 94) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,⟨Z1194,(R (R Z5093 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1867,Z6725,Z1867,Z1867⟩,⟨(R u120 Z2816 120),(R Z7410 u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4152 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1323,(R (R Z5175 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2200,Z6865,Z2200,Z2200⟩,⟨Z2998,(R Z7513 u94 94),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3268,(R Z7695 u92 92),(R u65 Z70 65)⟩,⟨Z1028,(R Z4813 u72 72),Z1028,Z1028⟩,⟨Z1528,Z5420,Z1528,Z1528⟩,⟨(R u49 Z2496 49),(R Z7004 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z304,Z3575,(R Z7832 u128 128),Z304⟩,⟨(R Z1143 u94 94),Z4985,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1633 16),Z5671,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2662,Z7195,Z2662,Z2662⟩⟩,⟨⟨(R Z510 u78 78),Z3820,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1222,(R (R Z5113 u14 14) u78 78),Z1222,Z1222⟩,⟨(R Z1939 u102 102),Z6779,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2876 120),Z7429,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z907,(R Z4338 u102 102),Z907,Z907⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z6891 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3057,Z7571,Z3057,Z3057⟩⟩⟩,⟨⟨⟨Z141,Z3373,(R (R Z7737 u92 92) u94 94),Z141⟩,⟨Z1067,(R Z4874 u72 72),Z1067,Z1067⟩,⟨Z1579,Z5455,Z1579,Z1579⟩,⟨(R u113 Z2518 113),(R Z7030 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3632,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1159,(R (R Z5057 u14 14) u78 78),Z1159,Z1159⟩,⟨(R (R (R Z1676 u80 80) u92 92) u128 128),Z5787,(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (R Z1676 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2712 113),(R Z7237 u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1275,(R (R Z5131 u14 14) u78 78),Z1275,Z1275⟩,⟨Z2021,Z6806,Z2021,Z2021⟩,⟨(R u113 Z2934 113),(R Z7451 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,Z4732,Z941,Z941⟩,⟨Z1414,Z5240,Z1414,Z1414⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6936 u92 92),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7600 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3173,(R Z7644 u92 92),(R u65 Z24 65)⟩,⟨Z990,(R (R (R Z4761 u14 14) u72 72) u78 78),Z990,Z990⟩,⟨Z1434,Z5300,Z1434,Z1434⟩,⟨(R u109 Z2317 109),Z6965,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3495,(R Z7777 u94 94),(R Z192 u72 72)⟩,⟨Z1100,(R (R Z4918 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1604,Z5511,Z1604,Z1604⟩,⟨(R u113 Z2555 113),Z7125,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3707,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1182,(R (R Z5079 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u107 Z1828 107),(R Z6587 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2775 120),Z7275,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4080,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1311,(R (R (R Z5157 u14 14) u78 78) u102 102),Z1311,Z1311⟩,⟨(R u120 (R u112 Z2092 112) 120),(R Z6849 u94 94),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z2984,(R Z7482 u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3232,Z7669,(R u1 Z42 1)⟩,⟨Z1006,(R Z4796 u72 72),Z1006,Z1006⟩,⟨Z1510,Z5362,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6992 u92 92) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z263,Z3540,(R (R Z7795 u94 94) u128 128),Z263⟩,⟨Z1120,Z4956,Z1120,Z1120⟩,⟨Z1620,Z5595,Z1620,Z1620⟩,⟨(R u113 Z2617 113),Z7152,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,Z3773,Z483,Z483⟩,⟨Z1198,(R (R Z5099 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1876,Z6736,Z1876,Z1876⟩,⟨(R u120 Z2820 120),(R Z7414 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4160 u14 14) u78 78) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1327,(R (R Z5181 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2204,Z6871,Z2204,Z2204⟩,⟨(R u43 Z3018 43),(R Z7527 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,(R Z7701 u94 94),(R u1 Z89 1)⟩,⟨(R Z1037 u92 92),(R Z4824 u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1537,Z5432,Z1537,Z1537⟩,⟨(R u113 Z2506 113),(R (R Z7008 u94 94) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z310,Z3591,Z7844,Z310⟩,⟨(R Z1147 u94 94),Z4992,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u16 Z1637 16),Z5754,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u120 Z2667 120),(R Z7201 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3830,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1226 u56 56),(R (R Z5117 u14 14) u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1962,(R Z6783 u92 92),Z1962,Z1962⟩,⟨(R u120 Z2885 120),(R Z7433 u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z922,Z4520,Z922,Z922⟩,⟨Z1397,Z5216,Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z6897,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,Z7575,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z161,Z3388,(R Z7744 u92 92),Z161⟩,⟨Z1072,(R Z4891 u72 72),Z1072,Z1072⟩,⟨Z1584,Z5472,Z1584,Z1584⟩,⟨(R u49 Z2523 49),(R Z7036 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3652,Z354,Z354⟩,⟨Z1163,(R (R Z5061 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5850,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2719 113),Z7241,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3876,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1281,(R (R Z5137 u14 14) u78 78),Z1281,Z1281⟩,⟨Z2038,Z6812,Z2038,Z2038⟩,⟨Z2952,(R Z7455 u94 94),Z2952,Z2952⟩⟩,⟨⟨Z960,(R Z4741 u72 72),Z960,Z960⟩,⟨Z1418,Z5247,Z1418,Z1418⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6940,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3105,(R (R Z7604 u94 94) u128 128),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3137 109),Z7619,(R u1 Z5 1)⟩,⟨Z971,(R Z4748 u72 72),Z971,Z971⟩,⟨Z1423,Z5268,Z1423,Z1423⟩,⟨(R u107 Z2278 107),(R Z6945 u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z167,Z3427,(R (R Z7753 u92 92) u128 128),Z167⟩,⟨Z1083,(R (R Z4905 u14 14) u78 78),Z1083,Z1083⟩,⟨Z1589,Z5479,Z1589,Z1589⟩,⟨(R u49 Z2528 49),(R Z7073 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z359,Z3672,Z359,Z359⟩,⟨Z1168,(R (R Z5066 u14 14) u78 78),Z1168,Z1168⟩,⟨Z1756,Z6054,Z1756,Z1756⟩,⟨Z2734,(R Z7253 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z613 u80 80),Z3882,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1293,(R (R Z5142 u14 14) u78 78),Z1293,Z1293⟩,⟨(R Z2047 u111 111),Z6823,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2965,(R (R Z7460 u94 94) u128 128),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3183,(R Z7652 u94 94),(R u65 Z29 65)⟩,⟨Z995,(R Z4769 u72 72),Z995,Z995⟩,⟨Z1466,Z5314,Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R Z6970 u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3503,(R Z7782 u94 94),(R u1 Z206 1)⟩,⟨Z1105,Z4923,Z1105,Z1105⟩,⟨Z1609,Z5541,Z1609,Z1609⟩,⟨Z2575,(R Z7134 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z414 1),Z3716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1187,(R (R Z5086 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1853,Z6717,Z1853,Z1853⟩,⟨Z2804,Z7398,Z2804,Z2804⟩⟩,⟨⟨Z767,(R (R Z4142 u14 14) u78 78),Z767,Z767⟩,⟨Z1316,(R (R Z5164 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6854 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2990,(R Z7488 u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3252,Z7678,(R u65 Z63 65)⟩,⟨Z1016,(R Z4803 u72 72),Z1016,Z1016⟩,⟨(R Z1517 u94 94),Z5380,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R Z6997 u92 92),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3550,Z7803,(R (R Z294 u72 72) u78 78)⟩,⟨Z1128,Z4963,Z1128,Z1128⟩,⟨Z1626,Z5653,Z1626,Z1626⟩,⟨(R Z2651 u56 56),Z7163,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z499,Z3799,Z499,Z499⟩,⟨Z1204,(R (R Z5104 u14 14) u78 78),Z1204,Z1204⟩,⟨Z1885,Z6746,Z1885,Z1885⟩,⟨Z2831,Z7420,Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4180 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5194,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),Z6879,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),(R Z7537 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z7713,(R u65 Z117 65)⟩,⟨Z1042,(R Z4861 u72 72),Z1042,Z1042⟩,⟨Z1572,Z5445,Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R Z7021 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3602,Z340,Z340⟩,⟨Z1152,Z5018,Z1152,Z1152⟩,⟨Z1643,(R Z5766 u102 102),Z1643,Z1643⟩,⟨Z2674,Z7227,Z2674,Z2674⟩⟩,⟨⟨(R u107 Z547 107),Z3854,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u120 Z1236 120),(R (R Z5124 u14 14) u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1969,(R Z6792 u128 128),Z1969,Z1969⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7443 u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z929,(R Z4560 u102 102),Z929,Z929⟩,⟨Z1404,Z5225,Z1404,Z1404⟩,⟨Z2242,(R Z6907 u92 92),Z2242,Z2242⟩,⟨Z3074,(R (R Z7588 u92 92) u94 94),Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),(R Z7629 u128 128),(R u1 Z12 1)⟩,⟨Z982,(R (R (R Z4754 u14 14) u72 72) u78 78),Z982,Z982⟩,⟨Z1427,Z5274,Z1427,Z1427⟩,⟨(R u45 Z2308 45),(R Z6958 u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z182,Z3464,(R Z7763 u92 92),Z182⟩,⟨Z1093,(R (R Z4909 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1593,Z5488,Z1593,Z1593⟩,⟨(R u49 Z2532 49),(R Z7098 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3680,Z363,Z363⟩,⟨Z1175,(R (R Z5072 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1781,(R Z6165 u128 128),Z1781,Z1781⟩,⟨Z2759,(R Z7259 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z3978 u14 14) u72 72) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1304,(R (R Z5148 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2053,(R Z6830 u94 94),Z2053,Z2053⟩,⟨Z2972,Z7471,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3206 u94 94) u128 128),(R Z7656 u94 94),(R u65 Z34 65)⟩,⟨Z999,(R Z4785 u72 72),Z999,Z999⟩,⟨Z1477,Z5328,Z1477,Z1477⟩,⟨(R u45 Z2335 45),Z6975,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3517,(R Z7787 u94 94),(R u65 Z227 65)⟩,⟨Z1109,Z4940,Z1109,Z1109⟩,⟨Z1613,Z5549,Z1613,Z1613⟩,⟨(R u113 Z2602 113),(R Z7141 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1191,(R (R Z5090 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1862,(R Z6721 u92 92),Z1862,Z1862⟩,⟨(R Z2811 u56 56),Z7405,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4149 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1320,(R (R (R Z5170 u14 14) u78 78) u102 102),Z1320,Z1320⟩,⟨Z2177,Z6858,Z2177,Z2177⟩,⟨Z2995,(R Z7503 u94 94),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3262 u111 111) u128 128),(R Z7687 u128 128),(R u65 Z67 65)⟩,⟨Z1022,(R Z4810 u72 72),Z1022,Z1022⟩,⟨Z1523,Z5402,Z1523,Z1523⟩,⟨(R u49 Z2492 49),(R Z7001 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3557,(R Z7822 u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨Z1137,Z4979,Z1137,Z1137⟩,⟨Z1630,Z5665,Z1630,Z1630⟩,⟨(R u120 Z2659 120),(R Z7192 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3813,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1213,(R (R Z5108 u14 14) u78 78),Z1213,Z1213⟩,⟨(R u45 Z1892 45),Z6758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2870 120),(R Z7425 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z904,Z4324,Z904,Z904⟩,⟨(R (R Z1359 u92 92) u94 94),Z5207,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2224 43),Z6887,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R Z7563 u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R (R Z7734 u92 92) u94 94),(R u65 Z127 65)⟩,⟨Z1063,(R (R Z4868 u72 72) u102 102),Z1063,Z1063⟩,⟨Z1576,Z5451,Z1576,Z1576⟩,⟨(R u113 Z2515 113),(R Z7026 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z346,Z3613,Z346,Z346⟩,⟨Z1156,Z5026,Z1156,Z1156⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5776,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2688 49),Z7233,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3861,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1248 u72 72),(R (R Z5128 u14 14) u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2017,Z6801,Z2017,Z2017⟩,⟨(R u49 Z2908 49),(R Z7448 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z933,Z4588,Z933,Z933⟩,⟨(R Z1410 u92 92),Z5234,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),Z6933,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3080,(R Z7597 u94 94),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z7636,(R u65 Z21 65)⟩,⟨Z986,(R (R (R Z4758 u14 14) u72 72) u78 78),Z986,Z986⟩,⟨Z1431,Z5295,Z1431,Z1431⟩,⟨(R u109 Z2314 109),(R Z6962 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3489,(R Z7774 u94 94),(R Z189 u72 72)⟩,⟨Z1097,(R (R (R Z4913 u14 14) u78 78) u102 102),Z1097,Z1097⟩,⟨Z1601,Z5507,Z1601,Z1601⟩,⟨(R u113 Z2552 113),Z7112,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3688,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1179,(R (R Z5076 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u107 Z1815 107),(R Z6458 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2769,(R Z7263 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u109 Z659 109),(R Z4008 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1308,(R (R Z5154 u14 14) u78 78),Z1308,Z1308⟩,⟨(R u112 Z2080 112),(R Z6842 u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2978,Z7479,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3210 u94 94) u128 128),Z7661,(R u1 Z39 1)⟩,⟨Z1003,(R (R Z4791 u72 72) u102 102),Z1003,Z1003⟩,⟨Z1506,Z5353,Z1506,Z1506⟩,⟨(R u109 Z2361 109),Z6980,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3524,(R Z7791 u94 94),(R u65 Z237 65)⟩,⟨Z1113,Z4950,Z1113,Z1113⟩,⟨Z1617,Z5570,Z1617,Z1617⟩,⟨(R u113 Z2613 113),Z7147,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,⟨Z1195,(R (R (R Z5094 u14 14) u78 78) u102 102),Z1195,Z1195⟩,⟨Z1870,Z6726,Z1870,Z1870⟩,⟨(R u120 Z2817 120),Z7411,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4154 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1324,(R (R Z5176 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2201,(R Z6868 u128 128),Z2201,Z2201⟩,⟨Z2999,(R (R Z7522 u92 92) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3271,(R (R Z7696 u92 92) u128 128),(R u65 Z71 65)⟩,⟨Z1031,(R Z4816 u72 72),Z1031,Z1031⟩,⟨Z1530,Z5421,Z1530,Z1530⟩,⟨(R u49 Z2499 49),(R Z7005 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z307,Z3581,Z7833,Z307⟩,⟨Z1144,Z4988,Z1144,Z1144⟩,⟨Z1634,Z5715,Z1634,Z1634⟩,⟨Z2663,Z7196,Z2663,Z2663⟩⟩,⟨⟨(R Z511 u78 78),Z3821,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1223 u56 56),(R (R Z5114 u14 14) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1955,Z6780,Z1955,Z1955⟩,⟨(R u120 Z2878 120),Z7430,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z908,Z4372,Z908,Z908⟩,⟨Z1365,Z5213,Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R Z6892 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3059,Z7572,Z3059,Z3059⟩⟩⟩,⟨⟨⟨Z158,Z3375,(R (R Z7738 u92 92) u94 94),Z158⟩,⟨Z1068,(R (R Z4876 u72 72) u102 102),Z1068,Z1068⟩,⟨Z1580,(R Z5456 u102 102),Z1580,Z1580⟩,⟨(R u113 Z2519 113),Z7031,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3633,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1160,(R (R Z5058 u14 14) u78 78),Z1160,Z1160⟩,⟨(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),Z5788,(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2713 113),(R Z7238 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z3873,Z567,Z567⟩,⟨Z1276,(R (R Z5132 u14 14) u78 78),Z1276,Z1276⟩,⟨Z2022,(R Z6808 u92 92),Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R (R Z7452 u92 92) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z957,(R (R (R Z4733 u14 14) u72 72) u78 78),Z957,Z957⟩,⟨Z1415,Z5241,Z1415,Z1415⟩,⟨(R u107 Z2270 107),(R Z6937 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3102 u92 92),(R Z7601 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3176,(R Z7646 u92 92),(R u65 Z25 65)⟩,⟨Z991,(R (R (R Z4762 u14 14) u72 72) u78 78),Z991,Z991⟩,⟨Z1435,Z5301,Z1435,Z1435⟩,⟨(R u109 Z2323 109),Z6966,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3496,(R Z7778 u94 94),(R Z193 u72 72)⟩,⟨Z1101,(R (R Z4919 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1605,(R Z5513 u102 102),Z1605,Z1605⟩,⟨(R u113 Z2556 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3708,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1183,(R (R (R Z5080 u14 14) u78 78) u102 102),Z1183,Z1183⟩,⟨Z1833,(R (R Z6597 u94 94) u128 128),Z1833,Z1833⟩,⟨Z2778,Z7276,Z2778,Z2778⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4124 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1312,(R (R Z5158 u14 14) u78 78),Z1312,Z1312⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6850 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2985,Z7483,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3234,(R Z7672 u128 128),(R u1 Z43 1)⟩,⟨Z1007,(R Z4798 u72 72),Z1007,Z1007⟩,⟨(R Z1513 u94 94),Z5363,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u112 Z2472 112),(R Z6993 u92 92),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z268 u14 14),Z3543,(R (R Z7796 u94 94) u128 128),(R Z268 u14 14)⟩,⟨Z1122,Z4957,Z1122,Z1122⟩,⟨Z1621,(R Z5600 u102 102),Z1621,Z1621⟩,⟨Z2626,Z7153,Z2626,Z2626⟩⟩,⟨⟨(R Z484 u14 14),Z3793,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1199,(R (R Z5100 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1878,(R Z6738 u92 92),Z1878,Z1878⟩,⟨(R u120 Z2821 120),Z7416,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4162 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1341,(R (R Z5182 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2205,Z6872,Z2205,Z2205⟩,⟨(R u107 Z3028 107),(R Z7532 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R Z7702 u94 94),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z4830 u72 72) u102 102),Z1038,Z1038⟩,⟨(R Z1540 u14 14),Z5433,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u113 Z2507 113),Z7010,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z320,Z3596,(R Z7845 u128 128),Z320⟩,⟨Z1148,Z4999,Z1148,Z1148⟩,⟨Z1638,Z5758,Z1638,Z1638⟩,⟨Z2669,(R Z7206 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u43 Z531 43),Z3842,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1228,(R (R Z5118 u14 14) u78 78),Z1228,Z1228⟩,⟨Z1964,(R Z6784 u94 94),Z1964,Z1964⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7434 u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z923,(R Z4524 u102 102),Z923,Z923⟩,⟨Z1398,Z5219,Z1398,Z1398⟩,⟨(R u107 Z2238 107),(R Z6900 u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3070,Z7576,Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z162,Z3390,(R Z7746 u92 92),Z162⟩,⟨Z1076,(R Z4901 u72 72),Z1076,Z1076⟩,⟨Z1585,(R Z5473 u102 102),Z1585,Z1585⟩,⟨(R u49 Z2524 49),(R Z7044 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3653,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1164,(R (R Z5062 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5954,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2720 113),Z7246,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z3878,Z579,Z579⟩,⟨Z1283,(R (R Z5138 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2041,(R Z6819 u92 92),Z2041,Z2041⟩,⟨Z2958,(R Z7456 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z962,(R Z4742 u72 72),Z962,Z962⟩,⟨Z1419,Z5248,Z1419,Z1419⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6941,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R u45 Z3108 45),Z7607,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3139 109),(R Z7622 u128 128),(R u1 Z8 1)⟩,⟨Z979,(R (R (R Z4751 u14 14) u72 72) u78 78),Z979,Z979⟩,⟨Z1424,(R Z5269 u102 102),Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R Z6949 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3460,(R Z7755 u92 92),Z175⟩,⟨Z1089,(R (R Z4906 u14 14) u78 78),Z1089,Z1089⟩,⟨Z1590,(R Z5481 u102 102),Z1590,Z1590⟩,⟨(R u49 Z2529 49),Z7078,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z3674,Z360,Z360⟩,⟨Z1169,(R (R Z5067 u14 14) u78 78),Z1169,Z1169⟩,⟨(R Z1778 u102 102),(R Z6066 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2754,(R Z7255 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3883,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1299,(R (R Z5145 u14 14) u78 78),Z1299,Z1299⟩,⟨(R Z2048 u111 111),Z6824,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2968,Z7464,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3189,(R Z7653 u94 94),(R u65 Z30 65)⟩,⟨Z996,(R Z4774 u72 72),Z996,Z996⟩,⟨Z1467,Z5316,Z1467,Z1467⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6972 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,(R Z7783 u94 94),(R u65 Z221 65)⟩,⟨Z1106,Z4927,Z1106,Z1106⟩,⟨Z1610,Z5542,Z1610,Z1610⟩,⟨(R u49 Z2576 49),(R Z7138 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1188,(R (R Z5087 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1856,Z6718,Z1856,Z1856⟩,⟨Z2807,Z7399,Z2807,Z2807⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4144 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1317,(R (R (R Z5165 u14 14) u78 78) u102 102),Z1317,Z1317⟩,⟨Z2155,(R (R Z6855 u94 94) u128 128),Z2155,Z2155⟩,⟨Z2991,(R Z7492 u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3258 u111 111) u128 128),(R Z7681 u128 128),(R u65 Z64 65)⟩,⟨Z1018,(R Z4804 u72 72),Z1018,Z1018⟩,⟨Z1518,Z5384,Z1518,Z1518⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R Z6998 u92 92),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3551,(R Z7807 u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1131,Z4964,Z1131,Z1131⟩,⟨Z1627,Z5662,Z1627,Z1627⟩,⟨Z2652,Z7165,Z2652,Z2652⟩⟩,⟨⟨Z501,Z3800,Z501,Z501⟩,⟨Z1206,(R (R Z5105 u14 14) u78 78),Z1206,Z1206⟩,⟨Z1886,(R Z6747 u128 128),Z1886,Z1886⟩,⟨Z2839,(R Z7422 u128 128),Z2839,Z2839⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4182 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5195,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2217 43),(R Z6880 u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3041 107),(R (R Z7538 u94 94) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,Z7715,(R u65 Z118 65)⟩,⟨Z1044,(R Z4865 u72 72),Z1044,Z1044⟩,⟨Z1573,(R Z5446 u102 102),Z1573,Z1573⟩,⟨(R u113 Z2512 113),Z7022,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z341,Z3606,Z341,Z341⟩,⟨Z1153,Z5019,Z1153,Z1153⟩,⟨(R u16 Z1644 16),(R Z5767 u102 102),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2678,(R Z7228 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u107 Z548 107),Z3858,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u120 Z1240 120),(R (R Z5125 u14 14) u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1996,Z6794,Z1996,Z1996⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7444 u92 92) u94 94),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z930,Z4568,Z930,Z930⟩,⟨(R Z1407 u92 92),Z5226,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6908 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3075,(R Z7591 u92 92),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3147 109),(R Z7632 u128 128),(R u1 Z18 1)⟩,⟨Z983,(R (R (R Z4755 u14 14) u72 72) u78 78),Z983,Z983⟩,⟨Z1428,Z5275,Z1428,Z1428⟩,⟨(R u45 Z2310 45),Z6959,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z183,Z3465,(R Z7764 u92 92),Z183⟩,⟨Z1094,(R (R Z4910 u14 14) u78 78),Z1094,Z1094⟩,⟨Z1594,Z5491,Z1594,Z1594⟩,⟨(R u113 Z2549 113),Z7102,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3682,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1176,(R (R Z5073 u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z1782 u102 102),(R Z6166 u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2760 u56 56),(R Z7260 u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z618,(R (R (R Z3979 u14 14) u72 72) u78 78),Z618,Z618⟩,⟨Z1305,(R (R (R Z5149 u14 14) u78 78) u102 102),Z1305,Z1305⟩,⟨Z2056,Z6833,Z2056,Z2056⟩,⟨Z2973,(R Z7473 u128 128),Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3207 u94 94) u128 128),(R Z7657 u94 94),Z35⟩,⟨Z1000,(R Z4787 u72 72),Z1000,Z1000⟩,⟨Z1489,Z5331,Z1489,Z1489⟩,⟨(R u45 Z2337 45),Z6976,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3519,(R Z7788 u94 94),(R u65 Z231 65)⟩,⟨Z1110,Z4942,Z1110,Z1110⟩,⟨Z1614,Z5550,Z1614,Z1614⟩,⟨(R u113 Z2603 113),(R Z7142 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3735,Z455,Z455⟩,⟨Z1192,(R (R Z5091 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1863,(R Z6722 u94 94),Z1863,Z1863⟩,⟨(R Z2812 u56 56),Z7406,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4150 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1321,(R (R (R Z5171 u14 14) u78 78) u102 102),Z1321,Z1321⟩,⟨Z2178,(R Z6862 u128 128),Z2178,Z2178⟩,⟨Z2996,Z7507,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3263 u111 111),(R (R Z7688 u92 92) u94 94),(R u65 Z68 65)⟩,⟨Z1025,(R Z4811 u72 72),Z1025,Z1025⟩,⟨Z1524,Z5418,Z1524,Z1524⟩,⟨(R u49 Z2494 49),(R Z7002 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3559,Z7827,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1140,Z4981,Z1140,Z1140⟩,⟨(R u16 Z1631 16),Z5669,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u120 Z2660 120),(R Z7193 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3814,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1215,(R (R Z5109 u14 14) u78 78),Z1215,Z1215⟩,⟨(R u109 Z1930 109),Z6760,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2872 120),Z7427,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z905,Z4328,Z905,Z905⟩,⟨Z1360,Z5208,Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6888,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,(R Z7568 u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R (R Z7735 u92 92) u94 94),(R u65 Z128 65)⟩,⟨Z1064,(R Z4870 u72 72),Z1064,Z1064⟩,⟨Z1577,Z5452,Z1577,Z1577⟩,⟨(R u113 Z2516 113),Z7027,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3614,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1157,Z5027,Z1157,Z1157⟩,⟨(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),Z5777,(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2694 49),Z7234,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3862,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1254,(R (R Z5129 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2018,Z6802,Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R Z7449 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,(R Z4640 u102 102),Z934,Z934⟩,⟨(R Z1411 u92 92),Z5238,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2251 43),Z6934,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3099 u128 128),(R Z7598 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3169,Z7638,(R u65 Z22 65)⟩,⟨Z988,(R (R (R Z4759 u14 14) u72 72) u78 78),Z988,Z988⟩,⟨Z1432,Z5296,Z1432,Z1432⟩,⟨(R u109 Z2315 109),Z6963,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3491,(R (R Z7775 u94 94) u128 128),(R Z190 u72 72)⟩,⟨Z1098,(R (R Z4914 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1602,Z5509,Z1602,Z1602⟩,⟨(R u113 Z2553 113),(R Z7117 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3690,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1180,(R (R Z5077 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u107 Z1818 107),(R Z6585 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2771 120),(R (R Z7264 u94 94) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4050 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1309,(R (R Z5155 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u120 Z2081 120),(R Z6843 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2979,Z7480,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3211,(R Z7666 u128 128),(R u1 Z40 1)⟩,⟨Z1004,(R Z4792 u72 72),Z1004,Z1004⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6981 u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3525,(R Z7792 u94 94),(R u65 Z239 65)⟩,⟨Z1114,Z4954,Z1114,Z1114⟩,⟨Z1618,Z5571,Z1618,Z1618⟩,⟨(R u113 Z2614 113),Z7150,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z3765,Z475,Z475⟩,⟨Z1196,(R (R Z5095 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1873,Z6727,Z1873,Z1873⟩,⟨(R u120 Z2818 120),Z7412,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4156 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1325,(R (R Z5177 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2202,Z6869,Z2202,Z2202⟩,⟨(R u43 Z3005 43),(R Z7525 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z87,Z3277,(R Z7697 u94 94),Z87⟩,⟨Z1034,(R Z4819 u72 72),Z1034,Z1034⟩,⟨Z1532,Z5424,Z1532,Z1532⟩,⟨(R u49 Z2502 49),(R Z7006 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z308,Z3582,(R Z7839 u128 128),Z308⟩,⟨(R Z1145 u94 94),Z4989,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u16 Z1635 16),Z5716,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u120 Z2665 120),Z7197,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨(R Z1224 u56 56),(R (R Z5115 u14 14) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,Z6781,Z1956,Z1956⟩,⟨(R u120 Z2879 120),Z7431,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z920,Z4472,Z920,Z920⟩,⟨Z1371,(R Z5214 u102 102),Z1371,Z1371⟩,⟨(R u107 Z2230 107),Z6895,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3063,Z7573,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z159,Z3378,(R (R Z7739 u92 92) u94 94),Z159⟩,⟨Z1070,(R Z4886 u72 72),Z1070,Z1070⟩,⟨Z1581,Z5461,Z1581,Z1581⟩,⟨(R u113 Z2521 113),Z7032,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3635,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1161,(R (R Z5059 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5793 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2714 113),(R Z7239 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z568,Z3874,Z568,Z568⟩,⟨Z1278,(R (R Z5135 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2029,(R Z6809 u94 94),Z2029,Z2029⟩,⟨Z2942,(R Z7453 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z958,(R Z4735 u72 72),Z958,Z958⟩,⟨Z1416,Z5244,Z1416,Z1416⟩,⟨(R u107 Z2271 107),Z6938,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7602 u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3179,(R Z7647 u92 92),(R u65 Z26 65)⟩,⟨Z992,(R (R (R Z4765 u14 14) u72 72) u78 78),Z992,Z992⟩,⟨Z1436,Z5310,Z1436,Z1436⟩,⟨(R u109 Z2324 109),Z6967,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z194,Z3498,(R Z7779 u94 94),Z194⟩,⟨Z1102,(R (R Z4920 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R Z7130 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z372,Z3710,Z372,Z372⟩,⟨Z1184,(R (R Z5081 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1837,Z6713,Z1837,Z1837⟩,⟨(R Z2785 u102 102),(R Z7277 u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z724,(R (R Z4126 u14 14) u78 78),Z724,Z724⟩,⟨Z1313,(R (R Z5159 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2987,Z7484,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3235,Z7673,(R u1 Z44 1)⟩,⟨Z1008,(R Z4799 u72 72),Z1008,Z1008⟩,⟨(R Z1514 u94 94),Z5373,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z6994 u92 92),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z3545,Z7797,(R Z269 u14 14)⟩,⟨Z1124,(R Z4958 u102 102),Z1124,Z1124⟩,⟨Z1622,Z5611,Z1622,Z1622⟩,⟨Z2628,Z7154,Z2628,Z2628⟩⟩,⟨⟨(R Z485 u14 14),Z3794,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1200,(R (R Z5101 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1879,(R Z6739 u94 94),Z1879,Z1879⟩,⟨(R u120 Z2822 120),Z7417,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4164 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1342,(R (R Z5190 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2206,(R Z6873 u128 128),Z2206,Z2206⟩,⟨(R u107 Z3031 107),(R Z7534 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,(R Z7703 u94 94),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),(R Z4835 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1541,(R Z5435 u102 102),Z1541,Z1541⟩,⟨(R u113 Z2508 113),Z7012,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z323,Z3598,(R Z7851 u128 128),Z323⟩,⟨Z1149,Z5009,Z1149,Z1149⟩,⟨(R u16 Z1639 16),Z5759,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u120 Z2671 120),(R Z7217 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z533,Z3843,Z533,Z533⟩,⟨(R u120 Z1231 120),(R (R (R Z5119 u14 14) u78 78) u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1965,Z6787,Z1965,Z1965⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7435 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z924,Z4532,Z924,Z924⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨(R u107 Z2239 107),Z6902,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3071,(R Z7577 u128 128),Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z164,Z3412,(R (R Z7747 u92 92) u128 128),Z164⟩,⟨Z1077,(R Z4902 u72 72),Z1077,Z1077⟩,⟨Z1586,Z5474,Z1586,Z1586⟩,⟨(R u49 Z2525 49),Z7050,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,Z3654,Z356,Z356⟩,⟨Z1165,(R (R Z5063 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1731,Z5982,Z1731,Z1731⟩,⟨(R u113 Z2725 113),(R Z7247 u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3879,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1284,(R (R Z5139 u14 14) u78 78),Z1284,Z1284⟩,⟨(R Z2043 u111 111),(R Z6820 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2959,(R Z7457 u94 94),Z2959,Z2959⟩⟩,⟨⟨Z967,(R (R Z4743 u72 72) u102 102),Z967,Z967⟩,⟨Z1420,Z5257,Z1420,Z1420⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6942,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R u45 Z3115 45),Z7608,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34345 ok34345)
