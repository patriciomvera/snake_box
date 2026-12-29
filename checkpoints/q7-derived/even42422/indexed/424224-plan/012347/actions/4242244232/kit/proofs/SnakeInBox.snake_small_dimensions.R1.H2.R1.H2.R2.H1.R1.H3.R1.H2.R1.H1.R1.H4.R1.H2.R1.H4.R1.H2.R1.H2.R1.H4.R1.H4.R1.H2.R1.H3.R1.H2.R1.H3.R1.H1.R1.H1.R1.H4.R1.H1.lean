import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31040 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 65920703) (lf 7330466860392490) (lf 9733)) (node (lf 23128786052) (lf 51167296) (lf 23128786052) (lf 23128786052)) (node (lf 8740173357) (lf 14591636570156) (lf 8740173357) (lf 8740173357)) (node (lf 128667) (lf 14315161690120) (lf 128667) (lf 128667))) (node (node (lf 13764334260870) (lf 219439) (lf 8389848737566780) (lf 13764334260870)) (node (lf 62218925) (lf 19344156688) (lf 62218925) (lf 62218925)) (node (lf 60661447) (lf 24989692980) (lf 60661447) (lf 60661447)) (node (lf 64872167) (lf 16376747580430) (lf 64872167) (lf 64872167))) (node (node (lf 54862479) (lf 215393) (lf 54862479) (lf 54862479)) (node (lf 8737020433) (lf 8738251655375896) (lf 8737020433) (lf 8737020433)) (node (lf 6020685853485732934) (lf 14181201910842) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12885191691914286) (lf 16240118650918) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 24872563337) (lf 26213939230) (lf 24872563337) (lf 24872563337)) (node (lf 24878337687) (lf 23110637608) (lf 24878337687) (lf 24878337687)) (node (lf 6128983214411523140) (lf 27681407054) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271059509) (lf 15965778661418) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 6836920372497540) (lf 29672001) (lf 6697698719199280) (lf 6836920372497540)) (node (lf 15828877395078) (lf 27423195212) (lf 15828877395078) (lf 15828877395078)) (node (lf 8740695583) (lf 17065547186220) (lf 8740695583) (lf 8740695583)) (node (lf 54885) (lf 6626087655197704) (lf 54885) (lf 54885))) (node (node (lf 74373) (lf 213303) (lf 74373) (lf 74373)) (node (lf 6319525391) (lf 16512031162384) (lf 6319525391) (lf 6319525391)) (node (lf 31327621831) (lf 14596199980084) (lf 31327621831) (lf 31327621831)) (node (lf 32407670473) (lf 6697281838933006) (lf 32407670473) (lf 32407670473))) (node (node (lf 13380115) (lf 203117) (lf 13380115) (lf 13380115)) (node (lf 23802239120) (lf 16513104920600) (lf 23802239120) (lf 23802239120)) (node (lf 16383207117966) (lf 14595931543616) (lf 16383207117966) (lf 16383207117966)) (node (lf 62758575) (lf 13492681738288) (lf 62758575) (lf 62758575))) (node (node (lf 95899) (lf 13424771230766) (lf 95899) (lf 95899)) (node (lf 7664849433) (lf 24444431400) (lf 7664849433) (lf 7664849433)) (node (lf 42519) (lf 14524542906382) (lf 42519) (lf 42519)) (node (lf 31780407) (lf 12944000710712) (lf 31780407) (lf 31780407)))) (node (node (node (lf 10228231) (lf 211217) (lf 8319478382252080) (lf 10228231)) (node (lf 7930664459) (lf 33337176160) (lf 7930664459) (lf 7930664459)) (node (lf 17071665) (lf 13767268139054) (lf 17071665) (lf 17071665)) (node (lf 120483) (lf 7330599735944200) (lf 120483) (lf 120483))) (node (node (lf 4866635141830415366) (lf 202053) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32124526247) (lf 14587888969744) (lf 32124526247) (lf 32124526247)) (node (lf 8177644761352328) (lf 14180660314166) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 16239310198804) (lf 65919723) (lf 65919723))) (node (node (lf 55913093) (lf 201607) (lf 55913093) (lf 55913093)) (node (lf 32662972051) (lf 11978427882526) (lf 32662972051) (lf 32662972051)) (node (lf 10891858449) (lf 32555072) (lf 10891858449) (lf 10891858449)) (node (lf 29676113) (lf 14318389207096) (lf 29676113) (lf 29676113))) (node (node (lf 113301) (lf 27700010036) (lf 113301) (lf 113301)) (node (lf 33334586520) (lf 26868748328) (lf 33334586520) (lf 33334586520)) (node (lf 111193) (lf 28369307708) (lf 111193) (lf 111193)) (node (lf 16271069753) (lf 15970878935120) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 9804456457) (lf 218399) (lf 8386824543696952) (lf 9804456457)) (node (lf 14642600491) (lf 11976528384016) (lf 14642600491) (lf 14642600491)) (node (lf 28642218693) (lf 14179598638126) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 8177086256685064) (lf 64346853) (lf 64346853))) (node (node (lf 7259957204161670) (lf 221519) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960926002318) (lf 11840167893016) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 5984586550283113540) (lf 14592989243446) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561189211801688108) (lf 24739135544) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 78361) (lf 21917368344) (lf 78361) (lf 78361)) (node (lf 10844766130432562) (lf 21231599646) (lf 10844766130432562) (lf 10844766130432562)) (node (lf 32401365649) (lf 16519550525512) (lf 32401365649) (lf 32401365649)) (node (lf 16593399685296) (lf 16386952846444) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 13078217176214) (lf 13770116599866) (lf 13078217176214) (lf 13078217176214)) (node (lf 25416263339) (lf 11980299590700) (lf 25416263339) (lf 25416263339)) (node (lf 63069) (lf 14524551819312) (lf 63069) (lf 63069)) (node (lf 128635) (lf 6627328632320038) (lf 128635) (lf 128635))))) (node (node (node (node (lf 75397) (lf 65658046) (lf 6909079025907754) (lf 75397)) (node (lf 15691169481860) (lf 33337176128) (lf 15691169481860) (lf 15691169481860)) (node (lf 16793237037) (lf 23117987884) (lf 16793237037) (lf 16793237037)) (node (lf 32817757) (lf 12116675289096) (lf 32817757) (lf 32817757))) (node (node (lf 73355) (lf 208177) (lf 8176268870715454) (lf 73355)) (node (lf 8316454742348964) (lf 19359885328) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 102985) (lf 27669332020) (lf 102985) (lf 102985)) (node (lf 60657319) (lf 12941310588942) (lf 60657319) (lf 60657319))) (node (node (lf 23798817423) (lf 221537) (lf 23798817423) (lf 23798817423)) (node (lf 15183667753) (lf 13764315349016) (lf 15183667753) (lf 15183667753)) (node (lf 6020685853350202382) (lf 16517668323386) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63299307) (lf 12254925841450) (lf 63299307) (lf 63299307))) (node (node (lf 6484940155332744) (lf 26886311976) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 25683644055) (lf 14042147085352) (lf 25683644055) (lf 25683644055)) (node (lf 32941386437) (lf 16521157984340) (lf 32941386437) (lf 32941386437)) (node (lf 6705586425683814452) (lf 12942926968880) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 70277) (lf 201987) (lf 6697973597108272) (lf 70277)) (node (lf 6587436553) (lf 27700019278) (lf 6587436553) (lf 6587436553)) (node (lf 8471207455) (lf 12805191788590) (lf 8471207455) (lf 8471207455)) (node (lf 6381115388755739682) (lf 6204150064894984) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 88709) (lf 212283) (lf 88709) (lf 88709)) (node (lf 14910510607) (lf 7261743893483536) (lf 14910510607) (lf 14910510607)) (node (lf 31327621829) (lf 17070915889204) (lf 31327621829) (lf 31327621829)) (node (lf 33481411273) (lf 8175712672446478) (lf 33481411273) (lf 33481411273))) (node (node (lf 47001235) (lf 201071) (lf 47001235) (lf 47001235)) (node (lf 32258743440) (lf 21223198750) (lf 32258743440) (lf 32258743440)) (node (lf 10892384841) (lf 27412961344) (lf 10892384841) (lf 10892384841)) (node (lf 29679213) (lf 16378899782704) (lf 29679213) (lf 29679213))) (node (node (lf 49100435) (lf 14042169907246) (lf 49100435) (lf 49100435)) (node (lf 8739121689) (lf 24981304360) (lf 8739121689) (lf 8739121689)) (node (lf 6165082517612825622) (lf 55396512) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 127735) (lf 16792291436600) (lf 127735) (lf 127735)))) (node (node (node (lf 39654023) (lf 210195) (lf 8601228238968880) (lf 39654023)) (node (lf 5372024291182269986) (lf 32263436400) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17068593) (lf 23379083310) (lf 17068593) (lf 17068593)) (node (lf 8530729332999330) (lf 8175436989231112) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529857679) (lf 206151) (lf 23529857679) (lf 23529857679)) (node (lf 25681548967) (lf 8742236311314448) (lf 25681548967) (lf 25681548967)) (node (lf 20748875) (lf 17066889347126) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 12666434252820) (lf 62772939) (lf 62772939))) (node (node (lf 14430743) (lf 221565) (lf 14430743) (lf 14430743)) (node (lf 16655124874386) (lf 21231593502) (lf 16655124874386) (lf 16655124874386)) (node (lf 15192072777) (lf 7262026287585352) (lf 15192072777) (lf 15192072777)) (node (lf 32409246417) (lf 13494292351036) (lf 32409246417) (lf 32409246417))) (node (node (lf 81439) (lf 33337176116) (lf 81439) (lf 81439)) (node (lf 8471737907) (lf 27412961320) (lf 8471737907) (lf 8471737907)) (node (lf 25473609) (lf 14523475451942) (lf 25473609) (lf 25473609)) (node (lf 33485089465) (lf 6204154091426854) (lf 33485089465) (lf 33485089465)))) (node (node (node (lf 4758336132710927364) (lf 202023) (lf 8317830188539960) (lf 4758336132710927364)) (node (lf 46488235) (lf 16512031150096) (lf 46488235) (lf 46488235)) (node (lf 28642216581) (lf 16516057710638) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 11015017736206) (lf 64342693) (lf 64342693))) (node (node (lf 74257) (lf 217429) (lf 74257) (lf 74257)) (node (lf 8737021485) (lf 7048852026711064) (lf 8737021485) (lf 8737021485)) (node (lf 53843653) (lf 16517134606390) (lf 53843653) (lf 53843653)) (node (lf 32408718029) (lf 27960361040) (lf 32408718029) (lf 32408718029))) (node (node (lf 9857679021583380) (lf 26212352024) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8470160935) (lf 13765134290974) (lf 8470160935) (lf 8470160935)) (node (lf 16520780028048) (lf 8739907902151756) (lf 16520780028048) (lf 16520780028048)) (node (lf 30729779) (lf 12666706882598) (lf 30729779) (lf 30729779))) (node (node (lf 42286745) (lf 16518895689786) (lf 42286745) (lf 42286745)) (node (lf 33738290859) (lf 23110641708) (lf 33738290859) (lf 33738290859)) (node (lf 63051) (lf 16795920558136) (lf 63051) (lf 63051)) (node (lf 128699) (lf 8597653483974694) (lf 128699) (lf 128699))))) (node (node (node (node (lf 75399) (lf 32830049) (lf 8597928898754602) (lf 75399)) (node (lf 5299825684777029154) (lf 14045667956808) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16793233965) (lf 14041883908140) (lf 16793233965) (lf 16793233965)) (node (lf 58043085) (lf 14315698561032) (lf 58043085) (lf 58043085))) (node (node (lf 40705675) (lf 205107) (lf 8319482677219408) (lf 40705675)) (node (lf 6589011471) (lf 12801166832656) (lf 6589011471) (lf 6589011471)) (node (lf 14114132489) (lf 33317486644) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 6485350971100174) (lf 16267907625) (lf 16267907625))) (node (node (lf 54862473) (lf 209251) (lf 54862473) (lf 54862473)) (node (lf 5480321169996402704) (lf 17062862815256) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 28105870991) (lf 17067427295290) (lf 28105870991) (lf 28105870991)) (node (lf 32409243311) (lf 14316510158890) (lf 32409243311) (lf 32409243311))) (node (node (lf 7612490269928584) (lf 51181608) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8668436843023510) (lf 17065815596072) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530516) (lf 17070916956244) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17075377129684) (lf 16241461876784) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 76421) (lf 208131) (lf 8316454725253168) (lf 76421)) (node (lf 14103629321) (lf 16521179750484) (lf 14103629321) (lf 14103629321)) (node (lf 50165423) (lf 23386417198) (lf 50165423) (lf 50165423)) (node (lf 117443) (lf 6486037360566280) (lf 117443) (lf 117443))) (node (node (lf 73231) (lf 211265) (lf 73231) (lf 73231)) (node (lf 5444222897855681574) (lf 7262018771392528) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 31325522569) (lf 32555060) (lf 31325522569) (lf 31325522569)) (node (lf 17073763371208) (lf 22053726228) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 11422413333) (lf 218023) (lf 11422413333) (lf 11422413333)) (node (lf 15450533427) (lf 11840973199390) (lf 15450533427) (lf 15450533427)) (node (lf 13040393801) (lf 17070110579776) (lf 13040393801) (lf 13040393801)) (node (lf 15195755057) (lf 13080633310258) (lf 15195755057) (lf 15195755057))) (node (node (lf 49624725) (lf 16518892544046) (lf 49624725) (lf 49624725)) (node (lf 16255314457) (lf 27400372264) (lf 16255314457) (lf 16255314457)) (node (lf 111255) (lf 28369829950) (lf 111255) (lf 111255)) (node (lf 64874167) (lf 15968194580540) (lf 64874167) (lf 64874167)))) (node (node (node (lf 43851399) (lf 208149) (lf 6697973865543730) (lf 43851399)) (node (lf 25144678027) (lf 10464704606224) (lf 25144678027) (lf 25144678027)) (node (lf 38467) (lf 7191379175313454) (lf 38467) (lf 38467)) (node (lf 27576901) (lf 8175711867140104) (lf 27576901) (lf 27576901))) (node (node (lf 27824823947) (lf 211277) (lf 27824823947) (lf 27824823947)) (node (lf 32128196267) (lf 11977602125848) (lf 32128196267) (lf 32128196267)) (node (lf 61709003) (lf 13768355516470) (lf 61709003) (lf 61709003)) (node (lf 8812479994762410) (lf 16789602887700) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 40185479) (lf 21915271184) (lf 40185479) (lf 40185479)) (node (lf 15718443571) (lf 12528167971870) (lf 15718443571) (lf 15718443571)) (node (lf 6056784125626454032) (lf 14045649344584) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 32409232049) (lf 16380510395452) (lf 32409232049) (lf 32409232049))) (node (node (lf 10069198377858062) (lf 26220199990) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 5658706694147429402) (lf 28486707240) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 31765017) (lf 14523476500522) (lf 31765017) (lf 31765017)) (node (lf 33484550841) (lf 6486041387098150) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 27017941639) (lf 199979) (lf 7331843665856572) (lf 27017941639)) (node (lf 49633963) (lf 8456088408053776) (lf 49633963) (lf 49633963)) (node (lf 8036632797480068) (lf 16516060864558) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31248999) (lf 11703823127566) (lf 31248999) (lf 31248999))) (node (node (lf 10884489737) (lf 213335) (lf 10884489737) (lf 10884489737)) (node (lf 6589010449) (lf 20417898520) (lf 6589010449) (lf 6589010449)) (node (lf 58041037) (lf 14181197185082) (lf 58041037) (lf 58041037)) (node (lf 16524545476812) (lf 32792199284) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 24870465173) (lf 13425303909406) (lf 24870465173) (lf 24870465173)) (node (lf 5588619561984091158) (lf 8740314044999710) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 58963) (lf 16520084242508) (lf 58963) (lf 58963)) (node (lf 64349875) (lf 15965241790502) (lf 64349875) (lf 64349875))) (node (node (lf 21650550928) (lf 26894700608) (lf 21650550928) (lf 21650550928)) (node (lf 6697975103968410) (lf 12530055408684) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113363) (lf 6624438387743752) (lf 113363) (lf 113363)) (node (lf 32831037) (lf 8175715893671974) (lf 32831037) (lf 32831037))))) (node (node (node (node (lf 83595) (lf 32817729) (lf 6486180168229936) (lf 83595)) (node (lf 24607805063) (lf 16519569137736) (lf 24607805063) (lf 24607805063)) (node (lf 8740697655) (lf 14591639726124) (lf 8740697655) (lf 8740697655)) (node (lf 48719) (lf 16789599741960) (lf 48719) (lf 48719))) (node (node (lf 53302923) (lf 212277) (lf 8390129521055848) (lf 53302923)) (node (lf 14911036967) (lf 14038120562704) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877871624) (lf 14595931543604) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489412817325690920) (lf 6626775655276558) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 23798817417) (lf 207209) (lf 23798817417) (lf 23798817417)) (node (lf 23802501777) (lf 14039206893592) (lf 23802501777) (lf 23802501777)) (node (lf 32132404879) (lf 16519547359296) (lf 32132404879) (lf 32132404879)) (node (lf 62772943) (lf 12255731147824) (lf 62772943) (lf 62772943))) (node (node (lf 15480339) (lf 26217594924) (lf 15480339) (lf 15480339)) (node (lf 7664855577) (lf 27669325864) (lf 7664855577) (lf 7664855577)) (node (lf 45639) (lf 17074675052656) (lf 45639) (lf 45639)) (node (lf 32946899156) (lf 13080634358834) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 51718789) (lf 206089) (lf 7331842055243824) (lf 51718789)) (node (lf 14107824649) (lf 32255041632) (lf 14107824649) (lf 14107824649)) (node (lf 50163359) (lf 12530331184174) (lf 50163359) (lf 50163359)) (node (lf 118467) (lf 8174887233413128) (lf 118467) (lf 118467))) (node (node (lf 10615529999) (lf 220481) (lf 10615529999) (lf 10615529999)) (node (lf 23802500751) (lf 8458424870280208) (lf 23802500751) (lf 23802500751)) (node (lf 31329718921) (lf 12806275494966) (lf 31329718921) (lf 31329718921)) (node (lf 28628523) (lf 12253580518420) (lf 28628523) (lf 28628523))) (node (node (lf 55913107) (lf 209269) (lf 55913107) (lf 55913107)) (node (lf 5516420955041973266) (lf 6556271619103774) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040393745) (lf 17070915889216) (lf 13040393745) (lf 13040393745)) (node (lf 15195230801) (lf 16379168218162) (lf 15195230801) (lf 15195230801))) (node (node (lf 96929) (lf 42762292) (lf 96929) (lf 96929)) (node (lf 16255308313) (lf 33317486632) (lf 16255308313) (lf 16255308313)) (node (lf 126663) (lf 28366161968) (lf 126663) (lf 126663)) (node (lf 127609) (lf 14319195562046) (lf 127609) (lf 127609)))) (node (node (node (lf 70153) (lf 210207) (lf 8598067411450930) (lf 70153)) (node (lf 8245948021818506) (lf 10877021469712) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 100933) (lf 8458291457857582) (lf 100933) (lf 100933)) (node (lf 62247653) (lf 6909211901459464) (lf 62247653) (lf 62247653))) (node (node (lf 27829018247) (lf 213327) (lf 27829018247) (lf 27829018247)) (node (lf 32123997839) (lf 20426280984) (lf 32123997839) (lf 32123997839)) (node (lf 105037) (lf 14180665039926) (lf 105037) (lf 105037)) (node (lf 15195216429) (lf 22323216422) (lf 15195216429) (lf 15195216429))) (node (node (lf 41758343) (lf 26210254864) (lf 41758343) (lf 41758343)) (node (lf 8202250773) (lf 12803054269470) (lf 8202250773) (lf 8202250773)) (node (lf 32401366729) (lf 14595405162568) (lf 32401366729) (lf 32401366729)) (node (lf 32407659185) (lf 16244145182788) (lf 32407659185) (lf 32407659185))) (node (node (lf 25677872783) (lf 24470419510) (lf 25677872783) (lf 25677872783)) (node (lf 5660817893911712794) (lf 17074673999912) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65385161) (lf 14526160865322) (lf 65385161) (lf 65385161)) (node (lf 17144231342264) (lf 8315628749348902) (lf 17144231342264) (lf 17144231342264)))) (node (node (node (lf 10464723799172) (lf 208171) (lf 8317830725410876) (lf 10464723799172)) (node (lf 46488229) (lf 11976541494288) (lf 46488229) (lf 46488229)) (node (lf 5876288089845695494) (lf 24452820020) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62771943) (lf 12940773718030) (lf 62771943) (lf 62771943))) (node (node (lf 9575653213215752) (lf 212315) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 15179472401) (lf 17062862809112) (lf 15179472401) (lf 15179472401)) (node (lf 8318658068976836) (lf 17067426218042) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16317982808236) (lf 12666705834022) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 21649238665) (lf 14044987168798) (lf 21649238665) (lf 21649238665)) (node (lf 24878343831) (lf 21238956062) (lf 24878343831) (lf 24878343831)) (node (lf 124627) (lf 17069843214412) (lf 124627) (lf 124627)) (node (lf 8813030826419378) (lf 12667243753514) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 84643) (lf 27700010048) (lf 84643) (lf 84643)) (node (lf 8809037429298330) (lf 12804940657708) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128723) (lf 12116138418184) (lf 128723) (lf 128723)) (node (lf 32815677) (lf 8601226896791590) (lf 32815677) (lf 32815677)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 64872127) (lf 8597104265027626) (lf 4650039322884967428)) (node (lf 30646815394) (lf 32255041600) (lf 30646815394) (lf 30646815394)) (node (lf 16794286651) (lf 23110647852) (lf 16794286651) (lf 16794286651)) (node (lf 17209452237978) (lf 15964429144072) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 13764334260868) (lf 198961) (lf 8390123615475772) (lf 13764334260868)) (node (lf 49633957) (lf 13763241601040) (lf 49633957) (lf 49633957)) (node (lf 54365831) (lf 24997033012) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 11429482089486) (lf 62770887) (lf 62770887))) (node (node (lf 21647138441) (lf 217441) (lf 21647138441) (lf 21647138441)) (node (lf 15183667757) (lf 12527378394136) (lf 15183667757) (lf 15183667757)) (node (lf 6020121941324106766) (lf 14181209250874) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597218146260130862) (lf 16377557605414) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 29167530633) (lf 42756136) (lf 29167530633) (lf 29167530633)) (node (lf 33200369319) (lf 23117977640) (lf 33200369319) (lf 33200369319)) (node (lf 6128138514200037396) (lf 8742244632813646) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16807938613) (lf 16240656570410) (lf 16807938613) (lf 16807938613)))) (node (node (node (lf 5509637) (lf 197891) (lf 7331017421516848) (lf 5509637)) (node (lf 15829951136902) (lf 27431583820) (lf 15829951136902) (lf 15829951136902)) (node (lf 8740691487) (lf 23118004268) (lf 8740691487) (lf 8740691487)) (node (lf 54887) (lf 6696456399899656) (lf 54887) (lf 54887))) (node (node (lf 88721) (lf 214327) (lf 88721) (lf 88721)) (node (lf 14910510631) (lf 17061789073424) (lf 14910510631) (lf 14910510631)) (node (lf 28104298121) (lf 27674057780) (lf 28104298121) (lf 28104298121)) (node (lf 33481412297) (lf 7331012858114062) (lf 33481412297) (lf 33481412297))) (node (node (lf 4938833749578622995) (lf 207213) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32258743468) (lf 20433649688) (lf 32258743468) (lf 32258743468)) (node (lf 16383207115918) (lf 27405621312) (lf 16383207115918) (lf 16383207115918)) (node (lf 8460704723606702) (lf 14317315465264) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 41760403) (lf 23396646958) (lf 41760403) (lf 41760403)) (node (lf 16255315497) (lf 24452820008) (lf 16255315497) (lf 16255315497)) (node (lf 60999) (lf 28363008020) (lf 60999) (lf 60999)) (node (lf 31254071) (lf 14318390255672) (lf 31254071) (lf 31254071)))) (node (node (node (lf 10231303) (lf 215313) (lf 8389847126954032) (lf 10231303)) (node (lf 14376786475) (lf 42793056) (lf 14376786475) (lf 14376786475)) (node (lf 8740172337) (lf 14042147094574) (lf 8740172337) (lf 8740172337)) (node (lf 124611) (lf 8597237140579336) (lf 124611) (lf 124611))) (node (node (lf 21378702987) (lf 204101) (lf 21378702987) (lf 21378702987)) (node (lf 25682075279) (lf 16512031178768) (lf 25682075279) (lf 25682075279)) (node (lf 8177645701663880) (lf 14592978747446) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 16789066016788) (lf 62248651) (lf 62248651))) (node (node (lf 14588969297028) (lf 212349) (lf 14588969297028) (lf 14588969297028)) (node (lf 12806297306258) (lf 12803044304926) (lf 12806297306258) (lf 12806297306258)) (node (lf 15192072781) (lf 17074673999936) (lf 15192072781) (lf 15192072781)) (node (lf 29676081) (lf 15967656661048) (lf 29676081) (lf 29676081))) (node (node (lf 58030741) (lf 42778676) (lf 58030741) (lf 58030741)) (node (lf 33334586520) (lf 26876088360) (lf 33334586520) (lf 33334586520)) (node (lf 25473621) (lf 25275973180) (lf 25473621) (lf 25473621)) (node (lf 31773273) (lf 16795512662096) (lf 31773273) (lf 31773273)))) (node (node (node (lf 9808650761) (lf 220447) (lf 8597930777802808) (lf 9808650761)) (node (lf 14645746219) (lf 19344150544) (lf 14645746219) (lf 14645746219)) (node (lf 30789702341) (lf 14591908161582) (lf 30789702341) (lf 30789702341)) (node (lf 62245573) (lf 8317823746088968) (lf 62245573) (lf 62245573))) (node (node (lf 7259959083474570) (lf 203089) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8386960790473870) (lf 7048714587756568) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 11687544482993220) (lf 16517131452470) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32408721101) (lf 25276006460) (lf 32408721101) (lf 32408721101))) (node (node (lf 7656974857) (lf 26212335640) (lf 7656974857) (lf 7656974857)) (node (lf 5552520258781471764) (lf 16513910210590) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401363601) (lf 17069306343496) (lf 32401363601) (lf 32401363601)) (node (lf 16593398636720) (lf 16799269709932) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 13078217176206) (lf 14044994508858) (lf 13078217176206) (lf 13078217176206)) (node (lf 25416263323) (lf 11980306930732) (lf 25416263323) (lf 25416263323)) (node (lf 47643) (lf 14525088692272) (lf 47643) (lf 47643)) (node (lf 32831035) (lf 6697697377021990) (lf 32831035) (lf 32831035))))) (node (node (node (node (lf 83589) (lf 64609470) (lf 7331291494119466) (lf 83589)) (node (lf 85543) (lf 42793024) (lf 85543) (lf 85543)) (node (lf 8740170285) (lf 7191378906877996) (lf 8740170285) (lf 8740170285)) (node (lf 24422989) (lf 12666431107080) (lf 24422989) (lf 24422989))) (node (node (lf 79499) (lf 197939) (lf 8177093504442430) (lf 79499)) (node (lf 89647) (lf 12526288923664) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 28476211252) (lf 14114132549) (lf 14114132549)) (node (lf 8671741968485542) (lf 13491066406926) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28093784719) (lf 197987) (lf 28093784719) (lf 28093784719)) (node (lf 15179469329) (lf 14039194304536) (lf 15179469329) (lf 15179469329)) (node (lf 32132931275) (lf 17067426234426) (lf 32132931275) (lf 32132931275)) (node (lf 32409245359) (lf 12942120613930) (lf 32409245359) (lf 32409245359))) (node (node (lf 7610840062175368) (lf 42778664) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8668436978558102) (lf 14179586563112) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 32939281045) (lf 17070915895380) (lf 32939281045) (lf 32939281045)) (node (lf 6705727163172169780) (lf 13080365923376) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 39129733) (lf 203659) (lf 6909079831214128) (lf 39129733)) (node (lf 14105727527) (lf 27691645006) (lf 14105727527) (lf 14105727527)) (node (lf 8470158879) (lf 23370688558) (lf 8470158879) (lf 8470158879)) (node (lf 118501) (lf 6626362533106696) (lf 118501) (lf 118501))) (node (node (lf 105093) (lf 215355) (lf 105093) (lf 105093)) (node (lf 8468057615) (lf 13763247902736) (lf 8468057615) (lf 8468057615)) (node (lf 28104297097) (lf 28486707252) (lf 28104297097) (lf 28104297097)) (node (lf 33483510473) (lf 8316450161850382) (lf 33483510473) (lf 33483510473))) (node (node (lf 7400970914441363) (lf 203119) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32258742416) (lf 14177439076382) (lf 32258742416) (lf 32258742416)) (node (lf 13040393805) (lf 14596199980096) (lf 13040393805) (lf 13040393805)) (node (lf 15195757137) (lf 16791216646192) (lf 15195757137) (lf 15195757137))) (node (node (lf 49100427) (lf 14044991363118) (lf 49100427) (lf 49100427)) (node (lf 16257413685) (lf 24989692968) (lf 16257413685) (lf 16257413685)) (node (lf 111315) (lf 43073631) (lf 111315) (lf 111315)) (node (lf 65400551) (lf 13081976536124) (lf 65400551) (lf 65400551)))) (node (node (node (lf 43848327) (lf 212243) (lf 8601365677923376) (lf 43848327)) (node (lf 5372023466279846922) (lf 33328789624) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 11263474171670576) (lf 16516057694254) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 117349) (lf 6697968228399112) (lf 117349) (lf 117349))) (node (node (lf 27824824975) (lf 213321) (lf 27824824975) (lf 27824824975)) (node (lf 23533014671) (lf 16512034332688) (lf 23533014671) (lf 23533014671)) (node (lf 20747787) (lf 24460165174) (lf 20747787) (lf 20747787)) (node (lf 62772907) (lf 12941312161812) (lf 62772907) (lf 62772907))) (node (node (lf 14433815) (lf 211867) (lf 14433815) (lf 14433815)) (node (lf 8527424342803602) (lf 17063668115486) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040390673) (lf 14045642004552) (lf 13040390673) (lf 13040390673)) (node (lf 32409246385) (lf 14318926078012) (lf 32409246385) (lf 32409246385))) (node (node (lf 8463855119) (lf 42793012) (lf 8463855119) (lf 8463855119)) (node (lf 8471737899) (lf 27674057768) (lf 8471737899) (lf 8471737899)) (node (lf 31769177) (lf 14524549197862) (lf 31769177) (lf 31769177)) (node (lf 33485083321) (lf 6626366559638566) (lf 33485083321) (lf 33485083321)))) (node (node (node (lf 4758337232222555140) (lf 208167) (lf 7331431348993084) (lf 4758337232222555140)) (node (lf 31856089771) (lf 19359879184) (lf 31856089771) (lf 31856089771)) (node (lf 7473132551373956) (lf 17065815621678) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60132005) (lf 6624851509913614) (lf 60132005) (lf 60132005))) (node (node (lf 6581132809) (lf 218453) (lf 6581132809) (lf 6581132809)) (node (lf 6589012497) (lf 11977615236120) (lf 6589012497) (lf 6589012497)) (node (lf 62233291) (lf 17066890424374) (lf 62233291) (lf 62233291)) (node (lf 32408717997) (lf 31181586536) (lf 32408717997) (lf 32408717997))) (node (node (lf 9857679021583368) (lf 21917399064) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8470154775) (lf 14177443814430) (lf 8470154775) (lf 8470154775)) (node (lf 16520780026000) (lf 14183625169996) (lf 16520780026000) (lf 16520780026000)) (node (lf 6669628066400871474) (lf 12941584791590) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 42286737) (lf 25007290426) (lf 42286737) (lf 42286737)) (node (lf 25684698795) (lf 23117981740) (lf 25684698795) (lf 25684698795)) (node (lf 38427) (lf 16246165788732) (lf 38427) (lf 38427)) (node (lf 65922747) (lf 6697972254930982) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 83591) (lf 32830017) (lf 8317828309491754) (lf 83591)) (node (lf 5299825134215644166) (lf 14183106911304) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 49641133) (lf 14041891248172) (lf 49641133) (lf 49641133)) (node (lf 113365) (lf 15964966014984) (lf 113365) (lf 113365))) (node (node (lf 44899979) (lf 207155) (lf 8389851421921360) (lf 44899979)) (node (lf 14911036971) (lf 12801175221264) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872708) (lf 32538676) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489413298765219912) (lf 6626088460504078) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 46482065) (lf 199017) (lf 46482065) (lf 46482065)) (node (lf 5480322201191733264) (lf 20433633304) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 32132931215) (lf 14183076237376) (lf 32132931215) (lf 32132931215)) (node (lf 63299279) (lf 16240655521834) (lf 63299279) (lf 63299279))) (node (node (lf 7612490269927560) (lf 23128211500) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 94777) (lf 23386414120) (lf 94777) (lf 94777)) (node (lf 8599858840176788) (lf 17074673999968) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33350345956) (lf 16791217694768) (lf 33350345956) (lf 33350345956)))) (node (node (node (lf 84613) (lf 209815) (lf 8386823469955120) (lf 84613)) (node (lf 7663276553) (lf 28496951380) (lf 7663276553) (lf 7663276553)) (node (lf 50165407) (lf 6556823522405422) (lf 50165407) (lf 50165407)) (node (lf 117411) (lf 6626774849970184) (lf 117411) (lf 117411))) (node (node (lf 4165213707) (lf 213313) (lf 4165213707) (lf 4165213707)) (node (lf 5444222897855679502) (lf 14038125811728) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31329723081) (lf 32244817972) (lf 31329723081) (lf 31329723081)) (node (lf 17074703682760) (lf 11428946791444) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 9716666117399556) (lf 212339) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 15449482771) (lf 11840981587998) (lf 15449482771) (lf 15449482771)) (node (lf 15187877449) (lf 27681397824) (lf 15187877449) (lf 15187877449)) (node (lf 29679185) (lf 14317583900722) (lf 29679185) (lf 29679185))) (node (node (lf 96923) (lf 23396677678) (lf 96923) (lf 96923)) (node (lf 8739115545) (lf 27669332008) (lf 8739115545) (lf 8739115545)) (node (lf 108231) (lf 31730778220) (lf 108231) (lf 108231)) (node (lf 126695) (lf 16243072489532) (lf 126695) (lf 126695)))) (node (node (node (lf 52240007) (lf 211225) (lf 7331292567861298) (lf 52240007)) (node (lf 6556273527833738) (lf 10464712994832) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 101059) (lf 8739491558756398) (lf 101059) (lf 101059)) (node (lf 30726757) (lf 8316449356544008) (lf 30726757) (lf 30726757))) (node (node (lf 27829018251) (lf 212301) (lf 27829018251) (lf 27829018251)) (node (lf 32123999887) (lf 20414746648) (lf 32123999887) (lf 32123999887)) (node (lf 61710027) (lf 14043226085430) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 7330463907602452) (lf 121453) (lf 121453))) (node (node (lf 48050839) (lf 26210238480) (lf 48050839) (lf 48050839)) (node (lf 8201201173) (lf 12528176360478) (lf 8201201173) (lf 8201201173)) (node (lf 28105874121) (lf 14183080959048) (lf 28105874121) (lf 28105874121)) (node (lf 32408720081) (lf 16792827258940) (lf 32408720081) (lf 32408720081))) (node (node (lf 10069198377856014) (lf 24470405174) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5660817894048293930) (lf 32241664040) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56994505) (lf 14523744937002) (lf 56994505) (lf 56994505)) (node (lf 33481405113) (lf 6626778876502054) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 20573393541) (lf 203051) (lf 8176268602279996) (lf 20573393541)) (node (lf 31859235499) (lf 11839109879824) (lf 31859235499) (lf 31859235499)) (node (lf 101959) (lf 17065816682542) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 12116139991054) (lf 27577895) (lf 27577895))) (node (node (lf 18702439554056) (lf 214359) (lf 18702439554056) (lf 18702439554056)) (node (lf 15179472425) (lf 14039194298392) (lf 15179472425) (lf 15179472425)) (node (lf 62235341) (lf 14593515618362) (lf 62235341) (lf 62235341)) (node (lf 16524545476780) (lf 11704633152550) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 21649239689) (lf 21918941214) (lf 21649239689) (lf 21649239689)) (node (lf 5588619561984085014) (lf 14589768017950) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42515) (lf 17069842153548) (lf 42515) (lf 42515)) (node (lf 65924851) (lf 16240119699494) (lf 65924851) (lf 65924851))) (node (node (lf 20003) (lf 27423184960) (lf 20003) (lf 20003)) (node (lf 8809175004832938) (lf 12530062748716) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113355) (lf 11289894070280) (lf 113355) (lf 113355)) (node (lf 32828013) (lf 8386822127777830) (lf 32828013) (lf 32828013))))) (node (node (node (node (lf 99979) (lf 31777377) (lf 6626917657633840) (lf 99979)) (node (lf 31050256007) (lf 26886338632) (lf 31050256007) (lf 31050256007)) (node (lf 8740697647) (lf 8458840945240108) (lf 8740697647) (lf 8740697647)) (node (lf 48671) (lf 5992768952880136) (lf 48671) (lf 48671))) (node (node (lf 74379) (lf 219445) (lf 74379) (lf 74379)) (node (lf 14914708015) (lf 14175560040464) (lf 14914708015) (lf 14914708015)) (node (lf 28104298181) (lf 27405621300) (lf 28104298181) (lf 28104298181)) (node (lf 6489413298765205544) (lf 8597100506931214) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 28097987217) (lf 209257) (lf 28097987217) (lf 28097987217)) (node (lf 32392961709) (lf 14176638508056) (lf 32392961709) (lf 32392961709)) (node (lf 32132402831) (lf 17069305270336) (lf 32132402831) (lf 32132402831)) (node (lf 62772911) (lf 12668048011312) (lf 62772911) (lf 62772911))) (node (node (lf 81563) (lf 23128242220) (lf 81563) (lf 81563)) (node (lf 16255315509) (lf 25192488) (lf 16255315509) (lf 16255315509)) (node (lf 61017) (lf 14522662278152) (lf 61017) (lf 61017)) (node (lf 33350338772) (lf 14317584949298) (lf 33350338772) (lf 33350338772)))) (node (node (node (lf 51726981) (lf 208137) (lf 8317004481071152) (lf 51726981)) (node (lf 10421728492671496) (lf 32241664067) (lf 10421728492671496) (lf 10421728492671496)) (node (lf 50159263) (lf 12805193364526) (lf 50159263) (lf 50159263)) (node (lf 118435) (lf 8315624722817032) (lf 118435) (lf 118435))) (node (node (lf 10611334667) (lf 222127) (lf 10611334667) (lf 10611334667)) (node (lf 32124526251) (lf 8739899849088016) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701663940) (lf 12806282834998) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 12665897381908) (lf 29152811) (lf 29152811))) (node (node (lf 40184453) (lf 203659) (lf 40184453) (lf 40184453)) (node (lf 5516420955310408722) (lf 11978412153886) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 15187877393) (lf 28486707264) (lf 15187877393) (lf 15187877393)) (node (lf 15195230769) (lf 16791485081650) (lf 15195230769) (lf 15195230769))) (node (node (lf 113313) (lf 51150900) (lf 113313) (lf 113313)) (node (lf 33468804761) (lf 32538664) (lf 33468804761) (lf 33468804761)) (node (lf 102039) (lf 28366686258) (lf 102039) (lf 102039)) (node (lf 31780457) (lf 15968463015998) (lf 31780457) (lf 31780457)))) (node (node (node (lf 3359904263) (lf 213279) (lf 8317829383233586) (lf 3359904263)) (node (lf 8245948290253962) (lf 10877029858320) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 11428729413) (lf 14042159683630) (lf 11428729413) (lf 11428729413)) (node (lf 64344805) (lf 7331424369671176) (lf 64344805) (lf 64344805))) (node (node (lf 27829026447) (lf 215375) (lf 27829026447) (lf 27829026447)) (node (lf 32128196239) (lf 17062862802968) (lf 32128196239) (lf 32128196239)) (node (lf 14651005515) (lf 14180672379958) (lf 14651005515) (lf 14651005515)) (node (lf 16805829165) (lf 22860087338) (lf 16805829165) (lf 16805829165))) (node (node (lf 48053911) (lf 16518884679696) (lf 48053911) (lf 48053911)) (node (lf 15719494197) (lf 12803061609502) (lf 15719494197) (lf 15719494197)) (node (lf 28105872017) (lf 16519547371592) (lf 28105872017) (lf 28105872017)) (node (lf 16593399697616) (lf 16795511613520) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 25677346447) (lf 26220230710) (lf 25677346447) (lf 25677346447)) (node (lf 25685227187) (lf 32244817960) (lf 25685227187) (lf 25685227187)) (node (lf 56988313) (lf 15971283161130) (lf 56988313) (lf 56988313)) (node (lf 8777846451450040) (lf 8597103728156710) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 7047339141565572) (lf 213295) (lf 8388199470112828) (lf 7047339141565572)) (node (lf 31856089765) (lf 8456225847008272) (lf 31856089765) (lf 31856089765)) (node (lf 54366919) (lf 17066889342004) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 14315163262990) (lf 64869095) (lf 64869095))) (node (node (lf 38084233) (lf 207763) (lf 38084233) (lf 38084233)) (node (lf 8737020457) (lf 20433627160) (lf 8737020457) (lf 8737020457)) (node (lf 106063) (lf 24997036090) (lf 106063) (lf 106063)) (node (lf 16524543891628) (lf 12941583743014) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 24872563349) (lf 21918957598) (lf 24872563349) (lf 24872563349)) (node (lf 25684176551) (lf 16513913380894) (lf 25684176551) (lf 25684176551)) (node (lf 108179) (lf 14596210468942) (lf 108179) (lf 108179)) (node (lf 125557) (lf 12942121662506) (lf 125557) (lf 125557))) (node (node (lf 85667) (lf 28496930880) (lf 85667) (lf 85667)) (node (lf 8809174868251802) (lf 13766999703596) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108187) (lf 12665894236168) (lf 108187) (lf 108187)) (node (lf 16807942717) (lf 8601364335746086) (lf 16807942717) (lf 16807942717)))))) (node (node (node (node (node (lf 69253) (lf 65662190) (lf 6627329169190954) (lf 69253)) (node (lf 15691169481860) (lf 32263430208) (lf 15691169481860) (lf 15691169481860)) (node (lf 8202775085) (lf 16515789258796) (lf 8202775085) (lf 8202775085)) (node (lf 25475669) (lf 16239307053064) (lf 25475669) (lf 25475669))) (node (node (lf 71179) (lf 201009) (lf 8601229849581628) (lf 71179)) (node (lf 62216869) (lf 14175560034320) (lf 62216869) (lf 62216869)) (node (lf 60657287) (lf 26862452788) (lf 60657287) (lf 60657287)) (node (lf 62770855) (lf 12116676861966) (lf 62770855) (lf 62770855))) (node (node (lf 23794622089) (lf 218465) (lf 23794622089) (lf 23794622089)) (node (lf 15179471377) (lf 12802248963096) (lf 15179471377) (lf 15179471377)) (node (lf 6020685853485732878) (lf 14593518774330) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12885191691901998) (lf 16789874468902) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 29173826201) (lf 42762280) (lf 29173826201) (lf 29173826201)) (node (lf 25683650215) (lf 23370685480) (lf 25683650215) (lf 25683650215)) (node (lf 6128983214411523092) (lf 16520355831886) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16807930421) (lf 12255732196400) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 18092549) (lf 199555) (lf 8175442357940272) (lf 18092549)) (node (lf 8104935922943110) (lf 27431598156) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8471211567) (lf 16515792429100) (lf 8471211567) (lf 8471211567)) (node (lf 58983) (lf 7329775102217224) (lf 58983) (lf 58983))) (node (node (lf 105105) (lf 219447) (lf 105105) (lf 105105)) (node (lf 8468059663) (lf 19359891472) (lf 8468059663) (lf 8468059663)) (node (lf 31325523593) (lf 27681397812) (lf 31325523593) (lf 31325523593)) (node (lf 33483510501) (lf 6909075267811342) (lf 33483510501) (lf 33483510501))) (node (node (lf 39660179) (lf 209261) (lf 39660179) (lf 39660179)) (node (lf 16516476655760) (lf 16513108074520) (lf 16516476655760) (lf 16516476655760)) (node (lf 16383071587470) (lf 16520084232256) (lf 16383071587470) (lf 16383071587470)) (node (lf 123505) (lf 15966582919216) (lf 123505) (lf 123505))) (node (node (lf 41760395) (lf 26218102830) (lf 41760395) (lf 41760395)) (node (lf 16255315481) (lf 17066889341992) (lf 16255315481) (lf 16255315481)) (node (lf 36375) (lf 14522665423892) (lf 36375) (lf 36375)) (node (lf 31247927) (lf 15967657709624) (lf 31247927) (lf 31247927)))) (node (node (node (lf 18632199) (lf 216337) (lf 8600953361059888) (lf 18632199)) (node (lf 7931188747) (lf 51181664) (lf 7931188747) (lf 7931188747)) (node (lf 17070649) (lf 14179586572334) (lf 17070649) (lf 17070649)) (node (lf 124579) (lf 6627324605788168) (lf 124579) (lf 124579))) (node (node (lf 21378702983) (lf 206149) (lf 21378702983) (lf 21378702983)) (node (lf 32128197295) (lf 17061789089808) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701662856) (lf 24452825142) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 12116678434836) (lf 62248619) (lf 62248619))) (node (node (lf 77335) (lf 213919) (lf 77335) (lf 77335)) (node (lf 16655125669538) (lf 21223204894) (lf 16655125669538) (lf 16655125669538)) (node (lf 13040392721) (lf 32244817984) (lf 13040392721) (lf 13040392721)) (node (lf 29663793) (lf 16792290388024) (lf 29663793) (lf 29663793))) (node (node (lf 113341) (lf 51167284) (lf 113341) (lf 113341)) (node (lf 65106584) (lf 27405621288) (lf 65106584) (lf 65106584)) (node (lf 23374409) (lf 32804522100) (lf 23374409) (lf 23374409)) (node (lf 31773241) (lf 16248978069608) (lf 31773241) (lf 31773241)))) (node (node (node (lf 9808654857) (lf 197927) (lf 7331430812122168) (lf 9808654857)) (node (lf 14645748269) (lf 14038120550416) (lf 14645748269) (lf 14645748269)) (node (lf 28641168005) (lf 8458841213675566) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 8599298724896776) (lf 62245541) (lf 62245541))) (node (node (lf 7259959083474566) (lf 211285) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 90673) (lf 11840176281624) (lf 90673) (lf 90673)) (node (lf 11688645606021706) (lf 17066889363510) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32408721069) (lf 25544441918) (lf 32408721069) (lf 32408721069))) (node (node (lf 9855475836790792) (lf 13770107686936) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 93751) (lf 17063668121630) (lf 93751) (lf 93751)) (node (lf 16520780028104) (lf 14183617829964) (lf 16520780028104) (lf 16520780028104)) (node (lf 16593130201264) (lf 11704634201126) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 13078217174158) (lf 25007276090) (lf 13078217174158) (lf 13078217174158)) (node (lf 33738290867) (lf 12804923353132) (lf 33738290867) (lf 33738290867)) (node (lf 48667) (lf 16246162642992) (lf 48667) (lf 48667)) (node (lf 128755) (lf 8175441015762982) (lf 128755) (lf 128755))))) (node (node (node (node (lf 99973) (lf 33619041470) (lf 8175716430542890) (lf 99973)) (node (lf 7394316839) (lf 51181632) (lf 7394316839) (lf 7394316839)) (node (lf 16794286645) (lf 13767005999148) (lf 16794286645) (lf 16794286645)) (node (lf 32815701) (lf 12941309016072) (lf 32815701) (lf 32815701))) (node (node (lf 87691) (lf 199987) (lf 8317831799152708) (lf 87691)) (node (lf 6589011495) (lf 12526297312272) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 25198644) (lf 10890807817) (lf 10890807817)) (node (lf 119401) (lf 14315700133902) (lf 119401) (lf 119401))) (node (node (lf 42279561) (lf 202083) (lf 42279561) (lf 42279561)) (node (lf 15183667729) (lf 20426293272) (lf 15183667729) (lf 15183667729)) (node (lf 28105873039) (lf 24997052474) (lf 28105873039) (lf 28105873039)) (node (lf 63299303) (lf 13079559568426) (lf 63299303) (lf 63299303))) (node (node (lf 7612490269928596) (lf 51167272) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 8668024526163094) (lf 23379074088) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600134121530564) (lf 28486713428) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484564181) (lf 14317316513840) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 43324037) (lf 205711) (lf 7331292299425840) (lf 43324037)) (node (lf 7661178377) (lf 27700033614) (lf 7661178377) (lf 7661178377)) (node (lf 25684700831) (lf 23379077166) (lf 25684700831) (lf 25684700831)) (node (lf 120549) (lf 6696731277808648) (lf 120549) (lf 120549))) (node (node (lf 105133) (lf 219451) (lf 105133) (lf 105133)) (node (lf 14914706983) (lf 8458012553416720) (lf 14914706983) (lf 14914706983)) (node (lf 31329718981) (lf 32241664052) (lf 31329718981) (lf 31329718981)) (node (lf 17074703682788) (lf 8386818906552334) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 76309) (lf 205711) (lf 76309) (lf 76309)) (node (lf 91699) (lf 21231587358) (lf 91699) (lf 91699)) (node (lf 15187877453) (lf 27674057792) (lf 15187877453) (lf 15187877453)) (node (lf 29679209) (lf 12668316446770) (lf 29679209) (lf 29679209))) (node (node (lf 82587) (lf 23396663342) (lf 82587) (lf 82587)) (node (lf 7664325145) (lf 24997033000) (lf 7664325145) (lf 7664325145)) (node (lf 111303) (lf 28363538470) (lf 111303) (lf 111303)) (node (lf 65400503) (lf 13494293399612) (lf 65400503) (lf 65400503)))) (node (node (node (lf 52236935) (lf 198933) (lf 8316180115779634) (lf 52236935)) (node (lf 5372024291182003210) (lf 33337178232) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 35395) (lf 17065815605294) (lf 35395) (lf 35395)) (node (lf 28627557) (lf 6909074462504968) (lf 28627557) (lf 28627557))) (node (node (lf 27829019279) (lf 214345) (lf 27829019279) (lf 27829019279)) (node (lf 32123999911) (lf 17061790150672) (lf 32123999911) (lf 32123999911)) (node (lf 5948486421909898250) (lf 13768348176438) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 65918635) (lf 14315701706772) (lf 65918635) (lf 65918635))) (node (node (lf 40185491) (lf 21915258896) (lf 40185491) (lf 40185491)) (node (lf 8202250803) (lf 21238933534) (lf 8202250803) (lf 8202250803)) (node (lf 15187874321) (lf 8458294947518536) (lf 15187874321) (lf 15187874321)) (node (lf 32409244369) (lf 15968193531964) (lf 32409244369) (lf 32409244369))) (node (node (lf 10069194215795726) (lf 51181620) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8202774059) (lf 27681397800) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 14525086070822) (lf 25473561) (lf 25473561)) (node (lf 33484559065) (lf 8596691411293222) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 4758337233296296964) (lf 214313) (lf 8175856285416508) (lf 4758337233296296964)) (node (lf 45438629) (lf 11839094151184) (lf 45438629) (lf 45438629)) (node (lf 8036082504795268) (lf 23386439726) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8601235784829092) (lf 22053723150) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10876100105) (lf 221525) (lf 10876100105) (lf 10876100105)) (node (lf 15179472429) (lf 8456226920750104) (lf 15179472429) (lf 15179472429)) (node (lf 31864494789) (lf 13768878751802) (lf 31864494789) (lf 31864494789)) (node (lf 32408705709) (lf 31718457452) (lf 32408705709) (lf 32408705709))) (node (node (lf 9857679021582344) (lf 26212366360) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5586648824694721558) (lf 8739901728136222) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 16520779501712) (lf 14595934693452) (lf 16520779501712) (lf 16520779501712)) (node (lf 64875251) (lf 13079023746086) (lf 64875251) (lf 64875251))) (node (node (lf 21650813585) (lf 26221279290) (lf 21650813585) (lf 21650813585)) (node (lf 25684694683) (lf 12530047020076) (lf 25684694683) (lf 25684694683)) (node (lf 63003) (lf 16383604743228) (lf 63003) (lf 63003)) (node (lf 65918651) (lf 6909078489036838) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 99975) (lf 32825953) (lf 8601227433662506) (lf 99975)) (node (lf 5299825683971458054) (lf 14595423774792) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 49640620) (lf 14179322862636) (lf 49640620) (lf 49640620)) (node (lf 113357) (lf 16239843923976) (lf 113357) (lf 113357))) (node (node (lf 53288587) (lf 208179) (lf 8390126299830352) (lf 53288587)) (node (lf 8468586023) (lf 12801182561296) (lf 8468586023) (lf 8468586023)) (node (lf 5911824443228325896) (lf 26868748340) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6489413298765219880) (lf 6626363338413070) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 54870673) (lf 201065) (lf 54870673) (lf 54870673)) (node (lf 5480322201191731216) (lf 13764321644568) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 32132404935) (lf 14595394670656) (lf 32132404935) (lf 32132404935)) (node (lf 63299247) (lf 16378094476330) (lf 63299247) (lf 63299247))) (node (node (lf 79387) (lf 26217578540) (lf 79387) (lf 79387)) (node (lf 8739122741) (lf 16803880) (lf 8739122741) (lf 8739122741)) (node (lf 8600133718083732) (lf 32244818016) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33350345940) (lf 12668317495346) (lf 33350345940) (lf 33350345940)))) (node (node (node (lf 100997) (lf 220075) (lf 8597929704060976) (lf 100997)) (node (lf 14107828777) (lf 28505339988) (lf 14107828777) (lf 14107828777)) (node (lf 25683648159) (lf 12530315455534) (lf 25683648159) (lf 25683648159)) (node (lf 120551) (lf 6697143594672136) (lf 120551) (lf 120551))) (node (node (lf 6316368399) (lf 215361) (lf 6316368399) (lf 6316368399)) (node (lf 23802500775) (lf 8458287431325712) (lf 23802500775) (lf 23802500775)) (node (lf 29180138121) (lf 33318563892) (lf 29180138121) (lf 29180138121)) (node (lf 17074703681736) (lf 11703824700436) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 40184467) (lf 205173) (lf 40184467) (lf 40184467)) (node (lf 5514450355327091730) (lf 11840988928030) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10892382737) (lf 28479367232) (lf 10892382737) (lf 10892382737)) (node (lf 29679153) (lf 15966851354674) (lf 29679153) (lf 29679153))) (node (node (lf 82581) (lf 26218133550) (lf 82581) (lf 82581)) (node (lf 16257413673) (lf 25198632) (lf 16257413673) (lf 16257413673)) (node (lf 126675) (lf 32804520052) (lf 126675) (lf 126675)) (node (lf 126647) (lf 16380511444028) (lf 126647) (lf 126647)))) (node (node (node (lf 43855495) (lf 213273) (lf 7331430006815794) (lf 43855495)) (node (lf 8245948290520738) (lf 10464720334864) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 102083) (lf 13767281774638) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 8386818101245960) (lf 28625477) (lf 28625477))) (node (node (lf 23529856647) (lf 216397) (lf 23529856647) (lf 23529856647)) (node (lf 25681546895) (lf 12527360036888) (lf 25681546895) (lf 25681546895)) (node (lf 54367883) (lf 8739767510407222) (lf 54367883) (lf 54367883)) (node (lf 16806894157) (lf 8315626333429780) (lf 16806894157) (lf 16806894157))) (node (node (lf 41758355) (lf 14040688531472) (lf 41758355) (lf 41758355)) (node (lf 15719492147) (lf 12528183700510) (lf 15719492147) (lf 15719492147)) (node (lf 32401366733) (lf 8458432386473032) (lf 32401366733) (lf 32401366733)) (node (lf 32408720049) (lf 16243339876414) (lf 32408720049) (lf 32408720049))) (node (node (lf 5155429569463331854) (lf 26220216374) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5660817894048293914) (lf 33317503016) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385173) (lf 14524550246442) (lf 65385173) (lf 65385173)) (node (lf 17144231350488) (lf 7330466323521574) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 27017941637) (lf 204075) (lf 8387374836385852) (lf 27017941637)) (node (lf 62216875) (lf 11976533105680) (lf 62216875) (lf 62216875)) (node (lf 20746823) (lf 24444431412) (lf 20746823) (lf 20746823)) (node (lf 29150759) (lf 12253578945550) (lf 29150759) (lf 29150759))) (node (node (lf 9575653213215752) (lf 217431) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8737021457) (lf 14588952209432) (lf 8737021457) (lf 8737021457)) (node (lf 62233285) (lf 24989696058) (lf 62233285) (lf 62233285)) (node (lf 8460567284127916) (lf 12116950016038) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 24872563351) (lf 26213908510) (lf 24872563351) (lf 24872563351)) (node (lf 25684176563) (lf 16513910226974) (lf 25684176563) (lf 25684176563)) (node (lf 109267) (lf 27412971596) (lf 109267) (lf 109267)) (node (lf 64874163) (lf 16377558653990) (lf 64874163) (lf 64874163))) (node (node (lf 22051) (lf 27431573568) (lf 22051) (lf 22051)) (node (lf 8809175004832922) (lf 12804924929068) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128733) (lf 7328538151626760) (lf 128733) (lf 128733)) (node (lf 32827965) (lf 8316590822030374) (lf 32827965) (lf 32827965))))) (node (node (node (node (lf 83603) (lf 31777345) (lf 7330605104653360) (lf 83603)) (node (lf 12530342511750) (lf 26894727240) (lf 12530342511750) (lf 12530342511750)) (node (lf 8740697631) (lf 14591647066156) (lf 8740697631) (lf 8740697631)) (node (lf 12391577405141072) (lf 6203875186985992) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 88715) (lf 220469) (lf 88715) (lf 88715)) (node (lf 14911036943) (lf 14587878473744) (lf 14911036943) (lf 14911036943)) (node (lf 31325523653) (lf 17069842143284) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298764681256) (lf 6486175604827150) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7330465535302792) (lf 199021) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 32392961681) (lf 14176645848088) (lf 32392961681) (lf 32392961681)) (node (lf 16383207118022) (lf 26876088384) (lf 16383207118022) (lf 16383207118022)) (node (lf 62770895) (lf 12942925920304) (lf 62770895) (lf 62770895))) (node (node (lf 79507) (lf 26217609260) (lf 79507) (lf 79507)) (node (lf 8739122729) (lf 33317480488) (lf 8739122729) (lf 8739122729)) (node (lf 45591) (lf 14522126978062) (lf 45591) (lf 45591)) (node (lf 126583) (lf 16241730312242) (lf 126583) (lf 126583)))) (node (node (node (lf 69127) (lf 206095) (lf 8317829114798128) (lf 69127)) (node (lf 87595) (lf 32263430240) (lf 87595) (lf 87595)) (node (lf 13150432353438) (lf 12805201753134) (lf 13150432353438) (lf 13150432353438)) (node (lf 124651) (lf 8597099701624840) (lf 124651) (lf 124651))) (node (node (lf 10615537167) (lf 198981) (lf 10615537167) (lf 10615537167)) (node (lf 25682075303) (lf 14175572106256) (lf 25682075303) (lf 25682075303)) (node (lf 7614145052117128) (lf 13768341880886) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28087851) (lf 12940775290900) (lf 28087851) (lf 28087851))) (node (node (lf 55915157) (lf 215971) (lf 55915157) (lf 55915157)) (node (lf 25146779283) (lf 11978420542494) (lf 25146779283) (lf 25146779283)) (node (lf 13040392777) (lf 32241664064) (lf 13040392777) (lf 13040392777)) (node (lf 29678161) (lf 12943999662136) (lf 29678161) (lf 29678161))) (node (node (lf 58030753) (lf 26894700596) (lf 58030753) (lf 58030753)) (node (lf 48589976) (lf 14045636759592) (lf 48589976) (lf 48589976)) (node (lf 126615) (lf 28368259128) (lf 126615) (lf 126615)) (node (lf 31779433) (lf 16243340924990) (lf 31779433) (lf 31779433)))) (node (node (node (lf 3359904261) (lf 215327) (lf 6697974670850104) (lf 3359904261)) (node (lf 88621) (lf 8736601314180112) (lf 88621) (lf 88621)) (node (lf 5840188786643076100) (lf 14179591298094) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 8175849306094600) (lf 61196997) (lf 61196997))) (node (node (lf 6132957785691270) (lf 216399) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8386960926004390) (lf 20433621016) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14649955909) (lf 14592981903414) (lf 14649955909) (lf 14649955909)) (node (lf 6561611630829422668) (lf 23665393712) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 48049799) (lf 21915301904) (lf 48049799) (lf 48049799)) (node (lf 15718443541) (lf 14177439088670) (lf 15718443541) (lf 15718443541)) (node (lf 32401366673) (lf 17069305282632) (lf 32401366673) (lf 32401366673)) (node (lf 16593399697584) (lf 16248977021032) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 25677344399) (lf 25007259706) (lf 25677344399) (lf 25677344399)) (node (lf 25685227179) (lf 33318563880) (lf 25685227179) (lf 25685227179)) (node (lf 65385113) (lf 16246161070122) (lf 65385113) (lf 65385113)) (node (lf 17144228196536) (lf 6486178826052646) (lf 17144228196536) (lf 17144228196536)))) (node (node (node (lf 13763258682500) (lf 215343) (lf 8599305704218684) (lf 13763258682500)) (node (lf 49636013) (lf 8737700825816080) (lf 49636013) (lf 49636013)) (node (lf 60658375) (lf 24460160052) (lf 60658375) (lf 60658375)) (node (lf 61198023) (lf 15964430716942) (lf 61198023) (lf 61198023))) (node (node (lf 42279567) (lf 211297) (lf 42279567) (lf 42279567)) (node (lf 6588486161) (lf 12527362665496) (lf 6588486161) (lf 6588486161)) (node (lf 10892381711) (lf 13768892387386) (lf 10892381711) (lf 10892381711)) (node (lf 122479) (lf 13491339560998) (lf 122479) (lf 122479))) (node (node (lf 24870464137) (lf 26213924894) (lf 24870464137) (lf 24870464137)) (node (lf 25684176535) (lf 17063669198878) (lf 25684176535) (lf 25684176535)) (node (lf 109141) (lf 16520352677966) (lf 109141) (lf 109141)) (node (lf 16808995413) (lf 13079560617002) (lf 16808995413) (lf 16808995413))) (node (node (lf 87715) (lf 28505319488) (lf 87715) (lf 87715)) (node (lf 96829) (lf 14041878659116) (lf 96829) (lf 96829)) (node (lf 128715) (lf 12940772145160) (lf 128715) (lf 128715)) (node (lf 6849877879488034876) (lf 6626779413372970) (lf 6849877879488034876) (lf 6849877879488034876)))))) (node (node (node (node (node (lf 71301) (lf 65662142) (lf 8597654020845610) (lf 71301)) (node (lf 30644978820) (lf 33328787520) (lf 30644978820) (lf 30644978820)) (node (lf 16793237045) (lf 17065547169836) (lf 16793237045) (lf 16793237045)) (node (lf 25475661) (lf 11429480516616) (lf 25475661) (lf 25475661))) (node (node (lf 11279883) (lf 203057) (lf 7331843934292030) (lf 11279883)) (node (lf 62225069) (lf 19352545296) (lf 62225069) (lf 62225069)) (node (lf 8106588688450694) (lf 27400372276) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64868007) (lf 12666432679950) (lf 64868007) (lf 64868007))) (node (node (lf 28089589385) (lf 220075) (lf 28089589385) (lf 28089589385)) (node (lf 8737018385) (lf 12802256303128) (lf 8737018385) (lf 8737018385)) (node (lf 6020685853485730830) (lf 14593526114362) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12885191690853422) (lf 12117486886954) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 29173822089) (lf 51150888) (lf 29173822089) (lf 29173822089)) (node (lf 25683650199) (lf 13767268129832) (lf 25683650199) (lf 25683650199)) (node (lf 32940337861) (lf 17070111649870) (lf 32940337861) (lf 32940337861)) (node (lf 6705727369736931380) (lf 12668049059888) (lf 6705727369736931380) (lf 6705727369736931380)))) (node (node (node (lf 18098693) (lf 199939) (lf 8597654826151984) (lf 18098693)) (node (lf 7663276583) (lf 27691630670) (lf 7663276583) (lf 7663276583)) (node (lf 8471211551) (lf 17065548247084) (lf 8471211551) (lf 8471211551)) (node (lf 58915) (lf 8174200038640648) (lf 58915) (lf 58915))) (node (node (lf 53828241) (lf 210235) (lf 53828241) (lf 53828241)) (node (lf 14914706987) (lf 7191375148781584) (lf 14914706987) (lf 14914706987)) (node (lf 29180138181) (lf 28479367220) (lf 29180138181) (lf 29180138181)) (node (lf 32407669449) (lf 7331287736023054) (lf 32407669449) (lf 32407669449))) (node (node (lf 47000211) (lf 197999) (lf 47000211) (lf 47000211)) (node (lf 16516476655760) (lf 17062863892504) (lf 16516476655760) (lf 16516476655760)) (node (lf 107089) (lf 17069842143296) (lf 107089) (lf 107089)) (node (lf 15195757161) (lf 16241460828208) (lf 15195757161) (lf 15195757161))) (node (node (lf 49102491) (lf 13770113454126) (lf 49102491) (lf 49102491)) (node (lf 8739121705) (lf 24460160040) (lf 8739121705) (lf 8739121705)) (node (lf 60951) (lf 43073619) (lf 60951) (lf 60951)) (node (lf 65400563) (lf 16242535618616) (lf 65400563) (lf 65400563)))) (node (node (node (lf 37556871) (lf 220433) (lf 8390122004863024) (lf 37556871)) (node (lf 14376787499) (lf 32255047792) (lf 14376787499) (lf 14376787499)) (node (lf 17070641) (lf 14591905005614) (lf 17070641) (lf 17070641)) (node (lf 100003) (lf 7331012052807688) (lf 100003) (lf 100003))) (node (node (lf 27821153927) (lf 209221) (lf 27821153927) (lf 27821153927)) (node (lf 32124526223) (lf 19359907856) (lf 32124526223) (lf 32124526223)) (node (lf 104011) (lf 16517131436086) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 12254117389332) (lf 65920747) (lf 65920747))) (node (node (lf 8139287) (lf 219517) (lf 8139287) (lf 8139287)) (node (lf 16654588003474) (lf 14589757515806) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187876369) (lf 33318563904) (lf 15187876369) (lf 15187876369)) (node (lf 32409246441) (lf 13081975487548) (lf 32409246441) (lf 32409246441))) (node (node (lf 15143559836820) (lf 32263430196) (lf 15143559836820) (lf 15143559836820)) (node (lf 95803) (lf 16520084232232) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 14522670142502) (lf 23374361) (lf 23374361)) (node (lf 33485089513) (lf 16386417024104) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 4757210232804084740) (lf 200999) (lf 8598068216757304) (lf 4757210232804084740)) (node (lf 23801976485) (lf 19352539152) (lf 23801976485) (lf 23801976485)) (node (lf 30791801541) (lf 14591915501614) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 8601222870259720) (lf 64342725) (lf 64342725))) (node (node (lf 7259959083209862) (lf 212309) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6589012521) (lf 11840183621656) (lf 6589012521) (lf 6589012521)) (node (lf 54893259) (lf 24460181558) (lf 54893259) (lf 54893259)) (node (lf 31871310509) (lf 26349748292) (lf 31871310509) (lf 31871310509))) (node (node (lf 9857674860046344) (lf 21917384728) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7664854567) (lf 21238939678) (lf 7664854567) (lf 7664854567)) (node (lf 14390073069712) (lf 8458432923343948) (lf 14390073069712) (lf 14390073069712)) (node (lf 124531) (lf 12116951064614) (lf 124531) (lf 124531))) (node (node (lf 13078081645710) (lf 26221264954) (lf 13078081645710) (lf 13078081645710)) (node (lf 25416259227) (lf 23102253100) (lf 25416259227) (lf 25416259227)) (node (lf 42523) (lf 15971286831160) (lf 42523) (lf 42523)) (node (lf 128747) (lf 8316178505166886) (lf 128747) (lf 128747))))) (node (node (node (node (lf 71303) (lf 32830065) (lf 8386822664648746) (lf 71303)) (node (lf 5298136284355380230) (lf 14045659568200) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16794286637) (lf 13767013339180) (lf 16794286637) (lf 16794286637)) (node (lf 32815693) (lf 13078747970568) (lf 32815693) (lf 32815693))) (node (node (lf 104075) (lf 202035) (lf 8388200543854660) (lf 104075)) (node (lf 8468586027) (lf 12526304652304) (lf 8468586027) (lf 8468586027)) (node (lf 14112033289) (lf 32241647668) (lf 14112033289) (lf 14112033289)) (node (lf 16267923017) (lf 15964967587854) (lf 16267923017) (lf 16267923017))) (node (node (lf 46473865) (lf 207203) (lf 46473865) (lf 46473865)) (node (lf 5480322201191733288) (lf 16513104904216) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32132931271) (lf 16517671477306) (lf 32132931271) (lf 32132931271)) (node (lf 32409243343) (lf 13491876431914) (lf 32409243343) (lf 32409243343))) (node (node (lf 7612489329617032) (lf 42793000) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8668436978551958) (lf 16516057685032) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 7755433910044820) (lf 16521161138260) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484557013) (lf 15966583967792) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 51712645) (lf 207763) (lf 8175717235849264) (lf 51712645)) (node (lf 14107824679) (lf 28505325652) (lf 14107824679) (lf 14107824679)) (node (lf 50165431) (lf 16516057688110) (lf 50165431) (lf 50165431)) (node (lf 124645) (lf 7330049980126216) (lf 124645) (lf 124645))) (node (node (lf 14041896522884) (lf 209815) (lf 14041896522884) (lf 14041896522884)) (node (lf 14910508559) (lf 13763255242768) (lf 14910508559) (lf 14910508559)) (node (lf 29178038921) (lf 33317503028) (lf 29178038921) (lf 29178038921)) (node (lf 16524007557320) (lf 8597925140658190) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 11415071251) (lf 209263) (lf 11415071251) (lf 11415071251)) (node (lf 7933291059) (lf 21238927390) (lf 7933291059) (lf 7933291059)) (node (lf 10892384785) (lf 16520352668736) (lf 10892384785) (lf 10892384785)) (node (lf 15195755089) (lf 12943194355762) (lf 15195755089) (lf 15195755089))) (node (node (lf 79509) (lf 26218119214) (lf 79509) (lf 79509)) (node (lf 16255314473) (lf 26862452776) (lf 16255314473) (lf 16255314473)) (node (lf 126681) (lf 28364587050) (lf 126681) (lf 126681)) (node (lf 126707) (lf 14318927126588) (lf 126707) (lf 126707)))) (node (node (node (lf 39657095) (lf 206101) (lf 8386548860481586) (lf 39657095)) (node (lf 25144679083) (lf 6132545443344400) (lf 25144679083) (lf 25144679083)) (node (lf 36419) (lf 23386423342) (lf 36419) (lf 36419)) (node (lf 30724709) (lf 7331286930716680) (lf 30724709) (lf 30724709))) (node (node (lf 23529856651) (lf 209227) (lf 23529856651) (lf 23529856651)) (node (lf 25681548943) (lf 10878103600152) (lf 25681548943) (lf 25681548943)) (node (lf 54368971) (lf 8739492632498230) (lf 54368971) (lf 54368971)) (node (lf 61707947) (lf 16239847069716) (lf 61707947) (lf 61707947))) (node (node (lf 41759383) (lf 13423689620496) (lf 41759383) (lf 41759383)) (node (lf 7664330261) (lf 6556821374921758) (lf 7664330261) (lf 7664330261)) (node (lf 15192072721) (lf 8739769926326344) (lf 15192072721) (lf 15192072721)) (node (lf 32409244337) (lf 16243071440956) (lf 32409244337) (lf 32409244337))) (node (node (lf 10069198377858070) (lf 24470388790) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8471209515) (lf 28479367208) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 16246160021542) (lf 23368217) (lf 23368217)) (node (lf 33484559033) (lf 6274935152992294) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 20573393543) (lf 197931) (lf 8598068753628220) (lf 20573393543)) (node (lf 31855040165) (lf 11839102539792) (lf 31855040165) (lf 31855040165)) (node (lf 8036632260609156) (lf 8742240337846318) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29151847) (lf 11428945218574) (lf 29151847) (lf 29151847))) (node (node (lf 10884489743) (lf 210263) (lf 10884489743) (lf 10884489743)) (node (lf 8737021481) (lf 11977622576152) (lf 8737021481) (lf 8737021481)) (node (lf 54893253) (lf 14043757707322) (lf 54893253) (lf 54893253)) (node (lf 31869737645) (lf 31986892910) (lf 31869737645) (lf 31869737645))) (node (node (lf 20574972553) (lf 13423693290526) (lf 20574972553) (lf 20574972553)) (node (lf 5588619561984091174) (lf 14177451154462) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 43603) (lf 14595942033484) (lf 43603) (lf 43603)) (node (lf 65923827) (lf 14315974336550) (lf 65923827) (lf 65923827))) (node (node (lf 42283665) (lf 26886312000) (lf 42283665) (lf 42283665)) (node (lf 33738815147) (lf 7471616935095340) (lf 33738815147) (lf 33738815147)) (node (lf 6237280849675981850) (lf 11289088760840) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 32831085) (lf 7331290957248550) (lf 32831085) (lf 32831085))))) (node (node (node (node (lf 75403) (lf 32825921) (lf 8601364872617002) (lf 75403)) (node (lf 5299825684776764422) (lf 26894712904) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 97855) (lf 14179330202668) (lf 97855) (lf 97855)) (node (lf 49759) (lf 16377282878472) (lf 49759) (lf 49759))) (node (node (lf 44906123) (lf 211253) (lf 8601232533936208) (lf 44906123)) (node (lf 6589009423) (lf 13763241607184) (lf 6589009423) (lf 6589009423)) (node (lf 5912387943877872648) (lf 26876088372) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489131342348980264) (lf 6486038165872654) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 54878865) (lf 202089) (lf 54878865) (lf 54878865)) (node (lf 5480322201191206928) (lf 13764328984600) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 27836386959) (lf 26868748352) (lf 27836386959) (lf 27836386959)) (node (lf 32409231023) (lf 16790411339818) (lf 32409231023) (lf 32409231023))) (node (node (lf 15482395) (lf 23128227884) (lf 15482395) (lf 15482395)) (node (lf 7664855593) (lf 26862446632) (lf 7664855593) (lf 7664855593)) (node (lf 45651) (lf 33318563936) (lf 45651) (lf 45651)) (node (lf 17075377129684) (lf 12943195404338) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 43330181) (lf 201993) (lf 8316592164207664) (lf 43330181)) (node (lf 14105727497) (lf 32241664035) (lf 14105727497) (lf 14105727497)) (node (lf 50163375) (lf 12530323844142) (lf 50163375) (lf 50163375)) (node (lf 124647) (lf 7330462296989704) (lf 124647) (lf 124647))) (node (node (lf 10611335695) (lf 219457) (lf 10611335695) (lf 10611335695)) (node (lf 25682075307) (lf 14175564766224) (lf 25682075307) (lf 25682075307)) (node (lf 31327621769) (lf 12806267106358) (lf 31327621769) (lf 31327621769)) (node (lf 29153899) (lf 12116141563924) (lf 29153899) (lf 29153899))) (node (node (lf 28628560531) (lf 207221) (lf 28628560531) (lf 28628560531)) (node (lf 5516420680164066322) (lf 6415534129699870) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15192072783) (lf 16521157978176) (lf 15192072783) (lf 15192072783)) (node (lf 29678185) (lf 16241729263666) (lf 29678185) (lf 29678185))) (node (node (lf 49627797) (lf 24470383668) (lf 49627797) (lf 49627797)) (node (lf 16257413657) (lf 32241647656) (lf 16257413657) (lf 16257413657)) (node (lf 108183) (lf 28364589098) (lf 108183) (lf 108183)) (node (lf 64868023) (lf 16792828307516) (lf 64868023) (lf 64868023)))) (node (node (node (lf 52252295) (lf 214297) (lf 8316592432643122) (lf 52252295)) (node (lf 8245123388097674) (lf 10877015178256) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 104131) (lf 14042152343598) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 8597924335351816) (lf 30722629) (lf 30722629))) (node (node (lf 27824823943) (lf 210255) (lf 27824823943) (lf 27824823943)) (node (lf 32128196263) (lf 20417892376) (lf 32128196263) (lf 32128196263)) (node (lf 8247326714725514) (lf 14043233425462) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16806894125) (lf 8597925945964564) (lf 16806894125) (lf 16806894125))) (node (node (lf 48049811) (lf 21915287568) (lf 48049811) (lf 48049811)) (node (lf 15717393941) (lf 12803045880862) (lf 15717393941) (lf 15717393941)) (node (lf 28105874065) (lf 14183088299080) (lf 28105874065) (lf 28105874065)) (node (lf 32408707761) (lf 14319999819844) (lf 32408707761) (lf 32408707761))) (node (node (lf 21650812559) (lf 17066900647990) (lf 21650812559) (lf 21650812559)) (node (lf 5660817894048289818) (lf 32555048) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994457) (lf 14525087119402) (lf 56994457) (lf 56994457)) (node (lf 17144231350456) (lf 8174891259944998) (lf 17144231350456) (lf 17144231350456)))) (node (node (node (lf 27017945737) (lf 207147) (lf 8177093236006972) (lf 27017945737)) (node (lf 25413638821) (lf 7048850952969232) (lf 25413638821) (lf 25413638821)) (node (lf 20745735) (lf 14592978742324) (lf 20745735) (lf 20745735)) (node (lf 27037223) (lf 12665895809038) (lf 27037223) (lf 27037223))) (node (node (lf 18702447682062) (lf 210267) (lf 18702447682062) (lf 18702447682062)) (node (lf 15183667759) (lf 20426287128) (lf 15183667759) (lf 15183667759)) (node (lf 62241485) (lf 16517668307002) (lf 62241485) (lf 62241485)) (node (lf 16524545464492) (lf 12254388970534) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 24870465161) (lf 13770109259806) (lf 24870465161) (lf 24870465161)) (node (lf 24878343847) (lf 17063668138014) (lf 24878343847) (lf 24878343847)) (node (lf 108227) (lf 16520087396428) (lf 108227) (lf 108227)) (node (lf 65922739) (lf 12117487935530) (lf 65922739) (lf 65922739))) (node (node (lf 26147) (lf 27691621440) (lf 26147) (lf 26147)) (node (lf 8809175004828826) (lf 12804933317676) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 108235) (lf 22053720072) (lf 108235) (lf 108235)) (node (lf 32823869) (lf 7331840713066534) (lf 32823869) (lf 32823869))))) (node (node (node (node (lf 99987) (lf 31769153) (lf 6627329974497328) (lf 99987)) (node (lf 15829952974498) (lf 14183643782220) (lf 15829952974498) (lf 15829952974498)) (node (lf 8740695599) (lf 16515789275180) (lf 8740695599) (lf 8740695599)) (node (lf 52837) (lf 6485350165793800) (lf 52837) (lf 52837))) (node (node (lf 105099) (lf 210231) (lf 105099) (lf 105099)) (node (lf 8468059687) (lf 19352551440) (lf 8468059687) (lf 8468059687)) (node (lf 27030030985) (lf 27412961332) (lf 27030030985) (lf 27030030985)) (node (lf 33483510503) (lf 6626913094231054) (lf 33483510503) (lf 33483510503))) (node (node (lf 75283) (lf 200045) (lf 75283) (lf 75283)) (node (lf 32392960657) (lf 14588955371544) (lf 32392960657) (lf 32392960657)) (node (lf 14321487285390) (lf 14183613110336) (lf 14321487285390) (lf 14321487285390)) (node (lf 62770863) (lf 13080364874800) (lf 62770863) (lf 62770863))) (node (node (lf 79499) (lf 23396640814) (lf 79499) (lf 79499)) (node (lf 8739122713) (lf 32532520) (lf 8739122713) (lf 8739122713)) (node (lf 42567) (lf 14522663851022) (lf 42567) (lf 42567)) (node (lf 31780467) (lf 16791486130226) (lf 31780467) (lf 31780467)))) (node (node (node (lf 3936775) (lf 208143) (lf 8599304093605936) (lf 3936775)) (node (lf 6320051723) (lf 33328787552) (lf 6320051723) (lf 6320051723)) (node (lf 17071677) (lf 12805209093166) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 6626912288924680) (lf 120515) (lf 120515))) (node (node (lf 4865508142411944966) (lf 200005) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23802498703) (lf 14587881629712) (lf 23802498703) (lf 23802498703)) (node (lf 8177095005538440) (lf 14043220836406) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 15964432289812) (lf 62773995) (lf 62773995))) (node (node (lf 28628560517) (lf 199555) (lf 28628560517) (lf 28628560517)) (node (lf 32664022707) (lf 8737702704864286) (lf 32664022707) (lf 32664022707)) (node (lf 15187876425) (lf 33317503040) (lf 15187876425) (lf 15187876425)) (node (lf 29678129) (lf 13081438616632) (lf 29678129) (lf 29678129))) (node (node (lf 96917) (lf 27691621428) (lf 96917) (lf 96917)) (node (lf 65106614) (lf 14183076237352) (lf 65106614) (lf 65106614)) (node (lf 16934037458070) (lf 25275967036) (lf 16934037458070) (lf 16934037458070)) (node (lf 31779385) (lf 14320000868420) (lf 31779385) (lf 31779385)))) (node (node (node (lf 5509489161) (lf 217375) (lf 8175718309591096) (lf 5509489161)) (node (lf 8200149547) (lf 10877037198352) (lf 8200149547) (lf 8200149547)) (node (lf 5840189336398889988) (lf 8739903875619886) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 7331836686534664) (lf 61196965) (lf 61196965))) (node (node (lf 7258857692533894) (lf 218447) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8385998717799566) (lf 6415395885439000) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14651005509) (lf 8740317266225206) (lf 14651005509) (lf 14651005509)) (node (lf 6561611630829422636) (lf 23933829170) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 6414433838244998) (lf 26210269200) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15719492117) (lf 14589757521950) (lf 15719492117) (lf 15719492117)) (node (lf 32401365705) (lf 26876100680) (lf 32401365705) (lf 32401365705)) (node (lf 8495820645179568) (lf 16798732839016) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 11016497343630) (lf 26221248570) (lf 11016497343630) (lf 11016497343630)) (node (lf 33738816187) (lf 11980291202092) (lf 33738816187) (lf 33738816187)) (node (lf 47691) (lf 16795916888106) (lf 47691) (lf 47691)) (node (lf 17143959761080) (lf 6626916315456550) (lf 17143959761080) (lf 17143959761080)))) (node (node (node (lf 13764332424324) (lf 216367) (lf 8319479992864828) (lf 13764332424324)) (node (lf 31859237549) (lf 11976548834320) (lf 31859237549) (lf 31859237549)) (node (lf 52792967) (lf 24981304372) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 16239308625934) (lf 61197991) (lf 61197991))) (node (node (lf 46473871) (lf 213345) (lf 46473871) (lf 46473871)) (node (lf 15179471401) (lf 12527371054104) (lf 15179471401) (lf 15179471401)) (node (lf 14919441935) (lf 14043770296378) (lf 14919441935) (lf 14919441935)) (node (lf 15195741743) (lf 14315973287974) (lf 15195741743) (lf 15195741743))) (node (node (lf 29173822101) (lf 21918971934) (lf 29173822101) (lf 29173822101)) (node (lf 33201943223) (lf 23102249000) (lf 33201943223) (lf 33201943223)) (node (lf 15725791765) (lf 17070110589006) (lf 15725791765) (lf 15725791765)) (node (lf 16808995381) (lf 14316511207466) (lf 16808995381) (lf 16808995381))) (node (node (lf 91811) (lf 42778688) (lf 91811) (lf 91811)) (node (lf 8740173365) (lf 14179318136876) (lf 8740173365) (lf 8740173365)) (node (lf 104091) (lf 13490527963144) (lf 104091) (lf 104091)) (node (lf 65924799) (lf 6908254392180778) (lf 65924799) (lf 65924799)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x859e1660b462f70a3a2a18bcc3d684e62ef21da2eb38a90158b9c2b2041c8fe2df4103040800a0416283352a2818b8ce3638f8c918a7cc0a2b7828e2e68c368a760a3197a0a18b7ce123868c918b6cbba0c662d71cc86e18b4d29647e62cf42c839d89fcbba89f4d6b0ac8d698b2c34a06183bd8afc7528af62932e38ade8a462c7482a2c3483916d8afcade2e3828e09882d242990aa4a5928a42c91ce0e78bc62c262bb2ec8d563ee62b736284ad8acc27a0e362af1de8fb98aacd563b16263217a2618a9c32e3f18c360a5865e21387aa454928a42d839d5c0c27609a80414a1d28a4a156ff5bf97018a8cc3620e832e0e7629f2c291ce4a290b642a91fe0e682ce0768c398a6c65e1b15197473928a465629719787a98a4cb0a0b4a28f473928a42a628b0a783198a1ccf240262833d48d3e3248fce384900989fc2a60c657072ba8f1e8628c915bfd6fe40c970589ed20e430627742c929645862732ea8fb189bcb9a30e626b2e98c262c7626730888c22c74d0f3448d0e2df62633f4a21f3da900d419c3f634490652c5c3f62c587062df8d128874b170fd843e1df8f562c5625f3208c6a0258441896ccb2356625732d8d59894ccba24e8d61893c3fa04684e212c624b12e8de5891ce5a38050d343492764958e01708c4ba20a44071019c2187bcd8a046a1ed890ccc237c412f04b8c0588fc56e36284a987dc3fe87d623b2ec8b7d86dcd0a365a1b611262373aa8cb233f8d59492c3fe492623335d8552043849588bc3fe1a1622b15f8cfe71462270ec83e1888d4d2533902a535621f02b844115cc12615c621b15da179885c3fe3b8868d462d1f6462457315c84ad884ccb2378620f15e864527bc9d627b8c05882c9d2301620713484b187cce4e87c620323f804187fc89a2bf88bd87ec3fe31a8c7a11280221a561f7007802e1128c6e1a561f335b8dbd87bc4ea12c61eb2e98b7d49cccb6357506702b84452c5cd122df407301c8b153efd06649c4faf3eb8b5e3ef522f443835749d922d0d4c3560d48041411d04600161e714d861d413d04e00161e33328de5876ce6234a5ccb3668c05731d276490526f70c8df1238c8a627a88e1101c066101511749f91153c5cf16099905e49b5cc30fc8cca1035c834479276439440786e83f21038cbe3329cc23b2a1de73284027279cc63fda1ba71b8e761019965717c8a62385beb02b8b7d49accf2356525b4969269412cdbe187904a48f44030fc80661418401412d2824424797334a1cd147c3f287644070fca1da71a904a10183f2334851e7329c5e1419c9e1e686b67209c8e1e3879672d86ea1a286863b8824e73286be6fa524b093a19d437d06649250cb49f90c9412c3ea1479c5d124c3f2124451f1369c69101c3f2101849312ea1e1101c3f21248cca1428405124c3f2876a1de7329c6a1369c5e7318ca686e9c6e0fc8c5e32f9cc239d850672786aa1af8ff67209bea858a13648e851e41290de12461b30fc807686c61e30198401877c3f2334a1db019840d415d0564345223314906648861d722a80a628d8d062435c333608d86301449312e8491147dc5e71b9c32147870a72d43870e18c05874d0ca49f9105124c49235c850a73150e34a090e1448c00a003844231a84ad416d05a44844130fc8411873c3f210161cb229807633588d9871c8a601d8cd6237509f2ea8b25417d05e42761c30fc8cbe10161bf49f90dd86ec4f271a511b4a0911986dc01e12b61b3335840d86bc02223f82862ed898586acba6869cc262c861a349d9181867cee21a45c6b0199c5b0fc8401102c3f201d8cd61025c530288441486cd9e04c84b137dd0564868c5137bcdee3168df5711c3ea02185421095c3b05b9a61558d082072d29642c41c7071801e07255535549c3a5588a7e2949571554dc46558955a2969551711dc466a68a5e6aa5c472a38a766a45c3b2a68a8229a9acd558d56255a8a665535c370208ce6109452b70e9c36714852a7165c3b71a9c461479c3971ac53e1469c69712c1323015c337129c6e1469c5d35ac18a8664d6735a8c563595c271159c256f9dc321ab9be5866c3360ef5ecb0f983ea7b2493b256893a2df61973658e45864cd9a12b618f1fc8fdb3f68fd6324498b0d2804125fc98a2d6897d2c5c8a62c58cce238618b3648d8e30161870ce833e0104d3b47f8d374a291cd30fcd3a30f8d3546fc9922714fff2df8ffe301506b41a91bd860c8f62678aa628f617f23d8a4585ecfd240461773f48eee1a4617370e9c621179c7185bcd9612d616b0b5a16742c929642947e71dd8bba0c8432712984ae0d08d9a3678c050c4c3262d883111f8c7e630087e1858cd7236f615f3378d76381615b0aa83460f3615717aa041854c5b2112614f0d383c1852c72a20ca14719786e1850c65e1ff86c5397ce5e395a0fd84fc77e0c6613b0cd83c182ac832197a0a9580d60284e99921cc9921580d622580872a57c613b1d4873e63d4117045811e3016137093868d) (ReplayFast.packedGroup 6 0x45d9139414d276414506f49d906d413d282413517f4a0917d46ad28248f51a749891a9422d262422509749e9095436d27a4364ed74a28ed5464d28a46450634a29061457d28a46951334a291312f7d2962f742474a58245453d296453499b457899947ad15e49751e74579235463d15e46348f347d88f141ed1f641e507347d9071314d27e314504749f9045478d27e4934ed74998ed5314d216314519f4878c512f7d1ee2f7519347c8bdd2d4d1ea2d450974798b51424d1e22d4499b467899923cd19223c42474248245418d09609140074188005414d052001442b0f984298dcc2960e7cc360e763172e68c3b30b8c391bccee209486f21a3627f0cd83d20a783c189bcbba8f7626b2eda3e588cc77689f46870ff868588acaea89a61ef0faa23115cc3fa15c5c530fd9c51867c3fe86761930fea19185dc3fe85d616f0fea16d103c3f210348df22988dd3bccaf23bc42572bd8255111c3f6111444b0fd8449129c3fa12944430fd844110fc3f610f443b0fd84392cacaea2ca4b1f2ba8b1d2c9caea2c949af22b89ad235c8a623548db22988d9243c8aa24344b70fe84b512ac3fa12a44b30fe84b112bc3fa12b46930ff86911a5c3fe1a5468f0ff868d1a2c3fe1a261370ffa1351f9c2a61f95daf216a371602cf5e8c555c70fea1ed570c3f688a521b0fe9219473c3de0508136466c0425c0829a0c550af473a3fa57096fe76ba46e60195c657096fe53680be91997f62a58f5291997f62e68c2e602a44289b8b4a480927a46690ae24b82ca3468fba2eaa462600580b3049811571d5c25bf94da02f980a19586162a797ce3d4875a571a0467188bb225b8fb976bd8065bf9dae91bc75a5f35daf76b980a91997f6032a46e600a41e604646f91997f6302a47291d64672ec8d568d0cf523ee5daf40a9811473e3fa601981240a980a76b981230487265708b9a30b96fe91994da02f91ce5fda32e2a59202910927a2d2828e0a4919a42b96625f6892a0b2a21e22c825a5f38bea2fc8b1e0989801473d5c23d48b9a30b93264ca8d5691b8faa6008ef62b7a34289b91fe4a291ce9188b09919ddae6048c121c995c25bfa47291997f6032a4779108a7a05297f9919d5c291c93264caa46e919980191cc28e0a496628be97d991bcf523558faa2ba8f1e3c6877a8b7901640286fa8c6a46b23e8b7d919cf523558faa3bd87268a4a46309897cd917c2aa866645b0e68bd6281645723d8ab6261645326489c1913d1fe4a291ce2b78b023bd8fa976bd81257096fe2ea8bb23e898025fd80ca5f3877a3c2826289897ea20a880e76b9cae01580fe912c0220a164470a4a4432e68c2e0b5a32a89b631f0a3a31d90fcd563ea62fb21ca2f990ec05203c64370a486e58a1cf668a163cb098a3c98fee3fa6036433309838e0a0827290a642f33d8d6190ac136010642723d8b7d908c6ba7d0641f2ea93264ca902a6028f523ec8fba3c6a281906d15242d64173d4a2ed904c65e7ef5cc72528b7d460cdc27319181903c8b65fe528f475928d902d02a602640732f8d5d900cf0a5f3418b4658925061c18606280418ffc29e8cf63fb604902260163f72b180ee0c58b7626163f330d828e0e763ef49e91998b0cb9e0b550c3430a2c222563eb45888958f9c29e0f680ee0c563e329498218e3c8768e3511f49d911d8f7cf5a1dd8fb98f6ce2640290122dc8f6a21e819a8cc63d7178841a77a621f21ca21d8f4ce26065900a8f3cb728cc4b072b78b058f2cf028a463c72fb8b7d8f0d0be106816a43fd26243f85658efd1ae42063bb3d687763ec63b73ee8cfa2df63b33d48fb18ebc28e0b463ab02f82d58d0ca4e29c8a8a5ffa3425fe63a70c483160a9877d8e8c8f68b4520f2dd8315475d20e475508f45d908d8e7e32642162b702981c146bd29646b54e3184860e53855c75bf810271880be03195c50b6c3fa8ad42cb0b68b3a0b2639b3eaa3168a063978c991698e4cb3a2cd86e5899caea899638f38a90118e2cb622de8fb18e1cb7e3ea8d5624363833d4900d85cca5677f5faf7eb847285c637f10686e58decab285f637749890fd8dcc2b68dbc34e0f3636b2678c058d9c9462df63630a3a2918d7ca26071635b03980de01061ab2baa1a98d5cbb60c651431ea9142454d28a45463532b788b62c0513f4a5913d8accc268ac634f38da349477d2964778b518d2cf5e3d98c91869caea869517345d917146ed26246e634703082d58d0ce2623d899e28e61473d08736851633f219a14d8cecaf2301633704580418cccaba291632f2e48a9630e50c745d90c5451d27a451632b480a32749e90ad8c8cf563d38c918b4ce2628e62cf30b832e30e91fa4a5828e214a2cd42ce2d242c631f2e68c2e0cba1660e7631b3f38fca32463172bc8fca3bc631332c8d5d427caea427630f154a0658c2cfd221990192c8caea3088b218c1caea2c85e537949e0e1519de98c0c2968a862ff32c8de58bec2b68bc4b1b2ba8b19482d20e48246870938685)) (q (ReplayFast.packedGroup 6 0x8a4650b098a5071cc82d1940c11a12b64ff38ba4fb2aa8a4193dc09690e64f322b8c0593bce2a85e64eb03181f1939c8ea05c8a0d938cc0a30e60e322da0e192dccf28c644a32de83cd10cc4a210c804192bccf232d8c91920cfca3cc644f215816a0e9641f8c69009900c8520e8629f098a29d709ccca87358133308d7e324519f467918a22e47eb3f487e9603c16e92b8a09601cc2a301580302fa1b55fdce3a38c8c915faccc623654db402900e37e882e5368a0d0d2c34a06883bd5f6c90e2df57cf3f18bdd536d1c243183a14cae44e0e6532707283a142bcc6e3c941ab5369c2642b81aa2eb98064c9932a60490226038f5209e8c262c7a3063338f1a8b7900a3008fd220aa2b1536dc2642b81aa2eb8aea60193264ca9812408980e90787763d483020ba82f65f397da2df96fe30983de2c7a3065368cce3c6a2de4028fd28c697ea20a868a23e880e19797f60319c7d5ffcede3c957fb3f490195efc8f628e41ab06a9811598c9922f7467b3d38ef106ad7fa0969c2619e97f660198023028b86408980e3d4a4022c291ca47691ae44e81aa5ef900a389966229897fd5efd0ae4ca93265f38bba3f48fca5faa282203a26e8d097da1c9a299598d0ae4c9932a37e8e2638a97fe5ef88ea283817a05c966293494d9903c06a235431b2de83195fedc2619e97f660198023028b8660490226038f5290081aa90397fa29e88b62c091ca46ba4824028bea3008fd220a838d920cdfa38997fe911c8ea891640f3d490ae2ee93264caa4b6052815671680fa0a8809a6d48b7d06ad0ae3028b860f483de59894da2a58c2e47e91fe48081ca46b8d368fb8b0290394da3d490ae2ee93264ca96fe03181aa8d08d1a34f8d4a24ba31a23aa44640241ab53696fe03190ae0c087765f6829692097fe2aa8405067c19e06a804119dc0a219d64df30aa1860e3648323aa481936d0b230e64d30a7a2ca35a9701933cf52402467f19f8ef1932c8b684663873359c5d8afca8a30e467b42b9806709a386604867a0bea4c919ed8126019c268afa4ce42ba38603b94da600867a5fe8a8a03a80b29348ab25ff899242ba2325f68c0a2e18c3a484908e93696620a7a19a05881e5936cb863028c3a47e91ae0728f520a5816e0e98a0a20ba4d737e9015934d7fa5368a8a7169dd1933d0ae8e1a4ce604467b60493264ca90ae03a80e28618bb630aa4d20e3813e010829a095831a20a867a1f287b68e0877d934d0ae933c302932e4668af64c346e9205929e4a62c264bf2c1a4a734d91fe30e644f2d28a058feca5689163876008c0a2e19812913a4be5fea3fa9298d3647f9022603a3862938c398e1d0ae2ed932a355898625f927e2dd8b722d988f623e80728e163fb42b8bb63028b860c5829e598a4c22938ac640894da603a3fa30e64c342b8bb60c58b7693064bf600981291390ae4c9932a8af8abe2eda4b6355826a09d927e04f8041913d0ae3028b860f483de59894da92f97fa2a28c3a8afa3fb47f8d3647e91ae42b8bb6355a44e2ac97fe5f3816e3c2a3fa2c0a4c722c898192fd0ae0f794da2ed8abe92f8a725ff88f6930c986355a2bd92fcabe3028b8630ea2be913d0ae2ed8d56261897e2dc88b291364bb213832e8dc64b70c5815604fa4b30a8919992bcbd60e664ab23d8ad1929c25a9008b09928cb72292649f21c83c1274caea3018b1e01a89d291b649b01a88d9925c1ae866645b2aca459924cc1a0988f0a2c2648f0ad8f6a21c8715922c78e20a64873da8872406648305b928991fc86691ecfd240363e70d08fd28f96477403900a20b8dfa0e98a0a91cd1ba42f410702781058a3c2628a442cb8a382c991bc116057493324c91974658b01918e34a4024a338628a3226b645b23d8a3d911ce265ff64230a487320b563fb23988f68fe640b23a8a058fee3da5ff63f701788d50aeccc237942af0ae82ad469c8b62c189c246991d18f9d00a2858c05062cc1622d818a2c163df0aa80413cdccce2364f2b3cd8c5e3ca63db2648a058f4cbd628163a30aa82558cbe18a39162cf32e88d98afd02260362472648a0188fcb723ee62073698eb9709dc2660161f323d897586dc74291161af015805e2c761530aea1430268b7d70dc8ce2c65c2790298115c1ccc23318faa2dc89750abc2ae01054e32708a0246b91a14a5cf1a5c1528b30ca4594a0e3d28f6527f002a1ad0c9c3fa0c9527b2eda3f549dcb9a8b3526730da2bd498ccde891525f1caa141493c6be908523f2aca3a148dc5f65384c2f30ba32d487cc9a87c52170fea23d47dc3fa88151f30fea1b547bc45270951771189c35448c3fa44843a330d83a1107c3e610746770fda1510fbc3ee19d466f0fb866d19cc3ee19c466b0fb8669109c3e6109442f0f9842d108c3e610844970fa8495126c3ea12648bb22688b922fc89a22f4a0730c8a052c2cade2c24b032b78b010eacc360ea439b30d83990e9cc360e94a1330c8a11283cc322834a0330c8a01282cc32282513b) (ReplayFast.packedGroup 6 0x1a48719483cb5a483671f261897a32e9c5d9c6c08e01480f99c5cbb684f5b436d08b7d9c4ca8e2a18a5a55b670f2b78c16464519746589255f3c32e5f3670b4bf930201066070a880e20c564d309ea1a5929cf6a3d7868d913c19a3908a452c1cc162c162930f7a6056aacf0a8a45a930f5a4d15c1ccb25c144370fd8435418da926aa4b4f302a4a52b9c6ba2d3499b0a5a44d23ccae641842472b98245228c8a2266489f22788f197accf297a471302a8711092c09209267070169c59927c2b692764932e3a491485c4d648551f316691f192fcb86302a4bd35ac3d635a67030cd83d20e366ff3d98f5e8c6a2de40461eb2baa1e99baca6223a8a018a2caea3098a33301812a28c54e30f4a289526c992538541352690324089411526d41a40f9499976caee22a8bba3d48b7d81ed3fa40c94694d0c83620c9341809e02681e84be83c5f8f2eaa5b17bacc269765c2f7e39c2e1189ee9703cac69bd51ef703a6ea47b9ee11f6c7da30166fb98085119b4cf6a9b4543f8159d4a148a011509d43e2958a7a509543f50f8a6250865db2eba5d99bdc8a622a80ee2ed89799bccaba9bb60e3294a0e19bbc8ae22aa2d19badc0e7c7650f22988aa94366cb9b2a6e7410902a5068c919b8cbaa9b7cc262c766db2ea8b1d9b5cbba2bb88aa3d6a6d30a98b7d947e51e0e766cb9b28c919b3c2b61c766cb500902e52266c74fa88b64fe51f704691f5988e6223788d824025fef81c9fee1149cbe9a49f7d2f6cab287c47a7218a4791e8c7a62f687a19b0ccf23638c9198ac126365a6299afc00a007815d238c06a33188e1385ce223858c914d9d3664da8c919aec16e62e66b705c96dd94ac11a94a66b30ff83fa1fc66af3bc8c91989c08698951770f9917593dc21e93d66ab0fe84b231f80419a9c11a12966a30848586071669f1bda69b33f843d9a5c32e8fc669332fa68f016841137acd5e31a8de99a2ceaa195668734284459a0c96e03e443731c8436010667f33f844599ec09602385bd99dccfe99cc096111666f342843d99ac0a210e6667622816e53a666327fa15d997c096110665b0258439995ccfe110565705c816a59566535dd902a5da577f020977d993cd0a110664b02084296a9ca8a2978a826a94e633988cde34b5093021855e5df4ed73b590915dfccea1094dcf3738c915ded7825df8a565de664747ea4e32e1a4e1990c9be5de663f34ba63b47990d598dcd0a71466332ee8fb92d3c6b27db46df11a9f251b6c6de2d386d9092c2de092662f049859612b457336284d615c652735d8526188a526125662b16984ad989c52e188a1d21095acf7ca86a676447132de900a4038d0a16b87121125aab6aa9a9a2989acd7cedf4e1a79f391c3c2521c3868d6a4ca8629b8a926a45aab2958a7a6aa662335f8de1987ce1e2408a39986cc222678aaa37488ce27c66172588cba01788dd984dc5e25e660f32c8cc23ea4ebf2ae863e3af660b2cc8b4a30e90b20e7660709e8c262eb8b1e8c18cce050814a04d88da03ba4b20c5660304684b597fc05e32e896223665db09e8b1d703e5da115846e70365db9769c117c0df627c784be7c065fb365a50197dce262b38ec903fc05603f65f33de9de197bc4567c465eb3a3a259979df167de84ca7d564a72e1a4a5978d08e484651f2e1a51d977cd9612a65db1189ecd975df2a7cf86ba763403b00e803e8d246773428675974d0224e665cf282a5cb2ef8c39971d0124058f668c665c306b81a201065bf48c8d2d96ec06e01d8b1d96dcc5a39165b33098b1996bce262ae8ec596ac82e37ea179969cc12303993d968ce4285e659f3308f25966c68a3bb8eea40365973c98cce2c762672e9a265964cd8626b658f2e9898590cc256010498b018806a2c7418795b81850f1e18690c418706182b395b83ca0f182b2262658b8d29015730c066730658704481c1960e31a8d3d00e8d39011469ca96469657f2ac8e263b1657b2fe89f195dc34e0f165732d88b76260642b76f9d621a99dc58a9c80e8a963a3050a4290d1c3468e8656f0aaa13995ad07248c4a272898ad1959c9922826147851914a92e6293098a291958cbfa40463df0aca3dd957ce2a3ae61470a5a145488c262488433b0ce89ae301655b0cea22d452e27a452651394483a98a6c33a0e36147213a1458a4cc1a8a4513744da299955cefe3be994d092c24a0af644b002a449954c06e953ccd21046363302a361859c28e859a3f1952cab23b151a7030a441062cc16264818a39b91a5250c9662508b7d33dccfa33d8b7d951cc0a2c265433de8c3d94fdde277186aa76f653b78ca537784851a77b65330a482d12c1c8b62c1652f3b8a135488cc1a488652b13a82d9127c49e1fb51d7018828544dd1d644d629b203a299949d0e2442652323d8ab2261622b0d087e9232c8ca0a0a229947d0b2938651b295a517264817a91d650f2ec8d5625d52230a48f0a94340b706d8a49001d22202d8005878cd8a878651391c8a0d943c732))) (q (q (ReplayFast.packedGroup 6 0x348684f2678aa65ef67a703081f1972d0be07291ba47ea5ca281661b9e991f996ad00a4038dfa20ba51a0e88bc62f58c3a9308a094caca723038c3a47e81ca46b9329249d03e40d90222499a898afcc0e8af63cb986a84d8cecc923f6a3392efcbc630e4927249a2628f2903e4088b963dc839255283e250499960a58bbe6948c0e2a28c3a47e81ca96a899a699989e389a8d12efcfd20d08c2a2ef9a66a3bc99ea22a2d12efcc2a89899960a594163f4834229c816e96a91faa3b8c3a69d8bbe2ba9eea91d8c06233a8fd96ac16e07291ae0e9a5aa603532b264816e4ca68f346b91fa8c5651b42f81ca46e91fa973640323189f18b4c99e2aaa2d1249e3ca40f90222e5839255283e267d832e2499a522a28c0e30e91fa072a4ba665a83e6278d2305aa401249c32e408903e2e5a51a66582a6a0f8f6a627816a21483a242e81ca8fb91faa3b9a762ba8bae7ba827a8998b7e22c9a3a2398a962498d225dd68ef302a4e230b8a7268e9a66a3ac99e48f651b408903e85199258f2d03e408a8f2a3b90220f7a8b640f999640d9a8a3dc96268f2a8ea9468b5e3d7836a96f68eb30399f692e81ca47ea8ea8c563cba3b903e40899960f796261d2a8b669da3ca64969032aea2d1946cfd240287a6389989e9469a65a3fc9a28d268fb18ea55da3dc9028cc68ef40f9022a3ba8f30529a518d8c2628d868ef30383de40f9036408a2625899a8a67da83e6279276a3aca7a2959a3a69992822fe923d8cdcb6e0a8a335a39c9022df67832a1a7819bfd80a8b740ff85480fd621e6fe40358836218a7a62047730d0a6b11d8c76256b875e57847631d887725ca58ef3c09265619c84261957df63b88165f768e347a90d5569cb1e3cda3051dbc7561da876e56950b342ca695a37c29621083a5a36c4525df644f23da44da35c6f640368d3218a179a33c0a21114a5b2969a598dfc296215a37da32ccc63308b19a31d00e4028e2a21e68c3295817a95968bf31a8de585ac28e85a8399906e41a1eb68bb0238041a2dc28e0a59605a2ce8b217a85ee56568b353f861a63868af174860253f68ab17785f65f168a7630816e53f556355883a1a28cbb69818041a27c5ea07c675331880419d2cf6a21b900d619c846619523748da7529d294d1a26c11626b689702881b9a24cb724026447294a445230c8c27ba688f1ff9a19a22cb663016887230897da20c15a20a684338aa8414c9d326458687f301a18a26b687b0a39aa9a1dca1e2df68732b18ec9931c8e693163db295a3d9127c6521278655a12c992a12686fa1b8e2638a98b9a1bdafa39098d1a1adeea01aa731955e856955996191cc16e264a471a19c60e5e96863136a7b1a17e1ae0c762937ba88a68a4685b10698d9a15e5563c09b1991cc3a691ca849a14cd9e26b684f3f68c059d3c16e2648c1e30d832e20e8fc60e8a74e42d8b42464684b2978a05a11cb6a402600b80f84d280264ef218a4ed880c8aa88068433da886e406683f3da886e8ba683b04e82ada0dca8e36c89c9558d56207b674f30da74da0ccf6a402674f264816e297a74e0e68b3e46490b5712dc4a0c9682f264a70da0ae82a17b86065f0682b63485d260f6827a0998d21849719a09c5de17b97a5a08d71a17496fda07c846210986da06cab685f675b296817a9d66247296817a0eaa4729d6433f85ba7d60cf8c052f7c99246b8bde2cfa2459eace269ea6817211883a61e68132149891a03c0ca0b550af31590ad6b3dace7d0680b3438445a01c8ae26a9701a00c00a05767ff044a7fb02381b901dc0768e167f73a490099fce39e07c67ef01b840d9fac11206e67e709386919f8e26268667df10e843e02a8d0d9f6c95686b88d90d7c35e30167d704c84b523fc8fe87a62cf36284b1254c9528b367d301b82859f3cc5a31e8f259f2c08e03c5f3b333806a7175d9f7ce9d9d9f1cf6a40567c31408ded486d21a0468c069efcfce12c67bb3308cc62ca57cf30d97cd9edca8a2d367b3046815d10cc3fa5c9932210c67af334840d9eacaba290676f309a1aa9db67a70728999918ce2691867a32418a499e7cc26301679b23da1e996fcc26965e596869657f06c8041227c89e96f646348fa57e2fe89a6353a4619e5cbe62ff838d9e4c8529a5678f29e8a8a541678b3be8efe63b67873728c9197de5f63ae67832959a5d9dfc05225e64ab260a4aa25f677b02580f99ddccd23c967732908a4a23d8ad99dbe1ca2ca676b98191cd556ca7a55664d32eba4d19d9c8fe9c7676386b83159d7c9aa04181b99d6cdfe9596757002800e06e675348d86025bf674f264816e0e6a472281674b18486065bf67471a487218f2cc168f2674309c8282010673f1ff880620097d5475d1d60e3449f2188fd2127673b9ce8efe3be99159ced9263c09a75127c342209849d9cdc8aa2bb8b7d0cec02e2bd83399ccdeea2eb8f3693464b32d8a4b184fcb5e2de8f6a84f672f3168c6a358672b0a682550c6cb5e0c667270ff83f61c66723) (ReplayFast.packedGroup 6 0x92e8d2240c98c266da83ea6c44971dda725059c8d20e6a4f238c89b250d816647ea4e222841670cb8f52072914e92e8d220e8839e660988a059828a2d0877621b8716699865a3048fc65f387b21ea8d7a204849550dcf5220b88526229a6640aa2ea69748d3233839a68188ce0e69032678439b38c8f5293c8bba05b839a234832e20e83a2a51a64670e916247e8dfa9389032410900a3f29436230a07a519a9b69468abe3ea8f323308eb550dcf524028fca50d9ab26b0943a7baa282276992e5e185ca1ff874e22548d30e6816e93c88ce603a94647ea4e22ef903299188d1603c39a38c8f52233882e2119032410901661f8e2a68748d367e88c2683439b05b8e323d4a4f29c6832e0e6a9460e891fa9919c3a9388dfa40288d24fe93f668a9a76946a26e661a2a664548d330a9eea2309c362299a3a4f7990a40aa31a8a99a3234fa26e65e439b9c6832e05b8e323d4a4f207488ce20b884e603a4e24058dfa70e839a2ce8c3a3049a7623499959c6e4f2233980e93899e623099f6a3b99d9603ce323d4980e47e651b3548d468c648a369588c2699a8ee689449722890f21254bbf0e983a22ce8bbd93ae26e3ec8cb690064d7183a4e9234c7763d6882e0a987162ee9eea93488c209e88d23c686920c7802203e5c3b42fa51a46e8b32283580f05b81ca46ba94620b901637e980d38cc92638c8a7270e4e332498e3270eda6240c9b0d38ce71a0cba4f2249816e70ea9460e891fa991a4e238c9032a705c3b9c6a4f2249883a6a38c1270ea4e230b8e3170ec83a21399923da882e05b91fa07291ae70e8b4a9358a0d9c6c8ce24999f240c9a2170ec32e0e6a2a270e48c7231a31970dcf1e2ea9c355c1cbb25c165472e1a5453d8cb86a42467f3d8867d2c1cb8a2c1660707da71987ecbb698161f7367a7d5299c70a16487d687da1fa12d49d330989d1062ca6606243c705083c524ccb8a24c6483330a481a3bcc1230b64a39289015a10c90229249db3b189da3ae66472e48a9605ba9bd93cc1d2a5864033b88f318eac75a8ea623f2d6a23d62fc16e05a98bd55eca72a6ea64538cda722309a35233e97a0f788ce38c957a552a3c3410959555ece32249a97a233957a3d48bba30a83423f4a4f28f0a842267a36a2ba8af27488e42410a9b689899d252398e230297f6266a60e07291fa30ba4e26b08a4e900684338c8926233957a3d48fd27488dfa944a9b18f0ce32a5e89260f788ce55e8fd20d08c2aa48a3c2699a36a2ba9a7693891fa0729d22390989e266a3cb89899958f0cf523f49d2237ea511748cfd29334e3340c8e32a5e83de2339b3b40a954138cd0323048926a5e88ce55e8f522ee8c2a0d08fd293c902a898a4ce1e9998e625940637e899a94481ca69791fa2678e3238e8c2e8ce9a329838aa6900557ba6b90326a148cf3f4a97a0f7834230a8926a3b9b3a2338f5293387a6403a26237e882e748954a547957a53594fe0a585de106817a43f83a5748d00e20ba512a7199b6630979a17aa3c226648cf30a83423f4a8ee6c3959a6a3816e29c9d22a6e91fa9389b228988aea9349eea23399d63018f260a5898e3d7a475748c84221199d6a1098e56cecc2a0d08fd2a3ba4f2a5e83de24983923049032898a4ee071a3ca2ee8f52933900e37ea66e20ba9c6545953654094ea531829605e841a1cb83a67489b3a42f82ea30191ba2df898e2398a11a71d00e20ba5126229766660899a05a85e210690ff43f90bd944d00e20b816e29ca5aa2ce8b3291d8bd694463cb5519a62664989a29c8296215a9468f291fa9389a718f2c34230a8afa230a3ca4a29a35a70db222309ac5a6fc8ea97269bb29ca945a6ddb1e4109a75a6cdb0a4109a65a6bda864109b31a6ac17a96a69a71cca361a68c2622d3699f30a89de2c7699b1d48732665528b29c816e2e48c2e23a91fa97291ae4a257fb21897f9a65ce2a93367d33348f31093c24e9f469933518fb9a63c7b61c7698b3308f318f2d40e69ca3ca69869872bd8af21a36983410a97f40c9965a5ec39205283e1a5dc77a8ec6973072a93b05ea939a5bd91e40a99256a1da8e40a9a85a5ac77a8ae69679308a05a58c3920f8695f564902a566661b986a4e1a56c99e9e8695729b817a37fa51a0e9694f02fa94d2c8cbaa2c86953355897da53c7420b5694b00a803622a81ba28f694746b81ca05ba3d30e983a22d2a3d1a50c28e0e9644f11e8dfa1584ab72ada44da4acd4ea4a693f019a861a4ec8460e969373f4a84165bc85265b69333bda4d29ce692f17881f1a4acd4232464f32bba4f1a49d52e29c9a25a48d54a2a79a89a47cd06391610b315890d808e10a80884c281a691b2a58a6254d69173349f5da44c80a67d4aaf0d08372056a5fa1fb419b0668aaea43c99e290678b9e299c23c098f9a42cc0a2c0688b267a88a2926907180860e5bf64fb267a4f98f2caea2678aaa987a3c993fc99e93f657f05e9579069c1a695f68ff45f9229603d80e2d28a0d348c32e)) (q (ReplayFast.packedGroup 6 0x61a691f2dfa18aa476aafaaaa19a21e6aab0a9829e21e63370a6a335285e18a28589adaa9ce269335c4b0d087de7126aa33468fa9977e26212aa5de402557f9118b92303957d88ecd5e3568f5a88e4e5faa88e5e83b8e4e83c6aa383da10239ca105aa7c22607f83bdaa6df127d984c27bd6a973a7a689764c45a7b5524f764924e7d46a931aaa9cdaa3df421a89f2d24cca8222d8931aa2c0de03b82ee5f666a33a6a689930c3b29a858370c282ea2df558313ba7052c5e7de1c08b1554ecdb636a9835519d46654e557f9308c39519d57e40c9581470cb4628450c742d90be46491ba2cf8a11425cc3646d91c242590c65196a8302b8441a9dc83e225a276a8f668b8a08fca93345b716185b63b1667f216a27d8dcc72a430a371894cdd23245ec386b95a57aaccb23eb519f226919d786cfd220a5d87187910e4159091720cf524055b6340fa4ce613512b1658cfe714505b4169d7a7a986ba79e505b4169d761ad9d85416c6b21af9e891f8ccba237479b26f891a22e466fa9daa82147866e786879a1f8877d1e6c79a4164e572bf99552a8cfca1a247e31bb9dbd19bc51e19b9d611e4ce562a8466fa9daa821479e1a33f87921f8866e32d8d6244aa67e87e878544ac7e233f8cb63568e9e1bd9015449dcda772854a76d4aa327f8aa119bc66e778505f3ac8942359466f43a87921f88cfe090912a10f84421b28702025866e449905e6d49bee8948046a3b826544aced25708242145857a15a9129614cb621c0aa7d44adcda7729db635c9c811f8ccfe3dc8f9e3e990ea416857a15a9de244a86ca419a67e02a87e144ac2423b4912a19b47e343a82421f898523b4912a9a2879e76d512b329912a3ef8fe63c358536da8b7d416cfa633f843e110a69e1c080ae41650eb1ab9de1416cb7e2fc900d1f8db622df479333f865a43aa42a1e6843e110a69e1c080ae1e49b627aa8b7e3e9a2351e4e69e7b08242614905a1e487e1614ccfe10f8d5a3a7a7c5416d05a3aa84d619147e3570a69e33f843e1c083ca19687e25a1985221198fd1e6c57a16090151e4c79a1e49e8d9a2c67219a8ed21b29b6aa9f47931e4879e7855ec332c9dd9720c10e1e7849a720867143ae68a776505b5709cfe6d98cfe3e78fa67b1aa7e1b287021bd866e2c59eaa416851615a858243a9e267b08d76043879e126668b3aaa68a13f814a37b6a8740c983d786c51e76c479b1e4879a7866a8376e851f32f851da9fd06611180aa2df6a7b08b8655a9dcf963da877da9cc41a7376a6f504aa6b500948a4099481626ea6a62698d64099891626d0324089899a9ad8e6636903e6276a675c8971a4089725a98ce6a3a28e7e84a668b13fa689a97c01e00380f9a96c6fe3e5877d7cfea5a7cf9f6e1ab9f2d7cfc6a61af9f3da96dd8e76586aa7686a57007800e03c6a53765804e7d66a4f9f2808e89f81bda92c30e25c8101259cfa62598d6519bced219b6a47060907a43b6a4330083cd94cc73e94c6a3f05eaa3b0a583a5a8dce268d2a41d8d1cb9e8d16a333038a8a8c56a2f2eda71da8ac08e9616a270cd83cd0b2c2620b2a491a88ea1292a8ad9a87c036006815da86c032005815da85ccce9266a132ec8ad9a83ccb63e38f25a82ea0a18386166256a0b53d861253a6a07008802e07057b35ec976a5ea903a5e96a0388b868609483155ecd7b240d90225ed57b35ec902a5ee69ff40893b1a7ee1b21038cbe26069f704984b5891c32e89169f397881eda08e82217785f65f069ef219834e91ea17a2dea62a0f3539397693919d4c3f29d4840da7ad8f2616a9e71069735129c12612967632eb827e9d869e33b88689a77d96a40c9921a76c32e0a5884e0ea69d73268ce62488e7234b69d3328917622e917e4334a330c080f1128ca32128492f2ce8b4a24b69cf7cf9f6e1a69f51202c80aa72c65e7cb69c71d49aa9a70c41a15969bf28e8a4224181b9a6bcbba3ec697b3cca6da3c96963016a95b32f840da48df0e7d284567b4690b76486ae7d468ef7789d622bf9dcd9f5cd0e5f644ab36684a987cc6363858eb92a9caa687c67a72baa7a59e6e4269e6a7a72bc8f319c6ca969e964f32a2a4da2665c7f3d087468df5ab38988f6a12d8d9a40259e32dd83bd603ccb235854672f383a950dca72a6e9c3a38cd1fa2ef4d9f3f4900935ec91e22e49db1f5a16d027c09e0298b7e0bfa44a2ea8781234e22e1a2802231b844912bcd9e12b48c70cb883a0e848c3627902a62548a3663902a66541b306ca9591ecd39e125c2a63d684950e6cf6a390886e4054167233839238ca4f20598a4e29c8a962a7839a40c8f522ee9456a6c945a6aba2ba35583021dd898625fa8c623e88c51c5c72a225439b23399e26899a5e355a26e66099128a99a65059e4f238c88ce0e4839a23481661c5a4e240c8f522ee8c2a515a9b26bd945a7baa4d22309c363c6994a5e69aae8a0a2de1ff80c63eea26e40589da0c0887a66d868a18d865e20a9c7d1c5c8d2059839a47e81ca) (ReplayFast.packedGroup 6 0x34a838a0d98c9649b4d2b76e84be7714c970e2837e7588cc67739dba12e8dee0dfa7ba3318cc232c8c967759de2a3b946617e8ed26fb805234a4ed30138e4a247a1fe46292329504d2b12e837e9ee8cc6330a8ee51985d617e9de232c9dd637b8e4a325815e0449cda0779dd23a49dde3de8d763378d1f34a8cd74898ca74788e0119cddb6121dcc2099c4ba4968ca66d99e260fa84be7a79dda0df838a0199d8291b815e953802e0449ec69db933e73fa38679b9eb20908ed21ab889a32b8afe013946609981d642690a270291164638fbe9a4867287f8f127ae84863478c51329c4ba13284c276d9e166d780660df838a0579d6a91b802e953a76e78b8ca64cf9e1249f86ae36da1ce64c8cd62bf9e1d4cfc7ca4c1ceee1a4527f75aa76e78b8f168e19e1d496de0e79384c6474ddba1009e393c5cafe01382423b486ae3c551b735aa3a146ce396225518720e832e85948d79cc88d53c3c57ea2540bb46c90b68f4400702e800537feb1a2c14c4f9278c0292141e70308a6a07948ef8f78b7d07acf5a2eea26e49c8fb1068c10664681064cf938a4e19a9254383d20a7a19a09a8276067827a65381a2651825a058a27e20b83368ffaac21a198f26589026306902e657995a2ee8f528e69736a7a8ef61ce81ea23b992a23a8a6a2818a0e263899237e9936933a68a30a8bf23f2a3423ff809e8428f3123be27e20b933e096827a041994e0f4aac263c9962306938a0a7a19a09a82764e1819e40b995a409995ea7aa3fe1a18bba8e68ef65cd873a07aa7ee99a8f526a481a26518162355a2ba0be91ee19088ee2658a4e49fa585265cf522818a0a2398dfa2df88f32fca4cd23bc992056993507ad1b246d8d36451a3922c241074cf827a041991640c9955041c10607a933e4dc93766a4950107ad032544933e0a783d235aa2ca4c141074748a7223b810640c903e93891fe34d9392474933e09e825a6198dfd041c8ee37e81d207a81a20f4829e866990a6198bb6a778f529338bf2041a58523bd1d207a933e09683d20a7a19a058937e23b986661548ef29c903240f8b4e92fa4e247e91fe48491ae4238a0e282a5662d288ee2f5899623c804a07948f32268cae22e917a461925a3c38c4e3b488f14dfd1d229c83d20a7a19a058937e17aa9f293848f323c90454dfd1d207a933e09683d20a7a19a058a27e20b990aab098eaa778bb629c8f525ca841aab290f644090fa34d906a451a5462838ef62d28b463ec87261b951d3068991240c994907ad33e09e81a20f4829e866816207a93824df99426a4950a2a599129389212423a4d65cc41eb2988b924cf827a09683d20a7a19a0589df28ffaac2619a9de1a18bba976a5d240c902a4dc9916615991e6a495025ca80c6178a39a3bd8b0a474908a07a639b3d4a399974c29ea77a5da4cf827a77c8b920f4a19a05899264e59a92544973e30ea5e293564972eea26b3d4a26937fcdfa618939665a995637f8bba3d4a5466598ef689ae68a3ea5df33028c12655533f77c933e6465df377c933f4cfa9dd77cd33e6d6d95e40999614cfd8660a783d22ee8316068a19aa8aa26aac853074e5939a5c041a30f4aac24c1a5d22ed83d20a7a19a4e481a292593725c083169c580ea3d480422bda4254c1e5d223d8bb60f4829e8669392068a49689f83364c19702538831603a80422bda72a2df86ea3d4a7154c1e5d22ed83d20a7a19a06d933eab0936eacc9df24db83f61df93063d4841a6d6a42577cc3f677c841a4c16b331ce9305974d392acc93864dc90324e553930a7938a9749391accc3d20a7a19a068a4965c0ab22a77ab2f6579962acad02664669dfa779022649ab2740f9969ac8c3d20a7a19a2eeab1f9818315ac6d1ca46ba445958cf5291e64a3958a4a1ac5cf5291f6b1305ca89dac3c91222d8a827abe40e7ab64db3488a8a9366b0b3c68f1e8b86b07225a2768bd6b03030a34622481f1abfc8b681c6afb1de8fb1859c752674c262859598f66399d1671cd9226b598f66390326716af72ec8fb9abccc5633c8f323ea6aef2eca425ab9cbba04d8142ab980de8d69702abac29a8b66ae792c8321261cbb226167ef334a7ed35ecca235e6ae30d38fd221987ed2ddcb5a2dd8b6633d894a3576adf7b784627e06adb0f4a199ab5c42698e8d29ab4e68a3ad688b30aa889406c87606d901a2fe8c022928b760f36acf29ea4e193acf5a1dd8bba93a6acb178a9c16a1c0a2165843940dda8640890366a264970a8a4953c0c02600c81c13becf023be6ac72bc8691ab0c3369276abf17c989d48dc8b27ba460b48d81aaaaf976e18294c5aafc5fa17f9541619c87689f56e305689ce7868c055a5cf025a54efb3be96995a7cf2a795567304a81c13c0cf025be8f0a5b84f033bf8f025b9566f61996725a7883659b567320c883e59c6abb46390760344efb3be968daadc2a2850586720e9865aace89a30168bf11182ee343673b315a8bd61de73a6a39a723c2992161ad87659d884e)))) (q (q (q (ReplayFast.packedGroup 6 0x14f900277241833378d2e48990ca151917505fc4620479db1000c0b2058810e01f81da00040d33268d72074821e07f822e6fb9cda774810e01f8e72000c002777855227fa15e0fa8181000dbee736892211f9db201f810e6d39b566d487261608d0a99b84421b287061bb87021bd80ae76f9dca4498b7e1e78b8212690e643b911e0d5906e41e818205f89fa0e584823128ce20fb91de000824242982d2034448301a8d263ef8f727788cce2c3878a0dfa1fa237447f339846234ba63a71140db26e840277580da77343eb47a907d036ddba6d48d7203686561908e4a3a78516777837e19b80820e28366091882a33a87ca1ef9dbe77286d2380a8e210b424701aa20a91b40db76e848277480b207481fe736810e01f80da3928e9e777855227f818241f91ea3818cea0df866d036c246036837e3e78d66256a3a5036ccba036424732e9392036c37e052927d013de2e13084ba79b80da0138246100804a32a88b235c9dba775848277489be1e6917a462a1be49183ea195864607f8516736810e42643eb3928dba3f9950a778424701380b20369e6e78b84c212e824676e9dc2775847e75883120b183ea76c95c2736841e77484833acaa79107c07e0128caa246879a076aab90fadd620b184c276e804a32a88b2226808211683ea774891a4e087990fadd620b18eb208b83ea76f841e778a8ee19986ba57a441f32d8ee20e2a9790fac45a090869e0fa84ba02086ce193851610790ce446904e120866911fc37e79b424701380da79b807a0df84ba019a54e7af9e8602c88b275f83120b186ba2bf867211f407b12ea1c1013c0da79b9e2e13084ba013807a8709c0501ec4ba9a49582792404f12e9e2e1309e6e03689ba32a8d7276e9bee775821e014807a25c804e163a7ca0df94e29ff404f0369dd678b8d7232a9e6e1309dba01e896e77489be2448052087889a0fa9cda043824602480f20b782a60a69d6299d804e76c88ba021854245ea1be411849a090878e88b9dbd091c4ba78b84c276e82460878655091c0da7759e2e35c8caa79b84c276e807a25c9b522528b7e33d9cda25b9dd2014821e3928e9e77789fe154837e758831a091804e76c9b5e33a917a4788e0501ec0520879b5222683ea04080fa981802201e80960a89cda0df9db28b6810e1509d620c68d66013905e3928e9e7749dde27f8cea381925649490564148df6438842e0908ece12686ca76f878e1a549bb1009b5276e9bee77580520879d82a928656190858e26e810203e80966d9aab526ecd564459c09097c4026d49dba6fb9dd209780521958642040aa5e03ea6067608ea20c3815e025809a17189ce27883663ff48bf2eb8b19036de2e22780da79b84ba245891e1309dba0979bee014891222faa5e05748bf7749b520d989e25b8489f1009e6d199c38a2ca447f57c909e57a425f087822e70040db79b9e2e13080da1009db9036de6e10080d9091c21e025a4f611180fa0a9a35508fc4627ac40db3469e6e22c9e2e12e80da76c811e736824608f825e1549126777a66e19086f6087822e7709bee774897e11ca641097c23e34688b2190821e08b9dd225f89be628423f32a8d7214585827778e4e08f837e7778cde09788b222f8afaa3b8cd67778cde3498f723ca424779b9e2e0369db232a89b209185161609dde11f825e22e447f35c823f08f9179091c4ba052864108fd1e2498411f07f857e19040db78b8d7213083ea33986660479bee11882467ac9c4611f854614f80d9047c6663399e2e79b84ba087889e770821e190858e7368516195805276084166d48caa35c838a0d9837e758823e26c89be0579dd2047aa5e3a8896a2518ffe171423f021810e22683ea46788ba3b3917a432904610b823e0909dbe1b2868d163c0520878112981858e75aa84e057489f0148ce634688b212e872611782467119cda044a606023a7ca0578bb60df94e22a981bd199de6e097c04e0df9d61091ccaa433937e43540db32a889a0208d32489922a48c90ca314904645f90729928ae21e68d7a22f80da03582921998f4636c89ba2e3825e07b908242291ae0918a0a2f2889e2d44d330208caa2268d3234ba9d636c8d7a467917a4638f3e432904641da64a03680d60a486661d281ee1b891464215eb3339891e0128caaa74917636ca63d79bcda6124933d78bc49276d442b0208ce61188429784c4ba9c15b673a79b65760c0920bb80f175ac586a935c0b3a7894a19b8b7e1059b67a9685c56d7c05212e8102a958912258815e77389b222e59439858962934810164cc9565ccc8d603d550b4e48f9e7ba8f294e4cf9e1e253834639076036537f45f91e622e8db234b533f76d9dda1319dc549fc06a236a1aa717526f339aad5445c2fa1e250a331e8cc220a8f32309834270c509b92284993efcc9e3de8d253dfcc7a3cc4f1333484ba8734ed301b84ba7164d2b4028c9738a864119cc6727a28f8a7af46733df8f7a7a14487a3f8c3d099c26612e848619c9b52) (ReplayFast.packedGroup 6 0x53783ee1b9a3b22ec8fae3d4a27234b866a5f093324cba68a389a6a23a78e8e60a839617781a90e5d5ca60696fe0329832414a61605298220e5aafd414dc7a3f99c75413c3ee1b9a3b22ec981a3eb8d2e572866a5f093324cb81d203096fe04085e2393a68a389a6a23a7982a29a9c6d411c0c223a817229a81f28ef8a0d3ffcfba2ea8f313efd1b28d14f3f3d48bb29468fb91e5cfba8a08e4d1b9c79606a96fe34b95ca5f4875a19a97c20fb87ca177881a7d08f52786882a933900e898886637e8e2620b86e50b2c7520b24d2f39384823d483eea6ba63232d8bba19a8d2a5f093324cb86ce8aeaa968a096fe5f4a7a63898ee234b97ee3cf97e20a9871a9b480ae9f54f3f1b2841a1cb865e23c9fb934bd6fe5f083ee89897e223c81aa106872e1779fa12cac856a8f495330a89f11efcf52720a4b6403466b34a866a0fb932e4cc8e4e38a84821b3cf529a2a63119acd2a39386ce19a96651b3ce2a21d9c82120466b19a848312081a919ac39293b8e2a57293324cb83ee3d4a68a3ee81aa2e08baa34b43ef1c996fe19a8f520fb87a61ef81aa1f28e2aa0fa2ee8baa8c620b8fc23f2895240c88064cb93325f896668a082962ca8f3e1b390ba072a3264588896172a9063b194de2b1981a032a2c12cad3324cb97e2925882a1a297d21e5a9c9254cf528ba882e8bba83e5f9966a0cba4ba42d91529cfa2965f547bf19a8f520fb87a65fb8d2a5fc46cf8bda4ba56f466f7e99d321509ff90fbc66a5bf87261b38776898882a06a8f3e0fba8aa5f197d65fc87fe20d889645881ca9e4966a19ba21e0ada0527a38c0219082120f343ef19a86ce1dd81aa3cf87ca898882a1c99032254932e4cc97c2a0897ee20d87be0fb98323ef96662ca832e27e4fbf3d488728879c828148bea3008e1aaa592963ea43ef5f4a4920fb91d91efd7d206a8b822ea8fa234b983221c87bd3cfd5ce40c95c91b3c6ce19a8ee72ee87791b3c66a23c86ce5f097c634ad03206a48f399b88f29f746cf19a8f525bf87261b3882e34a8d9e21981aa37e87ca1778e261b990325f9966a60b841a05e90fea8f46e75f8966660a841a0a58b2a159910243ea27a41a91460ea86e639ccbd64704d2b1b3866a3d496fe06a887a1f285de39c90325f997f21068ee64008e26386877a20aa73e34a97d53b9c1aa40c9b623f297f25f981aa20aa73e3b997d539cd6fe06a85de21e97e261197ee106880639ca4ce3f2882a5f48ee71a2a41139ccf524008e2638681aa61197ee20197e21de882a5f48d2b6e69fa61978d2a7ef83daaa2aa011b3c66a5bfa56206a86ce40c8e725fb46cf06aa562966882a1b397d539cc1aa20da5625f89846106880620a9fd5393c7ca06a4dff2bd8aea2fd91d534cc5ae99b4d2f5f497ee599918660c4ce31bda66d335c2fa01c8981314c29e0f4ab1e8664c4b2e68292a534bcb8df914a2664b5345086d92cac16205a817a537982a389a7aa8cc8bfaa244ae30bf82e22df4aa72ac97bd282ca8a6004933305893127ed326225466b19a81a926ec32e85a495b2e680be1788a7205c81f2420908a46b92069734953206a73e5f2489f2e391851f2c7ca611904261247cb40baa851efcf0a83746cf5f997f220fa73e8284673030a7f28d1466f21c966919ac48211f4667225a2c6938448340c9026610447f611903e61343ef45c88950fac26237f43970e58a628f843976068a5660542bb3038c39097e8f2911412332c8e8e379411f01f891e035a56a30f410f35f8e960ae40db0ed8122a6f81c5013d896634903263840475c9970a40c9719000c4ba3699e2e130804e000889e6d4933e76e9dc2773838a0d9837e758882a01187be1ed824676f821e052869e6fb83120b195e636d95f5011cda6227933e12e882a1e39e2e00084c276e9dc20139dce0df9d620d9838a6d48d7209787ca09181d208781fe08b9bee7369126774807e0b18046043811e1269dde43980da41b80cd097c89e369933e12e882a0d99e1a1fd42432778951060ccba92640db11680da1609db1047c10e15489fea918499036c4721918e9e77540d3160a64d000c04e78b84c21318da612e80024cf840a7a4400310080da3268d726d49dba773806a034800277489de057838a00b810a0448116736818219586423928ea21459dde337811e772857a76c808611f8462244aad63cda5f1060ddd26fb8956097411f4989252438849a1e3879e4c19dbd000c0d201a9b520009bee760811e76c809693d80fa0c3893e05fcb7e1c1a809047c6421639cda195806a39c8a4e6d48c9a3468d72369811e48e922605f8912040aa5e03e830e0578026aad838a0d989b20918dba3b98eb62298e163338fe6778417f0218ce60438516229817e10b90ce43590e247a849a9989dde1629dca3ef879e7789dbe33383fe3b88e1505fcce63498f721b2877d047dcda14591e238aa662777400339c80d26d48c9a35c89220009cda0e28366091817e0479db2060a9d677792264329176)) (q (ReplayFast.packedGroup 6 0x48ad0324a951db40c92bd44ec16e44e51c346182be46cd3be40c93d9468cf521e9519f4c890324c351974d290324da51934c090324ba518f7899e02150851a73f81fe79351873f488ae2bb8342601517f31f8c863238c72318a6e5452dcde7388546740514310685ce7e4513b05c92dd270cbb69b442bf0af8ad60af89c240faa692b5d41252049c350082be50446c721ca21e0adaa410afc2be27086c644e941a30492c645c8a728c5921242381d2006802a03c930e02fa1b64e8914a4d28406a0f940a2b586162ec81f2450816e4ba514b05ca92d44ec2be500512fa6a93552f7d2da03094392cfd46246294292c7c8ea298a5c91b8d14a97586a2a4246c70af92a605282be50093ea30391722cf93e229889c24b18c325068fc61b192ea0cba31647e81ca2f7a3f237e882e72046c70af941a50093ea30391722cf93e22988f5227092c61e38c7e00d8c7200aa2fa0f593a244ba2ee4d284b611286c636d814606a46c74fa88ea22986c69b1949a787854677e46c73f188a62ea9f8e3098b1e4dd8ef6096880e19787321b186e23fe512f0af93a21e3803e321869650693ea45c94024f88a6231f8c625028de22b28daa82d865e4dd4b3f0af8c7e3218c8e31c8c624628a052cbd1fa0ae4b0331f8c863238c72318a6ca4e343877caa9ce1adaa8d0d8c3620e149c32c089c20af91724a98b2e0b492e92cbd40229c88a60cb8296213a51e7ba93f92c0cbba0af8aee22aa6d24e840bb303899229c8c320cb816e02e932a2cb9191270c2be45c941a270814a4fa4a079b29409270c9925008a562298c7e3218c8e31c8c627ba93fa9b2a5da502829e70392ea27093e10fbcf52a3142bf2cf8a060fb82be45c88a64b4912e264948a9d392b240b947a703942e29489c27ba945d270cc1e2b788b62e297ce46891ca2708fe62c0512f0af83ee4b48b3e2819172511814a4ac816e2ee832e20e8aee22aa6d24c6948a4ea873a183880627e4b3f0fb82be0b492d1281d2fa0fbc3ee40c93022cf903220e832e4108a0644ba51e0a2a5d9281d1722938a6229c8a0650ca6f64ad512f2299eea51a4b3f40c82be4b646e344e92910fbd0320af92da0b4c29e97642bf1b890322e68c863238c6231f8c720afa6ca3d49492281a2ee46193b60a4873e0fba07a93892028c982d209893990fbd3b61cf88a62ea939a7e3917e1ff865e3bd825a1b183ee94c46e33218c8e3188c7e31c91720afa6ca229947a2cf948a5178fc62018baa7e38c264508ef62c7938a3d4a2ee4d093aa0968752197925e4d7829244b913e45391ae1b886da1ea87a22d185422f585462844b3f5228c863238c6231f8c720afa6ca51e8f528bb91864ea92224e24a0745c8a62293a50e50e42bf46590324be919640b903245c947a0af8a4e943942e29a8a524ac814a51142bf465902e40c917251ea2f642f908a46e90ba8c990b60cb8fc60b0803600a82be511814a06f92b20f8816e4639cf62af942d0afcf5230c8992307a70e464945e2cf8baa28182be05ea83e4d751974c0a2f607291fa0cb883a31f8c863238c72318a6ca0b0917200d802a52294922e682ba512814a06f92be05b91950aeca560ae519752281d229c932a34a83e2512943a2af9cf5463c28e05bab01462cac6943495322988ae254518721c803600a82b68be81c2a89517f229a6dd45dc3d60e351734fc945240c9459452e5d6768869e7d451433d682b69cd51373218c8e3188c7e31ca6c9383cbf22df4e0ba7c8c39311ce0a3118e0d449cdd69e1511f334a401446c3b2167a7f943fc29294150ef9eb8fa9439c112a00a585435d0d656880c25c350d702f80c6574509f3c2a545426dc1a1149ed5421c292197a2d541fcbaa869507b0a7aad941dc752098a3ad41cc8729f1505f3e29cf9414c72aa9d504f0ec81c53d8dbea9f54e4f2e288b629488ea4654e331c684161594d2b05ba646a6e8e311f2cf5634f8fb91e5df467c6844e7b7447f0a391a50fbd13242a439734a879630283960fb933a4cd81aa1f2847e3d4a2ba607904e3bd8e4e5398c2e2a591fa47f921207291ae34d908e3d888b660990521b38d9e9a295ce5fc8fba030a2f62d6966a8b4a2ee60bab125f1505337e8e2638a982e93997c5413cf520fba2ba60793364ce8faea6ba6a29a2aa965738e2638a96fe1d9982e5f185de4134e4f0e58d2a06a847e3d483ee1f2a2ba60793364ce8e4e9a8a68aaa58e2638a96fe5f5982e5f185de1d3904f298a045393cef60e5879606a87ca11f8e4e20b8f520fba632573905241397f1414cef63d4a47e59a92665f5504f1e381aa5f5a73e20a87524999e7a0f59669393cf5206a93364ce83ee8ba900e95897c65f58fca78697f220da2821ffa63282e87525734d7b32d87bd1e5c39660e93364ce83ee35e984e3d48baa89c8f1a1e54d7b34a903e06a4d2f303a4f134ac39661146e70128d79120ce1236843971208d2a0e542bf00a803e0afa73519acf0a098a4921cc91350e5ce4e5bf904e) (ReplayFast.packedGroup 6 0x1139b6e0fc9cc26ee84ca0a1a9624e39bb66cf8e76339852e45f42876db80664ea9ba26ea88862ba8af66cd8f820a19b4a0b186b25784f832db8b560c7836a0c84e572bc8af61a49ba66eb93b62bc8af61a49ba63959b366db80664ea9ba2a569bb611b93bd395dbae6db9cc2019a9624ed8e566ea93aa6e89bb611a9b6e9eb8f81395dbba6eb9b6e2ba92924e8a1b26ef9b4a6ec8ff639553bf6ed80b26db8b662d5a1b26ec8982247972d4eddb6e1a986aa6d2a7ee6ef53ab6db84f271a9b6d4e8c05a2ba8af60be82854e4c532a364f2f2bc8aea32d8f9e3cb4fb72fca845035c07e07580d53e0dbb61c98b6a2d59bbe3ed8f825ce538f0148aee2bd8112a2e53832d58c054dfc59e413479307689be1e4537b33a9092a388e054daccc29e9524f1d99739084ca962a79a9904ac3b2161812a084924e8d7887a3678b6a3f4a4c228683420dd8c051f7caea9e7412b08483b2161924e8d7a83221783b2084a4c2493858619483e20a98bf2288a35e4d3812a1f78fce3f298369c9936aa8d8d160448f0d4dac3e20a993323159c529c8534f00a803606e533736788792e2cb8a8d453075bb90325be53031be86fe383524f084858619485860ec821293093062a989aa06e802604a924e3d78f661db93014cadac640c9ab94c1c3b2084858604a924e1dba4c24028bfa3f28a3aa6f890200c86524c0ceb64498641493e4c216182123898651471d1c62a38a8655551c75538a9e6a54aa72dc900628e4a2f3d98f5e44949c72d98a2e30141ef2a09cbd04ac3b20848586930932a3ac8e9e4c0a7560f8933626a8a2e9fe8aa6a8b83b2161932a3a793362fe91c6084a4c23ac93020588aa6263924e172812a4c1934e305ab2e9e3a4e247f9212457908e27181ee22d95054d8d026657535f2a28fd607b53576b99aea4099a454cde4c24ca8e9e3ac858608483b24cd534f6539952249968d4cecbea40253032679335493c3b20848586930932a3a78aa64ce4ae749393022b99d954d2da2e22d9a694d0da3a22d9a752a9e7562ba83e29cca4d22ed8aa63b6a75d4cec21216183b24ca8e9e190a756a56933a4cc8826748885e3678f2a1dfa4a60e1c386aa3a9cd4cec3b20848586930932a3ac8e9e21ea8322fe9337044a9bd04ad32a3a78eb23aaa4c216182120ec8d4a34f8129368d9ae65f902666a49a76939a464089a5104ac76e04a81baa6f8026269aa3504ac032049812a3f68da2a8d5333008802e06e532f40e9026659532b16182121944387aa483854c9d95622d992d4c1d90e64f902664e53034938ae61ad9da1490d05649051c7a0c88791f7cf6a21e47db1f787d91e4c79a246a1a247187914bcd2f217a861a63452f353c85ee56152b74ada08639ba08d4adce52396a0811fac34e1fa52a7a29816a95f5197465935d4a7d29e502934a17c92a54a7d29e4d885ea4ad529f17b861a4a752ef2de9851446d66e61a418b23a81893c5c1264464caf32b8f15393cc1639344833f38481282cc0e2824d2b29a8d294b8cf6a977479b32a879928cc23228c52df05b9435137c4de8784ce316b8ce1048cd7e04852cb07da7fd3b6cedaa8349db16889d91dbc8ae1db5293016a7ad49fc4f2870413304ca85112bc13212b52673089c35498e6ee09752079bc825d06ac5ea17581a9422c5967148c6a98b433f365833d062cb8a062476fa52825d1d8c76e1d850833d58cfe98c4fd7420908a07292062ef467f3f5867d497c88287940d302580d148cc06a23889ea96397e916cc5b298d51df7d284627b451db638985e63295da488998d470ddba76c84521139c1546cdede7c684567e0519346491b27eb846a1199c4d46cd19270f9fa211b9fc9464d19246c84521159c9146cd19271884628125193113845e1169c71462d18aa48844e1179f1d462ded27b3846a7b84f7f3168f7d45fc61e874842145cd1727818526779517314c851a78a513b8cf8b7a8c2501b390901944bc87639081b69284b3f95ba22e79843a305e88460e8425f2cf825e3dcaa692cfc25e3dc94112b5cb7a91f42bf3d08292477425f2cf825e2b582be45c93ce44b8862217935e4be93aa0a5817a5008fd23d491865118992a4e90be46ea75a51ea4762938a52943942d44bc25e0af93ce9588ad52cfc25e0af93ceac58ad5097cad648c917e0af8ad6470913a499918a50982be45c8dfa464825e4bc957e4bb425f462825e5088b9250982be45c92623d48fd244b425f462942645c8dfa4628b3e2298c0e7ba8c269b6825a46c93e209792c546ccc0e46c91fa48091ae8c9a4468fe92ca4de8b321d4a3ad46ce31640c92d92cfce4a46c91ae47e82ba9388b922cf51b337e918a911a8c238a934d464d3c64f08b2f2e4a44646b8b2d44ecad60af9172476925e44e926646c8dfa45c8f5291e882e50d9191499dd2246c526346893c544ec16e44e91a24b8517f45f940a40c9491497cad648ceb1648c82be4f652330afab1648c52472ec898148cd0324ef51db47692a5))) (q (q (ReplayFast.packedGroup 6 0x62dd8b666b841a5e45e07781904240c9aed781dae240b9ae977ed9e26c4902e6c65de766398d210697a528fca3e0975ddf34f8ec5768d02e6585b9b6e69a1175fcd56a215d7b70c8de575dcdda0e5566330c96616ebc74e6eb5d7329e8665385c5d2496473b1ce97461d398f102dce1622b80b60975d03183866573fca826ba5cfb18385ea5c65cbf05383952f6cd562f65caf3558bb22f65ca76f0a7de7e85c931c68d0f2df8d0eaa052733ec92723ee5c7b40c996971dcf0a6cb5c73389a379377cbd21ea4dcf3778dcd71bd0325625c6b47f82b9406e15a1a343cb3da88729b342b321d83ca95b825e0ac43cb21d901a06d8b7a0f243c32d78b620f05c633f3a9f5713d02e6cb5c475f5900970fdd328c39ff970dc86685e5c0f40590122deaa41702e47e2198b7a8db5c07219834e1fd5beb1dd825e2ee8f523558f9e8a0a39a2bc9bea88b58036009df5700c51e1445beb008829a5f65bbb6ee9e796efe1de14458a314498a16eec89278e5bb72a586654b4d0324b45bb305e8a6296a4b1f57b872a57f43a305e8b1e0e8534f22b934d6ebc5f622543c34038c020f04f6339ea059250c9423d85bab98093a96d8cc6e6d844ff13f839547ad1ea9335ba78c6a4cd1cec73a1ca97356e8d02e563461318686125335b9b40b9a196e3e9e663c4d7b89b84969b5886e35e8ff56dbcbb23ea5b6331e8e4550adb6250a54db264817a5368b4a91d564b41090325925b6740b96456d8d04240c96f550ad42a5bc5a1f41090326875b5f6639b57410902e6735b4f2fea4cd6d2cdb20e5553b54e8db26c75b3f3d49b37983a6216b7e7722b45adb9cb84b1621ccf23ee55db576988512ac4aa9335abb1069ded003c00e12d5a9b21c95da8874dc7371a25159bc5d259b5a73292825d693cdda3ae5a438c88b7d572da4240c95c9690db2240f9a75678e9b640c902a69b59ab66a9a412b5cad68cf44a33f4834e219a47e128a1795f2c0ee5f259ab6b690326b75673a12a4c646f470704c87d91c0c7061c08f61271c0a62d98c0627196714c4d29a4c48a964c54e1f387a8f5580c54683055b756d924d56ad6021d4872a56a56035d0873256b55b71d887521d395b5065ce260f581954dbc74e1ce936d065c1962ae8a428cc8bfe67855f31d89601493c76257c924e648594f6539f5d0c3c30eaa251cf05080ee2ed91ce8a4a76565bc22a7714c9f3278f7a50d5953807853a74a411f012811d610c8ae610594f7bf84be7c6593b7719dba12f9db5632c8aa22b8a3a09758a30e5986baa6986a12f84ca7c1586b7c884c67bb585f04684b1614cf9e3584b8b3058b89610c8aa610825d385ce2e0978e15613cc32a0b584b14b9f95611c6ba77858432ae8a3d60ad82a7c3583b046a6a90acc19e0ac58330009dd960bc002789405b016a6929538fad60adef21309f4d609ccf6358581f1a89b75606c32e906a4b9605c8b629ea4bd604cf52abd580776c9dd61179dc1600ddd61189bed5fcde7a6fe84727a64c4f3da82b61c78c4e16c83c901bd7ee01b97e649297e901bc06e5fbd7f26009e5e5fb86b676fa7ee79d58031a8869a1a79ea6771a7ee75e57f379e9e5a77086a61aa9d769fb9e895fbde5a79786b275c54cb53494ca36a94d55faddc677086b275857e77719de21ad9dc101bc06e416a19e004a7ad01bc06e9f98c5e10357e33158c6a96257d72fe900229257d340c97412c9c8da2c957cb2eda4555f1c68aa788eeaa6b57c30a783d20c5566f18185f65c7511b59b911a5f0884a21596ad5f0d96e5a8573b0dba139128cb6a128572f2ec8f5290f47eb21987e9049c126070570f3a590095a9c8c25a998915bfc3fa276a6ad308cc228da56e32ea8b7d5a9d8d240b98d95a3cbb225e48c3230903241098e15a1c25e9608e4559acfca3f3a2e296256672b9a7e60e155eb72b8fe672955e70fd83fa16e55db3f28fce8b7a5892d4c72e197884a1068b51574c4964e953c79fb93c5573cdaa69e55cb4089a7156fc65e66255a340899912c6cbaa2c6534f22a825e481934e3898a49560d02a67a4b1b2c68f1e3ea557fa81a175542cb6250ca3892c6ccba32d8b19541cc022fa8baa89c8fba33c9295539c4964ec54df6bd8e266c7549b2e58b866c854832dc9015518c01203e545b18f8395514d0325a4543b21188365a14d1f3268d6e34754370218ce614baad550cccb63ee51eb125a6d647a542b40b96e9509eb0a9f15423341890d504cbae96553f340999c93bfcefe3c299bd4f6d0325a953c786c8cd2a5e53c301ba9594efc84620d96b54edc5421549fe54eac512aa683954e8d04266351eb2fc82a61dd8bba89b8f3e1b38cf607a517f719846281750f32bdaac53fdcbba8ee44a716584a5108c5321084957255a3f53e0c53a18844e7139839539dcaf22bba4ad395c6f616aa6692fdcaf22bb9811108ccea108488743c91ea38047ef016840d0a1db6e1009bae2fd8bf22bc8af639587ee1fc868e1b2870a1ba9b8e4ea9ba26ea8886) (ReplayFast.packedGroup 6 0x30a8325033c15a0e5404b012814a0339f5e0788fd9033df1201289e227389de0ed80ce1449f6a7d89f5a18b9d11033c9e227389de26c814e0339f690edc07e01289e227383b67da85127d99d1235b81d614e86227b58cea4349391188dd1214e9f662779f5a32a89e226c9f6635b9b820e593aa04683fa0c98592979888218a910644291e246a8c4636e89f63f9825e7db8cb659a45137da807e4ea811a0809b827d984a635b9ed636d8325129c4a698b91220d39cc90edc15a01240cf12e807e4ea811a6e09f667d68d6e32a8dc248e90de43291124e48f824979ed67449f5644885961f683b6144404b4ea804a03386227c48e5e7da9f667d89f5e35b8c9a3378922398922643291e24e49ed64229d1214e89fe38146237c493aa7da9f621889d1218b9f5a01a996e9ec46237d99f6232682029ec806a7d6891e39892264329392188462f2478ca1188d08a7b540cf0128eba4ea9f120339f6a01f84ba1888ca67d99f627b59f5e326892239891e6444925e12e811a051862e448c596a25462f18b81e283583b27a540cf01284ba7c48eba4ea80ce7da807e4e4853232990ca5c79106167925e7d540cf12e804a0339f6a329df6601f8d6e7d89d12337853a3e081273299105033d3aa04682020339fe66f68596028812606e8a1a7a8910f10c9c3671840cf0128eba4ea9ed61659dc66e0807e4ea80ce7d585360134cef1658ced18bc62e789982133bccee5db46234e48532432910618881e27d7404b7c4804a01f8ec241bd7b65e990325db504b632811a32e806a0609c5e0b1a7b285f8aea08e813210c4fdb01f8ec253440d707881d6753404b035804936dccea14590d25df44330dd835a30142c70fe8fda9ef40d77c49f6639f9f667da8d6e33a939214c90d1012c04a035839610ca0628198e520b1978d10cc07e0358396012978e7d982c736d97b5035c04a0b19f1201f814653481d6744407f39f8e6a841404b4ea804a0e59f127d99f6a7b58cfe4229d1214e80d665b807d035ccfe9a684429a991225c4802236d843101fe7b2002a83e111404b0b19ed612e8e4a09093aa33f937e14585927c49f667d69f6a744807e7d5a13e35b8caa0128882443904a41b8fe60359f6e2448cb6614613f07586214dfd3aa9a6811a6ac42c74ea912a7b540cf16782024df8a1a0dd835a1f6851101fdf127d69f6a7d09d12075804a3e0807e443906e03382c6765836a771610b014821e760457715d8d96837c4d29405e8f025955916bc5ae5a14ca30128ca2035a56a398417f76080fa251896a05f555b01482229a0507741d82132a282113e0c1d63e0554f3e5893913dccca13da68d532ccf2901507741d8a86556507755a8a925534cef33b94ca17a861a5c74cef177aa092e3d98a624841a5da4b1f2c7873e7a344272e39075022ccee022842582ece267485e2fa09976a69e85e6624534b4d29a45185e4ea72446131849e2e69e86165da4613561861254f5c0f21d8e2a70360b7014a7c9711cbb28b9434b3899c4506bc34a06b923e5c08be69c060a312e8655559ca7e55956bb528961203195ad53bd4ee03294c159dd676999816a05e953559dd4b25ae817259d55bf56f99e96d2cac64735b37032955558ad4a6031962904bc12e12d583f3d4aa126cd4513144a6fa87d9cc9608d58e5598daa5614daf36b9b2a6d29ae9573d5ce6914daf36b983e36a9821823c0027a74daf36b8db66b86087a329d7936ce08636b8db269460876a28db66925f0f2eb9f0e8c1575f5d794c6032952d5d7c0c202f975d38cc65a38c607b7a88546785604b409a7e1811db2a631e4ee686579f5e785de631498f263a7a97f2c16a05ba86d598c5ea5985fbf40996f1693c6366935e5b796958d020cd760208cea1519faf4348425709c4ba7099dc57e4c5d218094f17e0d03a7d3d0266ca5cfb73e94f217a85de5335f4b1e285b21c75eff13e839574edefe42f5c07174aa755a5c17274e4efb303a4d9285cbee2854dff3be9695313c872313479301287912f8cbe237f52ef2db92ed02dc8aa02d550b3f49c053c5cb7a54242070818f151e6c04a1e6424301a82417cace1a3848e260978c9146fca5246f5d6b0829d697c7cafaac34cd70bf8cd57c6d8caab459d32e399d1761c3deab9452f14b9d85285cbe62854ba33d4a13d0afcba20af40db2ff80d93becf723be556305b95617c3cee25045f0727f855e4de5eff46e9e61425d0967985eef0a88b7d7b8cf5ea3156db21d966959fd8be59f81725b6566305a89f92d0c1ca5988b428a843a32e483a13dbcf6ea395edf2888b7d7b3d0326bc4a2f3898aba3678a2e3b05e632649e6102dcc6232180b57afc87638a81927035a7322a88ae69c566b59aa34d2c9cb222c95eb3210a3717a9c93e03e5e8f1d498f17a2c25e2ae98c97a1cbaa3c78d4a3ea5e772ea8fa979bd06647b5e63294a40954ed53a0e55e5fa81a159796c60e5eb5e2f186a865789d0328f05d7f2af9d7d787c5de56c426f09ba729)) (q (ReplayFast.packedGroup 6 0x389825e3868e128d296fe576496717485ce25945130128e2a01fc07e626433f389825e3868e2a0cf446b14484690cfdf2a8c695da2bc87060cf4a1ba268431273c9ce74a851a74949cf1489849081dbe21489c55077c7de3ca40d70359c9e0779be101fc07e177820501fc46a1788965012cca6273807e0128a1a30aa0628198e529339c823f2882e1b4862e1c993c60528f5281a8faa3f98bb22ea9b2a6a295966c79bb66b04ca7012807e2738a1a818a066394a4ce7208bea3f2882e3288ca618b87264f18f5281a8faa3f98bb22ea9aee6ca9a8a6b09d726c74ca72fe83f232fa51a8c6a1ca33ea0563298a3a29282022b64ca72b2a05a41889be6b84ca35028a67524903251e4a1b273807e818a066394840d278d0b28c5440f103885a6c990326cc49cf012851e3ae43e70f9838d25bc206259d76a08197764089771250ccea7eb4793019815a71646d769b961e6a29222647407f01f86d61e4485b40f9f811e4c14a05686091b5c07e0128eba1b4ccbe056a1cd18be4ce3d48fca3ee8fae2eaa7d1189e31aa0c462321ba7c5165cd16907453b69ca6890f9ca2260da22501fc04a14b85960f9804a3ae807e019a862188853a3d48bba4a48fa9188c0f29f2a67a022aa0a5c745c33eba4ce3d48fca3ff45970f9a962012459303e81022eeaab514ed7b2108860e10343e701283e614bc0660519c59103d03669e43e7103804a0f9852e14d9ca21159c4114dc46e1149fe1108d5965619022564420708197aa40c97b9103c422012806601f840e9eb852e3ae85361839e2656145375509a8a57a846e0759d5114bc51e0124513129959a40f958d129d02671b446b5529546408953d119dd567529cd67579d3e3f98cad103c0661198066395840e315a7c6a334467a56844f1139ca2119a0bd113c46e11a9c89108c04a0f9c07e1478eba41b4207409903e5eb41275509a4a2a29a79022d9521498522756404b7c4804a01f808a12e85fa04983e61089ed697b844e7d89f420819f666e093aa1298ec256195964088fe6a578f9e7db44a704680520788c2a760aa4a273955a25b809a0238b7e1708f961f69ad9108c08a04983e64ea814a025805204683fa03c80fa2eda84e097804286197022bd829a095a80a299a7c50f9c0b212e93aa0818511049c3e602293aa012909a0909c1a1199f4204984ba6e08c2a771835a10843e70229f6a4ea804a426824270684667d0812633f84ba4229d127d983e6771822a7d787924129f590f9c4ba9ec800a9f18445022c396056839601f804a0229f660f99ed697b844e7d89f4297f9f5a1299d1214b8ec214d9f5d129c05207d808e18b43e70229f6a6e0805201f804a4ea80960f98eba7d8846a7d0817e7d7853a74489fe0778206129453b025805204681f61659a8603c9122897a67e12d453707789be051956914bc222556896e02681020be83022b3a79629244a703ea17e55c417f0258052088817d0f9d3aa99d8cfe99785929f1408b7da804a426824233f93aa44a808a3b09b827d99f5e7069d1211987927d09f5a4bb8cba060954e3564243706846e7d8408b012909a01f93aa02283e66e09f667069d1235b846e11981d614e9f627d0824233f92ee25981267d69f5632a8882189910644291e246a8c4636f89f63f989427db8f9689543e7022804a426807e4ea83fa3ae82427d99c1a7d69d1235b846632a81d614e9f420499f562208626441910a47891aa3118dbe27d8fe60979f6e32d95d9049c5929a7408b012909a4ea811a08085964489a8602881c211082b66e08a1a31a84b6216910e853404b7c4804a4ea807e02298ca3b0812670683e67da9b827d784a6a439d1207789fe0529571129c4ba014811a0fe808e30a81e2861859e108e17a48643e703381250ede0f20779d55049c04a4ea812612e851270682070869dc5049c08a3b0807e01293aa0e59f6670681460149f6a35b9f5e0499d1207789fe7c1956a55c9ed626fa17e02597327d641277d782067b583e633a81260ed42077d785960ed85367d5820677143e714c85367f5820677d43b762c94f62a298d1022df6a0ed89e2273807e01293aa046852e12e9b827d99c1a0148222078851602283e67a39f623288cde7d08f8a34743e76e0811a17087da9ef832710c9dc5022d3aa04684ba6e081e21459f662779f5a32a889a0888d6e6e19b7e27889ce26c859e129a5e67b583260f98cea3809f624959252347905637d91aa3e18f763de84220228dba1b486d63f78ed514bc0ce0eddf6a01283b608a82226fe43b701293aa0ed85139ec805270643b701f804a12e81527d99c1a35b83b6744853a1889f6232685127d08ca27b5909214b9436433902646a921d328c09618bc0f218ac302771462314e9e8e25b9ed64de89f62b343b77d98d6e12e807e4ea83b633b9ed633a853201381271679f56049925d0edc04a0ed9c19187ccde33a9fe1144ccde3e28892876922e18743b7023955a3ae432725ba605012c04a7c441e3) (ReplayFast.packedGroup 6 0x8b8e4a1198f721538a6a14780469339c823d485fa1878bb28ae89468428e0d187cace03e809a5f545fb1479c2e7d88d6e1878c9a3809256494835646a90e234985fa2448ab23cd894e2479c5687b9be129ac13a054822e29aa65a89ba4f529ada729339c827488a6a3008ace2ff8bb22b288792ffcbb20fd8cfa8f78aca419843e10e89823158f5633b4acb3d686f63ee455b7159caa1549be1153c13a0368eb608b86d2720855a04a88fe1534ab33f99f6d25acaea5b8494f8399c9a1189fd923fe07a77d454f6008045119c13a054804a10280da3ad822e25b989aa9b8fb6153851e0fd8a6a2b384663da82ae2ac896a34344673ed804a172843e10ea7de3158c6e3d9802202a88fe2ed894e3c88d9e1e1869691295f2119a00a154a0c12acca1a0fd8fb641c8f6a0ab86f63438bb60f897f129aca1a0fd8fb629aa8323da82ae5f58b5a3434a6b419843e3d98349286cfb69f190162d7a7dd153c04a626896e04e815210280da3ad822e153812a15698021b4e6062acaa29156e66a41c8f0d153e7c699a854e9818ab2a93454f70b86d2156854e7e546d38369fd61189c9517ed21e7d8440b102804917cca4a4918acd102c4d2046840a120c56e93ba7be404440b0368eb608b85f9036c0da18f8396089a08e036821e050813618e863e3ac98ca0fea0de12ba6a68648c5a31aa68a0d08d6236787de2d78b72984424722d9abd06be68a11a40db7d986d217c8eb263280da18daa1a7d7a4ce3ed900a404846a2d78b723d78586291833ea4a84822f98bfe91b82469df40db19086d217c8eb263285ca054a4cea0c900a404896e626a69a2d78b7a2dc851e036812a1029df61068a1aa8a92ca9f281ae4e9a9fe4eb4a1b054a71e8ac878657c9602802440b9a6989a25b818277d841a1028da11b4c5f217e856e40445fb134864117cceb22fe85f235597be3538d4217e86d20fdaa1a18d989a3c0851f1479fe67e5855274946d3632a31917ecc022fe8bea36684d23dd45f33ac818217e83faa868636102935251092aa5078a9617c45fb3ac98caaa58bfa11a85fa7d7833e28e8a422dc858640545fb11a8fd23f391f62fe98ca1728642626815204e85f20cf8a3a290a9be2d68b7224195c29819072405812a466878657ca00a83085467f045f383da016154854675395c27f7451f14793b61519d59147e01e1579d29102df5e26f9f590cfdaa617e8a9629a9ac9049c35a8628965012c51e0cf804a7c48f52102a0628178e6e01990ee2ec8baa86ca0561e4854a04981460e5953a36c88b63ff454b7819a4914bde066929a5240a9a45049c1262b68f61049e1ca2b6a056049a059147c40a0cf804a7c48066329852e1e4a5f5102c33e1479f11013d06e013841a663412704989be781404b0cf804a102a0621038e6e8178e627c4440b0128e2a0cf804a10285f21b4a05e3b2989a25b8d1e7fe82220809c6674c866e11c854a80f8ce281446d317c840a051a1c117cc40a17ca05e389989a25b846a3479ffa1b49d3219b854a05ca0521c18ce23e2a03d1b4c5b2a8a9fa61189c6517cc40a6f185f233c8e9a32f86d23848e26498a31a286440b6f193aa1028d9697e815a3898fd2286c96678e48830769d311c1db0e69890326bf45fb6a59a9e4089aa1003e7ae0039bbd17cc3f20fe93a9102d3aa3659ba904ccf1a89c412f04c870604b43b77b584567d8433f012833e10283b5169d42a5b1442331b8d02abc440b102815a055813e16991a238d84b2108440b0528409169c15a055a5fa108dc5a4ea440b05683965ec85fe17e84210edc8820cf804a0ed85a63908fde3d481468778396102a1c27e38a1a3ea906e2ec85f62b29a5e69b9a4a8389a31169de2e23085a641b85ce32b45a7410902a17997750edc04a0cf83b64ea85f23908ad28778ed641b8fda1839a8a049a0f23f9a0f90edc04a0cf83fa36585f216885a63908e3e5a18ad23b5906e3f6860e0ed9a8a0498fe6a45a0f917cc612230901e41085e617c94c5407d06e1788fd93ffdac240c9ab53f7d3aa365811a051a5fa46884b13f6d5867899541220c33e01288823988a1a10348834ea8fda051839697e85a2979888240d976a17f840d3f6c6121038f8741090353e0d03669f8f7b4079a813ddc11a0fe84b2a87a3393b5ce7e3a2a0f1398ccbe49a4a1b39f8e8683f433f0128a1a0cf4dc30f8a08d329e7ae5cb49db6a0998a646922269a47db40c993d144d4aa40c94a50cfc04a14487da3b2851e3528e123898e2a4eaa6020fe811a97e833eac58fd205183760718ca63e79bba59d9cf11f6c7da276a1de5cb49db1f68e2a3478e9a370a5f51f6ce260978f523848e2a4eaa6020fe811a97e8132958a2620d081522768e628ae87da1de83760e0a72aa284e6338aa5fa0518e9a97d4dc3051822a36de08e0e54d5b8f7a199347c4da97e4cfb8f783cd33bc8fe71747db6e087d9286c15a0e58e2a97e879261a49670dd8a19144c04a38a8512626896632bc1460e54ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x152cc8a32093664d190324d6453f02aa23912cdb5e2289989127cfce3f2a6c9126e65240b90425eb4327342832506bc49e194404b3cca3b100ec1ae056814a00e865601241af126803a01281b200e848206b804a127c58215e9c8106bc03a01281ae06c44831038f861209c4e69f448340e8f79117dfde805854683d445b116902e4109485116d3fe40a94150cfca9a47141b3191814619441af06b804a08b81b10bcc2ee3e4a425076c77e0c141b300e8ada2b488f601281b23909c8293385865f541b300e840e3909f6a3949f6506bc04a00e851606b81da152840e41b861e7d7821e0148fda2978a8aa1b81b1076c1da83c8e6e83b41db39e8e8283f41b300e8f523ed82f241b8bfe18741af012803a07681b206b8146127845a1628e42097833e35487be0ff841e117a71283ca016835a0a636a879e4f5445f78193e50cfc03a390840e11a833e7d7445b00e98ca0bc840e3548d466e9841f523947240c94050bcc2f283d8e5283c433f2a3833d0bcce6639ea10506bc04a00e81ae076c576134811a15b901285ea7bd06cc03a06c84ba051841e0bc803a0128e5e076840d107c1b205184ba00e804a35981da0bcce425549f5d076c5169339c822fe858629095527f7a0f683ca0167538e5233a8d76221a1ed06cc03a01281af0e58656089933d036e27219f877900ec03a036815a012814a325403b036814a056804a06b8abe2548eb6353864206c803a0fd857a59a41b30fe856e59a403b036815a012814a06b8abe3ad864249f8d563538952a13839604f815630a896ea0f81b214f9d6a2589c0e27c8dc22fe89a24cf900a0c0803a8d2a4a67d08eda4db83864dc41b325b9d9210785867d09dc659a87860da80269c081bd06bc0da06b8eb6277815a052815626c8e4a012864214581b29de9c5a7d89f5a70686e645e91e27da9f6635b8cde38041b306c80da056814a06b815607680fa71682f22ee8fb63d4aab50c1c45e7d842f325b9f6218a845d076c0da056804a052864206b8eb627783960559c5a076423f4ca903e4099abd076c04a187896e720856e161823d06cc0da056804a052864206b8eb62aa825e0e5813e05581b20fd857a15a857e370833633e41b3036814a040815a06b815606c9c5a18741b3036815a012814a190839625b9c82905856e37041af036804a3ac895249f814a06c853e0bc83f65709f5e74481da06b42f3036804a3ac82f2056814a19081b214f895249f81560c187e232ea4d2120841e9a28f9e7b59f5e7449f42076845a4a6441f11a9f5e0769d110c1c0da056804a052864214f8eb249f8c2a27c8bfa0c1858640443070b09f5e7d69d121079f650bcc3060368c2a0128eb2056814a04f86420bc89f232e84831619c8290b90150c1c0da056804a05286420e5813e703848237042f30e58bfa268a4ee12ca38e37041b3036815a012814a1908eb2254815603e8102981802602581b20a8809a0bc87e232e99422ba8b0e9a298250bcc0da056804a05286421458eb2254927e0e5813e30a89b227c8bee268830625ba4ee12c9d127d982f27d643073528bba69042f37b29ed67d79f6a32a889a3928d6e33a89fe3819256494a1a237d91aa3b38dba3f986964cf83060c082f233daa5232488ba3528cb62a58706831876a696469755b903254d453f012927e706423f7d6851e08f442f43594ee527423f7d89ed67d9823e706433f4d58a7268f903e6b4411f5de89162469ca1036c49a012811e036432799b8442007a26285b411f15d8e9e3a88e4a38a8e26386832603485b299b84421b18f6a02b833e011896e3dca26e10b89869038a6a0f89cf26fe9e9a7a49656047433f0c98e2a386844202b802299b8f6a16c80d238985763a78ea21988ce24038bea2fc8c027d78a6a3da86c60cfa26e10b83e2475433f11a833e27083e26fe81da73c43273898e2a3a7853e087aa2a190813a671821e01485761a58f520c98bf22ffddc62ff830298c4bff03c810271183e12acc2fa98c43276e083251a5c6966264a6b18f822636d453f3a7861e38a804615d8a6a2ac9ef67b5853e7d54ab304a9dc529ac61e1a58045253df2e1a79d95244cf5a2fc80f20408bb285446977bd9ed61509d11117c45e7b546637d89c1a11c9f41153c76256d875a58844ab840a01a1549d51117c45e7d040db036849b86e8049119dd22718a4cd10bcaea2ea8b163ee440b74884a9042dc8225b40db01280da3ad8e4a08b840a119851618daa1ea86a6be188a4ee2539d121119eca7b5854e021805264c815e00b810a7d99f5a7d88c9a2268ce67da9ef635b8e0249592524158df6438842e3b3849a19886967cb4447188857a5f88445153ded6244896e3dc854e7d9494f15f858e1619c8225b861f7d8861e7b549137d8861f1189c1917ed2a65a0431b0e3831a4ce446701280da3ad822e1198641153c51e7449ed615380863108c9a250a101153c51e7449ed6021926e8409ca2020a019119df66054804a12e840a0368eb6) (ReplayFast.packedGroup 5 0x8d8ea66328cb2018819a0ed85de01f85e24a8a6890eddfa67fe8546819419b6268d3e152a689018c08616f819a0189e8a0808ec625ba68a4c7930a40c9315018c08606685ba20b85be00e896e93b8fb621da4ce3d48bea3f08c0236083060188dda375808206f83b64c694ce5eb93165e297565969ba69d38d1624097950edcf5240c94d64c8931e5e4975a5979ba602e8d16240979906fcf525da930a5d8930e53197525949ba602e8d162409765020ce4a3a98d5683d9fde805a6060209c9d018c1120e5994e3a989e637c815e9af8cc201881be0f98fad0c1e4ce3f28a4e3b198ca35593128a0419b02185be00e870608d8ea67d781f606642370ed9fa697ba05d066c086066870616f808e00e8dda981811216e8a4e3b198ca355887611a81be91882361839f1108dc9a62a293fd066c08616f85ba1c18112023a606014815ea13887606f408700e8086066823314081fe190419b021858606682322169c821038f86713423306680861619c823e0840d066c086161810a18d803a3aa858e187408714780865a9804600e8eae7da9f5e06689fe744419b00e8eaa3ab9f5e06698ba2909b4e626419b0668306187903277182320c081028de98c1066d892622a4fa8de9881021c0861269d1214f862a14f8632116808669c803a066803a32c863208d902e40e90421078de62269b2d08ddf6a17189fe08d45c76be90326c2453f00e80861b9445b171853e187845a0c1861e77183020f8886a1de453f021803a14f81d21b9c502195453f7da803a02186e618c819a14f823708d9f5d226cc6a6e9453f399853d066ccb2066a81a37a46e7550835754f902a5524087744863a00e8eae3aa859a1b989427da8e4a14783567f7a01602188990d5ce4a27f83565e5a4fe8de978a2a097810d5c9fe40f8a9631192560d5905630f90927f8494353388bb40c94d51b9ce4a147976a53186e67f7a016021a0f6226cd7625046e72a28a725d8a4fa5d9459b00e8eaa0c1861e18e9dc60c09c0e0f8453f27f9a5d11cc53e9a6408b0229c3d113c44e817a03e11c9c65090c2427c443271668325081c20671940d703586e6719453f33fa65602b853d221c7e23fd488338a98991b9c882816448724784861b94093024a14119bc9ce19b47e33e38f9a73185911e7d17e1158452728476b55280c668e47074269f111a5cf52933858a403423708d9dc519fd5a2665462b187845b08c9dc5107c45a107449b126906d15ac64215b8109)) (q (ReplayFast.packedGroup 4 0x1469e1514dcf526db451f094a22d137c4de00e44eb2ec805e25d44df08d8cca08d87ee1034467040a43a2ec809a25d42db2ea8f1a3ea41db22a88ae28f4063018803a07682da13741db0b681da00e8062362849a08d84ea8bf42db00e806213a82d9102c4661679c810b6c03a018811a0b6a4ee8b341db00e80621028cca076440b15c9a7236283fa8d2a5c63679215076c03a01884d6076819a15b840a12041db147803a0188d8a135853618e840a4b881da25b45373aaa2fd147c03a01884d6195864215a806200e8572166445f4d3a689116dcc200e440f1e79fa61e78536710406300e9cc201843e728e8aa6240a41d0edc14637b430768b8a5269641bf8d2859506ad4ea53c903253f419b7208481021c9e660f40833309ea901fc13e5c0a4dd018c06212680860188082044803a1c1823632c805201f955a63281f6981a7ca25c841e4e380420a68cf66e9a259020c66e16f96a501fc08e99e866e5a94063021806201f8082011866e07e88fd020c03a011810a25b866e0eda4ce74883063f0845e02089e60668dd606a85ea22e9cf906ac82e06f83b245c419b0e581aa17494c501fc062021803a1c1823632c8ea6632807e06681f619b407f00e8086) (ReplayFast.packedGroup 3 0x38a8e2607e84de08d8dd637490e508dc0620538e2638a84de00e8e923a381fa3c08e96116823694a9262576904e14f8045137c06200e814e3a38e96116823638aa52a07e8e263a4866e530971a5c58a727d7440f2978a8a69641fb018814e38a803a3a38e9607e9cc294a81f608d84dd07ec40e07e803a7309dc5103c0620538e2a00ea52a3a58e8e10384df19b8045053c03a053856a1b984dd15ac06200e812235f815a884414f126803a05384de7308629137c4de126414f018814e00e43b705283b5053cd7e884814e04843573f683567899ba1152c1f6a8a453f77d9e3a))) (ReplayFast.packedGroup 0 0x1fb34283f639085ad053cb5a2dca60d018c03a018814e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,141381939357200257403511378953),(3,1159160726100479466625701),(14,61962300),(17,45636648),(18,8777569421863096),(19,16517147713575),(22,17135890942601),(24,49368124),(27,12944274440245),(28,32936921749),(29,28507736741),(30,61164077),(31,1894292686682091490436),(32,33482459832),(33,17143424197264),(34,4294053624691587119),(36,16934037426823),(39,4438943489041178247),(45,16587612308639),(46,1127001570016834108945),(51,105004),(52,32124522121),(53,3753621665647458321),(54,4494257384618030744),(63,2272848033630958725769),(64,26883465353),(65,21380776500),(66,62487592),(67,16868412056236),(69,33612211339),(71,561916272974058322939639848),(72,32140284588),(73,4512023838824437921),(74,25682068111),(75,1182753860344609188437163),(76,17144231078584),(83,33482459847),(89,7262089777528337),(95,14459190201993),(96,31326310597),(97,3501489495608205956),(98,3981685824983572),(101,32400817809),(102,63036606),(103,3500961729889246852),(104,41759284),(105,3735818307338051204),(106,23391656976),(107,17143408447120),(108,63005358),(111,2199386092491646782626),(113,14179607584911),(114,211743),(118,54625934),(119,17213219509402),(120,7402829030446730),(121,9575587851280910),(122,4494045310533856921),(123,1921996996149471355400),(126,8460704723066535),(129,1737170468186056842760),(132,8458294943588881),(140,31856090255),(143,33338462273),(144,4185967232827815977),(145,7045408540105285),(146,12528190827145),(147,14592597373077),(149,12252775786643),(151,105667),(153,7189729393057837),(155,14661179749011),(161,55399466),(171,6838365632402564),(172,12047693725316),(174,24202298039885),(175,7444210364093853209),(177,4529722125584520842),(178,4403896404685320),(180,33471413913),(182,17144231088341),(188,1178132878896619223069321),(193,7261737451821632),(195,2273100235622677029513),(196,12665898739848),(198,4294054173108417172),(201,62740135),(206,8812202961770643),(207,7191375158485521),(209,23932512403),(210,8671944762818190),(212,6838640511356036),(213,62988304),(215,17209452237973),(216,17208107956885),(225,8597930794108981),(229,88108),(230,54357679),(231,19662099985430),(232,1750181246073060890),(233,19662099983374),(234,10066995192540174),(237,63036049),(240,29175136415),(241,3843905591751811718),(242,24744119455),(249,2199277160233087631010),(250,1984579946863159833),(251,8813236567239838),(256,96933),(257,27952979976),(258,33482692239),(259,14167104061457),(260,30646815364),(263,123043),(264,17143288410324),(265,9857474078457369),(266,20217633197577),(267,7048852045585417),(268,33609585825),(269,8139638313653380),(270,24473325190),(271,30917876903),(272,30915776134),(273,4294264800321291398),(274,15829952974470),(275,4185967784194242601),(279,4494081049088312478),(281,4493762323183378569),(282,65085456),(284,8460291596180647),(287,1750638641698058769),(288,127216),(289,2165675696575500297),(292,84525),(293,33468270233),(294,122920),(295,17279518590065),(296,29581473439),(297,17061790384656),(298,2199348511588986419247),(299,27291900075),(300,63007798),(301,16105367754378),(313,31859234348),(314,4493762323866522245),(317,31856085641),(319,31859237420),(324,10464704868368),(327,25012299415),(330,3428939870916075016),(331,63019084),(333,33484296393),(334,8777502048994446),(338,27694538377),(339,17062846294569),(342,2198555242810909416968),(349,62743211),(356,4494255042366345860),(361,32253730846),(364,62738063),(365,8495404559457935),(368,17143154460856),(380,308823615992587091569276951688),(382,3717099050733952015),(386,32257417265),(388,32250052657),(389,603208756397685093497909910),(391,4185966545633048617),(392,62484143),(393,8389716689383074),(395,17143154438309),(408,4185967782583629865),(409,896201130673089572912),(410,4403895599917593),(412,739186787666307326478),(413,32125832847),(414,17213353486002),(415,17066883317814),(417,25012299413),(418,32529542323),(419,32528492178),(420,32529540754),(421,33619796655),(433,48053902),(435,4494081043856442521),(436,8493819435753097),(437,8458838260875319),(438,10911423485731878),(439,4401716971392234025),(440,8597655107217461),(444,32931931799),(448,3898512979291106983),(451,32530851479),(452,65621655),(453,5766898775895075376),(462,24452825657),(472,39907897),(474,7046786682212873),(475,14319869312144),(476,33603810979),(484,105125),(485,3753480931387678761),(486,22279761463817),(488,11052161512006698),(489,64583343),(492,17133067337782),(495,8776950940794018),(498,17143556845752),(502,14031812330036),(503,33610372250),(504,2301041377221619552900),(505,17135753573000),(506,25282045087),(514,3392981015941900845),(534,62976577),(544,33349295662),(545,1178022089392090154865284),(551,2995146326294041),(552,16517127503926),(559,16797136160921),(560,32257917486),(561,19662509981198),(562,55939717),(563,14112633700895),(564,12806297312423),(565,14045668520580),(566,15695473642116),(567,15696547383940),(568,62236869),(571,1163698193149439382459524),(572,17140188535975),(579,15833181032070),(580,4530387530633253508),(585,21640823327),(587,11547631627283976),(588,2093335253306581512),(590,8671395410446998),(595,3392981027888591413),(596,31730014915),(597,14596634151561),(598,1985002155293291025),(601,8812201619593377),(602,17144223206550),(603,127016),(607,15970888681608),(609,8776879538801800),(610,29584632453),(611,16589215046731),(613,3085099455681406997518),(614,19661164658193),(617,33339512896),(619,16108059989642),(622,1587346799245663240),(624,14458119876249),(625,4511353887800238223),(628,4511214112116123792),(630,14592981893145),(632,1750639123547045401),(635,17211733940890),(638,600638190020214928398),(640,11759150178276422),(641,2236387737540332700736),(642,3418182885061137),(643,11759150178274318),(644,11759150042745870),(645,8423454733579402),(646,31993715879),(649,8460701361315983),(651,2226568480015858877585),(652,6521293828852868),(662,7255758857345600),(665,32263430209),(680,33737501875),(681,17001682408639),(683,4512022805342936225),(684,8777844820093577),(685,27835850385),(690,8776880609914535),(693,49103007),(696,8669813247652501),(697,8597930790430773),(704,63014452),(705,23376050819604),(706,11970670340647444),(709,14871641283751),(710,17144227412181),(711,12527371059769),(712,17143954774676),(713,2301023187322036889732),(714,19664387989023),(715,7572182309449),(719,3429292538471414834),(720,1951464268923188162608666),(723,7984500744212),(724,1126334332071501910554),(733,16524007018121),(738,23380213668425),(739,12530323849255),(744,33193800340),(751,6351137682297994766),(754,2127673134846066193),(758,8777499089408708),(759,7050295149339145),(760,28369305752),(765,8636626986706594),(776,8810758510844570),(779,24202299085329),(782,24202299093072),(786,9858297366852113),(787,24744116383),(788,14870292279956),(807,2111632497415573007),(808,63014512),(811,74284),(821,2263912680934764524181),(824,32128201383),(829,16042699105430),(840,19661701529105),(842,3418322745441809),(843,1750498178957590033),(844,32128199847),(845,213845),(846,181077),(854,3500504195612087428),(858,41755271),(862,33468276377),(871,64609467),(872,17069858396214),(875,16520099977824),(876,16520083439661),(881,4367980190407951522),(883,4367838968524921506),(887,5659164228560118810),(891,32274487468),(895,17070925867550),(898,1750639675715887630),(901,4257602201528327725),(903,16592452526734),(908,374453553973451205657451585038),(915,4088545417140809),(917,25684168335),(924,11759772680074766),(925,8636626584839842),(943,4349860170331675281),(948,43330093),(950,64875241),(953,33477194422),(956,17212950832818),(958,1750498179494460945),(959,4475042440987044917),(964,64309805),(965,33480339607),(970,65137364),(971,32944531129),(975,8848415572717730),(987,8142461599575702),(991,64345812),(1003,33484296376),(1005,122067),(1007,345333391439504313953297),(1013,9612010123181582),(1021,33484271257),(1023,16519547359297),(1030,8527699220709006),(1041,1984368424414622225),(1043,7261129466519695),(1044,729819441663666314783),(1046,8597930789382197),(1047,8173788531552782),(1049,52260007),(1050,219983),(1052,62484127),(1053,8458294955917905),(1054,41759374),(1055,33484286612),(1056,17142202322585),(1057,5588619562386745881),(1059,221969),(1061,285722791715617888622357518),(1063,11971289486223892),(1064,8636489274063532),(1067,65137383),(1072,10102389892739120),(1073,1356446416869584292819982),(1074,199463),(1078,215849),(1082,8596278272615957),(1083,8777844836616836),(1084,55407795),(1087,9857678894707220),(1093,33334569609),(1094,12806295993407),(1095,32939009701),(1097,4367980190405057186),(1099,54353567),(1100,213813),(1101,99953),(1102,31992922271),(1103,211767),(1104,1626381770624710497321),(1105,215863),(1106,4293419617457036814),(1107,211771),(1108,213819),(1111,213837),(1116,8385585190298159),(1117,7753502502234257),(1120,5858627669931890732),(1121,53839547),(1122,8175442374248489),(1123,4257390820438890543),(1124,8175442374234153),(1125,51207214),(1127,51167784),(1128,65369775),(1129,1750638641696484369),(1131,211791),(1132,4186670920545378345),(1133,13353363514513),(1134,217935),(1135,11687544348774980),(1136,3320853204719177769),(1139,3754186340573983377),(1140,23664293936),(1142,4330927259497062446),(1143,4185825808123712009),(1146,33482698393),(1147,8174891275718697),(1148,16448427742887),(1153,63276689),(1154,220001),(1155,13696690890888),(1160,8601357543961),(1162,13419658134032),(1164,8354667072948872),(1165,55915077),(1167,32400839881),(1168,187175),(1170,32932193941),(1171,33325871668),(1174,8315629299851309),(1176,63283395),(1177,33480354509),(1180,4494257107996086456),(1181,1750639123141246489),(1182,4349646649239611537),(1183,61170341),(1184,17212270015633),(1185,213885),(1186,1750639056296619025),(1187,195413),(1188,64309897),(1189,1178133293932367349105818),(1191,16518892560433),(1193,7259957199126031),(1197,8390129538359856),(1204,13420731859480),(1207,3876957338484241),(1211,30918659735),(1212,8456225842823729),(1216,8846147426546359),(1217,17063668122142),(1225,7472847441398324),(1227,32244007476),(1228,11978433962127),(1229,8671736452701342),(1231,8316453934678061),(1232,7472847441398336),(1234,7473132524833344),(1235,32397679774),(1239,1750110119128736270),(1240,17059232645684),(1241,4367733418490394670),(1242,64346835),(1248,17209454072986),(1251,28362481289),(1256,16517127504438),(1263,6555167545916975),(1264,61164181),(1265,32946895013),(1270,6414430191774750),(1276,8738248025211446),(1284,8742383975215764),(1288,16451656322694),(1289,2301040672440045100706),(1290,32253706782),(1292,8777846584881336),(1294,6555159626541103),(1295,1811173830294194124847),(1300,10874471606302),(1302,32392946220),(1304,13763663172230),(1305,28491950096),(1312,62492350),(1318,17070916944473),(1330,16524813635749),(1334,2310277371435979390490),(1335,8423650130700366),(1336,14868144796308),(1337,17133067368502),(1345,2319560638287537860770),(1346,25145463967),(1368,1443935713211724817),(1369,3680011623722160656),(1374,3418735867608593),(1375,8845457677164687),(1376,12798629543994),(1385,3970782161138690180),(1386,12527360829992),(1389,33325875769),(1391,6556813054994995),(1393,62223531),(1394,33341620820),(1395,8458284880412736),(1396,17133067354166),(1398,16592046488738),(1401,16380783058595),(1402,4403829685674604552),(1404,33333784633),(1418,3608237634954211337),(1426,16513100972568),(1432,600638190020080710673),(1433,4404040798633543733),(1434,15694128832162),(1435,16516045365805),(1436,212109208294624868769071887557134),(1437,7259959083433999),(1439,4474830789428650511),(1443,8775229331048584),(1445,1700312019333171142161),(1447,8740316471420976),(1449,63003694),(1454,7047339122372617),(1462,15694124893343),(1471,310080955790626680631388362378),(1472,6836921314907270),(1473,17143019446473),(1475,17212950043313),(1483,33484301001),(1486,13082109488277),(1495,13763239490057),(1511,7471056978739761),(1516,65134632),(1520,14864787777672),(1521,8773715216656025),(1522,15970754441873),(1523,7444350964144305695),(1524,12523747437608),(1525,17276423732878),(1526,2273100447006618365062),(1527,3825467870771706422),(1529,8597930790436917),(1530,6627328390146101),(1531,12944004431925),(1533,8531072656442530),(1534,33080047279),(1535,33753787108),(1537,8175441031544873),(1538,64087730),(1539,17074301029576),(1540,33481134776),(1541,6677217972756),(1542,2199942180328199199),(1543,7436156620010037),(1545,4475784486135107734),(1546,4257884090190032941),(1547,16240655489578),(1548,16240656597037),(1549,8669813247656601),(1550,6556135948094596),(1552,32397664910),(1553,8596278273665557),(1555,14680278366460442),(1559,31455795371),(1561,45956761),(1562,8316454741559341),(1565,33341631040),(1569,8777845780099256),(1574,65100846),(1576,16243075667108),(1581,7190142237317159),(1583,4474830784305046031),(1585,16584914550842),(1586,62496963),(1595,2182737366376267289),(1614,6626779440693293),(1619,3753621669412905005),(1627,14387646636604),(1635,32260022326),(1642,28507678796),(1649,16451657373322),(1652,1533409159787852825),(1656,32267878996),(1671,16517664375354),(1683,8495820101213869),(1692,62490254),(1700,6836922121267857),(1702,8495127800399007),(1706,4403895196725782),(1708,16379843008138),(1710,3212414542965923369),(1715,3393193098364350517),(1719,4331843912636899470),(1741,3607952854056443913),(1742,8454161708646416),(1743,17143424200908),(1744,2272847610314550177806),(1746,4348661491386888849),(1749,24457282102),(1750,33311195700),(1751,32259998262),(1752,16731107859630),(1753,10460552266264),(1763,12519843323431),(1766,16517664113210),(1769,8777294815528098),(1771,5766898775894546985),(1772,2310277970189055450655),(1775,8636414237432490),(1785,4401293662086260232),(1786,1178096292356863174198425),(1792,8319548730202794),(1793,729819441732653963807),(1794,49102478),(1795,32392429198),(1800,49640493),(1801,16311790893101),(1804,16318114931866),(1805,62486175),(1806,10105486972067342),(1810,3970569540789164203),(1812,30915776143),(1818,28600344550989),(1820,32400839310),(1821,8733986343922229),(1822,17058561819188),(1823,10915477798539807),(1824,65395902),(1828,2272848032531453926550),(1833,1995569424960092921894),(1835,17143550546628),(1839,53813804),(1840,121509),(1854,11976541504049),(1855,7186146027409937),(1856,458854978904621861327377),(1864,65395899),(1870,19733113246222),(1885,32408705580),(1886,4331810036084463770),(1887,8777498686231176),(1889,8774264967213713),(1895,4257884226819512373),(1896,15191802420),(1899,25146769038),(1911,8777502048493744),(1913,8456779629379623),(1916,28479633972),(1918,32267872321),(1924,43323949),(1926,65895084),(1927,5354630364290584),(1929,16512027230736),(1931,32257916977),(1940,4293630999377502255),(1942,9912272847409),(1943,7261060746520208),(1944,22962928652814),(1947,4186354674855645225),(1949,17144231350485),(1953,17144230562517),(1961,7015247145929860),(1963,3826384879063441476),(1964,1173050752139017754),(1967,32392429201),(1968,3970782161138690185),(1971,8739759182878785),(1975,4439156316899716239),(1976,8812824250379422),(1978,55937177),(1979,8670227178533511),(1983,49635884),(1984,4185967233640484909),(1987,8740871198290580),(1990,8777502049804450),(1991,3754183508423381521),(1994,16662522611874),(1998,32939022533),(1999,8597929985124405),(2002,2291836229319548546191),(2003,16508944171073),(2016,32244023361),(2020,6131989250073133),(2031,10873942868510),(2034,8416774403662351),(2043,1102233388918692525410345),(2056,2254760801820231104557),(2057,2180469422367125315629),(2065,12042580836410),(2066,12591929786938),(2081,2217886456725803456666),(2083,8316453933578285),(2088,32258727981),(2090,1921890387707124543029),(2093,20438916745),(2094,33483497147),(2125,32528492181),(2126,25543392918),(2129,8322989976095),(2130,5588619768545176086),(2133,1755761533252741914129),(2136,6561611630827821099),(2139,16448965138058),(2140,3752846503895144998),(2141,65889938),(2142,62487739),(2144,27836912270),(2145,13353362459780),(2146,16455553885338),(2147,1088250721305268557792410),(2149,8460704180427947),(2150,21516594318),(2151,32932193938),(2153,32805857940),(2155,15147331818117),(2156,101029),(2161,28506688165),(2165,32130567823),(2167,125605),(2170,16933632445590),(2172,1145039781091852829940386),(2174,13834129844359),(2176,7085755747341444),(2177,16593398620269),(2179,16518356490407),(2181,32931145362),(2182,13081845784235),(2183,65629855),(2184,32250023952),(2185,13147069030543),(2186,25550747314),(2187,25012299410),(2188,17135753573012),(2189,17074301002407),(2191,33481133752),(2192,16868142848172),(2193,1043666891112028323350),(2194,16524545476653),(2195,31456588971),(2198,17074704732902),(2200,95927),(2201,28642218644),(2202,4494186809045124258),(2203,33481125529),(2204,17144231340728),(2205,164639),(2206,219935),(2207,49888921),(2208,8777571171140770),(2209,65655527),(2210,8812545619080335),(2211,2092913038017704470),(2212,28630921873),(2214,15143559833747),(2215,1071661547248501142033),(2216,19662509981206),(2217,8597867883039),(2218,8777502042460848),(2219,8777844836625560),(2220,14662523499673),(2221,7261679217876618),(2222,17144230548152),(2223,24202298038801),(2228,32400841414),(2230,8773574548860052),(2234,33080835247),(2235,33080827551),(2236,25543126161),(2237,19662509981209),(2238,48053905),(2240,19662509993503),(2244,16524545215688),(2245,24202299088921),(2246,17279518606498),(2247,1749582148462719508),(2248,8777913827689634),(2249,215833),(2250,181017),(2251,2217922837641017515162),(2252,8495816743920270),(2253,4511353542591983236),(2256,33481142456),(2257,9856648229432337),(2258,17005177570466),(2262,3500503712831706249),(2263,8423450695245967),(2264,2093088959878151705),(2265,4439156316898143369),(2266,8811239547181722),(2269,217903),(2271,5588619149530911263),(2272,65663678),(2274,33484271767),(2275,33617698463),(2276,10913279717174822),(2277,164633),(2278,4494186806086558882),(2279,144145),(2280,13353360106118),(2282,5047131455040531473),(2284,33484288184),(2285,4494256487640166550),(2289,16934035623062),(2290,25131253814),(2291,8707133297992334),(2293,3176385745946169873),(2294,11758256690334734),(2295,6836922120737924),(2297,8670502059351739),(2298,14500436403843120),(2299,215881),(2300,19662099985433),(2302,11759152459979334),(2303,25140739737),(2304,32943220915),(2307,28507738309),(2309,33483480735),(2312,9857678894707208),(2313,8670227180917398),(2314,6626916073285685),(2316,917783781660550981291140),(2317,5588619561984085017),(2318,20438913670),(2320,1750639122732821512),(2321,22967089928777),(2323,5448769174157418022),(2324,5984586550283639364),(2326,16589230019214),(2327,21516592782),(2328,8493685633802402),(2329,33483494072),(2330,8671258779161238),(2332,1425851497592925201),(2333,2310277371435572538382),(2334,64584891),(2335,64583327),(2336,33752996564),(2339,24744125599),(2340,23381421615641),(2341,4494186809039340697),(2342,30655221957),(2343,24603868826),(2345,64841362),(2346,2217796243169519673480),(2348,1792258147742279864452),(2350,38401764895),(2354,2180469699157761759817),(2355,65663726),(2356,64072345),(2360,47270111824),(2362,17139651929753),(2363,63272623),(2366,16593392081550),(2367,16589230792334),(2370,5047133655950176790),(2372,4512262555086634513),(2373,2310277371435979390486),(2374,8848419869525154),(2375,1750392832935080982),(2376,8495405637407368),(2377,1035018993425958576138),(2378,62217387),(2379,32931145365),(2381,3212555706864001583),(2382,3212767088808584239),(2383,8597929985130549),(2385,23380216818196),(2386,8495820101751472),(2388,32928516757),(2389,28485937760),(2390,25012299419),(2391,16593130184879),(2392,65371323),(2395,25543392915),(2396,15969947823752),(2397,13081841319566),(2398,8847524773337796),(2401,14179603914374),(2404,16314218419850),(2405,8742383976032916),(2406,25550220467),(2407,33350345965),(2408,27832972975),(2409,27405892148),(2411,16592586760337),(2412,32805857988),(2413,8460704186473646),(2414,15147331832453),(2415,17074967653012),(2416,3735817413582200452),(2417,16385888058530),(2422,33471410838),(2426,33348770537),(2429,4349789522949660816),(2430,32123738283),(2432,31455796395),(2433,52502153),(2434,1750639124755791386),(2435,17144229513944),(2438,1750392831999753745),(2439,16592452820682),(2441,1034856863838970322959),(2442,32123213455),(2444,17144228180121),(2451,32123735686),(2453,31318429318),(2454,24473325193),(2455,30915776137),(2458,24473325199),(2459,32125836455),(2460,30917873289),(2461,31320526473),(2465,32125832838),(2466,8777502049010850),(2469,19662107328025),(2470,31320530087),(2471,16037322251431),(2472,8777501371630754),(2476,17205151221402),(2477,3716533751274545679),(2478,3717094776948662799),(2479,27425579143),(2480,4530145099213014178),(2482,8530729332982897),(2484,14871644696217),(2485,33471426201),(2487,29046966420),(2488,33476151444),(2490,11759152459977801),(2493,14320680120977),(2494,2180937797416389270180),(2495,4404009124594541730),(2496,15143559574164),(2498,2851421384130754590),(2501,4474655417601174676),(2502,4903334301642531342),(2506,12252776573075),(2508,14664681468548),(2510,32274501292),(2512,7507624615810182),(2513,2273315703342694476946),(2514,65629871),(2515,2254584679219609105),(2516,11358345694340),(2518,11759356201950751),(2520,7755220623109253),(2522,1021888558583445984453256),(2523,16796194261652),(2524,4331843775197945998),(2525,33350345893),(2526,13766347526788),(2528,8458418553920064),(2530,14592988473910),(2532,19661701529113),(2534,4440177901580423830),(2536,16383071558791),(2537,64342227),(2539,64309892),(2541,4088064380250129),(2544,32274487473),(2546,10464725373572),(2547,65137387),(2548,32946890917),(2550,2106899606564699736713),(2553,32529540757),(2554,11978433175174),(2555,64309909),(2557,17212950043345),(2561,7297136859622022),(2562,7614279932783750),(2563,5047132831447527958),(2564,6128686419703327),(2565,6556263299448351),(2567,6415525811093023),(2568,11980299600433),(2570,8456229600920113),(2572,65658039),(2573,5984762471740103185),(2574,6838367111687812),(2575,63270575),(2576,16386294125710),(2581,14584800133173),(2582,6130614857912871),(2583,2033040465122312136837),(2586,28641955993),(2588,8495682661212305),(2589,4439965969909390998),(2590,4403895196728857),(2591,2310156205478112212106),(2592,53836474),(2594,8812476094559374),(2595,6552827325610549),(2599,4902735617424890888),(2603,6131993008169517),(2604,8456225850163761),(2605,12527378382359),(2607,1996037905285858529926),(2609,8813030408809630),(2611,30917873295),(2612,62486191),(2613,17212935335591),(2615,19662508932622),(2618,32400841417),(2622,16593130184337),(2624,16589230017681),(2627,16383207119502),(2628,6552823029590573),(2630,7257889295340096),(2631,595927079562985032340026518),(2633,3718012876016095296),(2634,4367979984651125922),(2636,20567091776),(2637,32395587247),(2638,10068167992557078),(2639,27425327760),(2640,19662099984910),(2641,14536653850295825),(2644,8777498014091400),(2645,1043991538481925733910),(2646,61164164),(2648,61164169),(2649,12425591528131598),(2650,8777846040652952),(2651,32237715508),(2652,14536583247838742),(2653,17143955549336),(2654,8636831934548116),(2655,16507732263476),(2656,32237716020),(2657,55405747),(2658,32946903764),(2659,2272360834531140127894),(2660,8777844702417592),(2661,33619829423),(2662,12523602733593),(2663,14872050244244),(2664,4088064381053465),(2665,2093088959743933977),(2667,17144231325849),(2668,16520355824206),(2670,14537822081400337),(2671,2198916836731160961162),(2672,2787442124183280833038),(2673,4403896404685334),(2678,19661703626254),(2680,32932195507),(2683,25143891615),(2686,7613663604445316),(2688,3897666902268392072),(2689,14179604701327),(2692,8777430504675472),(2693,32936923333),(2696,2300951269983241969800),(2697,25543126158),(2700,24202295128593),(2701,4349719019989599394),(2702,19662106279438),(2709,20438914697),(2711,26881365641),(2712,16386965430833),(2713,33331633192),(2715,127171),(2716,2996029417668235790),(2717,729819441732654226975),(2719,8671190059674791),(2725,8777501367689890),(2727,12184728448145),(2728,17144231342185),(2729,33619829455),(2730,13150430245527),(2731,3447306938860253838),(2732,4511847916963993754),(2733,8670227166728839),(2735,6130617141977617),(2736,48054431),(2738,2787442124183145030158),(2739,24202297252425),(2743,4186670233060135433),(2744,25282040991),(2746,8773574548859027),(2747,8777841881485974),(2750,8777846447238296),(2753,600638190227451559449),(2754,4494221852617039522),(2757,65369759),(2760,17138035012244),(2761,17059098690100),(2762,16808984628),(2763,65060916)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31040,get4 s31040 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31040 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27cd4f22ca956d221c8868ac49df24996a9255e69625583a5273e5566579c766c549c30e186862b9400f003a6f9192cbb219249a33d58bb2a64497386ba7c9255d87a549816a5ac4943454a37638c87a923fe65a60148e33038c0a66a48bb355a549226cb3634b488709e88ca87ea185220c6868a6a22d21acfee733446f76e9bee11b9dd5155c55677a46df81386de82247ef492a19e1e7831d1a7ddbe1a79dc11e7c022518471338996dd1c1d94aa3a992d1b9cdfaab2463fab38d3a2e2462718f86251b4c172382466fa46a925198ca72697465745c9e51192cf5691a46332d78f5e965462f2ba8c2118ad02258945ff23d85fe9164627355a871188da664089a6117fcbb28f145f3173a9c1110ca8a110408744e8086ab84587052858515be7da255406b1d280690cfc1d20cf4457115856d176c6226ac42db3d382d904ccf4e04c40b732380b5076c22207d81da05081360f58d59171ca5e59c45af34f9be916acd965bf459b0cb8b41165c63e28b458f21b9425161e6f647345833d5a3b515fd36a42841eb1dd81e915ec9b27c745732059bad15bce86327419f06d825e067456b2deaaaa403455b29c9a3d154cac23b08ec634f8dc514fc82e4efa2ea61f453b79b983513dddaa81d8afe82444eb17685fe5c244d70ff83fa54293b912ad9e269a449f213981910dc99e10d41ab06a839a09744878c6849e4f4445b30aa36a8cb444f21ca27d111c5f61749725110cc0e382443b3078ff910dce260c68aa636743271069fa90c6ce26520a2d10a6e2621de424b9208eb9080c202266424320eab0508dc862968423376b901908bc742a03420f2098395081cffa4a3a491080e2761c541fb0a4a28d06bc32e67441ab21b9669066c73e0a488323ef410b0dfa231034d926a66962502bd0ea76f40a352c94665289502a1e9549022caea821408798aa57501acf4290d406329da94500ec062021806a00e857e08c4087018806a02885b202180ae995808a3b1820e1b4408b022848102bc086018806a16c80a20fd85aa07d938e82da6062ed819aa0fa2ea2dea809022c1f682d83f64e3805202282a6221a26d022c1f682d83f64e3a8ce1379081021c06201a85b202883f60219c5299aa6563158c7202282421269a9a3b182029fa408b018806a16c80a2021a65699a8a1a1bd844e18b896d021c06201a85b2188806201a85aa0fda8ce3158c7259a40833daa8d501ac06200e808201a80ae025808603484f6997a65a9958d1219486423ab84d608ba26e04084ea03c408702b806a0208062997a65a3428d12021989a0228fb66acaa56270aa5d021c06202b806a025a656996808202140d704ea1860daa43102bc06a020803a06a810a02b806a00e81ae07e80d694a9cc23a9808a090aa6507ec082042846906bc482042c06a020803a04281ab140864105fcc56154410b02b9a7201a80620fd803a10ea68a12aa52a022804502bc06a020803a02b810a3a58502192410b97a810a3a480d611a410b12a97b102bc06200e808202b8e9606b40af018806a342844202ba66e020803a10e8e8e3a4a26e035898606a817e0c986c6081810a24883e27a5417f555952e40c955d042c236817406b018806a1609a7215e80820fd803a140810a111a5c6374a6bd042c062116806b07e8516020806200e806a730896e0909b82025805290ea77a2ed84822209c0ea0f8ec6a02817e1c4824a0b98c020c6406b07e8082018806a04280963ed86223d4a43a137a631042c0969a1808789ba43901ac1fa02080620fd803a021843a3b19cc22798242042a83ea658f5212190662fe8d825f58c5617c8df22b388e201a813a604a1ea10d829a1de44ab7308241021ce2a00e81fa7308242020803a021a221121da72a659ba62fe8cc605385f110ec08200e8356021c08603541fb020806200e81fa3aa8e8e3a9843a11a80d6188a67510ec03a07e80620fd8e8e14e41fb00e806233fa25a32c83f607e9a726e941fb32c8d7e07e411f2798ad9020c03a730811e15aa52a15c8e96020822f14f9899020c11e15c803a3a58e4a018822e087856a15ba52a1409cc23dc8a1a748a4ce3008d8210e8aca1bd8b5a020923237c89b2198804612a8486156443b10e887a02aaa9d15cc03a047856a140864515bccfe32ca6563aa8d5e88d80ae5a389ea9f0456b047863a018845b160857a066411f00e9cc215a811e116a52a022856e3b18222090804515bc45a047856a61080620fd803a33f8cb2189a699116c11e15a803a730856e1168ec6088824225b445b047856a61080620fd803a33f8cb23a9a83e3eda31a99d900a08e845a8d2456f047856a610803a73080620fda68a65b8ec5047c56a00e8e8e0188d0a15ba65e3a4844202b923225f9cc2090a52a389804650f814a051811e653839515bce2a15ac3b600e43070c19a45154cc6a37c453f7da9d121549ef5137c0962eea8bd121c48683a9d4a154a011116cd8610c43070c18a7a2959a2508ddd52148a019) (ReplayFast.packedGroup 6 0x22a940e22b8d564f78f9e2ee84865058c124dc8916096827a4fd909e24c8d3647f8c2e05292a124ccf0a24c93dd245c5ba4f7941622a940e4dc84860058c662c993f63c28916052893318f93e5245d3de4c283f200583fe00992a203e80c66f99c8522bc5ba22a940e4c28bba1218c8a0fc83f631991ee0be82ee0c08f523ea8f3225a88ae49ea79a25192a24fb8a7246c48af16e88aa503801631d802603e890eaa98c023f487728ac469b16e88aa5038bba3228c661a68f323d48fa922ac5ba1219022505477305188291a6c3d20a78aea2eb8c26504a4d27ba94e20c5ab223e4895d16ec48616e815e40f90323228c8231d8c661a68396174949620a91a24d9469b16e848640c81464ae860e4c745bb121903216e869a107a4ee4f5469b16e848640f90321079496905869916ec48640c8c8a3208c76319936616e87721a6c78e121903e40c939652592fe1ff869a0cb9eb2539477316e848640c939640c87724f5a2624ec477340f90321ca93d61db8fd21fe841e52592feaa9aa7651545bb12190321dc85ba4f547f7302872a07e45bb12190324e588a616e848640c865e4ec45bb22985ba12190324ec841a4c745bb12190324e5848640c85ba22993b11dcc3fa0ff950916ec3fe0fd872a7ee86ca77b83d21de44870fe83fe4ff938612185ba52187724bd950a22993ca4e9865e409883251f841e905935a1fd88aa1b6913e8fa48ab4d6841a4c547f70fe83f60ff85ea4ab83d694d477352188aa4f28fd20fe83fe0d087f6409947e218935a1dc88260e585d221793a616e8486107aaa6a9d944d22ad486409947e107a2a64e995d2a0f92ce4d6868e1779315229cf6a0fd83fe21c82b61c8476f3f487711a6d2d64f5868f1d487fe09045bb2069485121c72a12193a5155c69a25344871d5875251f84964b3444b40a83b904ec13a0e543bb0ee9959102cc5696d43bba5f991d0d6cbea95e403700680de039a18600d40b764980b60479965097c7fa1999961047d04265840b74e5a292658939600f85860f7996200f814a64b993e4c98a7a7ab403f77c99562938ac62b08aba938992e64f994a47f88b645791bd00de72a8e8401b006aa6d00aca7a932401b0068c7e3218c8e31c8c62281801a44d8a65006d20609788aa0d6a2d200f848600d94020d6855650b8b9e030811e006802a03d825e2298c8632388aa31894463d4aaa67ca8fd269c9c824f381628899bfe22d945e4e2896a1d483ba26e92f900fd2b200dc036304811e00a835a15584863218c8e31c8c624989f2a2939a727208162102882e889922a8c591fa48481ca423a94240c92ea4f880b6ab0a71a465844a45c40374af835a16e84862e68556047801a321803e3238036318802a5068bde5128c427caa2be69c9c8247e9212058882e072908ea50a89e9c280b646545bb09788aa8b4455709788a672b448704792da04792d24b144132459cb90d6d13632842d32008039067ca52823415f2238039047c15e04782d2461819d0b4c25e2aa8e2e632419f057815a006802a00f983a067839631f8c62379801a20a84124cf41e37c29f261ab9d89067c15e04788a67baa6d609783720d6836a056801a31884120678aaa2c08c8600f868e3188f327cf419f3188c2a0978aee632895238b9d79057c15e4dd938a40c9399057c8a67ba8c863188f32321825e9b5803e1a3811e06781e26328a4e00d801a05788a67ba8bba22b8c7e2bb8c8e31c8c620b487fa14188260d9837e0e2a24e13e86e2301a5da3d487264bb85ba20b8faa34685562f6a6ca12185a612ca2a6524455724c876e155493350093fa4f893ea5068f0a18f476f1db948a4af9d0251a476f40c92b2511942e51780c63c28931155d19e4c642d30b485560b8a5d9155cc869b5803e1a38036006802a9d483850b4cc869b5803e1a38036006802a9d49f3d067c01a00f8c8e0679079078c25e390811d06edce61559e3d047c11e311825e22aa2d2056864d047cc460b4876e097802a00d81ba86088aa8b4811e22b8a4a22a825e8b4801a2bb803631c8c6205681e20e5841261a83667868459311cc869b5803e1a3802a229801a00d8c620579eea97682d24d3929e9d481b22c08f322eea3b20b89f3e209aaaa4469f15310d48a2a2944930fc0027099e9d061c3d60614bb70f78bb603ba769308cfd20d0a22a1fc88627124bff30992968694b7b0cd91752d0c292942418705081852bfc65e1cc913e45391ae42186da1e88b461518a122f58ddd2b9c3d28ff43c735a83c5257c93e2578b7d10dcaaa10d47131c498e238985f91c4cae652f96f605c87112b9c16a2b2d2a638995952a6d9eaa0496c129ac27a9c04a5f39a8e7e84c466fab784050c1c66e0c14a5349684be60b427f2eb827ea17422f2e7822d1acd63605e95d5084c21241d955655995851a6dace1ac869a7634a3f3d5988528bc16a9ae48bf2eba1b296ea7ae22f433f1aaa031084c2120cf4a1b0409c8d0cfc33e6ad8a826b849ff054a839)) (q (ReplayFast.packedGroup 6 0x12e864d123cdca0e5448b18d83950ccc4ba37b42cb12e8df1055cdd60e541472ea858e869400719183960018146561400719183966ca9a7a0ee881a00e882668484823d481d225096ea00196422ee986689f829e0f492f221c998e19788f21949de66e49f9e2dfa9e288baa023ea80122528591001c9425ba81d26ca86460e59a7a0ee881a00e88266848fc651b94761d482ca63492f220d8896458916645a913e45391328c981566638292197a14a1e887aa2cd8f4a3d1848e12283320b580063c186c1055da7a055aac10b2da7a25096ea6ca83ba1208f5251c887631da3822fa8b1a6c482ca02f97a5250c1d26ca86460e59a7a0ee881a00e88266848fc61208f5251ca2a66638942590868e22792f26c481ab06a8c262c649430cb9a7a20e81d23d482a61dd8d7a47a98d24bc8dfa7f28d2242d894242f465b3f490ba42f91468dd86da19687f2913a4cd337c3e279f4ca7201803920ac8161c5464769e86467d39b25191c3ba69e881600e864612e91a220a464712e8cde36b8dee69e9b2a2078ca6a0a803a120a562786a262933864634c9de67ec4ceb12e8645337c14a3374ce70f58ad5337d5860ee9a7a6ca881e32984baa0a98d2898998e080827e5ba420320f8201329da7a684880212e882a00e462f20e90c28a8427fac58481055c1568989a11055de2e1ff803a0de98d220d875251c868e22596ea45982b62168d366c99b2a3d4a49241ca21e6c48d8e3f2896a2c68d061d7404b2ee87760a9831e88c8f522ba8c26934827e012aab63c781661e58f6e1e9862d01fc15601f4ca31aba0390d7c2866dc84be6e041870e0835d006c01a0614bb70068bb52ffc01a2ff4c9f00691b50f1c01a0f14887006888527fc01a27f41a700681a5325c01a97045530068551324c01a6d240d700680d506fc01a06f43e700683e501fc01a01f4c8f006a5c50b1c01a0b148ef00688ed321c01a3564c7f0069ba531dc01a5b64597006859531cc01a3734c6b006a6fd318c01a6a64c5b006a32116ac01a16a4c5300695d9311c01a59a4c430069505163c01a1634bdf00691252f6c01a3cf47bf00687bd1b3c01a1b34b9f006ab092c9c01a8f74b23006a4952c0c01a89a4aef0069d852b0c01a8e64a67006aa95294c01a8cd4a4b006a689281c01a9a849d3006a1f126ec01aa8d495f006a929254c01a946494f006a3a1251c01a918493f006a4b124cc01a9d042af00682ad245c01a9b043530068351243c01a6a448df00697f5236c01a8d648af006970122ac01a4a5480b006a2811ecc01a8d247a7006a3191e5c01a8614763006a18d1d7c01a324404300680411cbd7ee5f9a52e5fa417f05f980d1a7cefe9e299d51a6c72e1d7999116ed5aa1cb874e1d695f916dc822205977515fdd626119dc113ec69e75844d7330a401125c76256d9771121db7a6079b890fdc01a8f7a1390d1c22677042f395b87b60d141cf006a73a3798c8235f9ba5056e85671d404b2eaa6e2569893e25a403330193821f78b6a9e994323ca402715fa241005c3fe0fe848616e937222a940e5058c1200592c200992e61078f52229950a135a4164e7880e4d18732197803a20a80320fe83f60ff84fa94e40334b0939e0a483d64a891a6a5a93dd009c5ba00592c212188aa5039372009825a00c93ba0df876d00cc41e505a2a64e7a83e4c293461d688528c740270a38b9a5058c120099aaa4fd8baa8698ef610780324ee8fc6203a2a600e939e20aa83e4c293469e490b642e92868c98ffa0b5a3aa36980ca4a886264f740333d48baa32080320d08d9e3f4876e38987de20989ae05289d1009c75a4c24017107802616e88aa5038bba50593723228016319804a1e3880e00e882a8ec8f520568f328aea731012c41e01285ba22a940e82e93b9012c41e00985ba22a940e2ee8c8a31981ce538827a01241cf16e93ee00988aa5038bba1ec937212192e6073930a1cba3420fc8eb235593de2989f45073c5ba22a940e1ec829600984865058c124dc83fa0fc83f64c2872e4628d564f78a624a287964a88ea660a8cad009c91610788ae16e88aa503930a2ee87b24dc8c663d48496355972e1a6a7a607380260bca521073c3f20ff86361e983964ee882a20240274fb92e60fc80320fd80264d181ce106817a741449716e85b64f988aa5038f522ee80164f784964fba73216e941622a940e4dc8c8a31993f63cc8f0aaa88e4d125c01616d8c6623685ba245841e22b88aa5038bba125937232283f20ffaaa63898bea3f49c82314a97a21e9f3e18d9e1916dc5ba22a940e1218f52245841e22b930a2ee84961ec941630488de2baa2662c88f9e1a692e60a5890e3898aaaa4384360c685b621e490f4f783f20fd8c7600993ee2438a624a28b7e4a882ee2b0866d245c41e22b85ba22a940e2ee891609e88df16e88aa5038f5232280163198f323ea972e3ac8eaa3a788de0d69009245c5ba22a940e121841e50593723228c6609e93f63cc972e24c48af10785ba) (ReplayFast.packedGroup 6 0x5a4819a1fe8fd2468aaa66169c06651417709799620b081b62c798f2646806a5a4819a00587fa08399028bd8fc609090b612785ca4a18f52a318fca202817664a89465cb99463bd822ea20993508bcfc6097806a5a4991a1fe8c1e9d38ffa5438da6a1c41770b0825e06d8b1e01a969264687fa08399028bd90ba8c9819a3d4822e005a8c63f2880a42f91ba09085ca392828e8d1950e96b9cbe6519936798a44605da52508bc25e06d98f201a96920a382c2066822e0bce96a64a41b7097806a5a4991a1fe81b6616a26264097361d985de09041b7349a83e0ee419b097ab2d01ac25e64687fa06895ee0bc950e274819a65181b661685ea35d98f22c7883e225916244f806a097819a651991a06895ee0bc950e35d8b1e63c82921fe89d206d985a17a883e225916a8c9a34664a996227d8d9b48f8bfaaa94d77097991a658819a65189f6356ce2641c4d4f1e39c21066c25e658825e646819a27dd02e0ee419b097991a066ab166d6419b097991a0bc950e658819a17a985a9059361066c25e64089f665898f264681a257b82f254387fa066992a3538d766574d4f097ab2927dc25eacb82b627d89d20bc8f5a21ca2628879072a0f8fca16caa069d149d3097991a06895ee27487665cd49d309789d21b198f1274c25e274991a06880161b29962353aa264098c52657877a3c54d4f0979c0a640991a20c81a257b86ca27482f254387fa21d985a17a819a225992a458913e35d86ca09795ee01ad95e6e38069349c25e327dda26464a970f5a45e32749d3097991a17cdda20ee44ff468a262615899a63a425f2748d2609785f254084fe649820e408902a33f992295883ba933aaa620b8dfa4b79911274c4fe0979926408ab1664845f313f825e083992633f8d4e0bc8d264089922aa991a28989d22644985663a8dfa05e88562ca90be8dd85f25ca470729c8a961c144ff09784fe24dcd5a64848932e1984e71a44ff3d489360e4825e00584fe5789926708902a0ee88926459e869348c523c6880a89b887a14389d1224c25e649902a0ee84fe578889224d832e1dc950234e98ea0a5884e9478a8aa20990d35bce26292a5ad13fc89224d825e366985635b98ea13fa4b9366c936224a79213fc1ca47e825e00599267088c1240aa3160ee8a4e36699123898a4a7c684fe3b14d9b29c8a622959502642990e75d862535be83ea5b49377088cae24d4d4f097a96d24dc25e649844a0978d26068950224d9856353990a35b8d773d4a96935bc25e5ca825e34981a2578907237e8e262569911353c25e24d9856349992630481a2578950230b92124238d4e0ad972a178a71a0588872a894d6341c86c6887a48e389957d353c25e6498c1230b92028c995e263a8c4a5ca49379058d25224d8fe097cd66353825e4688d6d097d03209746cf38a86cd097c78e7088d621728d4e35d8d660978d26005904222483baa65a83e38a8fce63e8a4a92e8ec63438eba42e81ca293a5a6055914647ea4e230ea3168e499562e495f6105992e7ba893606f4d63358878e708825e34990323538d6600587fa41083baa0f848a38a98fa29282963ae862e05587261704d633588d4f40c8d9a618825e34995f636a99060a387fa353862e177973d36acd660978d261fe820e17490428988fd20ee98faaa9873ea9d9949366cd660978d2640c986202d951217a816a36699064108f523f483ba367aaa637ea5126524d9b3598bba35d825e34980161fe878e0cb89fa41087260ee87ca3d4a34234e8d4a361c7a6a314d770978d262118d76360d0326184d770978d2620e8d633588d6f40c990535ac37260c4d634688d65097cd6a3598d6241083ba905ab1640c81a263e986265595f6708883e1cf825e32b9511097d03217a825e2a280ce64f4d6b3598d6241083ba905ab1640c87fa21ca2fa54490728879862655990638985ea20d9e5e652a17629ca48e1c98665359d03e71e4d6340f9c7a06880163d48baaa609e86318a9763c6880a7ca877a1704d5b4089925353d73e1d995f5350cef69348dfd34ecf6a0a980162ee87761b3a83e8d08e123fda2ba39d87ee7244d275a294525a64ccb332a249276c9da58642f30f5837e0058c9e0bc87712c7cb1e6464cfb33eaae1348d61e5928005308c75a5db44bb12e985d073c4ba07349ff12e8c2105fc4ba05f402712e80250e5c9fe0e5400f0038395189c6260e5408712e8085022c4ba02240d70358395347c4ba9af4d1312e8dad0b1c4ba0b14d0f6938395165c5960e54c7331c8395342dc020e54d036ef8395016c4ba016460b12e86092f7cbde0e5412312e8121043c4ba0434cff12e9e1933ec4baa7b49d3274839533bc4baa0844af12e84ad252c4ba5f7494312e9fed209c4ba97e46c33af8395193c4ba954464712ea20d190c4ba47c450b142839513bc4ee0e5450f1438395141c5060e544db1368395138c4e20e544f313c8395140c5020e541530548395133c4ce0e544d3134839518dc4ba190458f))) (q (q (ReplayFast.packedGroup 6 0x18387167ac8202458916e2f1987ea6e920a30b8e2a1229a0622e99f9114c23602280620839a1d08dc08a018820e01a872a0a588421b2839200587fa197832e8c0a2a618b90b642e90be0729042454a32645191ba47e87a21eaa14a1b6851a2f08bd23f08f3a2cd8b463d28c3aa31900a29388c237e8e42a6ca512284a6ea789a6263ff8452161a422348408b01a872a0a588421fe8572197832e08d808a8a9862e92e958e17a861a42d98da0019152a658fc21ea408b08d857201a808a139800616fa2a659145bf08d8f5215c832e01a865e1ca829621087fa8a9a2f609090b642e90be17b8e6a3a2915245191ba63687aa8528bd23f08b46280900a3909b0108dc57201aa2a608d44e7018945a15c832e01a865e022820e1ca88421b2839200587fa3d4a8c63f08fca1ea880a455915a96b914689e86da8bda9da10586b20588e2aa3e84e616f4573018820e01a9a1a022960a1ca82966aa9a0a4099a161b283920af8baa3d4820e005a8c67a187a61de87c9022c06208388421b2839201a80161fe808a686902640b9a160018f522eea8c65d58fc23f2868a2028ac23bd84a6549860e1c59eb208091662f1987a4a18ffa38a848a88144a70838771022c06a8a9808908de1466cb408b018808a32b9e59063ce2a2c0406315c818e018806a1ca884200587fa8a485d240c84a608d84461994237708823633fa3821ed8062410903217485720638016293860616185f1181ccfe0f78a6229e86060529aed181cbba1b28016aa98ac2630979a3c488f2180c41a76c45f3018904240c85d233f823601a872a1fe8ffe62aaaa67019aad174dc22468823515cc7fa01a872a0189c2208d88421b285f215c90324108afa6748426a698bd6429a3263bd91ae45a87161748cfe93391a237e91daaa9972e630a6ea62a45f37088236018806a1ca87fa33f9032410a4ce4688d2238995de701963915cdc2208d806201a872a00587fa40c84a615c8cfe3d4a38293391a21ed88c23099c062c6a9b22378f1a3bc457308d9c221b2834230985672ea801633fa4cea5d8e1a22a44a70189c22678904240c823601a872a1fe8cfe93ba4ce6339c06537423712082360c7e4ee70842371fe806240f806a1ca903208d989a174aa766c342371208cfe06387fa018903e210806a389900a2dca332058a8de072916215c87161749721063c7fa018903e01a8842063882a7ac916245b8bc6072920aa37831e4108202a6e8c2e70884a61599b0608d98dd159e4ee05898be71c98a5129c392018806a063884220a9162072a8de33f9042708a4ce46890321c4449f46896a50c7ccfe018884201a818e20a9162072a8de0c7903211a8e4a933a9962b2431f7898061063c0621809032789860211a8cfea65a8ad018ccfe0c7818e0189c22210806a1fe902e00191a2aa9849e07291627e48715127e8de28b89f10c7c49e0c7818e70883421b28cfe748aaa60e2814a04d99c64e0a9761de8031127c2be018431f00d818d0afd02e001403733f83de2ee9c22005a3821ed837e0e2814229480360c5422f05280267c8418f0189c2201a90261ca88421fe902e001a4ee63585d2080882aa9d84a64589afe0728e26a378d9e058a3cd022c06a1ca82961fe862d018c08a2109c2233f8862063800618180620cc8d1240ea06e1a59b2d018c062052958d018c18e001860633f9c220d0808a210806a1fe882a7ac91624598bc62f581ca018915ea0da8de6c09aea0588e42a22418f708878e631808b01a872a21086ca33f808a8e0818e4038c260df8631063c9ce3ca877e833408b0af98da17487fa01a82025639c220d087ba063831e08b9b1a3098baa0228e160008646463422f0c7818e63685d21fe806a080958e1ca884208b9646109a39620a422f63686ca2ee97ae05283b6344822d0c7c18e63685d21fe806a33f872aaa9831d063c2be63685d21fe806a080958e708872a210818e0c7ea766c0418f6cb885a01a80163898aba3678aa62dc8be626a8a46063831e6c698ee591a8062e8431f005893218c42bf63685d21fe806a080958e33f884230d836e0f7905220a9eb25919b02458916a2f381ca8c9a94210981626c6831e6cb885a0af8e26239a3310c7c0162eaa1a63c78f1a237a4cd097c3de1de419b2eea34105dc7e60db831d01ac25e646806a1ce825e05d95ee0a9806a1c9819a0df83728b642c30058aed08bc41a33a9ca66f28b167ec406b097819a01a96926468d260ee973608b820e8988fd274891a217d98f2aa98dfaa07985a0a599466e3817a159910243ea27a41a91460ea8e728df422f097817657b8d260ee819a5cd8f522ee806a5a4991a00587fa6409c2206d98f2a3182963f2868a2028ac208b848a38a8ebaa62a292543860e18b422f097806a5a4991a066817657b8d260ee81b663c829664097361fe985a177862d06dcf522ee801635e91ea0a9877689b8ff634e8e128a48e761854177097991a17c817670882c209781b62c798f2646806a) (ReplayFast.packedGroup 6 0x592902a589424b6a0806a67a961a662866a69a4243090953e2a38005090ca8a2a19541080c146198954106ac7b25fe419b30c90c5063d65a0009769051c1466968a7654f41472a78a6e54d410b001a78269240ff0009429031dfb239e9fa9022d6d60009a59018d4b654f8003031903e022810a000806a0518062639964e1a385de5ee406305180021e39c22018808a042832e20e839201a80161fe818e03f8e26117819a1b08eba172868e57795ba52a874e598419baa98fca3899c823da80160558bde17089021bd8d1503fc18e05180623da808a042800201a801603f972e8ae872606a819a2ba9e863c68c527ca86fa1928c7d06ac146022810a000832e20e806a1fe868e27e95de05e963903fc146022810a03180020cb806a03f868e577963a0e8962d03fc18e05180623da808a042800201a801603f819a7a18baa89c822e31440ff0518002022810a01a80fe309819903fc146000808a042806a03f8baa06640ff172818e05180021e39c220188f6a022810a031832e01a80160668f1a20293c63ee81aa2ba9e867ca8eba1c091ee75d80fe7b041ab5c9979a0e89785066c19a17795de22798cd066d5ba22797a1063c1460319042022800201a8d22230868e1778499051c062000878e05181b605d8bba89b8ff632da7a62dda6d1051c0021e39c22031903e022810a0cb883a01a87fa6398cae11a81aa598406303180624e88392000878e022887a04280c60cb883a018801670898721149c823148dfa389815666d83a24b799a2189951d022c18e000878e3099c220668baa2ba814604280620e4801612c808a3d48e2a292848a1b39eea7a18d0e3b1974e22f856e14e846d063c19a051810a000878e018806a0059c22670889e5818bba12c8e2aa658a4a122824a063419b1298147111820206680c601a8752000883a8c7825a410889e0428016a0f81466c7420335e844506ac74e1d597b9066c0c6a0f9649042d032031c2020428f5a000806a005819a00180c61a3889e40b85ee77e81aa63640c706680060319b65066c0021e382020428f5a031832e20e806a00587fa066868e591a83e575824258f9e8656c874e27e966205886b25298e1e1e99281090c0c601a80021a3810aa0f95d60cb883a1fe8ade306824222589fa598916205886b2529898e5f3424301a80c61d395b1066c002031806a06682be227824204242bf042a83e5e7419b04280c60668243a0f9e1e575419b080810a3d69e862ea8016314819a89c822f1ba8ac1066c10a0808002a0f9cfa8bd90be46e90b64a191523d69e86172832e20e80161fe8ef63c6880a7caa5ae154a4ce3b18eba3f08ac636987ae06685de148978a5e09e625e5419b1fe98da10e98ad042c0c608080021e380620e4806a57f889e66e808a12c40c7018810a00580c60e480021e3819a0808bba21e818e12c419b018810a03182022ee80021e380166d7a59a2b040c71398062042820206697463e487263bd80020cb883a1fe951a598860e225862e61b89fa459916a0a28b3a2d2816205b8d368fb99b212ca4fe17f99a66668a820318b8a24a923666e419b066822e001419b080819a32d8f8e04280021e383920058d3e361422f04280626d5419b0668201042c10a08041771dd82a62ee8175080c20208b902601899cea0f8859080c22e7e0822e40998da01a800220e822e40982be1fe832e1d59662563945a08085de5eb420301a800208b90261d580161fe824259183de080a2925a7422f08b84e70af8cad08bd58a08b860e5ea422f1fe800220e832e08b958a59898d601899ca27e816e0e69afd111e83e12042bf353800108bc06a1d397a9080cef693489cd000c2be8988001043c372043410b0dc8109043c37e0c44037a638719000c2021298bba0af80620e48016083800212ca4ee9588fd2aa9986e33b87b666c817a2b08f1200d86360719d09000d03212982be3f48062000951e12ca4ce8e0aaa637e882e4b799b5000c4a60af8fd208382022ee806200583de12ca4ce8e0a4ee1ed87ba1118ac20008f1208b810e77644a701884a64fc99cd129c06240c845340f99d50afc06211499760af820212981b668744a711482be40f9a21114d0320afda1a0af806265c820206da04a6854203018839201a80161fe8202114960a65c828e1d49c22686902640b9a16001a83ea05987a5d585de22591620728956a4e945a35b9a01114d03240f8202018839201a87fa58399766879a222e687523daa83e14f987e5d6828e1778896458916a072a326a4e82d668180ca36699f9080c06211484a640f903289884b208099d5129c452018a26267384b208093f1114c4a68988451129c06240f903241084a6898998e018806a581a8b66758fd293baaa6109987266da97242944a789899c1114c06201a95fe66e828ea7199cd08ddc3233182c9080cc260d0820e8988565022c0163d4a8c63f2880a2ea877a8d0406311482361fe808a40f8062083884201a9032688975a129952a)) (q (ReplayFast.packedGroup 6 0x63a82920b582ce1c9825a88f838e0ec834902ec03e06895e202d8516642859a484908e02e839a05c81e5145c59a47e91ae0bc803e13f968a06895e264680ba0e680b6366991229c81721458b4a0a48a0e63a8dfa41c451700f82f213f968aac598fe646992601a803a2048fee02e839a02d8d9a644817229c8f528ae87263558bb216692028c991fe45791fa46b8c1206895e22e682d602c80ce6438992145899622ca57113fc03e06895e20bc80ba0e680b616691fa072a79213f98fd166c03e64682f26498c1206895e202d8c2e8c5990a29c8d9a64441a30bc80ba0e680b600f81a25a2816a06d8f525ca98ea266885642fa376ab28dfa112d33640542f300f991a00f893502ec03e646803e0bc968a649806a00e80b600f801630490223f8a4ee38aa83e64898fe63a8a4a204a4ba213848a34381ca64391fa02e8c2e644894664242f300f9926408a41664840b700f82f202d968a7af803e02d968a0bc806a00583c605281a2646803a645870664340b700f991a24d803e0bc801602d82d264440b700f844a02d990d112c14a0bc40b700f991a6498f5201a803a3fc82f2005899229580b66458c268a48b1a5788c52112a31620b839a47ea4ee072a69663f40b701a803a3fa803e64682f202d863e18e8e2a1ce9909145ca5691442f300f950107cc8ae0e341d702c91fe45791fa46b81d6171403f07c803e6d641f300f996201a871a00f82f289881f10bcc03e01a82f2068969232999023f48516aa99945145c03e63c88425cd806a0d091a20e68b2a6e385de19642f300f85160bc814a64d42f300f801614582d26518f5216698f25a4884257b85c21ac82f1170c03e00582d265181622a5803e5a481f205e91a20e6451700f85160e691a207cc06a07c451716685c23f4aaa61de803e14581c65a483e2651817a73b45c3145943a21e877a337459b00f806aac581f3329990100fc1f2068859a1de81f221c81a200f903254495f6359a4167208d5a0e68dfa652895a5cf459b40c81f200f859a1708e2a35845c307c9072166c1f206895f600f9512166872264198fa1cf88321daa0ca1708e2a3a8a1560e6476b07c81a257d803e54488760e685ea1708dfa3899006652904664ba2baac945c307c81a257d8b9a00f951216680161daa2be938993e655903e65a926629285c11dac03e54481f206895f6480a326312973d1c8c1f2ac58d65065cf5e84d863100fc06a00581f20f1803e05287d900fc06a00e815e40c81f20f581962b599066528802295945a00f9e4502dc0b601a803a1c1cc160e68016578992640899223d482d26448992295844a5a2ab1663f881232b444b0a3817a49da4763f498fd02dc44a02d83de0e6806a005803a64990223fa992218f8bba06d82d264298ea23c99125ca8ac6106a171112c0b606881f102dc44a02d439b0e698590d7c35e73082850e6cd82615404b09e804907cd0325a681f2652839aac9459b1c18a8a64f439b38980163669d2264b99062e482d2544814e2aa993e3bea2be61891fa0e681ca8c098f9053eaa62fe8e267c6814e28e42d3aa98bfa3898abaa409f1a053c14e0f941f3166993e0b4986207c814a54441f3211903e65a817a29c85ea55e8d2a3f581f2655992e02c9d7d0b4eb2638a801601a91a229299060b48d0d166cc0e29583a6618872205b951240f80b665a95f6a6591a28c58fc2641859a47e473b2b1a2a91c8c3a661882ba231a8de641a93663e43a72648a56211817a0ae83a62ef8b4aa59471b2228039157cd1e90e4417105855d186cfce18641b789881b5056cafa05646333d48631137c776137471740fa0491c0e6026284027009850d0f1c3d60f146cf2298c611b0cc2629a43db0ff8ee21d741f7243829e0f6a19a07d8315049c37604945af00585ad035c15203543e70f98c8d1aec17a1acdd3aa5044c359f957652e817a53e42870a184c212f84c66f244c36f184c26f545fb07485fa4a9a6b51abc462741468f5d796b91a0d5ea3fa886907bda3a694934255297761da81ed199de4679389be790438759989c21a08385125c496493420b0828651198e7d29b8a775192ceca2858eb9021c866021454f67c99ea24996ad125c54e12546470e186e20db86460e186e20db9de1191c6a276f462f32d98250aec1ca47e90be46e82ba2cca3d9189e21694baae9157d14a150855e78a461b862a4cd176e16e17646170ad851d14fc53e3eb4547825a0061519fb514cdf9a14ca02d183cb160bf8789181d18a47b82fa1de45ff5b09fbe5bb458716194ad17cd7d62b345ef0cdaa262df89c61e98d0632345d32eb8f2902bc0ae75845bf2bf9161161c00253145733088d2115bca7e68b456701a83e215f455343c848514fcee63ea453b302962668e8a92148420701a87fa3c28c1a08145238c5a32a2d044e71f1a559129cee2a5e445f7669f861ae9f4506ac01638a87b206aa83e2a89009114c0161ec900a17097fd10ecf6a1c843a37e19f361ab9d990afcd22) (ReplayFast.packedGroup 6 0x72087aa1f9824a92a877a1b1891216c80121a484391f9c7aa0f587e5092c06a2b682121e586160ad824a12ca0aa14247971e58b7d1c7c4ba07aa562708841e8e08fc23d49c82310a6323ee80ce1ea83720f041eb9589c22107a3823f28fc22fa9c823d489162548cb62c6849a03381ea8e2a9ae1eaa2f22b6821204084071c7840507ae3829589c22720841e3f289160338bea3d48b1a1f6895233c8fc20dc87e607a84b21dca27e2b6821203f9f7267a884e5b047e71deaac21eac0fe1ea9a8269a95ce08144bb958803a12e8c9d1f6c95253244bb04887c26a041231ff8509047c50a1ff83b902fc122143803a02fa56212e850a1ff83ba048850e00e80be12ea56214287fe201811d142da1e6e640bf048850a02f47cb1f09a8267da9b2197884a05c9d411f0c80e560465b67b83b76a2880e0ee40bf12ea3827208d8e02f83b63789b3e14baa125c18bba090865912ec1228e08fca720801612e4123958a38233f803a1c8a3827208d8e332812112ece1a2f740bb8e09c82363a56212e803a95880ba21f855f17798fe20499250d2d92640a99190ccd3ba2049415048c33202fe3820338cfe95895c62799c8235f8f528928122983814a2ee83560d7860a157849a0d29c1202f8d21104c41272da10e247a115104c41272c8922844441324684111e8db5206144cb80084c681644bf12fa0221e8a09112fe02213284be80a47a3131a0051c7d62a02f9b351accf1a41f457f1469cdd02dc06a13e857e0e280b5121d65e000977502dc6b202d80250d8c06a1f487c212b86e2121836115bc37e926a6e1103c40e691420356f8069051c2020518005026c2a62ba827a3099eea2eba2929b4a7620c5809a7a945475b290225b045272a1856d094c93e0c541170df806a04584821b8820e06a85521f1825201a811612086e20838bea1f287a27c387ad094c06a04584821b881aaa0f989a3da820e15487da3f3a176008802e094a65612d871e40085267bf85451f6c4821f1e83238984e70d9838a04e87c506ac20e005868a88b851e1398c5e31b8c7a3bb802226e81aa1528cae0dca5860ef454b1a28eeaa31431315283111f2cfca85d868a008a83e41ca64e0f2411732d8016120a7a65ff8f2a42ba7ce3b68c2626e900a04583661f1c0cea1f47b301a85060df837213e453301a837e02b439b1b8836e0e6452714c85261469ff51ebcd42000987518ad62218a96191ead61a000959d1e8ccae159443b21c8439154c55201a443b0ad84391e5e1d6a8943bb00f83b91cad30640f9fbd1adc0161eea47a3148b5e17e8f291acc6b235a409f02797d9085c21688946a319b849918dc0168808cd50d7c6360c7a0a10d1c31e0d186350cfc33e1ad86a280d433f0cfa03d09cc3f20fe98a1028d54a545953e09c835e1cc879652ca2a640880a2548954630983421ca47971e59522ac584691e5c33654582720d7954a54f902219a95465198c261cac77a2ea8aea3d492a20d58b1a18681321f2875d09cd54a545879654882720f4a2a652c42735458796548865e552880e1ca95462ee8356531803a1e894b2619827253a88f288b9ab91e8dc22143954a548880e3f18f5254592a20e4832ea318b523f294ea2029efe95747971ca954654587960d5a3fe3f49516468aaa6748a38253a967607194c634caa711e5cfd254f83d252c88ce54c8356468aaa653a953659d87930ae8b290a0cc26002828212242ab9349eea221aa1509ceac200b951691782aa00495220cd953e4a8954a09c82560acaa06552868a4088fca551aaa66ce427300892a222b82720d7950219a94651cacf7211a448b0e3898a1e5431f0c7848a00e8e2a1ca478f21f80391dac54e204874f5b39a8e2499a811d2c9de675473f2fea61e1e9473b200881e4f5472ba34872300f870720585dd157c55e27a84651c0df767b68462707469b1a6874e1d5872a5d2469b1a697721cd97411acc7c2708465b040868e101431f0c78489191c016316877614f463b7b99f8a1189c2908cc3ce08c861517ecc5e96f41af69d99f606b96cd177c822a4445571559acd171db82170db761a99b4516ad2b63a18a5d145c81a145459b1669a3a20399d9166c81a1ff99f9145c7fe58345131c08d9635f98a113fc11a16a44a71a58651115c2ce20696750d7c5125284267a2c954aaaf9a89025e1b202540e3665874a58940972d98b56025927e13c9e1226040970198b662d5a9fa1e48b662d5a96225d822209983f24e380662bd8b6a2db813a01080e2025a1de43b878a1259bd26f09bce6d084566e54267a4f82660d743b332082c90e6c646770434b6538e827c042f3a1699cd099c37209941a30688c3d0b5ca2e59e81725b542cf17e92a652f40f302480f1079ced23c4905902ec0ba7d541a306781a212f9cc276d41a37309db902edefa1319f7902dccc227a84a500fc0b600f806a00582f264681a25788b9a13f968a0cd8f5216692028c9851664280c202e9912389aaa635690162928bea)))) (q (q (q (ReplayFast.packedGroup 6 0x7088d6a039c7ba95840df8d9859102fc3de05081360888251015c0561dc8bba005837e0f783420c5a72a0a8894d015c0161dc80de03983520dfa72a25340530b08bba01580ae8d08cb63d4a2ba9e9810e0148591015c10e02b8bba01582e63d4a63232da7a616087e203a9271015c0ae4a4806a13e80560b780ae3d4a63232da7a61f840af3fd80be08380ae01e804502bc37e047806a02f820e05183de02b414701a8bba005835e0788ac2182411f02f80f31eda56102fcff670880be1a297c63bb90f21478c5e31b8c7a3d386462ee81aa4028b7e35788f613940bf0dc840214c40bb17881e1011cf5214f402b07d8879006e3829588c023f280be006802a7088016202804606da59a0338cae7bf83720df815204e808b97da72a87e8041011e3823f2801a00a8016202a5627088f5202f8bf27bf8cae05480ce97d8bb203c801a00a8016314a3823f2880a9589c220339efe02f8cae97d85363338bb22f68f528ba9c823b2815204e83720fda35e29385060df8d8e8938bea2c68e26300898295c846e88082561a286ee06384861618046238903214a81ba56b97665d881d68c5402b0059c82006a38202f808a0308c523338f528baa56202e85123a7945a3a88c022fc8bea054813a00aa9522f68bb2024846628c81f100ac01a7208f528baa56202f808a02e85123a8a38231480c2333835a00f8bea2c68e9e516803a2fc859a164841221f81ee2038fee67a99de00a99e5030e3822fa8f523148b1a720a2ea95880ba1448e9e5cb8cda033a40d02ee3823f283f2314880a334972e0338cae13ca5f5022c03a006a5621c8401b0228006958841e006820267880ba67b9a8a0308ff696684b20ee865e89f8f0a82c884e5b140c302280c202e841e006a5620018202678811e1968039047cd226a299ee001806a3c2866a15c88a28d8a2fa16940ff2548535030c08a001801a107820267880ba95899ee030824a196837200e40c30d59a8a00196c60cb83ba3c2a2a62288ff68a78d2102ec08a95880ba03f80c102ec08a95880ba030c11e00e40bb0068372092401b107808a001a3823f28c023f08bf22fa9c8237e8f5295880ba2c68baa3108b9e237a91e0ee87265a980c2142812240c883600ea9b203fa27e00682b6592835609984b205c85be22540c30a283ba00199ee6a2865a6978c1200e9c2203096c60cb88524b7817a55083aa066899272f852d030c0066a28c12697841e89f801a0ad8d220d5814612c81728c5884a2bf91f902ee3823f2808a00199e23cc8ef6022800695883ba02e812240c803a70880fe033a27e14b964a1fda9a26d78a8a8be959502ec08a0ee8cd2720a3823f2841e0898ef63f0a56267b9a8a196803a70880ce14b80ba5b180c289ba59a0ab84b1030c0063028ade348a492081a9a247289b65f340bb6a2800689f8d22924866a34d88a247fa2faa8c8355022c0be8e09c82022902a41081ea0308ef605896ce89f96260e899e20eb8cd202e834a033852e2a1a9a10ebd9e240a904289f96262e68ef61078fca31188dea6c8a6e5a98c0a2fa8b4e0968b7a0d582661b443a3022904240a81625b380c207a803a95899f6107a3823f28bf22fa9c823d48b1a2ea8b9e00688de0d296a6797835617b86920ad84b2197884a1f283ae2cf4163720a3823f2841e0308226958808a410902a67d8c022fc8bea37e8f520cb81622c68baa2e788de5a9a9b2a47885229b817a0a29c3a0ea422732d8915058c08a67880c202f83a20588e7a3a08a9e3a2a0827ae82260d543a3022902a410a382030a56267d8fca89ba59a12c834a9f482af197884e7cc41633bd904240a9626a688349030c08a410902a107a3823008f5208099e230282ae3eb85363ea872668e8bba2a4962603096ce0a3a4420328499030ca922d88c0a0f083ce0f581629388356480921246980c28fb908e24b8e869c642af022841e08081ea410902a02fa3823f29c8224589521f68cba68e80ba2a480ce14b934232b8ada7df41eb9589c2207a80ce14b42038e08bea3d48b1a1ef9e7507ae56202281ea8e08fca7208f522fc841e26c8a86080424b3d4a27e0f0aac2abe42037088372141815204e8cae14c9dd21a28ad2a8482aea1d41eb9589c22022904240a99f6107a3823f28fc22fa9c8207a852e0dc815204e8cae0fd83565b3841e37e8f520cb82025a98efa2148b864b799e26998b1a23742031078e422e7a9b222499e107ae562a20408b95884ba70880ce12e81ea9589c228e08fca3f08f52080808a79d85363ea87aa2d8973a8bcaa12084824a1a4879e1018499092c06a0e884ee184a07e3289da5080c1ea95880be89ba27e96684b203f99ea6a096c208095ce213a0ad022c71e3e8852e12e81ea958841e8e08fca3008bf22fa8f52720824a3338c461e988de3cc96a6341a91e0a2856e232843a00680fe2a6808a67aa2465b0443b3e88ad203c8985092c71e3e884ba092837e9b7424b1c78fa212e81ea958a3823f28fc22fc8f52) (ReplayFast.packedGroup 6 0x14d80620338cae2b6821203c9e661aa9eb50dac48214d8f5279da1c601881620daa4ce7308ce201d84f20338cae136852e0d58ada08480f20db8122166857a12a436f03d866677f851a788436b2fa8c0207a40c36cb88ce5be400300080c1017c002017428300082810d9c0021e3433f000833d0d8c002171435b000861d0d4c00214442ab00082a90d2c0021c6433b00086810b9c0020e141e700081e501fc00201f415f000815d0b7c0021db42d700089fd0b2c0020f1400f000800d0b1c0021b042b30008881021c00202142af0008d090a8c002340406f000806d0a1c0021fa42730008be1095c0029ac424b000855508ac0029c04227000a429088c00294f421b000a2b1083c0021d84207000a055080c0027a441f30009dc507bc00262841eb000838d078c00279e41df00087f1075d05e73b41a300081a1070ca7655840ab2428b7e02a8d1506ec0021df872d06cc0021cb41ab3f29ee1067c00209c8ec23ae895e2b340fb24180fa483408f023aa5607041770d784f1039c00233e405719380e63308d8a015a52a0b289e6275817631b8e227778f2505dc36a046864e0b187a1051ce92a108acd045d66e13a9896173976d00ec00200e88222059a82694989e5b3983215d84ae2909a6605e8a5674640e70da80e501dc00200e80763f4811501dc0761208f524028162168882501dc00200e8076045c116157407700080761208f52402803a05880f621784b234c849a45085ce10684c67ec40771208f52402869601d858d045c00200e88021424077058811606c8002052852e0588482400803a628828612f8fea051822a086836a10c81269db8a2a01d968e05d9dfa22384f613184ca26f9ffd05dc00236c9a8a149a025051c00206741170009002168858a38d8e420a1814a259819d03dc49e12040e7000993902ed6760b3902613040a773f9abd01ad22265e40630008039009ca6214840237f4a04e146a00d000c4020189efe0df80e60098022029837212080020518f6a111aac2626806a1ba86ee403901685d8e264cc967602ddce615f9ce101ac026008878a009802202983720518446626846a005806a0268f2a02e896d000c062029802611a848204e80ce05483660dc838a0838022005806a000872a92782b22c9878206ea716626a73217a8f2a07840a70188cad009c026018dc22008a262051402700883660dc80269278145009c37e0dc836604e815232b80226d48146008801a3d480161be886e1ba825614c80423e88b7e029890673696760b390320b58061008c0b632b802202d80cd008c02201a839a05d802202d820e03d81aaa0f81d63f2a7e6159802693487ae045896e11a989a1789efe1b741d702d80f6083817606a802215487c506ac54a2fa81b905dc0f600880b600581760458d4a29286ce06a8c6905dc0b608380f6008850e01a8fae07b81761b8a48e0db869a77041770cd861605d83d20de81ba1b1907221c8f6a7d241bb005868a88b8c5e31b8c7a3bb89ba0ce4177185801631383be1a2a22e3178c6e31e89baa8140f7008806a120a3b22ecaa12084837e117402302d8cae03d802206e817617494e106ec0f602d8022045850e08381761208f2a07b8aea2eb8c2617e9f0e18c97fea31856a72440f706e8cce00880b6125811600581ea1208c5242b8f2a25b989a2c38b12077843e075897203d41df21c81dd07ac0b6008811614381ee12041bb00880b6125811614381ba12090ae25b81d607781ea10f81ef0c7a55d07ac44671486c5077c3e277041d74779c1506ec0b6008811642b8f2a25b81ba99c844699741bb0408ba69b7836e601419b116a4cd03dc0e67bc9d0e1509ed1008c0b67bf802100cca8e2a28005008c3660e280222fb8bf200c402302d850e0dc815232b801603d80223f28bda3d4801a3cc900232d8eba126859211b40f70d9837e0e280ce005a6e204c8f1ea8589a2186875d008c0b614383660e2803204e80ce0548cae08380260059f3a3df87b226ba9e2867a4020e58f5a0088cb6abb80f6192aa2200682121c286a102dc37e0dc80b5063dc0a19d9c35058c01a12040e71389c2205880e505dc27a0098f29058dc221ee816288684ae70887d21f387ba8e081dd058c1760588f120059c221eea562898a47a85e86423d98f5e365875e32d860625b417770881621eea5621ad8481058dc22039c40289880e61df820e120a4ee0d841471df80261de411f34188a9043c69a63a972a1d1992103cc3ba03ac34a4108c9d02bc8222059a89022c8162089a75017c13a24c8489015ccc2362a24900dc31e20ba47a4464027009805693a82a61dda26e3d680ae2ee801605da2927ba896201787ee9de8035015c0ae00980f2a7840271008025014cbea3b793c5009c026015837201480160df8366054813a033a72a010a1fa2b6821277440530dc80267bf850e01580ae0148f9e005837e0d9815204e80ce02240270df9c220d080ae03a8cc24da802630a89ee27a8edea5e40eb)) (q (ReplayFast.packedGroup 6 0x6cf806204180fe00a41070418e6e394a125041e12a396a12103fc12203c40fb36585a204ba196309842103ad34a40a9341031c52e03aa26212c80f21208baa2ec8bba2e080620319dfa20680ee09890fe42a8d362c19abe4108ffd03bd64a59140eb03c84822ea8bb2018812219687c216684aa02b9a81031c4822ea8bb22ee8b82093802901fc2be40a99f649d96cd012e26212c84823d48d9e03d81621268d32179841a031403b00a806200e804a013c7c203a404b00e8162013804a12a84822ee802a14b841e6a099f62a180ee5b3887221d81f604183d241e829e12c826601f865e28983228ec8626082a03903bd9f60cb9a8237e8c161208bba3d4816220ba4e2947a60a47e828a0a591ae12ca3fa3fda26e6998ef632d863e9e69a39013c4829338c022fa804a12a803a2ee9b3e00a816220b852e01380ee08a81ea0f783562b4aa6203e902a67a96c2696832e07040fb058882e6a0a9b255e96cd03bc482107806209680f21f09a82a6c818a68e8bda0bd805d013c4829338bfa47a803a2ee9b3e00a81621078062013826a09d855e03b887a325907903bc27609a813a069a7a222b404f9338c022fe8bea47a822a07a887a0f7a77204a859e16a81ee2548cbe013404b00e802a058882e14b8482107806203c855e1f082c68a4827a9349a8267d96ce0d582421ac8c0e0cb804a1a2a60a12c887a0a58b9e91ca4ce6998bfa300a77209b8152069403b1208bba3d4841e3f48d9e0d0803a2ba87de309827a3648bfe38eaab100ec52e00e82420d5a26212c80f6058886612a80ee6a0a61a5b340ef03d802a00e83561208f523678dfa89884b2058886620b902a04296c100ec48210783de00e8aed00ac4823d4852e058802a03b900203f99ee898886603d998e5b1829603e40ff0ed806103bc0621208f5203b402b1208f52018802a03bcd9e196404f2b683e500ac06214b8162400802a09080fe196402b390816240080626a28fee3fa80061208f5214b841e0458bba6cf821200a80fe2938a7a68c88f65f280ee354a66e013897a2379b9e7809ff286c80723b880f260d9d9d00ac4822ee81621078029045c06204582138988659045cd22390816240080626a28fee001852e120998e04580fe29e9a322eca66e5db804e6cf8742066c77a7f34117196806103fc0626a28fee14b8006303816220b88665b180fe348a31647e91fe072915e8fc8bd627240ff120a4ce898816221980fe2ee9b3e39080626a28fee99b804e780410b05a899a42fa376ab2849903fe2626638e426258e3a5b18006120841e03f83560f8a61a0d08bba69b827a2ff40ff0188482107a2626638e3a6a28fee3fa8f520d083de1b58aea2ea8c268f99b3e22aa12d03eda5e042a51502bc63e1af9815017c4820028f9e3e880fa67880ae01884820b68f1e0458aea3d48016309805e20581220338fd2367834203f405f005828230984823c782da2ba8062066855e04e805e02a88de084a9b102acf5202a8c7d084da8a30982be2ba84823d4816220b8b9e5a981ce0cd811e23b41cf2e696ce0a3a955066da8a0af8b9a1208f52058882e2b58d9e89880f65b388dea2da956a6c41172ba8f520058822206902a196834230980ce3f48d9e03fc61a237aab102bc0fa678806202b904200e40af00580ae03382a903ec4820028fa23e78ef63d481620188afa3df80fa1dd807e12c849a2188d9e03d803a10688f21088e46205815e40c904277a80ce194852e5f2863e6b040fb0028c0a3bd87260af8afa058882e01881fa12c885eab0812219687c206b4013a61a2161bc87d694b84d62df801290982a20c5821e03e403b120877612c849a01f80f61068f523678dfa0028fa205888622b58fd203c8ef620b87260d0821a3df84aa1088e4603f8116077a98688586f2447a52e1358b7e0668012909a87607b80fa28d803a32b4117120877612c849a03d841a058882e11e856204585e232b835503fc06243d90fa34d91468e486da1a9a5462c28ff26a0407f120877612c80f20028062a788122196855e1f099f619784820028fa23e7816279a8e5a3a19e7278c90021a58369002c482107872608480fe1dd80f212c849a0db81ce14b807e30a800a0aca95a088436f12080fe126877612c80f20848062058886203da69e1069e0a1af9db24f09d65073c0f2058882e0188122196a4d21f084aa6a099f63058b862a1865e30e91fa072913e92e86da5b3841a61996a503fc16220b806203f80f2073852e0a681221969a8258999f62a18c0e8c591fa072a6965b388721de41cf073807603341cf084848232c81ce03340ff12082120188fea3fb9ec632c81ce3e99b3e6da816210780fe1dea3121be8cf503fcd4603f877a31c86ea19e436b120877612c8162338849a10796a621eaaae10685e607d80ce28984a66cf80c5084c2121208f523ea8bba05880f208886ea1de424f12a824e40a9222586424f14e9a81084c2127308075084c4823d4836a3ea8bba79d824e) (ReplayFast.packedGroup 6 0x40c99c21d28426018807a8c9881672f99a2480aace66b407f665998663a8f0a01f4097016805e027939e5a8998a249809666440a740c9605027c05e01680a663c809e031c81a01840a7017805a40c809f00599ce1d280972ea800604c880a8d0405b01698ea06c81e632b405b0118076016809658199ce03299a240f807a675409702580a5016c076011809e4ec960667387666fd903e001815e6759e36516831e299805a23f409f011809e029d03257f409f01d80971d981e22078cad017c016017407b9198005017c3d601d8cae05081360768c86064a66a07f919201e91c1011c0f201780463b48cad011c05e02982e20be80962ee80160f780c601180d284da98631b80063558f960058a660b48a060278239034cac20014047031804602540c701780a60be80962ee80763e780c60348006a3e88f1034c6060d6863a3fb8006665881651640c7017827a02580a63e78f920be8bba01da98a3b780c65c38005031caf231baa7e47b40a70b08097017827a3ca877e025869e1a68cae3b49f51025d8ea63d803e4cb405f0f7814a32b809602983f20fe805e60c40a7031814a3688cae050a2922ed88d602940c767380b34fc9989029c67e0f7903e67599be667881e22d8201025c3de04d8cae050814a01d8bba0058aee124a29202f8bb62358096236821e2bd84de029997e669903266b40a702999ce66299ba666881e17d88b608140a7029998625285f647440a7029997a40c99a1029ca7a22d894246c40970058bba094407f57e85ba8d840775d397d25d1405f31983b1013c0ce6ba404b3dc804e20687fe40e8049013c9b220687fe01387560179abe029964640e888e811828e19c816a636405f206903e013db2e5939ac6303875211f404b26ca86a6c69b2e6af815a0d9a0461c58b8a63699ce472816a072aa3900ec9b20e489260f89ac6a1a80ae6c8402b0749b02223a04605b81c674d400b20687fe68382621454007120802a3d4800601880f220585de208827e4688d9e6a096ce00288ce1638826068403306b962500ac0ce001400b0528007018848214b80c66cf800600c835603c800a012802a00e85262a18e7a2ad9a82586849a1f0875a8988b8e23c8199012c0f2018881632b400b03c852e00180320d580c61208f52058841e018804a0488fd289891a23679b62102804e3ec825e002404f0d08f329e98c26047896a03e870e077404b001852e00aa782296400b1208f520028fb1001c04e01880f22058cae001806201380f2048a26212c80f612091a2031835612688f2194a3d5001c06201380f2048a26212c80f612091a2001815e03183de012849a23c805d012c0060f7804a018804e03c812289884b21208f5236780f6468834a05780c6287849a23c86521069b9260d9fa1012c06201380f204884823d48d9e4688fd200180c61079b621028076a6b8faa002804a0f78ad101dcf329e981260aa40070138162018800621980fd017c6520c9400701384820318f5214b805e001902e5bc80963f480f601f8bc630594da77e80766c0409702c804d01fc52e031804e017800640b96f203b80f601f90ba42fa32646ea75a6c0807677e842603c407f89884b203d852e0318482013805e001902e5bc80ee0d28f522ca9b0203c807677e81fa3bdaaf901dc4823d48d9e38e83421078c262c688aa03688dd017c4823d4816220b841e303903241082be169a3160a391fa072839e9a5832a142a26203d8d9e12c83a601fa9b1013c16220b852e00e804e6a09626303810667d805e27896cd017c0f2013852e6a08c0e00e962612080c6058841e21c833612c805e0258a3e01d40970588872025405f03c804e04199f6058887212c865e00e80d26a0802a12080c66cfa4ce2fe8fca1a2810a01780ea08583d66b7410b8268e52827410714b804e6a08c0e00e962600a80c61208f52058882e107a26221980f6367834212c81ce699807f38e80f201de316480a3262e6852243f99e20968bfd013c03a01d829a00a804e018407700a806201380c6120a3b23d48fba32d803a00a902a58680623fb9b3e89891a212c80f29e9873211c8b8e7f3404b01d84820319b3e03a804a00e829a00e8162400852e0188096887a74a5a980f21f09a82303807d025c03a1de404b01880fe1208f9e0028162400a262012825e12940771208f9e018800600a8076678a4d203c877a898812101dc02a1208f9e00280960dd807502cc0fe0184097018834203f40771208f9e00280069389202436802a05780c66cf807605880ea400a286126852e025810632e80b1041c4823e7807605881060428ffd041cf9e400a28635480b34008f5232b84fe12981ed025cd1a1c9a1b2532847602580b2301812628a897903ac4820319b3e14b841e93381062548f9e01d818296c80ea001802a3ff8116678815e22d84f281c40eb12080c66cf852e04b80ea410902e0919df904be11a394a11d045c52e001802a3ff99e2042c8b67df41071208f5236780c6))) (q (q (ReplayFast.packedGroup 6 0x1a986aa75b9dba79593c21369cc24a49e4a7839e4e6fc8d72326842a4908dbd01ec0060d2815e01e9e36000877d01ec07a018800600f881613c407f002877d01ec00600f800206e4077055819d01cccaa26f91821e6406b0d78501019ccae0188086015c72200140530cfa04d011c00a11a40430008f2900dc73a0cc40333fb8f0a7b1402707c9de21af9d61007de82832812a751401300780120029a364089a39007c01240f903200180026b14013002823e68b400b001800300280160008036004877a007801a0099c829338eba3b18fca4c080ce2f788fa2408cae2b340270008f520058036004877a0078faa898a83e0028e1200ca60e00d80121dea83e0008f52005801e3ea8e120068e26386803e0f686ce3ea806232b83e2009401b898801900cc3523c4800d007cf9e352822e1ef401300d800a0008f5200580122c88faa2b08e263528e8e00c87bd004c1b600d800a00580023d48f9e0049d229338fb63ae8ec6a788bea3008fca983a98a02a9eea086827aa6782360ba80d5004c04600d8f9e00280020058e2a004826a09d801e07b811a20980ce18d8cae97d401f3d48f9e2ac8e26386a60e0158e922fd87a675d8ae201ca952508801e9648185004ce2a06da66e3898e12386804600d8f9e00280023d4803e010a60e0f68062014801216d8cad014c0463868e120008f5200280363e7804298383da00587a62fd8e2638a81b6014856a0fb8b7e41e81128ad40530d0a52a07740433898e2a00f80163b2835207ba47a0d080be046882603387d69ca8ace05483628809eee010404700d8f9e0008f5201990ed00dc00a00580023d4803e8d08fb22028a062928e8e2bc8c7a3b78ee20538e2a877824a0d481ee0d0838220980ceaac403316b87d607b84920ab401347b8606170830d002c00a8988012006c7220184013002a2620008f520058a663ee87763ea831e00f945a00483e209c80620068b161be86ea2df8026aa98d9a0538e262888fce014813a12d810276c9bee105842d009c1c61159cea1a99cd29fb9cd9004cf523ee87763ea831e0ad8872887907235686ce1b18bf21e58ea2333808e25f400b0188016000831e00280363d48a6623c8faa00f802601180120338031011c0023d48016299800a3eaa1b29fb8cd213392929b8866290097c231b81aa0d0820d00dcf52aa9814e3898bf23f49c8221eaaaa7b7907900cc076516831e00c970a02897625da97765d9880e05c82ba5d4899aac5965100cc81a1ff97925eb97265e6975a0e9ab16597401300f8016000831e3d48a663ea8fba00288f2009945a004881a02880320f4830200d870221e8fd236780ceaa98ea219b840e2a2855900ccfee1409dd9004c03e0008f520058a663ea831e3ee800a23c8026516803276c9dd66d484620069bee0be82ee02480ce04e815214082260aa98b601080de776a9e20049f3aa819dd226fab161159d1500cc31e39283d20c080361c0812a21e8d9e1c49bde1ab9d1d009c35e3c4881620885b60f78046180989d002c0023d48016299a2ad000c00200f806a00c800a0008bb22ee8baa00f802637e80c66ba9abe5919b1a0fa9b01009c00a000803e748802500cc00a000803eaa98fd2009c062206a88d002c0022ec8baa2d6803e002aaa68b48fd2009400b002ab160008bb22ea803e009800201a803d002c0022ec8baa00f800a3f4803201ac06220580cd00cc03e009c06220687fe00c9a0d002c0022ea803ea65800a00999aa018881a63396e60e99af5009c00a2ea803e018808a033400b8e0a9960008bb22ee8baa2e08b5a00f8026018881a2059cbe0f881c60b3834a002829a73b40279338dfaa6580022ec8bba2e0803e009a2620188033166881a1ff80ae67f4027018881a00c80266a898aa6ab83a65b4402730280ae58c80266b5403366d99ae2cb99a1000cbb22ee8baa2e08f5200f8002898ab163f491a2aa9807a01889da00c9a2a68e806a584403300c8fd201f9a566239bb25af407f02b807e033961501fcf0a488a9a2298998100cd6266a0803269d407b0008fd2aa9a2622ec8bba2ea8b8200f806202288225899a3a6a0803369999963028025000c0021578061000c0ce32b807a0058a062ec8baa2d680023df8fa202580323a89c8293380ce01f85f1025c1563a48451000c0162818bb22d68f523eb800200c815675da7f63a4848e31487a606f8bfa395814500ccbb2033a5f5000c0162818fae1c98bb22ee8baa3d4803e3ab800214f868e040882e21c833a00c407f2ee9c82889803e3e8806d01eccae2ea803e2d68b822ee8bb2006800a005814e0c1807aa0f887259d81c60f89cf501ecbb200f8b5a2e08bba006800a005814e0c1877a16e868e286400b20b8062166881a1ff85160029a0e6868c0a60599fe8b49cbe681952a55e8a725ad852221c9975017d9e62039a75016c05e01696aa4f696a1016c04601695fa02995fd016c28e025805a673998a66ea9c663c405b03c8046025807e016805e) (ReplayFast.packedGroup 6 0xa9a8d007c44a3ce8bc9004c01600880120f2907216c86c5004c026012903e0028016001800e0c7802200b800201190226998a7200e808e62681721729996038829200d806600f80122af801e212804e67d403f8d1a39e9c64037012903e0028016001800e0c7802200b800201190226998a7200e80360234027012903e0028016001800e0c7802200b800201190226998a7200eaac20389e823a8802500ed03e0f482c641e95ca0c4825aa4c8b4d00bc04a408903e00880063899072665800e002802e0f4808e00e806693e812a0c6403b001800e0008046012800a00dca0a25b402f0018e26009c02270d8006005806e00f40230128b9640f90220028006003831e626800201180161d3803205a8022389805e0198efa34ba3ca67d402300080460c781c669981d629c8eb273d400f008800e001a4ee0094023003800638aa4ee0189ebe21da2ee8e3912e5798f5e3f38c76015805a001400f00a8036002989a005896e008810e0038cae01185e278d400f002802a003803200d804a0338066008896e6268926664885632b804605a85e24d74023003802a89880160028062001803e024806d003c02a002989a001806a01c80220038c5e31b8c8a31e8fca3d7980a26e900a005a48e0cd800a001803e006804267d9a8e6659a660b2a28a19787365a58045003c016008a48e001803601c800a00a989a25b803a01185e200f810e014a7ce967800d008c006005833601c807621c806a00a800a626803e00688d288b8686a78868a6a3999600b82e69db8c7a1cd84b661d802101dc3fe3148c56317a59a08c9c520f2407370d9c0a0a1a47e3398e26a81a4a501ac0ce00dc06200d80e60154037018803600a800a626804a001806a052806601c8622015803205e804a002a2620218792664407301e807101ac06200d806a01d40370b7803501dc02a00c804a011800a62685d605a80620719ce6249876a0599a6289880660ae899a664406b00a80320128046002989a175816a0018e2625180122e48442019805f2678aaa04fa9bd016c0ce01d404b002804a00a801a6a0404b002804a17f805e03980063f4834e09588663148156898818e016800a25b80160188fee02c9fea7f3887e1d19a7d016c00a25b800693b989a898841a02c82f1012c00a25b800693b989a898805e02c8856012804605a899a01690be3cea3761b98d9d016c99a42e914671fa37e0d29a7d012c05e898801600280620018002016806a01f804a01e407f0229a5901ac00a001a4ee626817a25ba262005841a2ca90ba4519c7e69f815e0d29d2e99a9fa1017c02a6a040170028016898877d005c016002877e113878900cc00a15196cd005c0060058027a0f800a001803e00a801a6a396ce665a14667d401b00a800600f806220399ea40899f1005c00a1df800a006807e033813a019808205d806a025801a011800a0188006005803e00a878a0269876017804200c80266a0825a9ed40970028062001803e00a8091020c5da002989a0068062001803e00a8082024c54e203874d020c0920208bea2fc8c0218381e9024c65638981c602e80b5023c00a18a407f0158061006c00601f801a32b408b4099afd021c00a3398006018804a01e862293b989a4088b9666596ce0528f420a5885605e8066021801232496260aea941021c8ea425407b0008596389a5ae2ae894610d817e3b040730008e2696b92822ae8ec232c873d019c9a60199aea4099ae5019d03e7b3404f0dda4ee3f49c3612888662ab404b0b7803632b403b0f58065000d45a00f8002012849200e404b8988706018403b00f869a1df834500ac0060008086001806200f881600a945a011831e01c881a0d9834a25b989a01e877e012903e675841a00e872a0308bca2269af1012d89a0d9834a6cb99ce0bc8f4200e8bca1ca403b06388667f1402b021815e0d9834a00aa04201c8062001803e2068816005800293b8866626872a00e804a2519b0205e9d2e32b904d012c062001803e20680020058072021a4ee626815e0d9834a00aa042219872a00e9b2e205804e004881a205804a01183de16596461ae9b0100ec81a205903e2339af20e99b0e251859600e4087018800600f87fe2069a1a40f8002688407b018800600f87fe206800201e402b018800600f87fe206800200a807b8988716688402b001800201c806200f881600587860c282f60f783d2011802a2baa4d296f85fa42ba7ce3b789ba033896500ac0060008072018803e20580163ca80ce1ca80621ff881a001802a40f949a1d29af234b9a2293b98e500ac7fe2068e4a6cb9aea6c6815a012894600a4073001800201e8062001803e206881639283660d2815e02184f2516806a134808a01c9dd9022e26201b407300f8e4a1e282a676d8d7202391160bf808a7758eb277286fe1ba82223cb9bee774862e01c893a773408f08986ea772408b32686ca858923a432808a77286f676c408b10a9bed021c6ca78d9e3e1ba86f678c9dea)) (ReplayFast.packedGroup 3 0x28022006804a00890320058032001800e000804600280120079a6229c831e62681728989992215899a98692de0ae95ca37e80662ba8c2636780ce06582d5005c0060038002011804a002801200890320079a6229c80623fb8016009a26270d8ae63a58ea257ca0d1009c00a0068021007c0063898022002801e70d8019007c04a001800e0008046002896e0089032004831e6268032009810e0074027008800a8988019007c01e6644023004800a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  intro h16 h18 h64 h70 h78 h84 h90 h96 h112 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31040 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u127 (zu 62 1 [60,54,30] (by decide)) 127),(zp false [20,23,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R (R Z930 u84 84) u90 90),(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1521,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1521,Z1521⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 22 4 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨(R u70 Z1137 70),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u70 Z383 70),(zb 47 2 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1215,(zp true [11,26,59] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2017,(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨(R Z2809 u63 63),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z608,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z608,Z608⟩,⟨Z1394,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1394,Z1394⟩,⟨Z2176,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2176,Z2176⟩,⟨Z2962,(R (zp false [17,20,51] [] 0 0 (by decide)) u18 18),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [23,27,30] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1578,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1578,Z1578⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 26 1 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1160,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z1869,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1869,Z1869⟩,⟨Z2660,(zp false [6,24,30] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1248 u84 84) u96 96),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2046 u111 111),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2833 127),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [22,26] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1421,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),Z1421,Z1421⟩,⟨bk43.1.2.2.1.1,(zp false [6,27] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u18 18),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 7 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1050,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z1050,Z1050⟩,⟨(R u64 Z1634 64),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z323,(zb 33 2 (by decide)),Z323,Z323⟩,⟨Z1181,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1181,Z1181⟩,⟨Z1887,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z503 78),(m.conC 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1296,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1296,Z1296⟩,⟨Z2062,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z2062,Z2062⟩,⟨(R u64 Z2857 64),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1462 u90 90) u96 96),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2242,(R (zp false [17,29] [40] 1 0 (by decide)) u18 18),Z2242,Z2242⟩,⟨Z3067,(R (zp false [17,39,51] [] 0 0 (by decide)) u18 18),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z159,(zb 14 4 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),Z159⟩,⟨Z1099,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z1099,Z1099⟩,⟨Z1768,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z349,(zb 38 5 (by decide)),Z349,Z349⟩,⟨Z1199,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1199,Z1199⟩,⟨Z1964,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1964,Z1964⟩,⟨Z2757,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u18 18),Z2757,Z2757⟩⟩,⟨⟨Z565,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z565,Z565⟩,⟨(R Z1329 u18 18),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2091,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2091,Z2091⟩,⟨(R Z2890 u128 128),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z773 u111 111),(zp true [28,35] [32] 0 1 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1497,(R (zp true [21,22,47] [] 0 0 (by decide)) u112 112),Z1497,Z1497⟩,⟨bk45.2.1.1.1.1,(zp false [23,27] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3105,(zp false [18,27,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [20,29,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z934 u90 90),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1528,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u18 18),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 23 5 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1143,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1143,Z1143⟩,⟨Z1837,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u18 18),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z387,(zb 47 5 (by decide)),Z387,Z387⟩,⟨Z1219,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1219,Z1219⟩,⟨Z2022,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z2022,Z2022⟩,⟨(R u127 Z2815 127),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z612,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),Z612,Z612⟩,⟨Z1403,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨Z2198,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z2198,Z2198⟩,⟨Z2970,(R (zp false [17,23,29] [] 0 0 (by decide)) u18 18),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 0 2 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z995,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z995,Z995⟩,⟨Z1586,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(zp false [3,20,23] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 28 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1164,(zp true [7,35,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1875,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1875,Z1875⟩,⟨Z2668,(zp false [6,29,51] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 54 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1252 u84 84) u96 96),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2050,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z2050,Z2050⟩,⟨(R u64 Z2842 64),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [22,37] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1425,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),Z1425,Z1425⟩,⟨(R u43 Z2225 43),(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u18 18),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(R (zp false [17,27,57] [] 0 0 (by decide)) u18 18),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 8 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1064,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z1064,Z1064⟩,⟨(R u64 Z1643 64),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2521 113),(zp false [3,27,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,(zb 34 4 (by decide)),Z334,Z334⟩,⟨Z1185,(zp true [7,55,59] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u18 18),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 61 5 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1305 u90 90),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2066,(zp true [35,37,38] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2869,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2869,Z2869⟩⟩,⟨⟨Z724,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z724,Z724⟩,⟨Z1467,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3082,(zp false [18,20,23] [] 0 0 (by decide)),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z163,(zb 18 2 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),Z163⟩,⟨(R u70 Z1124 70),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1775,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z353,(zb 41 3 (by decide)),Z353,Z353⟩,⟨Z1203,(zp true [11,22,35] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R u70 Z1976 70),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2772,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u18 18),Z2772,Z2772⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨(R Z2099 u112 112),(zp true [37,38,59] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u18 18),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z804 78),(zp true [28,55] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1501,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1501,Z1501⟩,⟨bk45.1.2.1.2.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.1 127),(zp false [18,27,57] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),(zp false [20,29,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z958,(zp true [35,37] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1537,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1537,Z1537⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u18 18),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 24 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1151,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1151,Z1151⟩,⟨Z1856,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),Z1856,Z1856⟩,⟨Z2648,(zp false [6,18,27] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z392 70),(zb 48 5 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1224,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1224,Z1224⟩,⟨Z2029,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z2029,Z2029⟩,⟨Z2820,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z2820,Z2820⟩⟩,⟨⟨Z616,(R (R (zp true [19,61] [32] 0 1 (by decide)) u84 84) u126 126),Z616,Z616⟩,⟨Z1412,(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨Z2204,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z2204,Z2204⟩,⟨(R Z2993 u126 126),(R (zp false [17,23,53] [] 0 0 (by decide)) u18 18),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 0 5 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z999,(zp true [41,55] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R u127 Z1613 127),(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,23,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z300,(zb 31 0 (by decide)),Z300,Z300⟩,⟨Z1170,(zp true [7,37,38] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z1879,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1879,Z1879⟩,⟨(R Z2678 u84 84),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u18 18),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z475,(m.conC 9 (by decide)),Z475,Z475⟩,⟨Z1267,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1267,Z1267⟩,⟨Z2054,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z2054,Z2054⟩,⟨Z2847,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z703 78),(zp true [22,55] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1429,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1429,Z1429⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u18 18),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 9 5 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1082,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z1082,Z1082⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z341,(zb 37 0 (by decide)),Z341,Z341⟩,⟨Z1189,(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),Z1189,Z1189⟩,⟨bk109.1.1.2.2.1,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2731,(R (zp false [9,17,57] [] 0 0 (by decide)) u18 18),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1311,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1311,Z1311⟩,⟨Z2072,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2072,Z2072⟩,⟨Z2876,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1487,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u84 84) u126 126),Z1487,Z1487⟩,⟨bk43.2.2.1.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3094,(zp false [18,23,27] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z176,(zb 20 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z176⟩,⟨(R u70 Z1129 70),(zp true [7,21,55] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1782,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z372,(zb 42 1 (by decide)),Z372,Z372⟩,⟨Z1207,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1207,Z1207⟩,⟨(R u70 Z1984 70),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u18 18),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z594,(zp true [14,28] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1383,(zp true [14,41,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,18,51] [] 0 0 (by decide)) u18 18),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1513,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1513,Z1513⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3162 64),(zp false [18,29,51] [] 0 0 (by decide)),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(zp false [23,24,27] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z979,(zp true [35,55] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1573,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,17,57] [] 0 0 (by decide)) u18 18),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 25 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1155,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨Z1863,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1863,Z1863⟩,⟨Z2652,(zp false [6,23,29] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z396,(zb 51 4 (by decide)),Z396,Z396⟩,⟨Z1230,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1230,Z1230⟩,⟨Z2038,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z2038,Z2038⟩,⟨(R u127 Z2827 127),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1416,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u84 84) u90 90),Z1416,Z1416⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [17,24,30] [] 0 0 (by decide)) u18 18),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 3 4 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1009,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z1009,Z1009⟩,⟨(R u127 Z1617 127),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z310,(zb 31 5 (by decide)),Z310,Z310⟩,⟨Z1177,(zp true [7,38,55] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1883,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Z1883,Z1883⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z492 78),(zb 57 5 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1279,(zp true [14,22,28] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2058,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2058,Z2058⟩,⟨Z2852,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1433,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z1433,Z1433⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,23] [40] 1 0 (by decide)) u18 18),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3052,(R (zp false [17,30,39] [] 0 0 (by decide)) u18 18),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,(zb 14 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z141⟩,⟨Z1093,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1731,(zp true [22,37,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z345,(zb 38 1 (by decide)),Z345,Z345⟩,⟨Z1193,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1193,Z1193⟩,⟨Z1943,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨Z2750,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u18 18),Z2750,Z2750⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1319,(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),Z1319,Z1319⟩,⟨Z2081,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z2081,Z2081⟩,⟨Z2885,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2885,Z2885⟩⟩,⟨⟨Z758,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z758,Z758⟩,⟨Z1492,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1492,Z1492⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3101 u128 128),(zp false [18,23,53] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(zb 20 5 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨(R u70 Z1133 70),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1807,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),Z1807,Z1807⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 44 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1211,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1211,Z1211⟩,⟨Z1990,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1990,Z1990⟩,⟨(R Z2785 u126 126),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z602,(zp true [14,37] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1389,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2942,(R (zp false [17,20,27] [] 0 0 (by decide)) u18 18),Z2942,Z2942⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1517,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3174 64),(zp false [18,53,57] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (zu 62 1 [58,54,30] (by decide)) 127),(zp false [20,23,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R (R Z931 u84 84) u90 90),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1523,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1523,Z1523⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z193 u84 84),(zb 23 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨(R u70 Z1138 70),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,17,18] [] 0 0 (by decide)) u18 18),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z384,(zb 47 3 (by decide)),Z384,Z384⟩,⟨Z1216,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1216,Z1216⟩,⟨Z2018,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z2018,Z2018⟩,⟨Z2810,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2810,Z2810⟩⟩,⟨⟨Z609,(R (R (zp true [19,25] [16] 1 0 (by decide)) u84 84) u90 90),Z609,Z609⟩,⟨Z1395,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u84 84) u126 126),Z1395,Z1395⟩,⟨Z2177,(zp true [38,55,59] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2964,(R (zp false [17,20,53] [] 0 0 (by decide)) u18 18),Z2964,Z2964⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 0 0 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z986 u84 84),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1580,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 26 2 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1161,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1161,Z1161⟩,⟨Z1870,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),Z1870,Z1870⟩,⟨Z2662,(zp false [6,27,39] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z429,(zb 53 4 (by decide)),Z429,Z429⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R Z2047 u111 111),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2836,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2836,Z2836⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1422,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1422,Z1422⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,17] [40] 1 0 (by decide)) u18 18),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u18 18),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 7 2 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1051,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z1051,Z1051⟩,⟨Z1636,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1636,Z1636⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z328,(zb 33 3 (by decide)),Z328,Z328⟩,⟨Z1182,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1182,Z1182⟩,⟨Z1888,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z509 u90 90),(zb 61 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1301 u90 90),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2063,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z2063,Z2063⟩,⟨(R u64 Z2858 64),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1464 u84 84) u96 96),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,29] [46] 0 0 (by decide)) u18 18),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3069 64),(R (zp false [17,39,57] [] 0 0 (by decide)) u18 18),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨Z160,(zb 14 5 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),Z160⟩,⟨Z1104,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1104,Z1104⟩,⟨Z1769,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk113.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z350,(zb 39 2 (by decide)),Z350,Z350⟩,⟨Z1200,(zp true [11,21,35] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R Z1965 u6 6),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2763,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u18 18),Z2763,Z2763⟩⟩,⟨⟨Z579,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z579,Z579⟩,⟨Z1330,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1330,Z1330⟩,⟨Z2094,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2094,Z2094⟩,⟨(R Z2891 u128 128),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [28,37] [32] 0 1 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1498,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1498,Z1498⟩,⟨bk45.1.2.2.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [18,27,30] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [20,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z936,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),Z936,Z936⟩,⟨Z1530,(zp true [21,35,37] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u18 18),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 24 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1148,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1148,Z1148⟩,⟨Z1849,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1849,Z1849⟩,⟨Z2626,(R (zp false [6,17,33] [] 0 0 (by decide)) u18 18),Z2626,Z2626⟩⟩,⟨⟨Z388,(zb 48 0 (by decide)),Z388,Z388⟩,⟨Z1220,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1220,Z1220⟩,⟨Z2025,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z2025,Z2025⟩,⟨Z2817,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2817,Z2817⟩⟩,⟨⟨Z613,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),Z613,Z613⟩,⟨Z1409,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨Z2201,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z2201,Z2201⟩,⟨Z2971,(R (zp false [17,23,30] [] 0 0 (by decide)) u18 18),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z996,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z996,Z996⟩,⟨Z1589,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1589,Z1589⟩,⟨bk113.1.1.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 28 2 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1165,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1165,Z1165⟩,⟨Z1876,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1876,Z1876⟩,⟨Z2671,(zp false [6,29,53] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z455,(zb 54 2 (by decide)),Z455,Z455⟩,⟨(R (R Z1253 u84 84) u96 96),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2051,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2051,Z2051⟩,⟨Z2843,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [22,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1426,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),Z1426,Z1426⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [15,17] [46] 0 0 (by decide)) u16 16) u18 18),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u18 18),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 8 1 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1065,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R Z1646 u16 16),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,(zp false [3,29,30] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z335,(zb 35 1 (by decide)),Z335,Z335⟩,⟨Z1186,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u18 18),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 6 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1306,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1306,Z1306⟩,⟨Z2067,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z2067,Z2067⟩,⟨Z2870,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨Z741,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z741,Z741⟩,⟨Z1468,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,27] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3087,(zp false [18,20,29] [] 0 0 (by decide)),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z164,(zb 18 5 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z164⟩,⟨Z1125,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z1125,Z1125⟩,⟨Z1779,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.1.2.1.2.1,(zp false [6,9,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z359,(zb 41 4 (by decide)),Z359,Z359⟩,⟨Z1204,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z1204,Z1204⟩,⟨(R u70 Z1979 70),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2773,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u18 18),Z2773,Z2773⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1377,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1377,Z1377⟩,⟨(R Z2100 u112 112),(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2916,(R (zp false [17,18,29] [] 0 0 (by decide)) u18 18),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1503,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1503,Z1503⟩,⟨bk45.1.2.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),(zp false [20,39,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z959,(zp true [35,38] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u78 Z1553 78),(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,17,51] [] 0 0 (by decide)) u18 18),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 24 4 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1152,(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),Z1152,Z1152⟩,⟨Z1858,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1858,Z1858⟩,⟨Z2649,(zp false [6,18,29] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u70 Z393 70),(zb 51 0 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1225,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1225,Z1225⟩,⟨Z2032,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2032,Z2032⟩,⟨(R u127 Z2821 127),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z617,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),Z617,Z617⟩,⟨Z1413,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),Z1413,Z1413⟩,⟨Z2205,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z2205,Z2205⟩,⟨(R (R Z2994 u90 90) u126 126),(R (zp false [17,23,57] [] 0 0 (by decide)) u18 18),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 5 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1006,(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),Z1006,Z1006⟩,⟨(R u127 Z1614 127),(zp true [22,26,28] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z302,(zb 31 1 (by decide)),Z302,Z302⟩,⟨Z1173,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1173,Z1173⟩,⟨Z1880,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1880,Z1880⟩,⟨(R Z2679 u84 84),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z484 u14 14),(zb 56 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1270,(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),Z1270,Z1270⟩,⟨Z2055,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z2055,Z2055⟩,⟨(R u64 Z2848 64),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1430,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1430,Z1430⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(R (zp false [17,29,53] [] 0 0 (by decide)) u18 18),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 0 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1089,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z1089,Z1089⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z342,(zb 37 1 (by decide)),Z342,Z342⟩,⟨Z1190,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z1190,Z1190⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(zp false [9,23,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1313,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1313,Z1313⟩,⟨Z2076,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z2076,Z2076⟩,⟨Z2878,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1488,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3098,(zp false [18,23,29] [] 0 0 (by decide)),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z178,(zb 20 2 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z178⟩,⟨Z1130,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z1130,Z1130⟩,⟨Z1784,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 42 2 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1208,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1208,Z1208⟩,⟨(R u70 Z1985 70),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z596,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z596,Z596⟩,⟨Z1385,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1385,Z1385⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [17,18,53] [] 0 0 (by decide)) u18 18),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1514,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1514,Z1514⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,9,17] [] 0 0 (by decide)) u18 18),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 Z3169 64),(zp false [18,29,54] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),(zp false [23,24,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z981,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),Z981,Z981⟩,⟨Z1574,(zp true [21,41,55] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 25 4 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1157,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1157,Z1157⟩,⟨Z1864,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),Z1864,Z1864⟩,⟨Z2653,(zp false [6,23,57] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z399,(zb 51 5 (by decide)),Z399,Z399⟩,⟨Z1231,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1231,Z1231⟩,⟨Z2041,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2041,Z2041⟩,⟨(R u127 Z2828 127),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1417,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90) u112 112),Z1417,Z1417⟩,⟨bk43.2.1.1.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R Z2998 u90 90) u126 126),(R (zp false [17,24,39] [] 0 0 (by decide)) u18 18),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 3 5 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R Z1015 u18 18),(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u127 Z1618 127),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk113.1.1.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z315,(m.conC 11 (by decide)),Z315,Z315⟩,⟨Z1178,(zp true [7,38,59] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1884,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z496 78),(m.conC 2 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1280,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1280,Z1280⟩,⟨Z2059,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z2059,Z2059⟩,⟨Z2853,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1449,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96) u126 126),Z1449,Z1449⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,24] [40] 1 0 (by decide)) u18 18),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3057 64),(R (zp false [17,30,51] [] 0 0 (by decide)) u18 18),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨Z146,(zb 14 1 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),Z146⟩,⟨Z1094,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z1094,Z1094⟩,⟨Z1742,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z346,(zb 38 2 (by decide)),Z346,Z346⟩,⟨Z1194,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1194,Z1194⟩,⟨Z1946,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1946,Z1946⟩,⟨Z2754,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u18 18),Z2754,Z2754⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,55] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1320,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1320,Z1320⟩,⟨Z2082,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2082,Z2082⟩,⟨(R Z2887 u128 128),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z764,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z764,Z764⟩,⟨Z1493,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1493,Z1493⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3102,(zp false [18,23,57] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z189,(zb 22 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z189⟩,⟨Z1134,(zp true [7,22,55] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z380 70),(m.conC 4 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1212,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1212,Z1212⟩,⟨Z1996,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1996,Z1996⟩,⟨(R Z2786 u126 126),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z603,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z603,Z603⟩,⟨Z1391,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2946,(R (zp false [17,20,29] [] 0 0 (by decide)) u18 18),Z2946,Z2946⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1518,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1518,Z1518⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3176,(zp false [18,54,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128),(zp false [20,27,29] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z932 u84 84),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1524,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1524,Z1524⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z194,(zb 23 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z194⟩,⟨(R u70 Z1140 70),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,17,23] [] 0 0 (by decide)) u18 18),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z385,(zb 47 4 (by decide)),Z385,Z385⟩,⟨Z1217,(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),Z1217,Z1217⟩,⟨Z2020,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨(R Z2811 u63 63),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z610,(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),Z610,Z610⟩,⟨Z1397,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u96 96),Z1397,Z1397⟩,⟨Z2178,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z2178,Z2178⟩,⟨Z2965,(R (zp false [17,23,24] [] 0 0 (by decide)) u18 18),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z988,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z988,Z988⟩,⟨Z1583,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 26 4 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1162,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1162,Z1162⟩,⟨Z1873,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1873,Z1873⟩,⟨Z2665,(zp false [6,29,33] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1250 u84 84),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2048 u111 111),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2840,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1423,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u18 18),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 7 3 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1056,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z1056,Z1056⟩,⟨(R u64 Z1638 64),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z331,(zb 33 4 (by decide)),Z331,Z331⟩,⟨Z1183,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1183,Z1183⟩,⟨Z1889,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u18 18),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z512,(m.conC 7 (by decide)),Z512,Z512⟩,⟨(R Z1302 u90 90),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2064,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z2064,Z2064⟩,⟨(R u64 Z2860 64),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,57] [40] 1 0 (by decide)) u18 18),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3070 64),(R (zp false [17,51,53] [] 0 0 (by decide)) u18 18),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z161,(zb 18 0 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),Z161⟩,⟨Z1110,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z1110,Z1110⟩,⟨Z1772,(zp true [22,41,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z351,(zb 41 0 (by decide)),Z351,Z351⟩,⟨Z1201,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z1201,Z1201⟩,⟨(R Z1967 u6 6),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2764,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u18 18),Z2764,Z2764⟩⟩,⟨⟨(R Z586 u16 16),(zp true [11,35] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1360,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨(R Z2096 u112 112),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2892 u128 128),(R (zp false [17,18,20] [] 0 0 (by decide)) u18 18),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z775 u111 111),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1499,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1499,Z1499⟩,⟨bk45.2.1.1.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [18,27,51] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127),(zp false [20,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z941,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z941,Z941⟩,⟨Z1532,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u18 18),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 24 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1149,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1149,Z1149⟩,⟨Z1850,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1850,Z1850⟩,⟨Z2628,(R (zp false [6,17,39] [] 0 0 (by decide)) u18 18),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z390 70),(zb 48 2 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1221,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1221,Z1221⟩,⟨Z2026,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2026,Z2026⟩,⟨(R u127 Z2818 127),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z614,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),Z614,Z614⟩,⟨Z1410,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),Z1410,Z1410⟩,⟨Z2202,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2202,Z2202⟩,⟨Z2975,(R (zp false [17,23,39] [] 0 0 (by decide)) u18 18),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 3 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z997,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z997,Z997⟩,⟨Z1610,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1610,Z1610⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 28 4 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1166,(zp true [7,35,55] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1877,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1877,Z1877⟩,⟨(R Z2676 u84 84),(zp false [6,29,54] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z459,(m.conC 3 (by decide)),Z459,Z459⟩,⟨Z1254,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1254,Z1254⟩,⟨Z2052,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z2052,Z2052⟩,⟨(R u64 Z2845 64),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (zp true [22,47] [16] 1 0 (by decide)) u112 112),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1427,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),Z1427,Z1427⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u18 18),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 9 0 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1068,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z1068,Z1068⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z336,(zb 35 2 (by decide)),Z336,Z336⟩,⟨Z1187,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨Z1913,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),Z1913,Z1913⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,17,39] [] 0 0 (by decide)) u18 18),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1308,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1308,Z1308⟩,⟨Z2068,(zp true [35,37,55] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2872,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1471,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u84 84) u126 126),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,29] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3092,(zp false [18,20,57] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z165,(zb 19 2 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z165⟩,⟨(R u70 Z1127 70),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1780,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1780,Z1780⟩,⟨Z2574,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u18 18),Z2574,Z2574⟩⟩,⟨⟨Z360,(zb 41 5 (by decide)),Z360,Z360⟩,⟨Z1205,(zp true [11,22,55] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z1981,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1981,Z1981⟩,⟨Z2776,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u18 18),Z2776,Z2776⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1381,(zp true [14,38,59] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R Z2101 u112 112),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,18,30] [] 0 0 (by decide)) u18 18),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z808,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z808,Z808⟩,⟨Z1506,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1506,Z1506⟩,⟨bk45.2.1.1.2.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u64 (zu 63 0 [61,55,47] (by decide)) 64),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z960,(zp true [35,41] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [3,17,53] [] 0 0 (by decide)) u18 18),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1153,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨Z1859,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),Z1859,Z1859⟩,⟨Z2650,(zp false [6,20,29] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R u70 Z394 70),(zb 51 1 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1226,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1226,Z1226⟩,⟨Z2034,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2034,Z2034⟩,⟨(R u127 Z2822 127),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z618,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z618,Z618⟩,⟨Z1414,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u90 90) u96 96),Z1414,Z1414⟩,⟨Z2206,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z2206,Z2206⟩,⟨(R (R Z2995 u90 90) u126 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u18 18),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 10 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1007,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1007,Z1007⟩,⟨Z1615,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z308,(zb 31 2 (by decide)),Z308,Z308⟩,⟨Z1175,(zp true [7,37,55] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1881,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),Z1881,Z1881⟩,⟨(R Z2680 u84 84),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u78 Z486 78),(zb 57 3 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1275,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1275,Z1275⟩,⟨Z2056,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z2056,Z2056⟩,⟨(R u64 Z2849 64),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1431,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96) u112 112),Z1431,Z1431⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [17,29,54] [] 0 0 (by decide)) u18 18),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 11 1 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1090,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z1090,Z1090⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z343,(zb 37 3 (by decide)),Z343,Z343⟩,⟨Z1191,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1191,Z1191⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,37,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2748,(zp false [9,23,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,37] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1314,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1314,Z1314⟩,⟨Z2078,(zp true [35,38,55] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2879,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨Z750,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z750,Z750⟩,⟨Z1489,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1489,Z1489⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3099 u128 128),(zp false [18,23,39] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z182,(zb 20 3 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z182⟩,⟨(R u70 Z1131 70),(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z376 u6 6),(zb 42 3 (by decide)),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1209,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1209,Z1209⟩,⟨(R u70 Z1988 70),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2783,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2783,Z2783⟩⟩,⟨⟨Z597,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z597,Z597⟩,⟨Z1387,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1387,Z1387⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,18,54] [] 0 0 (by decide)) u18 18),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1515,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1515,Z1515⟩,⟨bk109.2.1.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u64 Z3171 64),(zp false [18,30,53] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(zp false [23,24,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R Z983 u84 84),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1575,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨(R Z2457 u16 16),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 25 5 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1158,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨Z1866,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1866,Z1866⟩,⟨Z2654,(zp false [6,24,27] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z404,(zb 53 0 (by decide)),Z404,Z404⟩,⟨Z1237,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1237,Z1237⟩,⟨(R Z2043 u111 111),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2830 127),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1418,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90),Z1418,Z1418⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,18] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2999,(R (zp false [17,24,53] [] 0 0 (by decide)) u18 18),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,(zb 6 4 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z88⟩,⟨Z1042,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z1042,Z1042⟩,⟨(R Z1619 u96 96),(R (zp true [22,28,47] [] 0 0 (by decide)) u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z320,(zb 33 0 (by decide)),Z320,Z320⟩,⟨Z1179,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1179,Z1179⟩,⟨Z1885,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨bk49.2.1.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 8 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1292,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1292,Z1292⟩,⟨Z2060,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z2060,Z2060⟩,⟨(R u64 Z2854 64),(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z713 78),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,27] [40] 1 0 (by decide)) u18 18),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3063 64),(R (zp false [17,30,53] [] 0 0 (by decide)) u18 18),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z152,(zb 14 2 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),Z152⟩,⟨Z1095,(zp true [7,14,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1754,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z347,(zb 38 3 (by decide)),Z347,Z347⟩,⟨Z1196,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z1196,Z1196⟩,⟨Z1949,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1949,Z1949⟩,⟨Z2755,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u18 18),Z2755,Z2755⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1323,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1323,Z1323⟩,⟨Z2085,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z2085,Z2085⟩,⟨(R Z2888 u128 128),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z767,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z767,Z767⟩,⟨Z1494,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u126 126),Z1494,Z1494⟩,⟨bk107.2.2.1.1.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3103 u128 128),(zp false [18,24,27] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(zb 22 2 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R u70 Z1135 70),(zp true [7,22,59] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z381 70),(zb 47 0 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1213,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1213,Z1213⟩,⟨Z2003,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z2003,Z2003⟩,⟨Z2787,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨Z605,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z605,Z605⟩,⟨Z1392,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1392,Z1392⟩,⟨Z2155,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,⟨Z2958,(R (zp false [17,20,30] [] 0 0 (by decide)) u18 18),Z2958,Z2958⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1519,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1519,Z1519⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3183,(zp false [20,23,29] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128),(zp false [20,27,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R (R Z933 u84 84) u90 90),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1526,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1526,Z1526⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,17,18] [] 0 0 (by decide)) u18 18),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 23 2 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u70 Z1141 70),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1833,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1833,Z1833⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,17,27] [] 0 0 (by decide)) u18 18),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z386,(m.conC 10 (by decide)),Z386,Z386⟩,⟨Z1218,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1218,Z1218⟩,⟨Z2021,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z2021,Z2021⟩,⟨(R Z2812 u63 63),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z611,(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),Z611,Z611⟩,⟨Z1398,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1398,Z1398⟩,⟨Z2195,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z2195,Z2195⟩,⟨Z2968,(R (zp false [17,23,27] [] 0 0 (by decide)) u18 18),Z2968,Z2968⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 0 1 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z994,(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),Z994,Z994⟩,⟨Z1584,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨bk49.1.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩⟩,⟨⟨(R u70 Z289 70),(zb 28 0 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1163,(zp true [7,35,37] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1874,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z1874,Z1874⟩,⟨Z2666,(zp false [6,29,39] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 54 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1251 u96 96),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2049,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨Z2841,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [22,35] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1424,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),Z1424,Z1424⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [15,17] [40] 0 0 (by decide)) u16 16) u18 18),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u18 18),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 7 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1057,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z1057,Z1057⟩,⟨(R u64 Z1640 64),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z333,(zb 33 5 (by decide)),Z333,Z333⟩,⟨Z1184,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1184,Z1184⟩,⟨Z1890,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,17,24] [] 0 0 (by decide)) u18 18),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 61 4 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1304 u90 90),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2065,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z2065,Z2065⟩,⟨Z2867,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z720 78),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1466,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3080,(R (zp false [17,51,54] [] 0 0 (by decide)) u18 18),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z162,(zb 18 1 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),Z162⟩,⟨Z1122,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1122,Z1122⟩,⟨Z1774,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z352,(zb 41 1 (by decide)),Z352,Z352⟩,⟨Z1202,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1202,Z1202⟩,⟨(R u70 Z1973 70),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2770,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u18 18),Z2770,Z2770⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1362,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1362,Z1362⟩,⟨(R Z2097 u112 112),(zp true [37,38,55] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2893,(R (zp false [17,18,23] [] 0 0 (by decide)) u18 18),Z2893,Z2893⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1500,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.2,(zp false [27,51] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(zp false [18,27,53] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z957,(zp true [35,37] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1534,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1534,Z1534⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,17,30] [] 0 0 (by decide)) u18 18),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 24 2 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1150,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1150,Z1150⟩,⟨Z1853,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1853,Z1853⟩,⟨Z2636,(R (zp false [6,17,51] [] 0 0 (by decide)) u18 18),Z2636,Z2636⟩⟩,⟨⟨(R u70 Z391 70),(zb 48 4 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1223,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1223,Z1223⟩,⟨Z2028,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨Z2819,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨Z615,(R (R (zp true [19,61] [16] 1 0 (by decide)) u84 84) u126 126),Z615,Z615⟩,⟨Z1411,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),Z1411,Z1411⟩,⟨Z2203,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2203,Z2203⟩,⟨Z2986,(R (zp false [17,23,51] [] 0 0 (by decide)) u18 18),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 4 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z998,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z998,Z998⟩,⟨(R u127 Z1611 127),(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u70 Z296 70),(m.conC 5 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1167,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨Z1878,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z1878,Z1878⟩,⟨(R Z2677 u84 84),(zp false [6,29,57] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z463,(zb 54 5 (by decide)),Z463,Z463⟩,⟨Z1255,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z1255,Z1255⟩,⟨Z2053,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z2053,Z2053⟩,⟨Z2846,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1428,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1428,Z1428⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u127 bk107.2.2.2.1.1 127),(R (zp false [17,29,39] [] 0 0 (by decide)) u18 18),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 9 4 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1070,(zp true [7,11,22] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z340,(zb 36 5 (by decide)),Z340,Z340⟩,⟨Z1188,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1188,Z1188⟩,⟨bk109.1.1.2.1.1,(zp true [26,35,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,17,53] [] 0 0 (by decide)) u18 18),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,22] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1310,(zp true [14,26,28] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2069,(zp true [35,37,59] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2873,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1477,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3093,(zp false [18,23,24] [] 0 0 (by decide)),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z172,(zb 20 0 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),Z172⟩,⟨Z1128,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z1128,Z1128⟩,⟨Z1781,(zp true [22,55,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z363,(zb 42 0 (by decide)),Z363,Z363⟩,⟨Z1206,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1206,Z1206⟩,⟨(R u70 Z1982 70),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2779,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u18 18),Z2779,Z2779⟩⟩,⟨⟨Z593,(zp true [14,22] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1382,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1382,Z1382⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,18,39] [] 0 0 (by decide)) u18 18),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1507,(zp true [21,26,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 Z2312 45),(R (zp false [3,6,17] [] 0 0 (by decide)) u18 18),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3160 64),(zp false [18,29,39] [] 0 0 (by decide)),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),(zp false [20,54,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z962,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z962,Z962⟩,⟨Z1572,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,17,54] [] 0 0 (by decide)) u18 18),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 25 0 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1154,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨Z1862,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1862,Z1862⟩,⟨Z2651,(zp false [6,23,27] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R u70 Z395 70),(zb 51 2 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1227,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1227,Z1227⟩,⟨Z2035,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z2035,Z2035⟩,⟨Z2823,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2823,Z2823⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1415,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),Z1415,Z1415⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2996 u90 90),(R (zp false [17,24,29] [] 0 0 (by decide)) u18 18),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 3 2 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1008,(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),Z1008,Z1008⟩,⟨(R u127 Z1616 127),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z309,(zb 31 4 (by decide)),Z309,Z309⟩,⟨Z1176,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1176,Z1176⟩,⟨Z1882,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z489,(zb 57 4 (by decide)),Z489,Z489⟩,⟨Z1278,(zp true [14,22,26] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2057,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z2057,Z2057⟩,⟨(R u64 Z2851 64),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z709 78),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1432,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96),Z1432,Z1432⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,20] [40] 1 0 (by decide)) u18 18),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u18 18),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 11 2 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1091,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1091,Z1091⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z344,(zb 38 0 (by decide)),Z344,Z344⟩,⟨Z1192,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1192,Z1192⟩,⟨Z1939,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1939,Z1939⟩,⟨Z2749,(zp false [9,29,57] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1317,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨Z2079,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z2079,Z2079⟩,⟨Z2882,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩,⟨⟨Z755,(zp true [26,59] [16] 1 0 (by decide)),Z755,Z755⟩,⟨Z1490,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112) u126 126),Z1490,Z1490⟩,⟨bk107.2.1.2.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3100 u128 128),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z185,(zb 20 4 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z185⟩,⟨Z1132,(zp true [7,22,35] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.1,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zb 44 0 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1210,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1210,Z1210⟩,⟨(R u70 Z1989 70),(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2784 u126 126),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z599,(zp true [14,35] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1388,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u18 18),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1516,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1516,Z1516⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u18 18),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3173 64),(zp false [18,33,39] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [23,27,29] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z984 u84 84),(zp true [37,38] [32] 0 1 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1577,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 26 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1159,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1159,Z1159⟩,⟨Z1867,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1867,Z1867⟩,⟨Z2659,(zp false [6,24,29] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z406,(zb 53 1 (by decide)),Z406,Z406⟩,⟨Z1243,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1243,Z1243⟩,⟨(R Z2044 u111 111),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2831 127),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1419,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),Z1419,Z1419⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [17,24,57] [] 0 0 (by decide)) u18 18),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 6 5 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1045,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z1045,Z1045⟩,⟨(R u64 Z1629 64),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z321,(zb 33 1 (by decide)),Z321,Z321⟩,⟨Z1180,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1180,Z1180⟩,⟨Z1886,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z500,(m.conC 0 (by decide)),Z500,Z500⟩,⟨Z1293,(zp true [14,22,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2061,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z2061,Z2061⟩,⟨(R u64 Z2855 64),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [17,29] [40] 0 0 (by decide)) u18 18),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3065 64),(R (zp false [17,33,39] [] 0 0 (by decide)) u18 18),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z158,(zb 14 3 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),Z158⟩,⟨Z1097,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z1097,Z1097⟩,⟨Z1755,(zp true [22,38,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z348,(zb 38 4 (by decide)),Z348,Z348⟩,⟨Z1197,(zp true [11,21,26] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1955,(zp true [26,41,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2756,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u18 18),Z2756,Z2756⟩⟩,⟨⟨Z559,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z559,Z559⟩,⟨Z1326,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1326,Z1326⟩,⟨Z2087,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2087,Z2087⟩,⟨Z2889,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2889,Z2889⟩⟩,⟨⟨(R Z772 u111 111),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1496,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1496,Z1496⟩,⟨bk45.1.2.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3104 u128 128),(zp false [18,24,29] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(zb 22 3 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1136,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1136,Z1136⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u70 Z382 70),(zb 47 1 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1214,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1214,Z1214⟩,⟨Z2006,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨Z2797,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2797,Z2797⟩⟩,⟨⟨Z607,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z607,Z607⟩,⟨Z1393,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),Z1393,Z1393⟩,⟨Z2175,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z2175,Z2175⟩,⟨Z2959,(R (zp false [17,20,39] [] 0 0 (by decide)) u18 18),Z2959,Z2959⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1520,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1520,Z1520⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u127 Z3250 127),(zp false [20,23,33] [] 0 0 (by decide)),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
