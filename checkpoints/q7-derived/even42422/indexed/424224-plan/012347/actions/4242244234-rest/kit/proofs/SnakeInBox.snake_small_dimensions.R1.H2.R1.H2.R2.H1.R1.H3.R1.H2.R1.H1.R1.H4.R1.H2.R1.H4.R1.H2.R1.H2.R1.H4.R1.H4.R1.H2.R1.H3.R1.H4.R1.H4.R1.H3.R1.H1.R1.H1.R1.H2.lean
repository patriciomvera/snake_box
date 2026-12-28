import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35573 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17346912833) (lf 8597242509288496) (lf 3589)) (node (lf 62218925) (lf 16514593382430) (lf 62218925) (lf 62218925)) (node (lf 14112034373) (lf 6415534129699870) (lf 14112034373) (lf 14112034373)) (node (lf 62771943) (lf 6203875186985992) (lf 62771943) (lf 62771943))) (node (node (lf 11279883) (lf 207141) (lf 15968447265852) (lf 11279883)) (node (lf 91699) (lf 15420057501768) (lf 91699) (lf 91699)) (node (lf 6020685853350202382) (lf 16519563108424) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34019330733) (lf 11701385712654) (lf 34019330733) (lf 34019330733))) (node (node (lf 14429703) (lf 217429) (lf 14429703) (lf 14429703)) (node (lf 16257413657) (lf 25010140206) (lf 16257413657) (lf 16257413657)) (node (lf 111315) (lf 8880230658773050) (lf 111315) (lf 111315)) (node (lf 34557254377) (lf 9023436949084180) (lf 34557254377) (lf 34557254377))) (node (node (lf 91811) (lf 42807320) (lf 91811) (lf 91811)) (node (lf 50165423) (lf 33887942776) (lf 50165423) (lf 50165423)) (node (lf 66435789) (lf 14522670142502) (lf 66435789) (lf 66435789)) (node (lf 6777925770117427256) (lf 9018903879504934) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 75403) (lf 34560406241) (lf 7331429738380336) (lf 75403)) (node (lf 14910510607) (lf 32263460976) (lf 14910510607) (lf 14910510607)) (node (lf 31325523593) (lf 7260783699850270) (lf 31325523593) (lf 31325523593)) (node (lf 32407670473) (lf 8174887233413128) (lf 32407670473) (lf 32407670473))) (node (node (lf 27425576068) (lf 203057) (lf 16248963387452) (lf 27425576068)) (node (lf 47008405) (lf 17072537792608) (lf 47008405) (lf 47008405)) (node (lf 15187877453) (lf 17349565544560) (lf 15187877453) (lf 15187877453)) (node (lf 32409245391) (lf 15962004813838) (lf 32409245391) (lf 32409245391))) (node (node (lf 20574972553) (lf 218465) (lf 20574972553) (lf 20574972553)) (node (lf 8471737899) (lf 30112530486) (lf 8471737899) (lf 8471737899)) (node (lf 25473609) (lf 8741143242129472) (lf 25473609) (lf 25473609)) (node (lf 124531) (lf 6274934884556836) (lf 124531) (lf 124531))) (node (node (lf 15829951136902) (lf 50366016) (lf 15829951136902) (lf 15829951136902)) (node (lf 8740172337) (lf 15416288133144) (lf 8740172337) (lf 8740172337)) (node (lf 58981) (lf 28366108720) (lf 58981) (lf 58981)) (node (lf 8777846451450040) (lf 9019865952186406) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 51712645) (lf 206083) (lf 16241715607602) (lf 51712645)) (node (lf 25681548967) (lf 13768365740086) (lf 25681548967) (lf 25681548967)) (node (lf 8177645701662856) (lf 7473126884546590) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773995) (lf 16236078462984) (lf 62773995) (lf 62773995))) (node (node (lf 14179607584390) (lf 201023) (lf 8319481066606660) (lf 14179607584390)) (node (lf 8470160935) (lf 27688737816) (lf 8470160935) (lf 8470160935)) (node (lf 32405562061) (lf 7895341500241966) (lf 32405562061) (lf 32405562061)) (node (lf 17343766125) (lf 11427313110036) (lf 17343766125) (lf 17343766125))) (node (node (lf 95899) (lf 203119) (lf 95899) (lf 95899)) (node (lf 16794286651) (lf 28504533056) (lf 16794286651) (lf 16794286651)) (node (lf 8741146621743256) (lf 8883531072729160) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 65399539) (lf 8175440747327524) (lf 65399539) (lf 65399539))) (node (node (lf 27554341) (lf 65095288) (lf 27554341) (lf 27554341)) (node (lf 17618139967664) (lf 7894101596861464) (lf 17618139967664) (lf 17618139967664)) (node (lf 120483) (lf 16795920558136) (lf 120483) (lf 120483)) (node (lf 17346914877) (lf 12117460672554) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 43851399) (lf 208149) (lf 17616915691576) (lf 43851399)) (node (lf 90673) (lf 17343529416762) (lf 90673) (lf 90673)) (node (lf 11688645606021700) (lf 13218612281398) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12814822679300172) (lf 9023160460562440) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 40184467) (lf 213321) (lf 40184467) (lf 40184467)) (node (lf 33201942183) (lf 32253730846) (lf 33201942183) (lf 33201942183)) (node (lf 6128983214411523140) (lf 7894517940256822) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17343750705) (lf 8316176089247764) (lf 17343750705) (lf 17343750705))) (node (node (lf 25543128214) (lf 213369) (lf 25543128214) (lf 25543128214)) (node (lf 5730834862954798110) (lf 33339535436) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 128667) (lf 8742247048732768) (lf 128667) (lf 128667)) (node (lf 65400563) (lf 8387371615160356) (lf 65400563) (lf 65400563))) (node (node (lf 25144153739) (lf 17068642594840) (lf 25144153739) (lf 25144153739)) (node (lf 28642216581) (lf 8740313239693336) (lf 28642216581) (lf 28642216581)) (node (lf 62247653) (lf 16798746208360) (lf 62247653) (lf 62247653)) (node (lf 67497711) (lf 16378081343530) (lf 67497711) (lf 67497711))))) (node (node (node (node (lf 5639) (lf 17345856065) (lf 8316179847344176) (lf 5639)) (node (lf 6589011495) (lf 17339227109406) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 7471065300229150) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 7329775102217224) (lf 62770855) (lf 62770855))) (node (node (lf 87691) (lf 202023) (lf 17617720998972) (lf 87691)) (node (lf 10774259677545490) (lf 17344194476104) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32132931215) (lf 16520099979340) (lf 32132931215) (lf 32132931215)) (node (lf 8882986311862444) (lf 6908250634084366) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 48050839) (lf 214359) (lf 48050839) (lf 48050839)) (node (lf 48590489) (lf 27694505006) (lf 48590489) (lf 48590489)) (node (lf 108231) (lf 8741142436823098) (lf 108231) (lf 108231)) (node (lf 34557254321) (lf 6274247689784356) (lf 34557254321) (lf 34557254321))) (node (node (lf 15691169481860) (lf 41453086) (lf 15691169481860) (lf 15691169481860)) (node (lf 50163359) (lf 7188490004479000) (lf 50163359) (lf 50163359)) (node (lf 48719) (lf 14523476500522) (lf 48719) (lf 48719)) (node (lf 33485089513) (lf 6908253855309862) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 99987) (lf 34560393921) (lf 8598067143015472) (lf 99987)) (node (lf 5444222897855681574) (lf 33874073724) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 31329718981) (lf 8738527338591262) (lf 31329718981) (lf 31329718981)) (node (lf 33481411273) (lf 8175024672367624) (lf 33481411273) (lf 33481411273))) (node (node (lf 9505146761122822) (lf 202035) (lf 16386939738172) (lf 9505146761122822)) (node (lf 64320165) (lf 17074693664880) (lf 64320165) (lf 64320165)) (node (lf 13040392777) (lf 7893829671742510) (lf 13040392777) (lf 13040392777)) (node (lf 32409243311) (lf 17611278546958) (lf 32409243311) (lf 32409243311))) (node (node (lf 29173822089) (lf 207203) (lf 29173822089) (lf 29173822089)) (node (lf 8471209515) (lf 25818595386) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 8883529998987328) (lf 23368217) (lf 23368217)) (node (lf 64349875) (lf 6908253586874404) (lf 64349875) (lf 64349875))) (node (node (lf 10242569) (lf 53560908) (lf 10242569) (lf 10242569)) (node (lf 33849917) (lf 6415533324393496) (lf 33849917) (lf 33849917)) (node (lf 6381115388755739682) (lf 16383601597488) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 32831035) (lf 15965226039334) (lf 32831035) (lf 32831035)))) (node (node (node (lf 43330181) (lf 218023) (lf 8175854943239218) (lf 43330181)) (node (lf 32128196267) (lf 15419383005238) (lf 32128196267) (lf 32128196267)) (node (lf 61709003) (lf 8880501778585630) (lf 61709003) (lf 61709003)) (node (lf 65920747) (lf 7331424369671176) (lf 65920747) (lf 65920747))) (node (node (lf 39660179) (lf 215361) (lf 9023993147353156) (lf 39660179)) (node (lf 5588619561984085014) (lf 33325903896) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16520780028104) (lf 8741140826210350) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195755057) (lf 9018626585676820) (lf 15195755057) (lf 15195755057))) (node (node (lf 49100435) (lf 213361) (lf 49100435) (lf 49100435)) (node (lf 42445340733) (lf 33873262656) (lf 42445340733) (lf 42445340733)) (node (lf 42571) (lf 8459669873934412) (lf 42571) (lf 42571)) (node (lf 34022484709) (lf 14315683870756) (lf 34022484709) (lf 34022484709))) (node (node (lf 27550217) (lf 66123843) (lf 27550217) (lf 27550217)) (node (lf 36419) (lf 7191376222523416) (lf 36419) (lf 36419)) (node (lf 8530729332999330) (lf 31730751548) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 6849983639570143292) (lf 7330604299346986) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 6977933276680327) (lf 218393) (lf 9020693001832504) (lf 6977933276680327)) (node (lf 29655601) (lf 14594751899712) (lf 29655601) (lf 29655601)) (node (lf 62235341) (lf 14593001826358) (lf 62235341) (lf 62235341)) (node (lf 32408721101) (lf 6906326488721422) (lf 32408721101) (lf 32408721101))) (node (node (lf 40184453) (lf 212301) (lf 40184453) (lf 40184453)) (node (lf 8668024526163094) (lf 47798326) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32939281045) (lf 8458842287417398) (lf 32939281045) (lf 32939281045)) (node (lf 6633810031208865840) (lf 15962810120212) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 17055257) (lf 219513) (lf 17055257) (lf 17055257)) (node (lf 25954186911) (lf 32266313806) (lf 25954186911) (lf 25954186911)) (node (lf 25475661) (lf 14522662278152) (lf 25475661) (lf 25475661)) (node (lf 126707) (lf 8599302482993188) (lf 126707) (lf 126707))) (node (node (lf 8245948290520738) (lf 12528863702046) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8036632260609156) (lf 8881875362824216) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64346853) (lf 9776435043336) (lf 64346853) (lf 64346853)) (node (lf 65920703) (lf 8175853869497386) (lf 65920703) (lf 65920703))))) (node (node (node (node (lf 71301) (lf 67500769) (lf 13492657616944) (lf 71301)) (node (lf 6589009423) (lf 25009669690) (lf 6589009423) (lf 6589009423)) (node (lf 5911824443228325896) (lf 7190140077239326) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 119401) (lf 9018624975064072) (lf 119401) (lf 119401))) (node (node (lf 53288587) (lf 199979) (lf 16381571008572) (lf 53288587)) (node (lf 49112723) (lf 17069861826636) (lf 49112723) (lf 49112723)) (node (lf 16383207118022) (lf 17070124232782) (lf 16383207118022) (lf 16383207118022)) (node (lf 122479) (lf 8597100506931214) (lf 122479) (lf 122479))) (node (node (lf 48053911) (lf 212315) (lf 48053911) (lf 48053911)) (node (lf 33468804761) (lf 33331671086) (lf 33468804761) (lf 33468804761)) (node (lf 102039) (lf 7473131447949376) (lf 102039) (lf 102039)) (node (lf 32407659185) (lf 6907566392101924) (lf 32407659185) (lf 32407659185))) (node (node (lf 27029031) (lf 51207214) (lf 27029031) (lf 27029031)) (node (lf 8740698681) (lf 8877339877325848) (lf 8740698681) (lf 8740698681)) (node (lf 6345578553394901072) (lf 14525355555882) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 33484559065) (lf 6486178826052646) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 9703941) (lf 34557248193) (lf 9023165829271600) (lf 9703941)) (node (lf 23802500751) (lf 13426113413166) (lf 23802500751) (lf 23802500751)) (node (lf 29180138121) (lf 7894514719031326) (lf 29180138121) (lf 29180138121)) (node (lf 16524007557320) (lf 8175436989231112) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 23529856647) (lf 214327) (lf 17624163474492) (lf 23529856647)) (node (lf 32797451428) (lf 21246262296) (lf 32797451428) (lf 32797451428)) (node (lf 11829656495364168) (lf 7190829419495470) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 62772943) (lf 9023985899595790) (lf 62772943) (lf 62772943))) (node (node (lf 7612489329617032) (lf 199021) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33738815147) (lf 28502960186) (lf 33738815147) (lf 33738815147)) (node (lf 65385173) (lf 7895482428857416) (lf 65385173) (lf 65385173)) (node (lf 125557) (lf 8597103459721252) (lf 125557) (lf 125557))) (node (node (lf 27550247) (lf 55658068) (lf 27550247) (lf 27550247)) (node (lf 25954185905) (lf 8737701899557912) (lf 25954185905) (lf 25954185905)) (node (lf 117443) (lf 14527773581362) (lf 117443) (lf 117443)) (node (lf 66451131) (lf 17614499772454) (lf 66451131) (lf 66451131)))) (node (node (node (lf 3936775) (lf 200975) (lf 9021516830253106) (lf 3936775)) (node (lf 32123997839) (lf 13770116599866) (lf 32123997839) (lf 32123997839)) (node (lf 105037) (lf 8881051534403614) (lf 105037) (lf 105037)) (node (lf 61707947) (lf 8598474091169800) (lf 61707947) (lf 61707947))) (node (node (lf 76309) (lf 198981) (lf 8601235755161704) (lf 76309)) (node (lf 25684176551) (lf 24469072926) (lf 25684176551) (lf 25684176551)) (node (lf 43603) (lf 8883527583068206) (lf 43603) (lf 43603)) (node (lf 17343765097) (lf 12114507882516) (lf 17343765097) (lf 17343765097))) (node (node (lf 57750676) (lf 219505) (lf 57750676) (lf 57750676)) (node (lf 8740697631) (lf 30117249096) (lf 8740697631) (lf 8740697631)) (node (lf 113355) (lf 8883531609600076) (lf 113355) (lf 113355)) (node (lf 65399509) (lf 16789594470436) (lf 65399509) (lf 65399509))) (node (node (lf 10488934797427722) (lf 13425302336536) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 100933) (lf 8880226095370264) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 34393341500) (lf 27576901) (lf 27576901)) (node (lf 9024618900871388) (lf 7331016616210474) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 27017941637) (lf 215327) (lf 9023166903013432) (lf 27017941637)) (node (lf 32397157039) (lf 16518897262656) (lf 32397157039) (lf 32397157039)) (node (lf 8318658068976836) (lf 17341780916278) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31871310509) (lf 11289068849166) (lf 31871310509) (lf 31871310509))) (node (node (lf 76421) (lf 210255) (lf 76421) (lf 76421)) (node (lf 17068599) (lf 53565516) (lf 17068599) (lf 17068599)) (node (lf 8599858840176788) (lf 8883528656810038) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32409246417) (lf 7331838297147412) (lf 32409246417) (lf 32409246417))) (node (node (lf 38679904280) (lf 211325) (lf 38679904280) (lf 38679904280)) (node (lf 50691767) (lf 32267886676) (lf 50691767) (lf 50691767)) (node (lf 32815693) (lf 16246152157192) (lf 32815693) (lf 32815693)) (node (lf 127609) (lf 8601226628356132) (lf 127609) (lf 127609))) (node (node (lf 23801976485) (lf 13426109218846) (lf 23801976485) (lf 23801976485)) (node (lf 5876288089845695494) (lf 12804949570590) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64342693) (lf 7328538151626760) (lf 64342693) (lf 64342693)) (node (lf 34425396414) (lf 8387372420466730) (lf 34425396414) (lf 34425396414))))) (node (node (node (node (lf 71303) (lf 67498689) (lf 16378886649904) (lf 71303)) (node (lf 6319525391) (lf 27694024270) (lf 6319525391) (lf 6319525391)) (node (lf 31325523653) (lf 8878989950086174) (lf 31325523653) (lf 31325523653)) (node (lf 29676105) (lf 6274931126460424) (lf 29676105) (lf 29676105))) (node (node (lf 105099) (lf 208171) (lf 16245742149692) (lf 105099)) (node (lf 8527424342803602) (lf 17070935568468) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16383071587470) (lf 16522784333920) (lf 16383071587470) (lf 16383071587470)) (node (lf 6597218146260130862) (lf 9019862730960910) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 6564361) (lf 211297) (lf 6564361) (lf 6564361)) (node (lf 33470902937) (lf 26891292726) (lf 33470902937) (lf 33470902937)) (node (lf 25473621) (lf 8880506341988416) (lf 25473621) (lf 25473621)) (node (lf 8495820645179568) (lf 6274522567693348) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 31050256007) (lf 48842298) (lf 31050256007) (lf 31050256007)) (node (lf 17331158585) (lf 13767020679192) (lf 17331158585) (lf 17331158585)) (node (lf 34418833616) (lf 16246161070122) (lf 34418833616) (lf 34418833616)) (node (lf 33481405113) (lf 12666679619622) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 18106885) (lf 201607) (lf 8316180115779634) (lf 18106885)) (node (lf 32124526247) (lf 17343526271022) (lf 32124526247) (lf 32124526247)) (node (lf 7614145052117128) (lf 7472852006637598) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120427) (lf 13074970474504) (lf 120427) (lf 120427))) (node (node (lf 11978432910470) (lf 198973) (lf 8317830993846334) (lf 11978432910470)) (node (lf 93751) (lf 25004373016) (lf 93751) (lf 93751)) (node (lf 30253883081) (lf 8457466824130606) (lf 30253883081) (lf 30253883081)) (node (lf 62758575) (lf 7329639273875476) (lf 62758575) (lf 62758575))) (node (node (lf 15482395) (lf 207213) (lf 15482395) (lf 15482395)) (node (lf 17205419664554) (lf 33871689786) (lf 17205419664554) (lf 17205419664554)) (node (lf 59093657) (lf 8459669337063496) (lf 59093657) (lf 59093657)) (node (lf 13096848487663700) (lf 8175028430464036) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 14967333) (lf 58820192) (lf 14967333) (lf 14967333)) (node (lf 25953923248) (lf 7893826718952472) (lf 25953923248) (lf 25953923248)) (node (lf 118467) (lf 28368205880) (lf 118467) (lf 118467)) (node (lf 65922747) (lf 8177090283216934) (lf 65922747) (lf 65922747)))) (node (node (node (lf 39654023) (lf 199957) (lf 14318368225336) (lf 39654023)) (node (lf 8385998717799566) (lf 15419384053818) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5984586550283113540) (lf 8742238190362654) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16806894181) (lf 8388192490790920) (lf 16806894181) (lf 16806894181))) (node (node (lf 9716662359303172) (lf 206149) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25683650215) (lf 27421874206) (lf 25683650215) (lf 25683650215)) (node (lf 124627) (lf 8457055581008950) (lf 124627) (lf 124627)) (node (lf 17343765041) (lf 8315626333429780) (lf 17343765041) (lf 17343765041))) (node (node (lf 5155429569463331854) (lf 205173) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471211567) (lf 27702369356) (lf 8471211567) (lf 8471211567)) (node (lf 128723) (lf 8459670947676244) (lf 128723) (lf 128723)) (node (lf 64342741) (lf 8175853064191012) (lf 64342741) (lf 64342741))) (node (node (lf 5372024291182003210) (lf 15415080173592) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5840189336398889988) (lf 7895475986406424) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625445) (lf 17620555857982) (lf 28625445) (lf 28625445)) (node (lf 17419646130396) (lf 13491852310570) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 13764332424324) (lf 198949) (lf 8601366751665208) (lf 13764332424324)) (node (lf 32258743468) (lf 17343530989632) (lf 32258743468) (lf 32258743468)) (node (lf 6020685853485732934) (lf 17067439878202) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34020383437) (lf 6485350971100174) (lf 34020383437) (lf 34020383437))) (node (node (lf 77335) (lf 203089) (lf 77335) (lf 77335)) (node (lf 31748663) (lf 63002736) (lf 31748663) (lf 31748663)) (node (lf 60999) (lf 8879680902955066) (lf 60999) (lf 60999)) (node (lf 32409244337) (lf 8388194101403668) (lf 32409244337) (lf 32409244337))) (node (node (lf 26147) (lf 219517) (lf 26147) (lf 26147)) (node (lf 25684700847) (lf 33344778336) (lf 25684700847) (lf 25684700847)) (node (lf 115421) (lf 14522665423892) (lf 115421) (lf 115421)) (node (lf 16271069753) (lf 11704606938150) (lf 16271069753) (lf 16271069753))) (node (node (lf 31855040165) (lf 14590448019486) (lf 31855040165) (lf 31855040165)) (node (lf 60661447) (lf 15416289706014) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 7329637663262728) (lf 29151847) (lf 29151847)) (node (lf 17346916977) (lf 12255704933424) (lf 17346916977) (lf 17346916977)))))) (node (node (node (node (node (lf 5637) (lf 17346904641) (lf 12668021796912) (lf 5637)) (node (lf 62216869) (lf 16518888349726) (lf 62216869) (lf 62216869)) (node (lf 9816541705) (lf 6556271619103774) (lf 9816541705) (lf 9816541705)) (node (lf 64869095) (lf 6274243931687944) (lf 64869095) (lf 64869095))) (node (node (lf 19668491) (lf 208165) (lf 16243326221372) (lf 19668491)) (node (lf 15450533427) (lf 16519569137736) (lf 15450533427) (lf 15450533427)) (node (lf 32132931275) (lf 17069318926408) (lf 32132931275) (lf 32132931275)) (node (lf 31869737645) (lf 6274931931766798) (lf 31869737645) (lf 31869737645))) (node (node (lf 40185491) (lf 218453) (lf 40185491) (lf 40185491)) (node (lf 31748633) (lf 25815449646) (lf 31748633) (lf 31748633)) (node (lf 111303) (lf 8458293068470330) (lf 111303) (lf 111303)) (node (lf 32408720081) (lf 9023986704902164) (lf 32408720081) (lf 32408720081))) (node (node (lf 84517) (lf 39880216) (lf 84517) (lf 84517)) (node (lf 50165407) (lf 11840996260888) (lf 50165407) (lf 50165407)) (node (lf 113357) (lf 28363487270) (lf 113357) (lf 113357)) (node (lf 6777679273082794040) (lf 6486041387098150) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 83595) (lf 34560406209) (lf 8175854674803760) (lf 83595)) (node (lf 8468057615) (lf 33331168888) (lf 8468057615) (lf 8468057615)) (node (lf 29180138181) (lf 7471889933956126) (lf 29180138181) (lf 29180138181)) (node (lf 33481412297) (lf 9019312169836552) (lf 33481412297) (lf 33481412297))) (node (node (lf 73231) (lf 208177) (lf 16386402865212) (lf 73231)) (node (lf 64317093) (lf 17072546181216) (lf 64317093) (lf 64317093)) (node (lf 13040393801) (lf 17350639286392) (lf 13040393801) (lf 13040393801)) (node (lf 32409245359) (lf 16236883769358) (lf 32409245359) (lf 32409245359))) (node (node (lf 24870465161) (lf 220075) (lf 24870465161) (lf 24870465161)) (node (lf 8202774059) (lf 32260022326) (lf 8202774059) (lf 8202774059)) (node (lf 31769177) (lf 8881880731533376) (lf 31769177) (lf 31769177)) (node (lf 30729779) (lf 6486041118662692) (lf 30729779) (lf 30729779))) (node (node (lf 8104935922943110) (lf 51216448) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17070649) (lf 16515799769112) (lf 17070649) (lf 17070649)) (node (lf 54887) (lf 14526162438192) (lf 54887) (lf 54887)) (node (lf 9024343482937528) (lf 13078997006374) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 76421) (lf 207763) (lf 16791473518642) (lf 76421)) (node (lf 23533014671) (lf 13770115551286) (lf 23533014671) (lf 23533014671)) (node (lf 104011) (lf 7895339352758302) (lf 104011) (lf 104011)) (node (lf 65919723) (lf 16373517940744) (lf 65919723) (lf 65919723))) (node (node (lf 7259959083209862) (lf 209815) (lf 8600956045414468) (lf 7259959083209862)) (node (lf 5586648824694721558) (lf 28494047256) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32405562057) (lf 7895478939196462) (lf 32405562057) (lf 32405562057)) (node (lf 15195757137) (lf 6907564244618260) (lf 15195757137) (lf 15195757137))) (node (node (lf 41760403) (lf 205711) (lf 41760403) (lf 41760403)) (node (lf 42429610554) (lf 30115151936) (lf 42429610554) (lf 42429610554)) (node (lf 48733) (lf 7895482965728332) (lf 48733) (lf 48733)) (node (lf 34021435093) (lf 9019865683750948) (lf 34021435093) (lf 34021435093))) (node (node (lf 27544073) (lf 65073219) (lf 27544073) (lf 27544073)) (node (lf 34410426544) (lf 8457051554477080) (lf 34410426544) (lf 34410426544)) (node (lf 124611) (lf 28371355708) (lf 124611) (lf 124611)) (node (lf 17346910781) (lf 6697148158074922) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 52240007) (lf 211225) (lf 7331430812122168) (lf 52240007)) (node (lf 17064495) (lf 13770118172736) (lf 17064495) (lf 17064495)) (node (lf 54893259) (lf 13768368099382) (lf 54893259) (lf 54893259)) (node (lf 12815647313021004) (lf 9023985094289416) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 40184467) (lf 214345) (lf 40184467) (lf 40184467)) (node (lf 6697699689188502) (lf 33327476766) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6128138514200037396) (lf 7472855227863094) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6633810031209926736) (lf 13076581087252) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 25543128206) (lf 214393) (lf 25543128206) (lf 25543128206)) (node (lf 11193036841708590) (lf 33876408396) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 17209452237978) (lf 8882984538136672) (lf 17209452237978) (lf 17209452237978)) (node (lf 127735) (lf 9020690317477924) (lf 127735) (lf 127735))) (node (node (lf 31590275755) (lf 17343520503832) (lf 31590275755) (lf 31590275755)) (node (lf 8036632798268098) (lf 8881050729097240) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 16799283079276) (lf 64344805) (lf 64344805)) (node (lf 67497663) (lf 16790399776810) (lf 67497663) (lf 67497663))))) (node (node (node (node (lf 9739) (lf 17343758913) (lf 8597654826151984) (lf 9739)) (node (lf 8468586027) (lf 17343522076702) (lf 8468586027) (lf 8468586027)) (node (lf 14112033289) (lf 7893277768440862) (lf 14112033289) (lf 14112033289)) (node (lf 64868007) (lf 8174200038640648) (lf 64868007) (lf 64868007))) (node (node (lf 104075) (lf 204071) (lf 14319978842172) (lf 104075)) (node (lf 49114803) (lf 17344202864712) (lf 49114803) (lf 49114803)) (node (lf 27836386959) (lf 17069855797324) (lf 27836386959) (lf 27836386959)) (node (lf 8460567284127916) (lf 8174888038719502) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 41758355) (lf 217431) (lf 41758355) (lf 41758355)) (node (lf 65368759) (lf 28499814446) (lf 65368759) (lf 65368759)) (node (lf 126675) (lf 8881879926227002) (lf 126675) (lf 126675)) (node (lf 32408707761) (lf 6485353923890212) (lf 32408707761) (lf 32408707761))) (node (node (lf 85543) (lf 51199006) (lf 85543) (lf 85543)) (node (lf 50159263) (lf 7469964983286808) (lf 50159263) (lf 50159263)) (node (lf 48671) (lf 14523744937002) (lf 48671) (lf 48671)) (node (lf 33485089465) (lf 7330466323521574) (lf 33485089465) (lf 33485089465)))) (node (node (node (lf 6836920372497540) (lf 34559353569) (lf 9020279611227184) (lf 6836920372497540)) (node (lf 5444222897855679502) (lf 13424771230766) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 29178038921) (lf 7050089782607902) (lf 29178038921) (lf 29178038921)) (node (lf 33483510473) (lf 12662653087752) (lf 33483510473) (lf 33483510473))) (node (node (lf 23529856651) (lf 205107) (lf 16799258171452) (lf 23529856651)) (node (lf 64320149) (lf 17349563185264) (lf 64320149) (lf 64320149)) (node (lf 15187876425) (lf 6768204634420270) (lf 15187876425) (lf 15187876425)) (node (lf 63299279) (lf 9020275047824398) (lf 63299279) (lf 63299279))) (node (node (lf 12664958429320) (lf 209251) (lf 12664958429320) (lf 12664958429320)) (node (lf 25684698795) (lf 26892341306) (lf 25684698795) (lf 25684698795)) (node (lf 31765017) (lf 7262026287585352) (lf 31765017) (lf 31765017)) (node (lf 64874163) (lf 7330466055086116) (lf 64874163) (lf 64874163))) (node (node (lf 27545125) (lf 53577292) (lf 27545125) (lf 27545125)) (node (lf 17068593) (lf 6767377047903256) (lf 17068593) (lf 17068593)) (node (lf 118501) (lf 16795918460976) (lf 118501) (lf 118501)) (node (lf 129787) (lf 16240104994854) (lf 129787) (lf 129787)))) (node (node (node (lf 51718789) (lf 220075) (lf 8316592432643122) (lf 51718789)) (node (lf 32123999887) (lf 13219146793018) (lf 32123999887) (lf 32123999887)) (node (lf 61710027) (lf 7895889108576286) (lf 61710027) (lf 61710027)) (node (lf 62772939) (lf 8175849306094600) (lf 62772939) (lf 62772939))) (node (node (lf 47000211) (lf 219457) (lf 8319482677219408) (lf 47000211)) (node (lf 25684176563) (lf 33862776856) (lf 25684176563) (lf 25684176563)) (node (lf 16522794081484) (lf 8881878315614254) (lf 16522794081484) (lf 16522794081484)) (node (lf 17343766097) (lf 6907839122527252) (lf 17343766097) (lf 17343766097))) (node (node (lf 49100427) (lf 215409) (lf 49100427) (lf 49100427)) (node (lf 97855) (lf 27432884296) (lf 97855) (lf 97855)) (node (lf 63051) (lf 8741144852742220) (lf 63051) (lf 63051)) (node (lf 34022484693) (lf 15964957603876) (lf 34022484693) (lf 34022484693))) (node (node (lf 27554313) (lf 66160252) (lf 27554313) (lf 27554313)) (node (lf 101059) (lf 7472851201331224) (lf 101059) (lf 101059)) (node (lf 117349) (lf 31999188028) (lf 117349) (lf 117349)) (node (lf 6849983639570135100) (lf 8175029235770410) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 70153) (lf 220441) (lf 8177092699136056) (lf 70153)) (node (lf 20905770115630) (lf 15418975371328) (lf 20905770115630) (lf 20905770115630)) (node (lf 58038981) (lf 15417635553334) (lf 58038981) (lf 58038981)) (node (lf 32408721069) (lf 8313701382760462) (lf 32408721069) (lf 32408721069))) (node (node (lf 78485) (lf 215373) (lf 78485) (lf 78485)) (node (lf 8668436978551958) (lf 48846906) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8600134121530564) (lf 8459666921144374) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6633810030940430384) (lf 16237689075732) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 25443865) (lf 221561) (lf 25443865) (lf 25443865)) (node (lf 50691771) (lf 33340059726) (lf 50691771) (lf 50691771)) (node (lf 32817757) (lf 14523736024072) (lf 32817757) (lf 32817757)) (node (lf 64874167) (lf 9021514951204900) (lf 64874167) (lf 64874167))) (node (node (lf 8245123388097674) (lf 13424767036446) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8036632797480068) (lf 8742237385056280) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62245573) (lf 7328125834763272) (lf 62245573) (lf 62245573)) (node (lf 64872127) (lf 8316591358901290) (lf 64872127) (lf 64872127))))) (node (node (node (node (lf 75397) (lf 67500737) (lf 14317294483504) (lf 75397)) (node (lf 14911036967) (lf 26221303866) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877872648) (lf 7471615056047134) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31773287) (lf 6485625043702792) (lf 31773287) (lf 31773287))) (node (node (lf 44906123) (lf 203051) (lf 16793889441852) (lf 44906123)) (node (lf 63796915) (lf 17344739735628) (lf 63796915) (lf 63796915)) (node (lf 14321487285390) (lf 16521173721172) (lf 14321487285390) (lf 14321487285390)) (node (lf 15195741743) (lf 12251141530638) (lf 15195741743) (lf 15195741743))) (node (node (lf 48049799) (lf 215387) (lf 48049799) (lf 48049799)) (node (lf 50688665) (lf 33868544046) (lf 50688665) (lf 50688665)) (node (lf 126615) (lf 7895343916161088) (lf 126615) (lf 126615)) (node (lf 34557239985) (lf 8174203796737060) (lf 34557239985) (lf 34557239985))) (node (node (lf 5299825684776764422) (lf 47793718) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740698673) (lf 12530070088728) (lf 8740698673) (lf 8740698673)) (node (lf 17622442815696) (lf 14526160865322) (lf 17622442815696) (lf 17622442815696)) (node (lf 33484559033) (lf 12254362756134) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 18092549) (lf 9059734283993280) (lf 8601228238968880) (lf 18092549)) (node (lf 32124526251) (lf 15416559452206) (lf 32124526251) (lf 32124526251)) (node (lf 31327621769) (lf 8457464676646942) (lf 31327621769) (lf 31327621769)) (node (lf 17073763371208) (lf 8316174478635016) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27824823943) (lf 217399) (lf 17624968783932) (lf 27824823943)) (node (lf 32797451412) (lf 45166616) (lf 32797451412) (lf 32797451412)) (node (lf 28105874121) (lf 7261198164197422) (lf 28105874121) (lf 28105874121)) (node (lf 62772911) (lf 5992633124538388) (lf 62772911) (lf 62772911))) (node (node (lf 14868143221896) (lf 200045) (lf 14868143221896) (lf 14868143221896)) (node (lf 25145726619) (lf 30113579066) (lf 25145726619) (lf 25145726619)) (node (lf 56994457) (lf 8458432386473032) (lf 56994457) (lf 56994457)) (node (lf 16808995413) (lf 9019315927932964) (lf 16808995413) (lf 16808995413))) (node (node (lf 14962185) (lf 55674452) (lf 14962185) (lf 14962185)) (node (lf 34544647865) (lf 7049401782529048) (lf 34544647865) (lf 34544647865)) (node (lf 117411) (lf 15971285258290) (lf 117411) (lf 117411)) (node (lf 128755) (lf 7331428396203046) (lf 128755) (lf 128755)))) (node (node (node (lf 10231303) (lf 203023) (lf 9023166097707058) (lf 10231303)) (node (lf 32128196239) (lf 14044994508858) (lf 32128196239) (lf 32128196239)) (node (lf 10891859525) (lf 8459663699918878) (lf 10891859525) (lf 10891859525)) (node (lf 8812479994762410) (lf 9020686559381512) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11415071251) (lf 200005) (lf 9023448223373416) (lf 11415071251)) (node (lf 33201943223) (lf 25005945886) (lf 33201943223) (lf 33201943223)) (node (lf 42563) (lf 6768205708162102) (lf 42563) (lf 42563)) (node (lf 15195230801) (lf 6697145205284884) (lf 15195230801) (lf 15195230801))) (node (node (lf 81439) (lf 199029) (lf 81439) (lf 81439)) (node (lf 8740695599) (lf 32264740936) (lf 8740695599) (lf 8740695599)) (node (lf 128733) (lf 8459670142369870) (lf 128733) (lf 128733)) (node (lf 34021427925) (lf 17614231336996) (lf 34021427925) (lf 34021427925))) (node (node (lf 10492234943714850) (lf 13765812719640) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 11428729413) (lf 7895338547451928) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 14527776727102) (lf 27576869) (lf 27576869)) (node (lf 17626208790764) (lf 8316179042037802) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 20437077124) (lf 217375) (lf 8390123078604856) (lf 20437077124)) (node (lf 32397157037) (lf 17068242825280) (lf 32397157037) (lf 32397157037)) (node (lf 106063) (lf 13768904970298) (lf 106063) (lf 106063)) (node (lf 34020383461) (lf 6696319766251534) (lf 34020383461) (lf 34020383461))) (node (node (lf 55913093) (lf 213327) (lf 55913093) (lf 55913093)) (node (lf 8739122713) (lf 54089806) (lf 8739122713) (lf 8739122713)) (node (lf 8600133718083732) (lf 7190831030108218) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409246385) (lf 8317000722974740) (lf 32409246385) (lf 32409246385))) (node (node (lf 18979) (lf 212349) (lf 18979) (lf 18979)) (node (lf 25954180767) (lf 33341632596) (lf 25954180767) (lf 25954180767)) (node (lf 59095765) (lf 16795907975176) (lf 59095765) (lf 59095765)) (node (lf 17345867369) (lf 9023439096567844) (lf 17345867369) (lf 17345867369))) (node (node (lf 46488235) (lf 13770109259806) (lf 46488235) (lf 46488235)) (node (lf 54366919) (lf 13767022252062) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 5851894024521736) (lf 60132005) (lf 60132005)) (node (lf 34424347838) (lf 9020691122784298) (lf 34424347838) (lf 34424347838))))) (node (node (node (node (lf 75399) (lf 67494625) (lf 16791205083184) (lf 75399)) (node (lf 14910510631) (lf 30109943392) (lf 14910510631) (lf 14910510631)) (node (lf 27030030985) (lf 6768202486936606) (lf 27030030985) (lf 27030030985)) (node (lf 31773257) (lf 12112897269768) (lf 31773257) (lf 31773257))) (node (node (lf 88709) (lf 216367) (lf 16383181627452) (lf 88709)) (node (lf 48588453) (lf 17345813477460) (lf 48588453) (lf 48588453)) (node (lf 107089) (lf 17072540151904) (lf 107089) (lf 107089)) (node (lf 12885191691901998) (lf 13075775780878) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 14955029) (lf 213345) (lf 14955029) (lf 14955029)) (node (lf 17068248624280) (lf 27428165686) (lf 17068248624280) (lf 17068248624280)) (node (lf 23374409) (lf 8740318608402496) (lf 23374409) (lf 23374409)) (node (lf 9023792654426288) (lf 11704338502692) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 12530342511750) (lf 48793146) (lf 12530342511750) (lf 12530342511750)) (node (lf 17071665) (lf 14041898588184) (lf 17071665) (lf 17071665)) (node (lf 34418831568) (lf 16795916888106) (lf 34418831568) (lf 34418831568)) (node (lf 9024343486091480) (lf 6697697377021990) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 70277) (lf 201987) (lf 9019867562799154) (lf 70277)) (node (lf 25682075279) (lf 12806293058614) (lf 25682075279) (lf 25682075279)) (node (lf 8177095005538440) (lf 8458014432464926) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29153899) (lf 13487288907784) (lf 29153899) (lf 29153899))) (node (node (lf 14177456166022) (lf 203069) (lf 8601230118017086) (lf 14177456166022)) (node (lf 8470687283) (lf 25809682456) (lf 8470687283) (lf 8470687283)) (node (lf 32401366729) (lf 8738941802938414) (lf 32401366729) (lf 32401366729)) (node (lf 8460704723606702) (lf 8314801699702804) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 81563) (lf 209261) (lf 81563) (lf 81563)) (node (lf 17205419664538) (lf 26893914176) (lf 17205419664538) (lf 17205419664538)) (node (lf 65385161) (lf 8881881805275208) (lf 65385161) (lf 65385161)) (node (lf 13097123365570644) (lf 12666411184164) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 12864009) (lf 62998128) (lf 12864009) (lf 12864009)) (node (lf 17618139967664) (lf 8456776676568088) (lf 17618139967664) (lf 17618139967664)) (node (lf 118435) (lf 14527775154232) (lf 118435) (lf 118435)) (node (lf 65918651) (lf 8389845784776742) (lf 65918651) (lf 65918651)))) (node (node (node (lf 43848327) (lf 202005) (lf 15967641958456) (lf 43848327)) (node (lf 8386960926004366) (lf 16518895689786) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 11687544482993220) (lf 8882975679766558) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 16806894157) (lf 8599298724896776) (lf 16806894157) (lf 16806894157))) (node (node (lf 9716662359303172) (lf 209221) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 24608853655) (lf 27690310686) (lf 24608853655) (lf 24608853655)) (node (lf 108179) (lf 8738530559816758) (lf 108179) (lf 108179)) (node (lf 15195218481) (lf 8385995078131732) (lf 15195218481) (lf 15195218481))) (node (node (lf 25677346447) (lf 207221) (lf 25677346447) (lf 25677346447)) (node (lf 8471211551) (lf 28507678796) (lf 8471211551) (lf 8471211551)) (node (lf 108187) (lf 8741145926484052) (lf 108187) (lf 108187)) (node (lf 8883537143515348) (lf 9020278000614436) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 25144679083) (lf 15419375140888) (lf 25144679083) (lf 25144679083)) (node (lf 5840189336935760900) (lf 8458425944022040) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722629) (lf 14527778299972) (lf 30722629) (lf 30722629)) (node (lf 17626207213788) (lf 14316489177130) (lf 17626207213788) (lf 17626207213788)))) (node (node (node (lf 26883461766) (lf 199973) (lf 9023991536740408) (lf 26883461766)) (node (lf 16518490709164) (lf 14045667956808) (lf 16518490709164) (lf 16518490709164)) (node (lf 6020121941324106766) (lf 17068245184576) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34020383405) (lf 11426507803662) (lf 34020383405) (lf 34020383405))) (node (node (lf 8139287) (lf 211285) (lf 8139287) (lf 8139287)) (node (lf 16255315481) (lf 65099896) (lf 16255315481) (lf 16255315481)) (node (lf 36375) (lf 7895068232945722) (lf 36375) (lf 36375)) (node (lf 34557255377) (lf 9021512803721236) (lf 34557255377) (lf 34557255377))) (node (node (lf 84643) (lf 221565) (lf 84643) (lf 84643)) (node (lf 25684700831) (lf 33881651296) (lf 25684700831) (lf 25684700831)) (node (lf 58043085) (lf 14523470733332) (lf 58043085) (lf 58043085)) (node (lf 17345860153) (lf 6696735304340518) (lf 17345860153) (lf 17345860153))) (node (node (lf 62216875) (lf 14594742986782) (lf 62216875) (lf 62216875)) (node (lf 54365831) (lf 16515801341982) (lf 54365831) (lf 54365831)) (node (lf 27577895) (lf 8174062599686152) (lf 27577895) (lf 27577895)) (node (lf 17346916961) (lf 6697286402335792) (lf 17346916961) (lf 17346916961)))))) (node (node (node (node (node (lf 9733) (lf 17345864289) (lf 6697698719199280) (lf 9733)) (node (lf 16241464267940) (lf 17064349200414) (lf 16241464267940) (lf 16241464267940)) (node (lf 14112034313) (lf 6767377853209630) (lf 14112034313) (lf 14112034313)) (node (lf 61198023) (lf 6485350165793800) (lf 61198023) (lf 61198023))) (node (node (lf 73355) (lf 197927) (lf 16380765699132) (lf 73355)) (node (lf 10770410849977362) (lf 17069316567112) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 28105873039) (lf 17344196835400) (lf 28105873039) (lf 28105873039)) (node (lf 34019318445) (lf 12113702576142) (lf 34019318445) (lf 34019318445))) (node (node (lf 41759383) (lf 221525) (lf 41759383) (lf 41759383)) (node (lf 10985779033828376) (lf 26889195566) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 126681) (lf 7895892866672698) (lf 126681) (lf 126681)) (node (lf 32408720049) (lf 5992772710976548) (lf 32408720049) (lf 32408720049))) (node (node (lf 20079518696452) (lf 51195928) (lf 20079518696452) (lf 20079518696452)) (node (lf 25683648159) (lf 6414433812757528) (lf 25683648159) (lf 25683648159)) (node (lf 129757) (lf 16246160021542) (lf 129757) (lf 129757)) (node (lf 6777925770114281528) (lf 12116923801638) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 99979) (lf 34560402145) (lf 8316592164207664) (lf 99979)) (node (lf 14914706983) (lf 33337202808) (lf 14914706983) (lf 14914706983)) (node (lf 31327621829) (lf 7894102402167838) (lf 31327621829) (lf 31327621829)) (node (lf 33483510501) (lf 12250336224264) (lf 33483510501) (lf 33483510501))) (node (node (lf 10615537167) (lf 197939) (lf 16798721298492) (lf 10615537167)) (node (lf 64317077) (lf 17347415701600) (lf 64317077) (lf 64317077)) (node (lf 15187877449) (lf 6556823522405422) (lf 15187877449) (lf 15187877449)) (node (lf 63299303) (lf 16374323247118) (lf 63299303) (lf 63299303))) (node (node (lf 24870464137) (lf 197987) (lf 24870464137) (lf 24870464137)) (node (lf 8202774043) (lf 33333768246) (lf 8202774043) (lf 8202774043)) (node (lf 25473561) (lf 8742242753765440) (lf 25473561) (lf 25473561)) (node (lf 64875251) (lf 12116655366180) (lf 64875251) (lf 64875251))) (node (node (lf 12865061) (lf 52528712) (lf 12865061) (lf 12865061)) (node (lf 17070641) (lf 17065555587096) (lf 17070641) (lf 17070641)) (node (lf 58983) (lf 15971284734000) (lf 58983) (lf 58983)) (node (lf 9024343214502072) (lf 13491315439654) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 84613) (lf 208131) (lf 17616110385202) (lf 84613)) (node (lf 32123999911) (lf 14044993460278) (lf 32123999911) (lf 32123999911)) (node (lf 20748875) (lf 8458289310373918) (lf 20748875) (lf 20748875)) (node (lf 62248651) (lf 16785836374024) (lf 62248651) (lf 62248651))) (node (node (lf 75283) (lf 211265) (lf 9023168513626180) (lf 75283)) (node (lf 5588619561984091174) (lf 30104666136) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8459670569720008) (lf 7895891256059950) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195757105) (lf 8314939138657300) (lf 15195757105) (lf 15195757105))) (node (node (lf 41760395) (lf 207215) (lf 41760395) (lf 41760395)) (node (lf 21732014455354) (lf 32262643776) (lf 21732014455354) (lf 21732014455354)) (node (lf 47691) (lf 8458432923343948) (lf 47691) (lf 47691)) (node (lf 66448115) (lf 13078728570916) (lf 66448115) (lf 66448115))) (node (node (lf 14967305) (lf 65111672) (lf 14967305) (lf 14967305)) (node (lf 99907) (lf 7190826466705432) (lf 99907) (lf 99907)) (node (lf 124579) (lf 28374507580) (lf 124579) (lf 124579)) (node (lf 16807942717) (lf 6908254392180778) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 43855495) (lf 213273) (lf 8316593237949496) (lf 43855495)) (node (lf 29647407) (lf 14044585826368) (lf 29647407) (lf 29647407)) (node (lf 62233291) (lf 14043246008374) (lf 62233291) (lf 62233291)) (node (lf 12815647716460620) (lf 6202639041701902) (lf 12815647716460620) (lf 12815647716460620))) (node (node (lf 76435) (lf 216393) (lf 76435) (lf 76435)) (node (lf 8668436978558118) (lf 33864349726) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128983214411523092) (lf 7895067696074806) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6633282059200667696) (lf 13488899520532) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 25543126158) (lf 215971) (lf 25543126158) (lf 25543126158)) (node (lf 25954186935) (lf 28508203086) (lf 25954186935) (lf 25954186935)) (node (lf 113245) (lf 8883534293954656) (lf 113245) (lf 113245)) (node (lf 65400551) (lf 8177090014781476) (lf 65400551) (lf 65400551))) (node (node (lf 31590276779) (lf 23128259614) (lf 31590276779) (lf 31590276779)) (node (lf 7473132551373956) (lf 8459662894612504) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 6202225919532040) (lf 61196997) (lf 61196997)) (node (lf 67493567) (lf 17615036643370) (lf 67493567) (lf 67493567))))) (node (node (node (node (lf 4650039322884967428) (lf 67500793) (lf 9019867294363696) (lf 4650039322884967428)) (node (lf 6589011471) (lf 24472798774) (lf 6589011471) (lf 6589011471)) (node (lf 14114132489) (lf 6556821374921758) (lf 14114132489) (lf 14114132489)) (node (lf 60657319) (lf 8314937528044552) (lf 60657319) (lf 60657319))) (node (node (lf 40705675) (lf 214313) (lf 15969252575292) (lf 40705675)) (node (lf 48064147) (lf 14183643782220) (lf 48064147) (lf 48064147)) (node (lf 32132404879) (lf 17344733706316) (lf 32132404879) (lf 32132404879)) (node (lf 8882986311850156) (lf 8315625528123406) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 48049811) (lf 218455) (lf 48049811) (lf 48049811)) (node (lf 25952611993) (lf 30110433326) (lf 25952611993) (lf 25952611993)) (node (lf 108183) (lf 7191381591232576) (lf 108183) (lf 108183)) (node (lf 34557252305) (lf 11429460593700) (lf 34557252305) (lf 34557252305))) (node (node (lf 14442023) (lf 88227) (lf 14442023) (lf 14442023)) (node (lf 6768549873409182) (lf 7892177451498520) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 115297) (lf 14524550246442) (lf 115297) (lf 115297)) (node (lf 33485083321) (lf 8174891259944998) (lf 33485083321) (lf 33485083321)))) (node (node (node (lf 68101) (lf 34559353537) (lf 8176266991667248) (lf 68101)) (node (lf 23802500775) (lf 12805219316782) (lf 23802500775) (lf 23802500775)) (node (lf 31325522569) (lf 7190827272011806) (lf 31325522569) (lf 31325522569)) (node (lf 8742248285587656) (lf 6697693350490120) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27824823947) (lf 210231) (lf 17623895038012) (lf 27824823947)) (node (lf 64309909) (lf 17349571573872) (lf 64309909) (lf 64309909)) (node (lf 15192072781) (lf 7894104549651502) (lf 15192072781) (lf 15192072781)) (node (lf 63299247) (lf 8316999917668366) (lf 63299247) (lf 63299247))) (node (node (lf 14863981684872) (lf 201065) (lf 14863981684872) (lf 14863981684872)) (node (lf 33738815155) (lf 27429214266) (lf 33738815155) (lf 33738815155)) (node (lf 59093717) (lf 7895344989902920) (lf 59093717) (lf 59093717)) (node (lf 65922739) (lf 8174890991509540) (lf 65922739) (lf 65922739))) (node (node (lf 14967335) (lf 54085198) (lf 14967335) (lf 14967335)) (node (lf 33849905) (lf 7893276963134488) (lf 33849905) (lf 33849905)) (node (lf 120549) (lf 14524552343602) (lf 120549) (lf 120549)) (node (lf 66451187) (lf 16377544472614) (lf 66451187) (lf 66451187)))) (node (node (node (lf 51726981) (lf 222127) (lf 8176267260102706) (lf 51726981)) (node (lf 25681546895) (lf 13426116558906) (lf 25681546895) (lf 25681546895)) (node (lf 54367883) (lf 8458839066191902) (lf 54367883) (lf 54367883)) (node (lf 62772907) (lf 7331836686534664) (lf 62772907) (lf 62772907))) (node (node (lf 47003283) (lf 220481) (lf 9023170124238928) (lf 47003283)) (node (lf 24878343847) (lf 45169694) (lf 24878343847) (lf 24878343847)) (node (lf 16522794081480) (lf 8742240337846318) (lf 16522794081480) (lf 16522794081480)) (node (lf 17343766065) (lf 8315214016566292) (lf 17343766065) (lf 17343766065))) (node (node (lf 79509) (lf 216433) (lf 79509) (lf 79509)) (node (lf 8740697655) (lf 27701320776) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 8881882342146124) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66450165) (lf 16239836559396) (lf 66450165) (lf 66450165))) (node (node (lf 10418428881422344) (lf 13421544225816) (lf 10418428881422344) (lf 10418428881422344)) (node (lf 102083) (lf 8458013627158552) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 34393335356) (lf 28627557) (lf 28627557)) (node (lf 6849983639568037948) (lf 8315766725174314) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 19149321) (lf 210207) (lf 8319479455993912) (lf 19149321)) (node (lf 25950510765) (lf 15419385626688) (lf 25950510765) (lf 25950510765)) (node (lf 62233285) (lf 16517147189302) (lf 62233285) (lf 62233285)) (node (lf 34019333837) (lf 5851894829828110) (lf 34019333837) (lf 34019333837))) (node (node (lf 55915157) (lf 216397) (lf 55915157) (lf 55915157)) (node (lf 8668436843023510) (lf 50419776) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 7755433910044820) (lf 8741141899952182) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409246441) (lf 16787446986772) (lf 32409246441) (lf 32409246441))) (node (node (lf 25461279) (lf 199555) (lf 25461279) (lf 25461279)) (node (lf 25954184879) (lf 33876932686) (lf 25954184879) (lf 25954184879)) (node (lf 24422989) (lf 28355622920) (lf 24422989) (lf 24422989)) (node (lf 126695) (lf 8389845516341284) (lf 126695) (lf 126695))) (node (node (lf 8245948021818506) (lf 12803741611038) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 101959) (lf 8882974874460184) (lf 101959) (lf 101959)) (node (lf 62245541) (lf 9016975707610120) (lf 62245541) (lf 62245541)) (node (lf 34425400558) (lf 8176266186360874) (lf 34425400558) (lf 34425400558))))) (node (node (node (node (lf 83589) (lf 67498737) (lf 15966568216624) (lf 83589)) (node (lf 14911036943) (lf 26888717896) (lf 14911036943) (lf 14911036943)) (node (lf 5912387943877871624) (lf 7893827524258846) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021193) (lf 11700580406280) (lf 16270021193) (lf 16270021193))) (node (node (lf 53302923) (lf 204075) (lf 17618526308412) (lf 53302923)) (node (lf 63792787) (lf 15421668114516) (lf 63792787) (lf 63792787)) (node (lf 16383207117966) (lf 17070929539156) (lf 16383207117966) (lf 16383207117966)) (node (lf 12885191691914318) (lf 12663458394126) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 6414433838244998) (lf 218459) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 65372857) (lf 25012237366) (lf 65372857) (lf 65372857)) (node (lf 16934037458070) (lf 8458293873776704) (lf 16934037458070) (lf 16934037458070)) (node (lf 9023792654438608) (lf 8385310030842916) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 24607805063) (lf 47744566) (lf 24607805063) (lf 24607805063)) (node (lf 17071677) (lf 12804947997720) (lf 17071677) (lf 17071677)) (node (lf 30256771280) (lf 14527771484202) (lf 30256771280) (lf 30256771280)) (node (lf 33484550841) (lf 8175028698899494) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 9710085) (lf 197891) (lf 9023990462998576) (lf 9710085)) (node (lf 25682075303) (lf 15419380908078) (lf 25682075303) (lf 25682075303)) (node (lf 31329718921) (lf 8879677144858654) (lf 31329718921) (lf 31329718921)) (node (lf 17074703682760) (lf 8386543223336968) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 27829018247) (lf 219447) (lf 8176268870715454) (lf 27829018247)) (node (lf 32795871380) (lf 23393754136) (lf 32795871380) (lf 32795871380)) (node (lf 30253883085) (lf 7472304398303278) (lf 30253883085) (lf 30253883085)) (node (lf 62770895) (lf 6203739358644244) (lf 62770895) (lf 62770895))) (node (node (lf 14868143220872) (lf 203117) (lf 14868143220872) (lf 14868143220872)) (node (lf 33737762475) (lf 32261070906) (lf 33737762475) (lf 33737762475)) (node (lf 59093705) (lf 7895894745720904) (lf 59093705) (lf 59093705)) (node (lf 16807938645) (lf 12254094320676) (lf 16807938645) (lf 16807938645))) (node (node (lf 27554343) (lf 58803808) (lf 27554343) (lf 27554343)) (node (lf 34544647857) (lf 7260508016634904) (lf 34544647857) (lf 34544647857)) (node (lf 120551) (lf 16246163167282) (lf 120551) (lf 120551)) (node (lf 128747) (lf 9020278269049894) (lf 128747) (lf 128747)))) (node (node (node (lf 18632199) (lf 206095) (lf 8601228507404338) (lf 18632199)) (node (lf 6697148857535630) (lf 14594750326842) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14649955909) (lf 8741138678726686) (lf 14649955909) (lf 14649955909)) (node (lf 121453) (lf 8177086256685064) (lf 121453) (lf 121453))) (node (node (lf 11415071237) (lf 202053) (lf 9023997979191400) (lf 11415071237)) (node (lf 24878337687) (lf 25811255326) (lf 24878337687) (lf 24878337687)) (node (lf 109267) (lf 7049680686969910) (lf 109267) (lf 109267)) (node (lf 15195230769) (lf 6908251439390740) (lf 15195230769) (lf 15195230769))) (node (node (lf 8138255) (lf 200053) (lf 8138255) (lf 8138255)) (node (lf 8740695583) (lf 33338486856) (lf 8740695583) (lf 8740695583)) (node (lf 113307) (lf 8741145121177678) (lf 113307) (lf 113307)) (node (lf 66448101) (lf 6909215659555876) (lf 66448101) (lf 66448101))) (node (node (lf 10492233332311050) (lf 13770107686936) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 11428727301) (lf 8458288505067544) (lf 11428727301) (lf 11428727301)) (node (lf 30726757) (lf 16246166313022) (lf 30726757) (lf 30726757)) (node (lf 17626208790748) (lf 9019866489057322) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 13764332424324) (lf 218399) (lf 8601229312710712) (lf 13764332424324)) (node (lf 25816292524) (lf 17068653080640) (lf 25816292524) (lf 25816292524)) (node (lf 14919441935) (lf 15418172424250) (lf 14919441935) (lf 14919441935)) (node (lf 32408718029) (lf 6907426000357390) (lf 32408718029) (lf 32408718029))) (node (node (lf 109205) (lf 215375) (lf 109205) (lf 109205)) (node (lf 16257413687) (lf 55662676) (lf 16257413687) (lf 16257413687)) (node (lf 48729) (lf 7472306008916026) (lf 48729) (lf 48729)) (node (lf 34557255401) (lf 8387369467676692) (lf 34557255401) (lf 34557255401))) (node (node (lf 20003) (lf 213919) (lf 20003) (lf 20003)) (node (lf 50691759) (lf 33878505556) (lf 50691759) (lf 50691759)) (node (lf 59095757) (lf 14523469160462) (lf 59095757) (lf 59095757)) (node (lf 17345866345) (lf 8601364067310628) (lf 17345866345) (lf 17345866345))) (node (node (lf 31856089771) (lf 14040692201502) (lf 31856089771) (lf 31856089771)) (node (lf 60658375) (lf 14179339115550) (lf 60658375) (lf 60658375)) (node (lf 8601235784829092) (lf 6203737748031496) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 33619041470) (lf 9021515756511274) (lf 33619041470) (lf 33619041470))))) (node (node (node (node (lf 83591) (lf 67494593) (lf 17615841949744) (lf 83591)) (node (lf 8468059663) (lf 30115977312) (lf 8468059663) (lf 8468059663)) (node (lf 31327621831) (lf 7049677465744414) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298765219912) (lf 6697143594672136) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 105093) (lf 198961) (lf 16795500060732) (lf 105093)) (node (lf 48588437) (lf 16522781974624) (lf 48588437) (lf 48588437)) (node (lf 10892384841) (lf 17347418060896) (lf 10892384841) (lf 10892384841)) (node (lf 12885191690853422) (lf 13488094214158) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 14955017) (lf 215393) (lf 14955017) (lf 14955017)) (node (lf 95803) (lf 27696602166) (lf 95803) (lf 95803)) (node (lf 31765077) (lf 8881056097806400) (lf 31765077) (lf 31765077)) (node (lf 9023792653377712) (lf 6696735035905060) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 15829952974498) (lf 51213370) (lf 15829952974498) (lf 15829952974498)) (node (lf 17331158577) (lf 14179337542680) (lf 17331158577) (lf 17331158577)) (node (lf 52837) (lf 14523746509872) (lf 52837) (lf 52837)) (node (lf 9024343486091448) (lf 7331016079339558) (lf 9024343486091448) (lf 9024343486091448)))) (node (node (node (lf 39129733) (lf 203659) (lf 14317562918962) (lf 39129733)) (node (lf 32128197295) (lf 13425310200886) (lf 32128197295) (lf 32128197295)) (node (lf 8177644761352328) (lf 8739489411272734) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28628523) (lf 14311925774344) (lf 28628523) (lf 28628523))) (node (node (lf 14179603649670) (lf 205117) (lf 8177094309748804) (lf 14179603649670)) (node (lf 7664854567) (lf 26883428376) (lf 7664854567) (lf 7664854567)) (node (lf 32405562063) (lf 8879679292342318) (lf 32405562063) (lf 32405562063)) (node (lf 123505) (lf 8385170444404756) (lf 123505) (lf 123505))) (node (node (lf 79507) (lf 197999) (lf 79507) (lf 79507)) (node (lf 17205419660442) (lf 27430787136) (lf 17205419660442) (lf 17205419660442)) (node (lf 56988313) (lf 8742243827507272) (lf 56988313) (lf 56988313)) (node (lf 13097123769010260) (lf 6697697108586532) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 27550245) (lf 62971971) (lf 27550245) (lf 27550245)) (node (lf 34410429624) (lf 8738251655375896) (lf 34410429624) (lf 34410429624)) (node (lf 124651) (lf 16246164740152) (lf 124651) (lf 124651)) (node (lf 129661) (lf 9023164487094310) (lf 129661) (lf 129661)))) (node (node (node (lf 52236935) (lf 205077) (lf 16242520913976) (lf 52236935)) (node (lf 8386960926002318) (lf 17068651507770) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 11688643994620996) (lf 8883525435584542) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 16805841485) (lf 9021511193108488) (lf 16805841485) (lf 16805841485))) (node (node (lf 18977855382532) (lf 201031) (lf 18977855382532) (lf 18977855382532)) (node (lf 33199842983) (lf 28495620126) (lf 33199842983) (lf 33199842983)) (node (lf 109141) (lf 8879268049220662) (lf 109141) (lf 109141)) (node (lf 17343763025) (lf 9019313780449300) (lf 17343763025) (lf 17343763025))) (node (node (lf 25677344399) (lf 203659) (lf 25677344399) (lf 25677344399)) (node (lf 8471207455) (lf 30118297676) (lf 8471207455) (lf 8471207455)) (node (lf 128715) (lf 8882982927523924) (lf 128715) (lf 128715)) (node (lf 126583) (lf 7331840444631076) (lf 126583) (lf 126583))) (node (node (lf 23533541003) (lf 16514591809560) (lf 23533541003) (lf 23533541003)) (node (lf 28642218693) (lf 7895888303269912) (lf 28642218693) (lf 28642218693)) (node (lf 30722597) (lf 17620560576592) (lf 30722597) (lf 30722597)) (node (lf 67499759) (lf 15965762910250) (lf 67499759) (lf 67499759)))) (node (node (node (lf 26883461764) (lf 202021) (lf 13494536666172) (lf 26883461764)) (node (lf 32262677166) (lf 14183106911304) (lf 32262677166) (lf 32262677166)) (node (lf 6020685853485732878) (lf 14183100881992) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408705709) (lf 9018625780370446) (lf 32408705709) (lf 32408705709))) (node (node (lf 14430743) (lf 212309) (lf 14430743) (lf 14430743)) (node (lf 17068569) (lf 66148476) (lf 17068569) (lf 17068569)) (node (lf 60951) (lf 8458018190561338) (lf 60951) (lf 60951)) (node (lf 34557255345) (lf 9023162071175188) (lf 34557255345) (lf 34557255345))) (node (node (lf 85667) (lf 211867) (lf 85667) (lf 85667)) (node (lf 50165431) (lf 33348972656) (lf 50165431) (lf 50165431)) (node (lf 66435797) (lf 14522669618212) (lf 66435797) (lf 66435797)) (node (lf 6777925770117435480) (lf 6907841538446374) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 46488229) (lf 15415081746462) (lf 46488229) (lf 46488229)) (node (lf 8106588688450694) (lf 17065557159966) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150759) (lf 8385168833792008) (lf 29150759) (lf 29150759)) (node (lf 17346916929) (lf 6908392636441648) (lf 17346916929) (lf 17346916929)))))) (node (node (node (node (node (lf 34309) (lf 17345864257) (lf 8175442357940272) (lf 34309)) (node (lf 89647) (lf 17068644167710) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 7048852832017438) (lf 14114132549) (lf 14114132549)) (node (lf 61197991) (lf 11425702497288) (lf 61197991) (lf 61197991))) (node (node (lf 79499) (lf 200999) (lf 16793084132412) (lf 79499)) (node (lf 10774259678340642) (lf 17069324955720) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 28105870991) (lf 15420588343372) (lf 28105870991) (lf 28105870991)) (node (lf 8882986311862476) (lf 6697144399978510) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 40185479) (lf 210263) (lf 40185479) (lf 40185479)) (node (lf 50688695) (lf 27426068526) (lf 50688695) (lf 50688695)) (node (lf 111255) (lf 8459667458015290) (lf 111255) (lf 111255)) (node (lf 34557254353) (lf 6203878945082404) (lf 34557254353) (lf 34557254353))) (node (node (lf 60119717) (lf 42810398) (lf 60119717) (lf 60119717)) (node (lf 50163375) (lf 7047752515075096) (lf 50163375) (lf 50163375)) (node (lf 49759) (lf 16795915839526) (lf 49759) (lf 49759)) (node (lf 6777925769845846072) (lf 6697147621204006) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 83603) (lf 34560402113) (lf 8386960908909616) (lf 83603)) (node (lf 14910508559) (lf 33868039804) (lf 14910508559) (lf 14910508559)) (node (lf 28104297097) (lf 8457052359783454) (lf 28104297097) (lf 28104297097)) (node (lf 32407669449) (lf 7330599735944200) (lf 32407669449) (lf 32407669449))) (node (node (lf 9502945590383622) (lf 199987) (lf 17623358165052) (lf 9502945590383622)) (node (lf 48581269) (lf 17347424090208) (lf 48581269) (lf 48581269)) (node (lf 15192072783) (lf 6767929756511278) (lf 15192072783) (lf 15192072783)) (node (lf 32409243343) (lf 16786641680398) (lf 32409243343) (lf 32409243343))) (node (node (lf 29165431433) (lf 202083) (lf 29165431433) (lf 29165431433)) (node (lf 16524801587) (lf 33870641206) (lf 16524801587) (lf 16524801587)) (node (lf 31765065) (lf 8882980243169344) (lf 31765065) (lf 31765065)) (node (lf 65923827) (lf 6697147352768548) (lf 65923827) (lf 65923827))) (node (node (lf 14962213) (lf 53516323) (lf 14962213) (lf 14962213)) (node (lf 17331157553) (lf 17340433496088) (lf 17331157553) (lf 17331157553)) (node (lf 58987) (lf 16246162642992) (lf 58987) (lf 58987)) (node (lf 128635) (lf 14315952306214) (lf 128635) (lf 128635)))) (node (node (node (lf 100997) (lf 209815) (lf 7331430006815794) (lf 100997)) (node (lf 25681548943) (lf 14594749278262) (lf 25681548943) (lf 25681548943)) (node (lf 54368971) (lf 8739764289181726) (lf 54368971) (lf 54368971)) (node (lf 62248619) (lf 17610473240584) (lf 62248619) (lf 62248619))) (node (node (lf 13380115) (lf 213313) (lf 8390124689217604) (lf 13380115)) (node (lf 5588619561984091158) (lf 32252157976) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15421268400328) (lf 8459665847402542) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195755089) (lf 8385307883359252) (lf 15195755089) (lf 15195755089))) (node (node (lf 49102491) (lf 209263) (lf 49102491) (lf 49102491)) (node (lf 42445339194) (lf 33336389696) (lf 42445339194) (lf 42445339194)) (node (lf 63069) (lf 8740320219015244) (lf 63069) (lf 63069)) (node (lf 64349909) (lf 13491047004196) (lf 64349909) (lf 64349909))) (node (node (lf 27554353) (lf 66143868) (lf 27554353) (lf 27554353)) (node (lf 35395) (lf 7894513913724952) (lf 35395) (lf 35395)) (node (lf 100003) (lf 31193878588) (lf 100003) (lf 100003)) (node (lf 6849983639570143324) (lf 8597104265027626) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 52252295) (lf 214297) (lf 9020280684969016) (lf 52252295)) (node (lf 15183667759) (lf 14044996081728) (lf 15183667759) (lf 15183667759)) (node (lf 54893253) (lf 14180684962870) (lf 54893253) (lf 54893253)) (node (lf 34020383467) (lf 10189557213198) (lf 34020383467) (lf 34020383467))) (node (node (lf 55913107) (lf 211277) (lf 55913107) (lf 55913107)) (node (lf 8668436978558102) (lf 45701166) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128982939130169364) (lf 7895342573983798) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 6633810031209914416) (lf 14313536387092) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 13078081645710) (lf 217465) (lf 13078081645710) (lf 13078081645710)) (node (lf 25954186927) (lf 30118821966) (lf 25954186927) (lf 25954186927)) (node (lf 25475669) (lf 8883536441438320) (lf 25475669) (lf 25475669)) (node (lf 65400503) (lf 8317827504185380) (lf 65400503) (lf 65400503))) (node (node (lf 6556273527833738) (lf 26217626654) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8036082504795268) (lf 8741137873420312) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 6483700898339848) (lf 61196965) (lf 61196965)) (node (lf 65924799) (lf 7331428933073962) (lf 65924799) (lf 65924799))))) (node (node (node (node (lf 69253) (lf 67500785) (lf 13080339183664) (lf 69253)) (node (lf 14911036971) (lf 26220255286) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872708) (lf 6767927609027614) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8671741968485542) (lf 8385306272746504) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 44899979) (lf 197931) (lf 16244131530812) (lf 44899979)) (node (lf 63794867) (lf 16520106008652) (lf 63794867) (lf 63794867)) (node (lf 32132402831) (lf 15420856778830) (lf 32132402831) (lf 32132402831)) (node (lf 8882986310277292) (lf 8385994272825358) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 41758343) (lf 210267) (lf 41758343) (lf 41758343)) (node (lf 33470902967) (lf 32257925166) (lf 33470902967) (lf 33470902967)) (node (lf 126663) (lf 8739493974675520) (lf 126663) (lf 126663)) (node (lf 34557252273) (lf 6696460157996068) (lf 34557252273) (lf 34557252273))) (node (node (lf 14437895) (lf 100012) (lf 14437895) (lf 14437895)) (node (lf 98881) (lf 8455127409114136) (lf 98881) (lf 98881)) (node (lf 33866321) (lf 28364535850) (lf 33866321) (lf 33866321)) (node (lf 34559355625) (lf 9019316196368422) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 5509637) (lf 34559345345) (lf 8600953361059888) (lf 5509637)) (node (lf 25682075307) (lf 13217536180270) (lf 25682075307) (lf 25682075307)) (node (lf 31329723081) (lf 7472302250819614) (lf 31329723081) (lf 31329723081)) (node (lf 17074703682788) (lf 7331012052807688) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 27829018251) (lf 213303) (lf 16799526607932) (lf 27829018251)) (node (lf 24742807700) (lf 17350645315704) (lf 24742807700) (lf 24742807700)) (node (lf 15192072777) (lf 7050091930091566) (lf 15192072777) (lf 15192072777)) (node (lf 32409231023) (lf 8317824551395342) (lf 32409231023) (lf 32409231023))) (node (node (lf 14868143221908) (lf 202089) (lf 14868143221908) (lf 14868143221908)) (node (lf 25684694683) (lf 27697650746) (lf 25684694683) (lf 25684694683)) (node (lf 56994505) (lf 8458294947518536) (lf 56994505) (lf 56994505)) (node (lf 8813030826419378) (lf 8315628480913444) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 12865033) (lf 54101582) (lf 12865033) (lf 12865033)) (node (lf 5769115597764849712) (lf 8456226920750104) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124645) (lf 14526162962482) (lf 124645) (lf 124645)) (node (lf 66451179) (lf 16789862905894) (lf 66451179) (lf 66451179)))) (node (node (node (lf 69127) (lf 197903) (lf 8177091893829682) (lf 69127)) (node (lf 32128196263) (lf 13768902611002) (lf 32128196263) (lf 32128196263)) (node (lf 8247326714725514) (lf 8740314044999710) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65918635) (lf 8176261622958088) (lf 65918635) (lf 65918635))) (node (node (lf 7400970914441363) (lf 222127) (lf 9023994757965904) (lf 7400970914441363)) (node (lf 33200369331) (lf 23395327006) (lf 33200369331) (lf 33200369331)) (node (lf 16522794080456) (lf 8882977827250222) (lf 16522794080456) (lf 16522794080456)) (node (lf 15195742769) (lf 6274932737073172) (lf 15195742769) (lf 15195742769))) (node (node (lf 113301) (lf 218023) (lf 113301) (lf 113301)) (node (lf 8740697647) (lf 28506630216) (lf 8740697647) (lf 8740697647)) (node (lf 113363) (lf 8882981853782092) (lf 113363) (lf 113363)) (node (lf 65399525) (lf 16377276037156) (lf 65399525) (lf 65399525))) (node (node (lf 87595) (lf 13424765463576) (lf 87595) (lf 87595)) (node (lf 104131) (lf 8739488605966360) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 34415116348) (lf 30724709) (lf 30724709)) (node (lf 6849983638762731580) (lf 12667216490538) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 27017941639) (lf 213279) (lf 8600954434801720) (lf 27017941639)) (node (lf 32392961709) (lf 16518487007296) (lf 32392961709) (lf 32392961709)) (node (lf 62241485) (lf 17066903007286) (lf 62241485) (lf 62241485)) (node (lf 34019333805) (lf 6203738553337870) (lf 34019333805) (lf 34019333805))) (node (node (lf 55915157) (lf 218445) (lf 55915157) (lf 55915157)) (node (lf 94777) (lf 52516936) (lf 94777) (lf 94777)) (node (lf 8600134121530516) (lf 8881879389356086) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557255405) (lf 17612083853332) (lf 34557255405) (lf 34557255405))) (node (node (lf 25461273) (lf 201607) (lf 25461273) (lf 25461273)) (node (lf 25954184863) (lf 30120394836) (lf 25954184863) (lf 25954184863)) (node (lf 32815701) (lf 14527762571272) (lf 32815701) (lf 32815701)) (node (lf 126647) (lf 9023164218658852) (lf 126647) (lf 126647))) (node (node (lf 8245948290253962) (lf 13216058474526) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 20746823) (lf 12530071661598) (lf 20746823) (lf 20746823)) (node (lf 64342725) (lf 10188751906824) (lf 64342725) (lf 64342725)) (node (lf 34425400510) (lf 8317003675764778) (lf 34425400510) (lf 34425400510))))) (node (node (node (node (lf 99973) (lf 67498721) (lf 16241447172144) (lf 99973)) (node (lf 8468059687) (lf 27431622732) (lf 8468059687) (lf 8468059687)) (node (lf 28104298181) (lf 8456777481874462) (lf 28104298181) (lf 28104298181)) (node (lf 31777385) (lf 7330049980126216) (lf 31777385) (lf 31777385))) (node (node (lf 88715) (lf 207147) (lf 15970863194172) (lf 88715)) (node (lf 32664022707) (lf 16521179750484) (lf 32664022707) (lf 32664022707)) (node (lf 16383207115918) (lf 17345807448148) (lf 16383207115918) (lf 16383207115918)) (node (lf 12885191691914286) (lf 6908800389902350) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 78361) (lf 207763) (lf 78361) (lf 78361)) (node (lf 65368729) (lf 25817546806) (lf 65368729) (lf 65368729)) (node (lf 111193) (lf 8739768852584512) (lf 111193) (lf 111193)) (node (lf 9023792654438576) (lf 9018628733160484) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 31052357287) (lf 51211318) (lf 31052357287) (lf 31052357287)) (node (lf 17071673) (lf 13217264861208) (lf 17071673) (lf 17071673)) (node (lf 34418833624) (lf 15971283161130) (lf 34418833624) (lf 34418833624)) (node (lf 34559349433) (lf 9019453635322918) (lf 34559349433) (lf 34559349433)))) (node (node (node (lf 18098693) (lf 199555) (lf 7331017689952306) (lf 18098693)) (node (lf 23802498703) (lf 17340704815150) (lf 23802498703) (lf 23802498703)) (node (lf 8177645701663940) (lf 7191377027829790) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17074703681736) (lf 9019861925654536) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 27829026447) (lf 201017) (lf 8177093504442430) (lf 27829026447)) (node (lf 32797444244) (lf 24467500056) (lf 32797444244) (lf 32797444244)) (node (lf 32401366733) (lf 7894516866514990) (lf 32401366733) (lf 32401366733)) (node (lf 62770863) (lf 11289874155540) (lf 62770863) (lf 62770863))) (node (node (lf 79387) (lf 204141) (lf 79387) (lf 79387)) (node (lf 13081846043802) (lf 33334816826) (lf 13081846043802) (lf 13081846043802)) (node (lf 65389273) (lf 8458844703336520) (lf 65389273) (lf 65389273)) (node (lf 13097123769017444) (lf 6697284791723044) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 27545097) (lf 58769475) (lf 27545097) (lf 27545097)) (node (lf 34544644785) (lf 7471614250740760) (lf 34544644785) (lf 34544644785)) (node (lf 124647) (lf 16383602121778) (lf 124647) (lf 124647)) (node (lf 128699) (lf 8176265649489958) (lf 128699) (lf 128699)))) (node (node (node (lf 37556871) (lf 198933) (lf 13081412925496) (lf 37556871)) (node (lf 8386960926004390) (lf 15418170064954) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14651005509) (lf 8881876168130590) (lf 14651005509) (lf 14651005509)) (node (lf 16806894187) (lf 8317823746088968) (lf 16806894187) (lf 16806894187))) (node (node (lf 18969802318852) (lf 204101) (lf 9023998516062316) (lf 18969802318852)) (node (lf 33200369319) (lf 26885001246) (lf 33200369319) (lf 33200369319)) (node (lf 108227) (lf 7894105623393334) (lf 108227) (lf 108227)) (node (lf 17343765073) (lf 8174888844025876) (lf 17343765073) (lf 17343765073))) (node (node (lf 16530959) (lf 202101) (lf 16530959) (lf 16530959)) (node (lf 8740691487) (lf 33875359816) (lf 8740691487) (lf 8740691487)) (node (lf 108235) (lf 8881882610581582) (lf 108235) (lf 108235)) (node (lf 66448085) (lf 7331428127767588) (lf 66448085) (lf 66448085))) (node (node (lf 10492234942923786) (lf 14594741413912) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5840188786643076100) (lf 8880500973279256) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625477) (lf 17617721009726) (lf 28625477) (lf 28625477)) (node (lf 17626208786652) (lf 13079533877290) (lf 17626208786652) (lf 17626208786652)))) (node (node (node (lf 26879528068) (lf 206113) (lf 9023441780922424) (lf 26879528068)) (node (lf 16518490709164) (lf 17343120734272) (lf 16518490709164) (lf 16518490709164)) (node (lf 14918915599) (lf 16517684060218) (lf 14918915599) (lf 14918915599)) (node (lf 32408717997) (lf 6203875992292366) (lf 32408717997) (lf 32408717997))) (node (node (lf 55913093) (lf 216399) (lf 55913093) (lf 55913093)) (node (lf 14970393) (lf 58808416) (lf 14970393) (lf 14970393)) (node (lf 61017) (lf 8738943413551162) (lf 61017) (lf 61017)) (node (lf 32409244369) (lf 9020688169994260) (lf 32409244369) (lf 32409244369))) (node (node (lf 22051) (lf 215421) (lf 22051) (lf 22051)) (node (lf 50691743) (lf 32271032416) (lf 50691743) (lf 50691743)) (node (lf 66437853) (lf 28357195790) (lf 66437853) (lf 66437853)) (node (lf 17345866297) (lf 9023988852385828) (lf 17345866297) (lf 17345866297))) (node (node (lf 45438629) (lf 14044987168798) (lf 45438629) (lf 45438629)) (node (lf 52792967) (lf 14591655979038) (lf 52792967) (lf 52792967)) (node (lf 118375) (lf 11288263542792) (lf 118375) (lf 118375)) (node (lf 131713) (lf 8601227433662506) (lf 131713) (lf 131713))))) (node (node (node (node (lf 99975) (lf 67486401) (lf 6909217270168624) (lf 99975)) (node (lf 14914706987) (lf 32257427056) (lf 14914706987) (lf 14914706987)) (node (lf 28104298121) (lf 7190414955148318) (lf 28104298121) (lf 28104298121)) (node (lf 33483510503) (lf 7330462296989704) (lf 33483510503) (lf 33483510503))) (node (node (lf 105133) (lf 201009) (lf 17620136927292) (lf 105133)) (node (lf 64320179) (lf 16522790363232) (lf 64320179) (lf 64320179)) (node (lf 13040393805) (lf 17074687635568) (lf 13040393805) (lf 13040393805)) (node (lf 63299307) (lf 14312731080718) (lf 63299307) (lf 63299307))) (node (node (lf 5047131659050690568) (lf 217441) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8471737907) (lf 28501911606) (lf 8471737907) (lf 8471737907)) (node (lf 23374361) (lf 8459668263321664) (lf 23374361) (lf 23374361)) (node (lf 9023792384942256) (lf 6907841270010916) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 15828877395078) (lf 50415168) (lf 15828877395078) (lf 15828877395078)) (node (lf 33849919) (lf 14591654406168) (lf 33849919) (lf 33849919)) (node (lf 54885) (lf 14524551819312) (lf 54885) (lf 54885)) (node (lf 9024343486083256) (lf 8175441015762982) (lf 9024343486083256) (lf 9024343486083256)))) (node (node (node (lf 43324037) (lf 205711) (lf 15966836652082) (lf 43324037)) (node (lf 32124526223) (lf 13426115510326) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701663880) (lf 8880226900676638) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29152811) (lf 15961199507464) (lf 29152811) (lf 29152811))) (node (node (lf 14179607584394) (lf 207165) (lf 9021519246172228) (lf 14179607584394)) (node (lf 8470687271) (lf 27420301336) (lf 8470687271) (lf 8470687271)) (node (lf 30253882057) (lf 7895066622332974) (lf 30253882057) (lf 30253882057)) (node (lf 15195757161) (lf 9018489146722324) (lf 15195757161) (lf 15195757161))) (node (node (lf 79499) (lf 201071) (lf 79499) (lf 79499)) (node (lf 17205014647962) (lf 27699223616) (lf 17205014647962) (lf 17205014647962)) (node (lf 65385113) (lf 8882981316911176) (lf 65385113) (lf 65385113)) (node (lf 34022484723) (lf 7331015810904100) (lf 34022484723) (lf 34022484723))) (node (node (lf 14961161) (lf 63014512) (lf 14961161) (lf 14961161)) (node (lf 34410429616) (lf 7049676660438040) (lf 34410429616) (lf 34410429616)) (node (lf 120515) (lf 16383603694648) (lf 120515) (lf 120515)) (node (lf 17346914925) (lf 8601226896791590) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 39657095) (lf 206101) (lf 16379960391736) (lf 39657095)) (node (lf 8386960790473870) (lf 17342315427898) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 11688645606021706) (lf 12806295417910) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12815647716463716) (lf 8389841758244872) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 18977856170500) (lf 211273) (lf 18977856170500) (lf 18977856170500)) (node (lf 25683644055) (lf 30106239006) (lf 25683644055) (lf 25683644055)) (node (lf 15725791765) (lf 7190830493237302) (lf 15725791765) (lf 15725791765)) (node (lf 17343762993) (lf 12664263700500) (lf 17343762993) (lf 17343762993))) (node (node (lf 21381065870) (lf 211321) (lf 21381065870) (lf 21381065870)) (node (lf 8470158879) (lf 32265789516) (lf 8470158879) (lf 8470158879)) (node (lf 104091) (lf 8883532683341908) (lf 104091) (lf 104091)) (node (lf 31780407) (lf 8317002870458404) (lf 31780407) (lf 31780407))) (node (node (lf 31587130027) (lf 16518886776856) (lf 31587130027) (lf 31587130027)) (node (lf 28641168005) (lf 8458838260885528) (lf 28641168005) (lf 28641168005)) (node (lf 26511909) (lf 16248990390376) (lf 26511909) (lf 26511909)) (node (lf 67499711) (lf 16240641865770) (lf 67499711) (lf 67499711)))) (node (node (node (lf 71179) (lf 204069) (lf 14319173532732) (lf 71179)) (node (lf 32262677164) (lf 14595423774792) (lf 32262677164) (lf 32262677164)) (node (lf 6020685853485730830) (lf 14595417745480) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34019330765) (lf 6204150870201358) (lf 34019330765) (lf 34019330765))) (node (node (lf 14433815) (lf 214357) (lf 14433815) (lf 14433815)) (node (lf 31752761) (lf 24473267246) (lf 31752761) (lf 31752761)) (node (lf 6165082517612825622) (lf 8739493169369146) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32409232049) (lf 8390118246766612) (lf 32409232049) (lf 32409232049))) (node (node (lf 87715) (lf 83523) (lf 87715) (lf 87715)) (node (lf 25684696735) (lf 33885845616) (lf 25684696735) (lf 25684696735)) (node (lf 113365) (lf 28362962980) (lf 113365) (lf 113365)) (node (lf 6777925770117435448) (lf 8174478943081510) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 31856089765) (lf 15419376713758) (lf 31856089765) (lf 31856089765)) (node (lf 102985) (lf 17340435068958) (lf 102985) (lf 102985)) (node (lf 27037223) (lf 9018487536109576) (lf 27037223) (lf 27037223)) (node (lf 17346912865) (lf 8175030041076784) (lf 17346912865) (lf 17346912865)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8939c4e0bb8646391818e144916e45492ba44962ff31d8bf232f8b5249892da49262f741e854e7174fa73e98aa63ed62eb45c86858b6c7961f54ccb0338a2931cc7968ae9cb671e9cae3e28baa0279c3e0bd9ade3318cca31c8d7a36a8d8a72a8c022e48c5e3b092af3d98e5d49bcc02317507f46b92864ac507b0279c3e71e87428ae9cb6022a2da0fb840670ba24e72b82ee3e2907a6f88542713864645ba2ea1a2507b0279c3e71e8742022a2da101a2ba72d9cae3e2830e2ea83ee70b8c7a41e89ba26f9c9a1e587d62288cc649b907e45e869141ec09e70f9c7a022a2da101a2ba72d9cae3e2830e2ea83ee70b8c7a0bba24e0e3835a72a9c128bd8cbe498926a41b907a44790b64ab83aa39e8006005860606d62f7303a2ba72d9c7a72b8f8a2ea8c7a0bb809e0bd8d7a3628c5e3b88e7a4a9906e447916e0ea86420409c926f5849e8bb62db0279c3e0bd83122f3838e72a62bb8ae83ee8b662ef030833d8b5c3360ce80322da83dd8aecbe20bda2ba8939c2e0bb809e70f9c7a8b5916e447855241b9c5e45c87421a162d770b86468b5624f70b809e70fa24e106a2ee0309bd58bbdc2e0279c3e0bd840e893841e0cf8c1272c508f4239275444d07a44452578b18c7a44c8b5242392558b1cc7a0e962af343a29732192ab3228ac545bc3a631e840672b50bf443860b4b79121027c3fa42f860a724846a0bd809e8ae460b42fa2fe8bd8609027e2ae6f88be272d83fa42fa2922f388768b1a2967179caa3bc8b962d5a2aa70ba2fe726806e1e382f60ce833e02780c26f581024aaa2ee72485b2713818e391801a39c916e41a52ab15ca2ae6f88be272d83fa42fa2922f388768b1a2967179caa3bc8b968bf860a72485b24aa62ab0bd845a8be83122d58b5a8aa62ff0fe82f60bb82f270b9c4e116a2fa0c48b562d6833a145a1b98bec01e008833e2da83d58bdc3fa0bd863a8bb9c2e116a1ba0f38b5a00883118bbc64271e61bb11683d1182e2ae0fea292726a2de72da29671782f602283122f38bda72a9cae3bca2ee1829c794aadc4e391a2f639c914a45bd2da4a9460b6f889be2ed9c5e1c88f8a39e92aa41c916e86e86098bbcbda72b8b568b79cb642f83fa8a59c5e0bd85720d0833a030840e1169bd670b9c7a04087223e2a2ee1a262f7063850989fc42e89f9c2d8bcd07e455627f103844a111a27d8b6cbe28b662ef0e8a2eb8ad91718b9c3fa8b8c2f60c462df2f883fa8b6c2f68ae62d71519c4d8b4c7960268be61f362cf72ea2cb3f29cb18b1c9ba26f9c9a1e5809a2f987d142fdc120fea296717a2c20da9ca9421d08642f62c30fea2bf0bd8bce8aec08a0c462b74b6911d8abc3fa0bd80928ab9cae2f683118acd10e4b7914d8abc0920fea29671782f6150855a71e9c4e72d8f8a0bc8e462ea83122d58b5a2f39caa3bc8e6e4a9906e452836a704a2ae143863a1919c2e04483d98abc57215d833a11a9c918aac33e00c83d58a9ca5e8a8cafe277629f4ae91a98a5c2f68a49c9a8a5802201680926f885361549c4e72d9c7a0bc818e39189be06e90ae41b914a144863a191863e70b9c928a6c45e0f362978a49c9a0bd831215385361548b5a2e58bda6f89c4e72d9c7a72b818e26f82f23918f8a39d92a641b914a144863a191863e70b9c9211783d18a4c2f60268be60c4628f49aa28b4ae90f98a1cbb201a83098a0cca204a83d989fdbd672c811e32683d589eccc2436d11e4b69261347cae62968b29346cd1a2d68d1d060d2fa436417f05f8032060627389ea272255893a5b4627b89c96a6250969989dc95630aa19589cd6b25af894a5a562673baa265728c78e01c87b61eb9ca220389be6f8626f55e96760b495ad728dcb62039ca189acc3264162673688f7e6b3626304a8ac5897ce522f18eb5896c1222b151cb0478c8e0f750974b192ca4644c6f31b987a30b9875424d2ce4b4909242591ca434882627d823d895d2ce894d29e472624f7049c3e1049c2d31bcc3230d98b131acc6e2d58c69892ce2613e624726a8a5a28a5bf70d8834a6fd505729b90562cb624325a888e2495e5f09d82bd795de5e22b9e5588fc2ea0b982ee782623b214883228a62373268d756d1db4628a623332783d588bc67e88acf763dc8b91220c28a01548772208a0621d62271e589d22f787d5888cc963248ac5098ca7a098621f09e827e015621b29e8265885d236884d2ea47e620f4ba9235882d9d632d99dd22dc88a22d62072268931880ca2a3f38ac587fc7e6223896624961fb0ed867987dc7e624b61f33db8fe187bc97e87acaea2c9467332683dd09ac3ce0f582823278ca22b1425709a8a0e095466f19c8ac219b61e731e8cbd878cbf231f8d31877c4a20d161db2f18c59336ccda33fccfe2e461d73378d022e461d30a382c1873ca5617d8f01872cd8e361a141871d68e5bca1c30b695c527ac9a227a8a8627261bf09d82c186edbe208d9c5d362dcb272b8d8a70f61b704381162b161b30bb843e19083a5) (ReplayFast.packedGroup 6 0x1c8a27e0279bf20b99ade190834e0e09c1272a8c0e8cb9bd610e81020e891224b7918263c857219a58f30c098be0d085f200d80ce03298f214c8a7e3958a298cece0a2f08c0e317631311683ce00c833d8aec30216c8c0e11a833989fe27e0f99c2d89fe27e016809e7049c5e0d39bf189fc05a717809e6fc9c7a0c082e60e09caa303a32e8ae9bd6724810210e872219083a2449911e4ae92da43e917289f868a01a84026f89cae3e2a3118cddcb26f5a33331f844204083a98cbc46e303a2ed45ed0fe1a2928645e63273a68f563ea63131529cb58c3c10210c83a98bdcbfa34b62bb0c0846a16c833989fc05a717809e6fc82e60c28ba60d39caa8bd9c1186cd0ba4a190fd728cae6277419b0279bf2116834e704405b066851601652b32bc8b311f5c11e1f551b32c28fa9237c09e6fc82e686c83a272c810211f9bd51b0cb460c9466b0ab86c1016c05a72b809e6fc853e72d8bba066863a0b99c7a3e288de027a27e6fc465b8ad90f1016c19a1968282016465b066a30e0279bf20b98c8619a8f621969c7a70b9c9214e853e6f89cb601a8bba0c290f244092da48b911e46ca1b272c8de6100809e6fc9cb62ee8d123468bd62f088a27269ca272a405b6b788ca0164e4348b91b11f5c4620f5405b8c384020c0805a32387d604483d51f5c19a32386568c3809e6fc845a1199c121f58d162f0835672a47d7384a1f1016ce42016801e70b819a18ea30e0c0867a1d887d64ac90f24b6911e13b809e6fc82e6103847a45b83a54acc09e6fc82e64ac9caa2f08d162da8c5e3c99cb62ee83091f5c09e6fc82e63828de672a9cb24ac8c7e43c92da44783a610384361f54e4305080fe70b819a18ea30e0279bf20b98e423468e0a3799caa72c8c7e0eb91264ae90fa4aca27f01a853a6f852b3027a2ce6fc507b0b98309390c1426b78b0a86d48df0c290fa4ae91761a348cb23288de2b147d70cd9c11165e2b60ea419b0279bf214f9cb62ee853a6f8806a71ea30e0c082e60c290f24b6910a4478e42066853215c85961669c9270487d670b83e60448e6e0f3a27e326846272c9bd62fe88d702983251f5c42e19083a60e88b460048325066c09e6fc82e62ee806a0c290fe4a190ba0c0818a06681ba01480260109ade26e89be72687d641e9c2d1f5c3e639ba2822d68c9e1f588d62b1507b26f9c9a0279bf20b98bba01a830a43e92ba45d926a41e8bca2f59caa72b8f8a879868e3968da2190a2b941ec9be72689ba01480260279bf22ee87d641e88a272b8f8a331cc7a3314e731d8847613e4e6f0f983d9396cd7e8c44e438c3853a6f89c7a14f9cb639b8ee2147809e6fc82e62ee806a0c290fa4ae926a43f92864aca32672a8eea72e876e18d822e14a8e5a3908b862d790ba0c09ade39c8e7626e89be726808e1f487d629e88d621fa1b68cac7ee0154e730279bf201a8e6606f4e6f3908b7a2d7809e6fc82e62ee806a0c290fe4a192b239b8e723de8f823e289be72e9cae7268e122368d0d8c9ce422db8b5e0279bf22eea3263178ee23cb8e6e3e09cb98c9c09e6fc8bba35e8df23829cb272b8f8a8c4630f0c0809e6fc82e66b79c3e0d2837a7049caa1668c0e0d0803603380ca8c3853214e853e2d78e566f89cb628a806a2ee830a3cc9102319922e1ffa23a46c9c9a8c8c78e26f87b18c3dc3e0279bf20d29c1216683020de9caa30383420309bd600f833a10382e618e852614e853e6f89cb601a8bba8c89c2e0c283ca43c90fa2e492da4ae8bc244791768c39cad8c8c2e604083a244992ba43e83098c7c1028c2631b00d853186ccc7e86c506f2f4809e6fc805a01c806a7269be21e589d241b631772b9cb2362a31331d8cbd8c3c63a0279bf20b9a2c670b86567249c7a1c98f8a1a2630b0b983a18c1ca5e28a63033c99c5d8bfcdda31862f730382fa0279bf20b99ade0c28b962ec8bba2ef9cae72d9c9a39487962e48cd63178c623c4a23a16d80ca0d062cf0b98ba60c262cb03383413d2c0968894f3b3ce8a0a3d2525f4ae925d0a4c2960a480558aee2ce7245073448907249f8d2d893d2fa4af516f31f9cb141ad06a006468718e868671e514b2c28fb10aec2ba05c50d73278ac5426d2ba49a507b26e89be726879641bc8da1f54c731e38bb626f87b5027c08a0274bab4b691490c4d09a435409f41e9c5e71ea2ba72d809e70f82f68bd9be245b9cae3e28baa72e8fa636c853671382f2391818e31c906e45285121919c2e0c48bce0c38e3e6504bab8ae9cb641e9c5e2ea8e468934bab41e9c5e2eaa24f14d9c4d2ead16e8ae9cb671e9cae3e28baa8bd9be20279c3e0bc85020638c7241b914a144863e724a24e2f38be672a9c9a36a878e8bfa2c9893dc7a8bd9be206382f21408c7241b914a144864670b82f60c4c3ee0c452b739d81ba4a9d0864ad4c738ae9cb671e916e72b8f8a2eaa2f66f892624a98e7626e89be72687962f987d62288c7145be2f66f8907a7179c7a8ae9cb60bd8bda0c483f214d9c2e)) (q (ReplayFast.packedGroup 6 0x2bd87ba276466b3068c1628a457f3db830b3b78fdd027c2fa306a2c9004cb822da80b60cf400f49190d1000c00270f800e7248736004800270f840e0279bf20b986c2717830a6f5834a70484a21219cb270b8c7e0e991224b7913e135837a35e8d9a3629caa1cc9cb90c2c00270f809e6fc857e1b09c5e0c29cba23592ba19a48d71b09c5e0c29cba004800270f840e0279bf244991428c784d670b837a35e848a72a8d8a1cccc0e3cb86c72f08c5d19ac0120009c3e0169c4e0279bf20b990fa454837a72a8c0e19a8f2e2f18c5e380a22672b46c30009c3e02783726fc430b004800270f840e0169c4e0279bf20b9830a72c848a70b81028c2912644892ba4b790fa454913e1b0866b72d8bba39186690c2c2e636684d6450913a4ae92da43e915249e86c60c2800a1448b4e2d28d2d1b1cb3a2cf8d2d1b0c00270f840e0279bf2135834a0de8d7a3669c1272a9cb23048f261a1cbc6317419b2f08d15004c00e724805a1cc9c4d000c00e724805a71387320169c4e0009cb6391809e6fc8bba10382e60669c2e0049c1211b86c66f581020ec91264ae90fa454866b1a18511004c19a70b805a713800272d8e460279bf20039c9210382e6160850e4559286445912a19a9bd611f9cb231f8bfa004466b04080a61b083b1066c05a713800272d8e460279bf20039c9210382e6118845a1199bd67049cb216080a62fe850e8ac8325000c09e6fc88d60008b962ef8bb22e99c9a72b9caa382819a0fa8c8e2368d15066c8d6000800e724805a713809e6fc9c2e194819a6f5846e70488de16091264ae8669237c00e724805a713865210388dd19acb420b98669066c00e724805a7139c2e194906e0279bf223580022e99caa2ec9cae10382e6051810212f83b28ce91223c98f1e4b79c5e72e9182066506f23580022ce800e724840e0169c4e0279bf20b9846611c847e70b9c126f5865216080a6040832642f83b1235c00e724840e0169c4e0279bf20b98b461b19c1216088d672c846611f9c2e6f58652029832644392de44888df2379c79235c05a713800e7248732103809e6fc82e61b19c122d1805a713800e724858231f9c2e1189bd6029832644392de4538b4e14346c7116847245b9c2d000c00e724840e0169c4e0279bf20b980021b1858215d9c12717845a11c846e70b9cb26f586522fc810272a83b23c991268ce92ba72b90fa88946c72fb809e6fc86c672c84727048bf672a8bc637c834e8c08c5d1b1cb4a0039c92103805a713809e6fc82e62fe9c12116846e70b9bd619481020ec91264ae866b454850d000c8d672b866a0009cb119ac00e724840e0169c4e0279bf20b9846611c847e70b9c126f5866a16080a644991120c940032359cae0039c92103805a713809e6fc80024b790f6448914e19a9c2e1b1873318f9c791b1c05a713800e724845a70485820279bf20b9850a1a1c00a0c2466b0b986528b1419b0039c92103805a7138576066873270b86521b140032359cae103927e0009cba3608d2d000d10e19a9caa3c78e1e2f1800e724840e0169c4e0279bf20b98c5e3039c121608326000868519ac09e6fc906e7179c7a19a806a1559be141bc09e0e09bf1235d06e1a1dc7a19ac05a713809e6fc800e724863e10382e60c290f24b6910a44783a619a9c2e704846216088d66f540130c980120ec400f1a1800e70b46870279bf2117848270f857f0d29c11003c09e6fc82e600392ba449868670f834a704849e126a335003c05a713809e6fc82e643e924e15f927611a847a7049cb20d38c7e2fe9c5e0039cb6889a27e72b400f0b98e460038309889c09e6fc82e68ae527715f915243e809e6fc82e670f83720d29c5e704849e1269cb26f5a33244c918649da22672ba3168a69cb68aec5568a19be18a6cf8a71e62270169c4e0279bf20b9a29a72d8e460c2800a889629b0279bf20b9a27f41b830915fd1520169c4e0279bf20b98b4215f9be2063a227144864671e457f0279bf22ee9cb62ec9cae2ef9c9a02588da889400f0038b51016c09e6fc805a717857e0dc9c3d86ec0860155adf32381120fd83d963dc1262b158c31178c8e0f4572f044a2991a1c47a45b809e6fc82e610384760ea81026f5457f15f805a717809e6fc834e0e09c128ae9ca919ac40e11688de70b457f19a851615f866a18e805a71783020279bf20d383827049caa303833a1169c2e8c4911e4b691721a1472329d8a291a1c71e1a1457f724a27e0169c5e0c0809e6fc9ade86e9c7a1c898c217b857e17c83825cb9c1263d9caa29f8c0e0d080ce032a31b3b18a298c4c05a71783020279bf20b9834e0e09c1272a8c0e8cb833a6f5840e04083a186ec51619a58f3323a1b919ad8f2724a27e0169c5e0c0809e6fc82e60d383828c49c1272a9c2e8cb9bd610e810271e8722190972a0e885ee44892de460866916ec30239585ba8c6834163cdc9271e98f270ba31389f805a71783020279bf20d383827049caa303a31163cc3020169c5e) (ReplayFast.packedGroup 6 0x48b90ed42ad22e42a50bb4a190b92d4d2da2d4506b4b69069488d2da49e509f4b6909d2d4d24a2d4521f4948b512a6d2262a6521b48a8a99485d21e2a652134888a9927fd21627f51bb48489fd422d21a27f47e346e87e1006d08a006507741d8019165cc7a0bb8f868798596498637f2c3a37d94ac276949c20a0b061cf3afa1cd922ca7e9225bd71889bd51ccc9aa1cc45bb30585b931cc06e31c63330bba3311f5c2fe1f562ef0bea2ed472c2fe47262330bfa23119cc2fe19c47c71e587c51f4c7961f44e5f26c8e5d067c9b606743430be83410d1c2fa0d143cf0bf83cd0cfc2fa0cf433b0be83390cdc2fa0cd49e726a89e5276c9aa27649e326a89e1227c79e22747cb1e587c91f3c7961f347fb1e687f90f7c2fe0f743d30bf83d10f6c2fe0f643d70bf83d514cc30214c64b729aa4b590ecf5690e640f1b8a40d4abced24ab5adf0bf9add8cbc2fa8cb62830bfa2818aac3e28aa61ef29aa1ed948c0560748206096651f2bca51b29a8b2d945cfee8d8651329b8b2d943caf2942ca6a2618b29941cf6a3d98d4a3a49cae3ce49df2988afe26a81ea27765032a982a13a8c21679749df3a889dd8c9cb0a8c964ff3158f3593ec07603964f70c69c096f8c7126f864f32f18eb62db8c5d93bc1fa164506f3b6906d3a9cea63a19c1193acf560c264e73eda4de3eb64e33a29c11937ccce8f264db3018c653edcce63aa8fb5935ca2609764631f98a2946ac84228a509b42691a9471e46247164d34bc91df49191dd481d2064bc64cf1f788b6208910b44291d1932cbce31864c70c69f61930cf3e3d18e823a464bf443881d92ec9862cd64b72ba897e2ca52e72918ff64b964b317c8ebe3c064af2ba896a23852e74b98f9592ad2c23be640b184a409929d0961d764a33a68f3d927cf5e3d68b91926cac23ec64974b291c5911caee911649303695dd923caee4128b2d454d2ba454648b3b386223d1648717ca4833af8f098a6ca668a6430b1c48309271c9a2271647f2bba44d91ecc828f2647730b8c3664064731e9a18991bc7de209646b375a4674b1a4634b29295917d01a916cec63cf5083006922e420629b3aba299915c7e68cd64532888259481d246481644f29c8b2d707c0c605e5bfb72f9bfa0d59c1d478d2fa478644b13495f147ec2fe47e6447412919d1b0c9aa1b064433568fe14a6d29e4a6643f3aa8fb190ed01a3b18fdd237c706237643770e9f0e0d49e4d90cc31a7c3629b26a8afa8a6642f0c6859190ac97687d51374a791354b9cf02172c5ca4b96427447918d8d0e3ea3c061bb072a1b907bc1ee8d064230a382cd907c88e2b1641b3569065905c56e16685698f0c9aa2bf81ea8f045cb4ba92c1171c5c628985c9904d03a1de640f3b7a401902c1da084a407299825d900d0268ec63ff2688e66272457f1be857d8feca728fdc212184a3658fcc91205f5be32aa9be18fbc9362cc63eb88492c18f9cede1b88fdd8f8c2768f7c2221c482c18a9c9aa8a963db26887a6270624f893858d456d2fa45663d72bc903e2cb516f2bf916d8f4cd668f263cf15582a1893e24e456520f4be920e27f63cb3b48eda2e463c78c486ee2898fdd8a8c9aa8a863c329989dd467c98629a8b25466d19e46663bf06882a18eec1d68edcb0a0a851ef4a791ed8eccf563f763af3ab8afa3ea63ab18982558e9c6261e163a31b5877d8e7d0528e3639b30a8cb685063971c1a1d18e4d0228e3caee2cb638b293a38730a8f098e0c0ba03b43cb88a83c91b7c2761b7637f290895e2c8637b26c8ac50f2c6f219d867a14b83c98ddcc0e318637326aa2998dbe1b6015636b05580558d9c1d6097636329b91418d7cece3cf635b2ba89822c96357289a3531b4a1d1728c9aa728634f1bda1d1458d2ca45850cf48e92ca433634b32da1ad8d1ceca3b08b918d0c1ce015633f2c28f623ea633735589218c7c6ee8c5cfde2b082c18c4c6ee86f630b3da8f662e452af26c92ad8c0c44280c62ff3db87063fa62cb26a89dd8aecbc234449d726a89d5490d24649062b32c28fa18a6c1da277627f1c5a2273568fe5883c21e03ec7ee28a40f703d801e03e5cbb2bb8fa93a4cc4a3a45cb73008bc28bf5cb33598d6e2e45caf3a08e9e2e45c9b145866d724cf521a08f95713c62a1de5c3f2c28fad70bcfda704cd3e3528b916fcca7e09746df1b79be308882c16f5ca7e36252772bc82a1493ca763158f4547fc2060838055417ca6e41751fb32383d5470cb0233c8fad460c1d60a8516f07682a10f2c3ca2e441d307481c201551572bc914f29b902e2cb51432bc8b2d448c7e621f511f4ba92e5417caf24178b2d445c82a443d1fa442d2ea47050fb4b291fd43ac6f6088a1d1432d1fa4ba90c9434cf6e3b190321b58fdd2d0ca6e2d050bf082825d41bcc023f6504388392e53a4cec630f8b923da8d3e3f64d8b084825d2eece7e3a48b912d2d24643a4b432bb90422cb4b3b49092464b448df082a1d1235c28a0b047332978afe27646c3))) (q (q (ReplayFast.packedGroup 6 0x3208cfd9d4cb023428fad9d3cf6e8d58fdd9d2c91226548fb22288f99d1ccf63eb67430ed866d9cfcaba3f8653b087a5399ceca3a29397959cdd03e9cb8b2e9ccca0a283a31d422d08a3c2672f2aa8aa61bba58e9cac6ee3f767273568e2d9b6caea9b648272c487de20967233d48cb63e664bb29aa4b99c7c16e0b1671709e889e2b166b3052921b9ac82b1476c2820a850c72b687a647649eb48692f1273cebe9b8480b3da8fe9201c19208a4803291a7150c4c9a220091f6482a21248383124b0823e2028f05200c9a227a89ce201823e431831248392d620048072018816483a71b4af8f059c5ca3a29597b99c4cada272483b217883a28a5ab73028c0628a44a712989255f0d7c22929ab5129c4a624866b72f1a6b59c3ccf233d81419c2cace96967072b6a5a59c0c7a62715a8f2b78ae26a366ff3c08b3b2ce8b0d9bed592571a6f70b596f188cc67688c866d9bccf623eba6e619f66ef1e988b59bac97a2cc66e70fd91f99b8ca3a9b7ce662b7a5a59b6c9822cc66d72b082a19b4cac294066cf0a0a65d9b2c7be07987319a7e69e21b65679118aee2608cf295991c19b1cb0233c88e19b0ce663c065073b18fde9418fe59afc02203a635f187a35d006d1b600666bb3a68f399adcbc23e9521f05b893132bccae4874b532d491a19acd0e623f66af04483d59aacd5e9a9c96e24a66a302da4f970be4de70b669f020a2d99a6e6762c290263d58fae2f482821b5a1f219ea40232082fe285a3ca9a5c79e2b166932f88eb59a3cd5a87c48032008f059a2d05a49366871ba8d723f96683300a30999fca260b3667b8c28fd9990d00a990647b99d8f564098b0a3eb8bd2900a47a3f866774098f5646c66733208b9199bd03291666630a0a66199ace421eb66673b78d6a9936663145a65f3db8675996c47235d66571818c2e3c366532c18ac5993c6e28c28fdd992c37680666473fc9939990cffe651663f41e91b6441663b29c914198dcd6a3588b910a2c28a05682bd98cc90a0af662f1fe8a2998aca728e466274b88f8d476c9c247688c122dcada22d91da27066233d49215422d08a4b4661f02b80ed986c20e03b661702389d9984cf6e3fa660f1f98921982d22692590ad960ccb696088b1937cce693766072229215980ca0a289825997fcb0a3988fa997ec08e1f265f71f7972d058cace28c89521e9a545055c1560588055926cb0a926450f030850d97ce52a797871605e649b926a3b597bcc3692165eb2c1a5e788782a1978ca7e18b92bb3b192b9977d01a3d5a5db3b18fd914bc52e39765d72f9a2d9974c20a79765cf2a782a1972c55e897856d971d1ee48f65c3023a2d996bc1d696b4a972a588bd96fc20e94865bb2858ac596dc7e626565b33208d1596bc62e09564eb408a4e996aca1e24c51171e98ada44589c5969e34227265a307a89d9967c08e1f3659b4818f8d965c16679765930428141963ca260b0655725da555962c222797658722fa5832a58f8d95fcede1c48fe995bc2823d8a56d95ec0ae03a65771c1a5733db8fdd952c2823dba549439d1ee43940fb02f80f995bcfae3ea8ac62f48c8a345656b32a88c1959caba238808e1f4451f3b5851e397656386d8141209c9fe89488254b2ca5a4b2655f2db8eb5443c82a146d10e270421b086851932cccb23e3655b8f28fd9888e222246889d920c5f692065571f98925954c7de23d654f02087c94b1c2264b1621788589c1476d1da480654b3f689062b162fb8be9e5d951c9c688492362c364bf2b687a692f89c5950ca5a8e4653f07a8eb5442c81e44288b194ec216015451b146819d94dcbde1f34a532948f0994ce3ea270652f2bb90222cc64c32238921915caf22ca63872b38ff63998b0e88589c98c3d20e47d62fb05188f58b5c9e68b4856d193c64e48562c73d58fe18a1d00a8e1521f420921d6fdd0226fd61df408857d63ccbca1f350af63c8ef941ad06a42b5bf73b7a3b163cc9f220758c33d58fd93a9cea63f6572f22288f14becbca1f152eb01e808227652e708992df02e8a294b6cbd22f58f36287886d4b2cae62c952c708680554aed02a93052570bb9255424cad64b94a53294909109ac2fe09a4e9340a8e914a7c976915528f409a3a14a1c2fa63c527b0bfa2d5396cb9a39652670f9972d494c2fe6304e6f0bf8e6d492c2ea8c352470d79bf548bc2ee8b14b230bfa2f90b9c2e68a1450f0bea1dd0bcc2f214345130bc8511142c2f214243270ba83250eac2ee0ea43a30bb83a10ebc2ee0eb43a70bb83a50ecc2ee0ec47af1e387ad1ecc78e1ec47b71e387b5273c9a227348f72c488f5272c9a227249c326889c12c3cb0e2c842b32c582b1240cb1224048ff2c488fd23ccb1223c48fb2c488f9486d246486508b491908941dd2ba41d50b74ae90b5469d2de46950b34b790b143dd2de43d522b4b79265476d29e47651bb4b291b9446d2ca44652274b292c5484d2ea48451d34ba91d1485d2fa4855187461928d46dd18646d50ef) (ReplayFast.packedGroup 6 0x132831a7c6400b2c2800933fc53215a400b508a47a2df8b624098f563f8800a1df8de61008d15199c1da27642970a5834e0df9c150a5dc620d49f3d002cf56409942291e879e9008a162b18b623f88d0a0029e7a1998295002cf564098faaa018f5640991c2508a47a9008faa00b803e0028eda282a43a90388d22c9877a0d0853e19ba3c6189928e039a7e666d8cfe79a545b4a6923d508e4023b690263d58fe290e9e1e0029c0250882f60be83020de8362784542300282fe0c0866e0bd82fa7829e4278c9e6a79b9e1210b8cfe51684da5085e0b700802a0be830200e835666d838203986267c85c030bf830219b82f60be9e727caa07e8249f96190842e508945a0d284da7ff5beb2f58bde3e95be76fa837a0d883926f95beb6fa83860d59c016fae7d66fa5ce7326a6ad714cd562638e3d701e47689a993d66dd9b60e1835670159b77ca835271454772498d75509c56e065c19614c4cff79b864278c4a9313683391a2cbda3e9400b4098f563f89e3a320868a00285029008eda903877e2a4942633f84720ce54271408f564098fe20029e3a320877e2a4866e508942691e5177291895a9ff4cff7399ef618f9ef11a2d0263d59c3e9008eda4098f563f8a43a454a40200290263d58fe2320917633f8582140a43a903a7f22a4866e1a2a7fa62f468b1609476194868966cc3560d89e4951dd47651e99b69378c2e66c4cff7828cfe78e515337686c533fd0263d58fe2320800a1408f7a1c7877e2a48cfe9ad8bda2f591527f44cff90090263d58fe2320850219b800a3b68ed290e8de63458cfe1b1a7f933fd4225098cfd79ec2fe326a8020f65e3b4099e233d59c3d787d28e37c877d782d0263d59e0a70f58ef19198ed782cf564098fe2002a7f237984f21408f564098fe2002a7f23208a9219ba4022898a0a11f91760da835679e9e8a78e8626191a39e0b2a7e5540d54630a95012a4c4662a4a7d945ec03a00fa3c945dcbda9f4a2e12cfcbda8b8400b4098f562c28fae00283ea1df44170d58362793400b903a4023b48eda4098f562c28fae787a43a33d86c63eaa80a3408d0a3ab8fe2320a7d28b68f7a1c7800a1059efe7bd9ef27829f167be4417140866e3eb84162cf835678e4b3f1609e7e1a2c63e0d59e35105c50219b9fd29fe9ead002c50219ba40e9008ed23b690263d58b0a3eb9e1e90e8cf61b18faaa028d023428eae3f88c829f4a2da2878a0a3de871e1a2886e1058b3e810800a454d1767ac400b8108cf63de917a191800a79f9eb64549ea945ec356a034b3f2cf917a739c6461949f4545ed17a0029e2e4549e21002cba6002517b7d89f4a454cdba20399f92cfdf6e7d49152789468b140866e7878cf63208f7a2cf868a9fe9e7e45d85827db91527d45177840a16a454cbbe002468b2e9800a45490f28ad8baa1a286520d59f451a2c68a2d3851200583a21038d7624483567d1843a73d51532e9907a01c83567d2468b0eb83a6040840e35d891274d842e73d400b191868a002917645ca28a8ad907a00183ad2cfde1e33d8c823dea80e191868a45e917645c91528ad83ae0e98016040840e1428d762448b3e739680f7a29e1a810c6527abc58279fd47651ea1d5787c2fa0d0803e875517b2d386461a2917645c91528ad85120bc80160e8840e35d833a2448b3e0c69e1d2cfc58210e9cd9105e80a1c7917a1058b4e2cf9e927ab86461a2917645485120bc818e15d9d721559e7d2cfcb4e2cf871e002a11683f8072194907aa0390f21368baa0ce82f21609f4d002cb4e2cf86461a291768a2915241e800a144517b85ea12e7b280722ef907a9fe91797c5c63e1a28ba601c91768a29079105e80a100871e1059eae0dea041105c652a03868a45ca2b60e9840e105842e0ce9f15a03e0260de9e91a02c3fe1548775a01c5521de6803012a3c99ffd00a9bf67fb9fe865218f9fb99fee1021919fd19fdc48a0ce67f3409877d9fbc96a2c967eb30aa14d9f9d6669f8d5720b595a54a3e6b631742974098f563f8867619b829632683d6119928d9f6c4669f667df2ce8f099f6cc9a0f45eb77ad858278b67d70db9e0d013c04e014a3c99f4c02a00ba3c9143cc1214367cf2b98a5a2cb67cb563895a55f4ea73a98fad9f1cfe23f98eda8c267b72888216087a7b624967c32b48b0d9efcad22568b0d9eec1669edc15a01567b32638e3e2448e2d9ebcb722df8d759eacafe27567a72bf91d92a4c66e19d82960f548f32a488f18dae7669e2a1be09d82c6079821e8da67a32a98aaa19e679f19a83459e6c89a01546c329786c19e5d03a9e4c6ee1df6617021a6153a9cf569378ea527fc8f647b89fd220e7660b282c608788819e3e3ca3f9678b2bfa1be9d98276283821e0b189da042808e01567873d48f959e0c10a05e677f8c2a3d33f7a3d23f8677b25d8d5638e677709d8b060a867732c2a6d63ea676f0a382c59daca0e28888799d9c28608582c19d8ca0a21e675f085a3519d6cb0a9d5c2760a84cff)) (q (ReplayFast.packedGroup 6 0xa4ac21e0648055a49d5629c8c2da5625f970be9f9578ec5f278e66572b8a7218a1ca569954a43290a285888caa2888511728d911592fca3692f52db2f092d93c1ca563c143330be8331699da566995a5b2539a5979fca0679f674f1c1a74d5f0c8025f06483295a4811f8c7921f8688b2b3a889454cc0245467f7304a7f59fbcaea9fb5a8b0329a89090c0b20905c033269c019ceca569ce66631bea6614a1c3ea4a152670bf9265494c3ea4946923082a351a20ca5aa20691f29ca39da46c5264ab679b24b892a1fda799a45e37e257923e4a68dd5a44d03a1dd690f3b68ed28c29c123f8630726aa3058d0ce668d089c1a42cac6888c122888690715b855e3948eb53c1cebe17d8f05a40c28e0af65a31e58afe96868ffa3f90063fd94e9a3fd4f2404955d8c6c9ae1e68a7e8c654631a0a721515d45651886b251f54571a7869a51568fb3a68fa5a3dd0263eb68f34168785a3bc3124f368eb2b8a58550bd42e32d9441997c2821b5a65da39c6261dc68d70759bd5199cafe19968cf0c487962e18b62417a8cea35935604f931da35c312a35939592bc7961e7a4ada38cc2a40fa1a9a35d05e4e2a8daa3568df29a897291568db1e58ae63999365a35d37e3fc8cb6a2ea8d340fa1ad2b9ca5a2b989d5a33e8c63ad68cb1e5a8c72968ae69686187399a1a978acb622dc8c5a2e18eb61e595525479506556952e1e98e6630da1856fec47a1de5be76f99bfa0db838678a68c318c8ec640c8589a2fc79619968bb2d88b7e0c4a59b344a56704f8d0d7ddce6696651c718c8a7e99b43134098b0a8b9879e2df8b860148b8e1e6804a2dc8b6200f82a60c4a44e8e981d618984c20a891da7dd82561de8ac24df80d63eb822a32a840234588d2959855e14ca3f61b68a2e29e8172249938a4d2935e30a91c5959c02e2d8a2e10c4e5668b98b622dc8b0a7b6a51a316802e00f80ea2cc804a0c482a22b08fae234814210084061e1860ea2e43137b68b0a946a39e28b81a207a8f563ea8e624c2a2e62c581f64d9938a4d28312903932d0c4cebe17d8311a2ec3424915edb7b69371959c02e0128b627b69f7607aa70e3e985561e184e6050a5664dc5f772c2802e01282a22b0a70e3eb5edb0b5930972fcac23eb5c433d58fad705d3c230a93a96f9dcbe7dd83527b651772b49175540d50254f52476f99c424919e260dd9c15a2dc7961e68a7a21e465f1978ac5a2cde3210268a73d88fada27c4e61e168973b7a8a5a24cb0a1e789ae546c2823d88ac553ed51a24f895253e551b546894653d66c71e5879e9b1466729986658c9cf561e789ae2c282762b1631f1e7879a8cd5c436f99c4279683527c6422b3fb8b92a24a8963ff901608aa31e8c994e98c7cb924e2a2e73a6a67508ad55e53c8ec608a8a0e29f93c60b5a31e505422b18a8ec600b89ae014879a00f8a2aa2b862a1de87861b8a89e08a81d68b9855da2bc6ee1de68ab29f89ae1e68ecea29c21228a68a308885d59b9e6e619f645f3a68a7e18ba45da27d0d2a26c6e214c68974dc8b91a24d00a4dc646f53387a65344e6f0448e6d471c94a91b91c6375688f40aa5d97acdeb23438c863f6688b28c8b0d966cade96689c9a21c54619b68832b989d93e7c70295c4f933e48a8e3e7687f579814a5736387291a3857adc11e3269eb5a1ecfee1e168770b59565a1cc19615866e7044a6e61b39add51cc01e354c0320504d473548d462e4546f51b94722e4686f044a6e5a1ac3020bf867da19ce5e2e468633298b91a17c81653f685b21688e1a15c0b603968530bf83da2df80552cfc08a2cf684f04483cda12c2d25fc68470b482da5d06843168a83f3038339144ce46144683b2f3a83701fa2e1a0ccb6a345682f38884fd7dbc6429f943bb0ef83ba0cc9f6e0d0682b02da8273048341380ce021b1682321980eda07c6da1dc43332dc8332015681b3038341a05c0b602b84b1a04c12e015680f61787a661542e78a282e5196e3321969079a02cc0ea01c0b60d0680331e83a99fcd0da8cc67d71008fad9f4cc120ce64a3030833591ec5521e1647731d8cc1900c3e619e61e323aa1e18d9c07a03b626b02d833d85ac0b60cd604302d9fd3303833d411c62a411464f3c78eb5192c64a1935f970cf9f6f00f8b917cacc120cf5f2331d8d823e18cbd7c5c11e19c5eff3d18f3e30f9cad7bec0ae05d5ef7189a36527ecc128bb480730b84ca17ca00d162ca7e3d1458716289fa16142430908805274c562274855d7adc4960f55047411a4a16a2ca263f68fde304849e16f8345699da6669789466a25a572569a55696c9422529a59695c94e2579a55699c93e2549a657accc823435eaf2678921353cd4e1fc89217aac85a2f280821f45e7f288884209650c728d90c579ecbc22f48f3579cca422518b0d79bca4279acad62c35e3b3af8c363c15e3304483dd787c0822f2885a1f3400b4098f560029c3d784d53e551949251a9e0b30b85f20c69f3d700c4660f559b7136877d508cc2e) (ReplayFast.packedGroup 6 0xa8dc6d61de6a33904aa25a8bc2d6561641318386cb1b8a411145c60e1b2851618386caa8b4517145866e0fb855da8bc51619b855e044aa2b0228141a89d5a2a87c2d655b6a1b1b5a571939cd563d5a4e63f66a0340e93d24f5983270bcb0a99d8f563ed8e8a70b8fada61d04e8cf681325da9855d7d03a1b587754eed75e4ee968a6acc20a8c453bb5d7968a1b793baa0497ca6759a7229585f6a8681a21b799d63af81eaa809ab26b1a5332b6a5329696a1b1b799d63af82769d69ac6a4f9ab22bf82a1a04ea1aa04aa1da86e81209daa1a0a86813a0481a205896a5a04ca462b4a75a5a9a2169e2ce665bf53bb4ee97caa049ab207a953a54f86ee9e268131b799d63af85f62958adaa0481a2a80a5a694c9ac5a88e59279768131b799d63af85f62b68a5654e953e09d88a29d682a26b18aa68d087a209d86ee8c4a7660b18a0e2888a26087810a3fa80569d2a8114eeea22a87aa224ee8e628a996e1a88d3ba3998e6299d96fda4ac276a4aa1bd4eed3baa86aa21a4ac2c6042a929a88c2760a8aa1f07a96e1a86cafe5b853bb2918ad24eea75a068aa1a27253bb5bf8a462b493ba068a3fea86e2124b0aa1a873958da86c6de59153bb2918ad209d88a20a88aa24eea7c224f893629186de9f296464dd937e5b485f63af87e68d087a28c48a0e9eda81301d88714eeca462b486de48d923a8c4a212489821e08589c21e88a465918ebe8738efa4ee93be308a76a5d18076a0465b721ea5b621d6a1705189315d7d75e5a25a0f282a5715d7d75ea7b9a0e5706a1329ea3f58eac1d68ea6a0f3b786e2084861a095825e29eaa0d683c1d618982569359a0e084a3f629e86e2a83c076175aa0b02d80ed683c1d6189825601d8b16228a9fea83953e54e99d668382723d48efe6ac8a3a39988aa4b0a4b13bfc1d6a8248ab447a2122b88a3a39989c222a8efda83c626075825601d88a24df9376a83aa0a5b86a0f4dd8a46075825601d8ae2399a2165a98a7aa55825e081805604b95f1885c9521e9a2162c36a0b299a95245ba95688769efa7b95c1a81c92a24c87e62676a0306881ea9b89ab1898cf6e89886798b5c4da1dd62cb8b5a2c922ac8aa3e362d7297a2d55d7d75e5bf69ff1b582823db867a07586269358772044a6120f99c01a7ee2d2279575f5d78b0a22881d68ee86260958ac209f80760509026a7dcfae100a3a58ebc2f6157582f25496a55edce628f0575f5d795c15e1c6ea002575f60b8b0a903a3ae4ee93be5f297762918ebe07fa69a5e182721ad902699d8f560028fae3988bd21ba975e17c8f024af92d206092420aca7c2051814a24d97b687d8e8a98d63af90381f60b599d63af85f69a69a0e1ada6760028e621baa1ce66392be456a42d60be3ae5c798a661d8a562b489522c3923a489a40e60ba9f3873a533398a6758ebe40ea7c8a560b59a72675902699d8f568eb8e626aca1ce2b687a694c69f35f2979a2b48a462548b0e48da212409a6763d5a3ae398a3da5ef69ef5bba9eb0b5958d979c13697969e717289ed3e4c75e9098f91a78cd2623e69df007802205c512329a89724484a9791a8f092a3ca8e2a569db1c39bf58ecd0228ec69d73bea9d31728f8d87ec2fe0448055825c95659d607382e9fa6191a0717f5c7023db828287e5f9b7e69fd682586468415f9ba749fbe18f9f99a74c652190a0819c5c04226da715a5fca3aa5f69cf11c846a3fa69cb1998a6694da49996fca0e96f4523148a9bda71ca022868259a70cb5a2da8c65a6fc20606769bb2808a1a09764d7282a4d50ccc3320d069b708380d1914c7a630da18982be0ae1cd872a808a03683ec9be76860af802874a8149da626fa03d802ddc683e89be8434747281a4511cbe00a1d1872e1d5a01d802e9b6802874a82b69b71cd872a801487f21f88722f2a2d9a6cc0ae01d80eda54c6662bf8a66a5469af1c08f9e906a611a6acf56356901e3f660a34dc95ee04da21d7fadfea828864684f69a71018569a68c27a0c085322e1a21da67d6f6a66c2da572699756ea9930b696dda63ca7a19981da2138259a62c95a25096cd3bfc9a22b69211146c51a20749ef3bf89ee3c351172558c2a4456987357a60da60cada28e8c2a1e9a97f94c8f0d988c2729885f7728e9f75a5ec6a21a0a971a5dc56e1578e5214c6207057a205a5ce6564bd919aa5bc4d21d7696b4e396ea4e5a6ca88769675b893764dfa6ca01569634f493d601549eb2c5962a58e964659394623d4827222289e9a57c6a21aa9629a56d4125058055a55c20e0378259a54e49a2f7a6161f3656b0a09181926c1da8a861d395aa4991bfc6fe874694f3d587163f749c725589c5a52e1ba8ed69472bf828246fc1ea0a842ab2c5888a1f7881e46f91e248382aa23d49c72b687a6295a38a30a92c24b3a21289489c608c8829a50ca6a25c8b29a4fcae21e9a341a4ece62a4ccaf2a4c52072b88e661e99c9248189c1a4dca062ca693329681ea8b2470b088870a86f692f2b6a701)))) (q (q (q (ReplayFast.packedGroup 6 0x32d82a64eb9d570a9a7e608d8f527dd96dd4ebd3ae7558076938c3e627d60e732d88022b882a61dc86e23f29dc2804a0e69f996423648f523afa9d5934cbde970648371994ad904cc2e8694c873219f6f40fa7cd5dddf6e17c97757dbc5f65915baf2b888c29348f8d321cafe476871e0a987aa32d9f6e2288ae23d39bae32185de3b89fa630b8e62869a2a631a4c872bf91da3de8afe7578d0e3218c8a7198d1a17789aa1838ac609e85329045a172bf855268564137e98e62a6962cb8a9a59e27962773b78fe585ccf523a9a625832c4023465f6f1c782a61ea8cb62bf8f4e2b888a23b89bae1d9a7a60a8827a1839f6e824a2a62678c6a89d96a1824c5de3989fa70a9a7e63d48c2ea798f8d7dbcf7a3b88d1a7199d5e34383f614c8b6a1b182a69f9964230b86b69fea091781cf6a0f65dc318185f25dc5d5f2f48bd62795c672d78b7a3435baf1c782a61ea8cb62bf8f4e3de88a29e982a28b28e8e6eb958a70bc27a70b82a671986e21dc83e61819d5782ea0ca7db9fa5719c27a14c855e0fb860681ca7e570bc4021018772a26855d6ebcafe8b28e8e3ac82a209f827a2b0a7a60a98d1a050801e00a802e022a6169b2855e2828a0e26785321b887723fa85d6a73a63605ca27275782ae85c53af77082327194f4f1c782a635e85162bc9062943a6ea4768b329f38b2e9ce8a062828a0e0a88ac209f8f4e177860e03d9d563af9c2e6eb84e61df8fda1ba8672378a7d205f840a03482f697993aaa4f93ad6ebc71e0a98d7a145a50e4188af22cc8b2e28282a22b0827e3d380f618388a26eb5c2f418860e2bc82a209f8ac22cb8a0e2828a062cc91da9ba82a670b84e61df8fda1ba8672378a7d205f840a03482f6154a5e6a369cc608c9e0570bd0621838af20a8827e2b09c2d755c71e0a98d7a14590622bc91da0a88ac209fa50e2cc8b2e2828f4e75584e61df80f61838a0e281a6ea3f686ea19c8de29f4817e10280d20bd932e9795d571c782a635e85162bca50e41880f61839c2f2288b2e2828b326ebc1420228fde3f686ea1d88dee9f492453d3c78637f8fd93a9cb1698847e328e8a4e69a45174ee85161ea8ea65588f4e6eb8a4657287e2a7c5baf904aa016abc7628304f4f3d395623af81a217da6e207a95b94eccc8e0f44f4f90495a13a9c1a25c68a563d38ebe17d93b262b93fe4fea6763a98e629c198954ecc5f63af81a29b881ea6254f4f60a860ea9397f11eac5161ea8f4e4ec81a20b581ea56595862918ebe99d8e6217ca7095ecc93e9f053b306882d63af81ea56185f29b84f4f1ea85164ee8f4e6ab97d24138b0a4ec8282a618f623eb854a9b986754ecc1fe06897821ad82722c2904e4ec93b63a9a676002a4e61ba88025ee8e625ec975a9c4814a47d81820ac5aaf1ea85163d381a207a9a7717d8a563af96f694c96dd3d3cf4e56251e7139aa413d3cebe06885f69b881ea5b747ab1eaaa1e90493b9307e9d23c049f70448141240c3c219e47ab2c593ba1ea977240eaa521b88ede90397828898fe63f797d209c975a3488d563d38ae21ae97b26eb888a052921243791e60ac89f624047ab4ee87aaa9496411eacc1e59045171ea851656f50b39388fd9145c5161ea93ba42c903a1b58bfe3568d5605f961a1af9d5605296cd685e2a6a7e54af2f48eb542cea3242c93b64ec9a765f450b342c9a1652c94ae69dd04e70b50b31ad8272a9186ea42c84e657b50b3586903a17d81fe3af831a164916a4568b4a4af82b2920a1ce0528c36398a676553954a6ab9a7635590b1a91c00a5bd6a33a8c9589a8fc7f624c6a339f9903a57b84e61df86ea3d482721ad85f607f8b163af961a0c68592457915a22a92be5b7a4828738c36398a2a65a84ea72c2904e3a9a675307c60e307697f2bf8ac5145c7aa14595899f6d03a1df655b30d8ada1e9a97d145c7aa4ee964218388a21458c1f1818c1d833c60ea924c1f1b8903a3b7aa4a8338fe683084e69f69faa19098e905ac16a01547aba8c93ba1ea8c1e95695619dccb5e14c655b291a55a9f0895256b655b48e92269208c3656b4c1f0b58a462b4a55a2c3aa5a3078e6299d9595956c95255e4c1f0b5903a228aa5a3988e66559958613981362bf89e6a9187cd1eaea324ee8c1e1ea956142cd29e9de8aba2258c4e9564bff1b5a1f11eaca461ea87e28738e629dc95c91f8d2d2490a7c224f930e4c595ca56d904e2c2a4e51eaca462b487aa873aa3e4b092d244792429f0893624fa7e256d8f523e3959a32a903a35584e638d47ab3988e668a995b902ac9a29c489c2483818e1ea80aa2ff81ae42c87e1307c2d6307aa6239895969dcd04e9dc4c1f0b58c1ea98c2d6291aa5a9f0893e560929ea97caa22af82a1a96ca4648eaa57489a4b1307ce62399a2a656147eb1fa8c1da94d03a15f4ea73d58ea5a93c4e6a92c6e2a446a33a8c93b9a91ceb233b89e62f29c537148e2d086c27a0866a4340e8785a8fd1daa8ecaa640e86d63f8877e9e88d5a1399ce5) (ReplayFast.packedGroup 6 0x5dccc360369cc12a6d1ba2a6575b6fa87c5494d0521e147ab0a5871e0a987aa49497725f4800a1d897ba5e197595eecc2e35e8ee213290263d5a0625e0d06e4a357730a597725e196f55dcd252177871e0a987aa0a596f65dca40e99d8e628a192be45681f659097ba58657731a58009494c8c269d9fa67de8b0a200a69a409a40e0028f565e0a5fe3eb97721a5925207f9dc23afa0c27ea8f02191a24d69ddf7a9a69f7a2c28296230a40e99d8f56590a8f669d8caa0688e8a57b9c2e8ed60670688e6287460172198c697e9df7a4098785509d4261585f9b0428171757cafe279a2a6757a59d7dec2965bd5d3307aa2a5230df6e2305a0f0cd833a0328669682ca5a728a536a2059fb21392ea1f359d30a68ac563ccbde967577729581f608f53af04a83dd1fbc7ee8c14a8b32383d9230c2965bd8eae99d48bb22e8a8a230476b4099c410f4cc2a86642970a5876a4eb8af20f48f4f40f86d66838b2d2a4c6063d343d740faa350f4caf20f48cb635e8ee28398af20f48d7a3de88a23b88d1a0f5854e183903e2cba51a2828c6a03d9eb22d58c2e7b79cc20dd83528188a927de43d70f48d7a2288f7a7198e6240f87861de83d61b8a8714ebc76a5dd93ad5eecebe90b4e0321298f11dac2965dd876a3808af20f48d7a3b8903e9468c6a30ba1a9380c3d232d8d7a3de88a23b8a48293c903e9044d9328ea3fd1dacae20a581a20f4977632d8d923d48e021da8e6f1b5853a9b34e032009a0a5e0a3fe8faa285364df763e397ba4bb92268a1476b39b977620082960f48cb60688ae21daa0ea77099d2998a3fe7dda2123d492c28a197811dace6e0a583d235e8f7a2288ee267e86e2770a0f63f2876a83ca016364a0de2f0851638059fb0a583d235e88a23de8d1a5dd81a21dc83ea67e9a6f0a08f6e19e59fb32d8ae27e999d27dd8f5259959d318197b939bd7760a583d232d8d7a3de88a23b8a48293ca532152855639b86e21b586ea77099d278ca07139bc2960f48cb63b888a23de977635ea48293c8556152a5321dca6ce6748e6e7e659d35e08c2e181a0d95ddc1ea0a54c872428ac5294cbc231685172da8d0d0f4c1a21c782a61458af207a8c86177977682483d2399860e5ef99d23af903e2cca51a24d8a5269b43d3321871e0a985160f497762bc8ee2153903e9469eee31aa1aa03d8386731577707a8c8617783d21c782a61458af206890629438b329ce89365dd84e667e8e66183958658f8ebe5a78a5330d80da29459fb03d9cc681a854e0dd9eed5ddc1ea5dd8e6657a57771c782a6145906294381ea32185de0f481a2228a5fa183a19257aa6e21e98ebe58c4c8707a83d21c782a61458c86636903e1de86e2972977683d58ef136a81d636d062a274c8707a83d21c782a61458c8640f877a1b898da63b8e6664958ef819a0f5321c3d21c782a61458af2418a6ea2cc87861388e163888c8663b8ef28538f8a86958ef0a9817ea1f9d610f4c71e0a985162bc8f7a2288ee23d281ea94c854a155903e946877a1b886ea1b59d320f4812e0f7a4f203d9776830a0d281d9faa8389c6e191881667e43d30f498ee636a06717d974563be0c281d98ee7ea5d3340f877a1ba8af21e1a6ea1398c8618195653d3c5f25db4c870a9817ea1f9d310a5cf7a2288ee23d382962bc91da8198c8632d82a209ea5c2183a622839a627719840633f66232bc8f7a3b88d1a839d03e9468c6a9045e2b02b80e5321e0660a58af24768c863d38f7a2288ee298882a22b0860e40f8b322cba51a78a8a062828a0e31a8fde3f687621baa7d2839813626480f624480d2979a9a20bd8569839c27e228aa2a83963e740fa3e5988e0669708295972ce665b865c32bc82a209f88a215b808a1f583fa05064d31018d19819c2962bc8c863d38f7a3b882a22b0a066183855293ca4d194ccb5a2de8eb5934caf240f8b2e9468a0a3f6a0e61d88fdd839c77e1baa7d203d9245824ca3a29597bd819c29632187d68b78af23b88f7a0a8827a476a9061578b5e14c9ecf1b89d5740f87791f5d03e1e143d70ff8d190a5c71e0a987aa32d8c863d38ae23de88a20a585de0f593ae755a1ae7e98d1a0fda0ca1f5a06a1b39e031329619755d3ae0f585de1db8766755a0667e987d613295ee0ed9619755c7664eb8f7a34683f61f585de7e947d79e891d90f5cf7a3b8a48293ca41214f87669b3a0910a5c71e0a987aa32d8c863d38f7a22882960f58786832a0ee780a1ae08d8e665ee43d732d8f7a2288ee2920a0ee780878608d97423b883fa972a4110a5c8a20a583d647686d69e8877204483e6050808a15b43d72288f4e321871e0a987aa32d82960f5958a1f593af39996dd1f5dd5683a43d73de8d1a101856d0a5cee23de8f4e1c782a61ea8cb632188a2920a4d24eb91da1b5a6ce2a8a7a21dc854689783e604489f6700a90601da6122d68a0a28787d60f5a5b624c845a267a27230b82967b353af3b888a23dea482398a0e61da958a2288ee23dea482)) (q (ReplayFast.packedGroup 6 0x35c956a133a0764a49296474a212982a0669c0669f9888af29a3d04a9ba65830a5a58282466233ed88b656565ff29a89722c965d73578929972ccaa22f65c33b7870e8e750af2709202884a2524b090ad934cc2e27b62633dba26219ea473328889d22dc8b69608fb6970958628e8e669349582943958e250a4be55ca66291c956d970c8b69608fb69349582a4ea50e563a4bea51957192fc94232d888a2b8a4be72464d3a3788b591ccebe17aa471875cebe17aa93d22dcfb622da4d29ce8ae2561957a1e98e6630a8956982a1d522dc8b63ed958d969c7a2a3148b73eda586934a73a561957a56087a6399893a22d65872bca24d960cfb655d64d3228a26d92fd2f247788bd919ca163f6632b1c0a68d825c79a8ca51d70f1a22d3edc2d23ed91d68256453474911e96151d72bca50a3db8a6a0a088a25a2a9420a8a3922ca969259f81a202189362b88cb622288be47391d647890fa81a8d9258196827f589aa95863ff1e888b9825cfb6998a4668ff8fb682588a289ba45259d64732b68cb63998f0230792c24748a8d914c2822958af25a0a3be90663ff3eda6628ffa452919c5f658b64532288fb689ba6625a09676295962e3afa93e5a4641b2b68c2a9c0a4be88489f24b0a389904e86e19f626f07a8af2682ca5a9859a0985cd03615f4fb70b48fb5448c9721f98a6a9a79121445cbd62f0886d3ede1722bca41295090223eda51a0a9823608ea26e4459681904e1722bc90223d5a54246c8e623eda51a5a0a98259d4fb74088f562bc8fb63eb63ff3d5933e4d1a0f25a24fb74d1933e3ed968985cc2d285c63eb3b7870e3fa62273b7870e889639f40da22585ce1725a4624f40da6e9875d1d64bba581874e6363f661a732d8f8d484cede3f650df48490dd85cc6068698ae22bc96525a089a239988aa4b089ee874a50aa50968a59f8cb6222a171874cc3659d61a7347a8c6a4c89361e88e629f39036594968a6ebcf5232d9bad83dcebe17a8f01824c296824a0f5865cbc231660f70a9a9265e360f32c2901e3eb8fb79378fb583bcfb2147a1d583ac4c6134998d824c2d28244eb307a8eb1839c56e2f4a905837ce663e550b33b68fe93edcf562c2901e3ed90b246c60db3aa8e8a72c4eb33aca2a1834cfde9068fe9824c2965a1607730a895637460733d5901e9d1606b250814aa7850e7250814a0ac90e6a785fab19c93ae09f8ac547bd1ee4804dc727ba4663715fa788787ab4b187ed0a5cee20a587aaa478af229c8b2a8fe81d6189a3aa95a825e49d807608380eea68884e159855e19982f62f8a21e2e18eb56faccb6a3a57c719a83415efcb622dc8c5d145cb561454efb2d88b7231647ab0a588a21ea81d618990261e18b0a09582a2a6e80762b0a7d69584b772d98b7631747ab5bd88a20a5862607597be1e1a3aa5f187aa1c78ee26fa93ba8328cb67e9a1ae8b7a9fea838ef97e9e0ee3988ef215ba2c28695beb228829607597be18987868ea80761ea8ee2139814200c80ee29ea3f6a7f9be97deca3a96957bf1ea82961c78ee25ef81d6189a3aaa7f903aa8393ba6fa99de1dc86ea66584ca17c88060c6a80a7c15cc324c8df62495c2f04288c15efc29618987aa0a5871e0a988a23b881d68ea807640e93ba32da9fea839bea1dc8fca1ba9c2e159856e9349f7a04b830e23097be0c08ee214c8b6e2e18c5e7305f7b01d88a2050804214c8b5e8b85c2f3b888a2075a3aa6fa8cb601da5329209c2e04b83de230a4f210282f61518be23ad8b86730827aa6f5cc32288056037899e30ba79aa62a19570bcee2228807607581420108efa2f8a2e16fac0765f18efa0fea2de8b8a77215957c701d97bf00d97bb081825e5dcca7a03b4efba41a77215749d308485d522acb1609c8f5222a48c302b81711f5c6ea88947ab0a581da9e98afea2f8a6619988a21ea88a2a5482951eae6caa55916e189a40a3bfa9a20bd89d10a5c8a23b8829623087aa2bc87d635e97725efa39e4148a0a28b8a6a2cc975a24da40e99d8f563988fae3f68caa3488c2e31a8dc64a5922627b8efa2a48ebe5ee97655efc29623087aa5dc87d635e8af22288ee25f1903e94697a297e8c6a5ee57731f58d7a2bc88a23b897728e790522828a6a5ef80f631aa40e99d8f563aa85523eb8fda3208d1600286ea9f4840249157bf35ea39e29a90523b880f631a8c2e5ef57731f58d7a2bc8ee240fa51a03d8c6a5dc5a77026a5d55efe0e208e9cc15eecc2a91c579b08d823a44547d72288ee21f597ba565a39e4148a6a5d6979a4149a755eec7d622897be8e7905229a975a03d9a765b897ba5a95a772bc8b323859c415efc7d65bf8af2418a50e2cc80f638897735dc96ad1f5caf22288ee21f595968e790522828a6a5d69bea5e6d7be69d97996facb323d58fae378cde23f65a7731aa4511f5caf23b887d669da39e4148a0a29a877e03da40e99d8f561ba85523eb8fda9f491524915a775bf906294380f622896ea97e96ae5eec7a60369ca5) (ReplayFast.packedGroup 5 0x5a796628e28682172a6553c3c5ea58f4c1f40d96e127ac942098a3fa02a963e17a80aa09889422bca56a94396e25baa97a598482b13396167f595e91f6c4fa7f584fd192c7a687540ab1928942098a3fa02a829617c962d192c9420988af295aa3fa02aa63a40d90220a58ada28e96925a2962e5948e6632d8ebe3d48c1d02ac5fe250826229c8af22caa63a408903689880aa075864a9e2a56a3998a3a26889362c596aea57938e4e5964e59c87a630a8ebe07f82724228f0a1f692be4b38182456a2520ac859220a81460c580d657ea9b6979464b25082622bc8a7298e902202a81d6399a9564e3939697995f902ae262098894298e90364088a722bc8b2a24da42642ba56a02a85ea58c8ada268a94227a40ab25082622bc8a722ca89369098a3a02a8cb63c340ab02a89420988af229c8b2a24da42642ba63a40896ad02ac9420988af295a8a722ca893690990ae898a63a40d90222b68a3a268822e2c5a94227aa95e3af81fe3c092be4b092d645691d2884911e466858e1649bea02a9672134888a192875d909c942098a26298e90364088ada5bf8af295a9646a57966a07fa17d3c3c4d230b8f0d42bcada1e98c2a42b6263098a3fa25061d728e8ada27060a33d5a0f13c3e46a3c352978988ac5481c3ee27d51d730b93b945ec18207f82721ad8ea60ac8886a8545233b786fa9844263250936a4818a7a09881d68eea95682842630a596865bd8ae209896de28e8e6617f85225908ebe1aa81fe92ca17e4af966645685920c6961a7f595ed148c942a849205098d6f62b889424818a7a4dc936a0a5968622889aa1998afe076a49a9b28bde398929659086aa07fa17e59982823db852286da562015820e03787ee0988eda45e853e475617f3af85fe1a09c924b892ee4bd915a489919a16489ee0d8875d4a5c2123b786128c1883609852074dc936a0a5968625088a23b896a24818b0a3d585fe30da29a5b787a69568e6283c8fb25bb899e31a895685e87c72f587c542bca4e42b52075bd96a229382965a192965b79206599a66287596414a5d29625060933d5901ea6a871a3f76077909875d819c7a684952fb2b89c914a5c8a2a5452933aa8e8a2e44fb797ea17d250c296824a6223ed8af2960929256090224a5958e250a54256192fa94695794bec8a21ff8c2a1e9899286692fa85f52973d5930a4c0a0f14a4e6223eda69e56390223d58af2a50a3929f38b3255e8a0a28b958624d8c2a1e98fda2b68d22))) (ReplayFast.packedGroup 3 0x42bc96a2ca47ab9b287aa07b4f0f2b58c1f291a6fd27ad0369b6494325590ad0a5c93e5974263355852102ac94202aa29a250826202a88a227a8296a548a7207688a21998af22ca9ca22f799fa096820e0958e621e8879624da50e9b2a56a8f3a21e52594de6eb94ed02ac29602a968227ac0aa250826229c8af22ca88a2075a56a27a86669509ca2a54a8be9b2a98e2138e62943a942a558206095a3ce09fa21ea59a96a4cca4be4d649eb250826298a8942098a3fa02a8f0e250826298e8af202aa3fa95a89ea307963e3af96ea)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(2,66421438),(3,219929),(4,31586864777),(6,5857004023020260356),(19,33213237395),(22,14317711826952),(39,52260007),(42,8812358572575),(61,52506761),(62,8670227179314823),(85,3500961729889246852),(88,4510276845343252),(90,1912738973357082219652),(95,27694546063),(96,211743),(101,16655125669525),(102,8460567285438636),(103,12252775786643),(116,6836921314907270),(123,7507624615810182),(134,48048275),(138,2236279510273802961521),(144,12528190827145),(149,24736245896),(152,32400832183),(154,7755016348718730),(162,27824827531),(164,6838640511356036),(165,7260775513365050),(170,285798432680011038290380831),(172,10066995192540174),(174,6732192562353286),(185,53313030677),(188,21043475934259),(194,34425368223),(196,34008302111),(201,10351222040579590),(204,3284789289625914500),(205,24473325190),(206,30917876903),(207,30915776134),(208,30917873286),(209,15829952974470),(232,20486200776202),(233,20492646374443),(234,20492643227146),(235,20492646372874),(236,10492234943714826),(238,586198478063903916253848708),(242,2125489689980095513754),(243,12805221734026),(244,2365369909050779934793),(245,30249678520),(246,16105367230090),(247,16105367754378),(261,6697147364047911),(297,7332601490144943),(322,21035958691346),(323,32125832847),(324,21043878585874),(325,17349582638796),(326,548755403131451269745732),(327,33618519735),(328,62486199),(331,8813030826407607),(332,16655125669522),(351,67204791),(353,10911423485731878),(354,9024343482921113),(357,1191836447364032779786),(366,33200629415),(369,13081444705446),(370,195449),(386,201515),(402,11971017158466121),(403,4638583747516942548),(406,3912343030603268),(407,4511354647482300075),(409,55937177),(410,15903245291158),(411,25550480554),(412,16448965138058),(417,17075376607974),(418,17626207210149),(432,28642218644),(433,17074704732902),(434,32397160631),(439,50687647),(447,25144671894),(450,48062111),(456,8777841879911574),(459,25549692993),(460,28641167508),(465,26749511816),(474,34019064001),(490,2272793673363767241354),(491,11406618723912196),(492,11406619797654020),(493,11406619798702596),(497,16315023724741),(498,14595962014340),(499,15695473642116),(500,15696547383940),(501,17625266881199),(502,32262682289),(504,7895894752280665),(506,8671741968487078),(507,16933632420999),(510,15833181032070),(512,15421656855129),(513,4185826489562066479),(514,33080071870),(521,558200063828146558086152),(522,7471952613638705),(526,8671395412546198),(541,15970888681608),(543,1996074744839839223940),(544,6838846670838916),(551,16108059989642),(554,3848456388750651717151),(557,2078722829643604597279),(558,22829382801988),(560,11978432910473),(562,17211733940890),(565,25543126155),(567,49102489),(572,11759150581194310),(573,11757088458443790),(574,11759150178277902),(575,11759150178274318),(576,8809174866932875),(592,2310108304884669001),(624,11970670340647492),(625,605581067504483689590809),(626,11970670340647444),(627,2310249382204698132),(628,8668436978551961),(629,16797136956100),(630,15147331848340),(631,127701),(632,16796599290004),(633,16797136160916),(634,63292109),(635,13238136269230136),(637,27425592964),(638,32123735695),(639,285751209015182341434780686),(656,6777679272678298168),(660,4548370673212692680),(674,16311525660298),(675,22831403409485),(676,7471614260455481),(677,310057506563106747073982512),(678,295536007888346133676176406),(697,32808217284),(707,12393708111573072),(712,11980319313541),(718,13273317413793872),(719,62216357),(720,66450145),(722,219935),(724,5858697831980762146),(733,33349030563),(746,199475),(750,4566420599288202402),(767,34422227643),(775,1182775522677467684920),(794,33349030600),(795,8742243837465118),(796,22280833894933),(801,4511354648426001551),(811,79369561411658638195984836332548),(812,3507191623459914697308),(817,12815647311435819),(818,8670227170405511),(822,4566173758384342178),(831,4404040660652468370),(838,17349582624940),(839,59091664),(849,4367980327575576226),(851,16592452820682),(852,27425574532),(866,14868151087764),(868,11971292709300756),(881,605581031477408826433592),(888,9024412204784337),(896,16039743163012),(912,207685),(918,25030561684073),(919,17212950832818),(923,25953137301),(924,16518358590095),(932,8777571171140770),(936,41756302),(937,7444350964144305695),(940,60141781),(958,17074703667395),(959,7508316108960388),(961,13237654558633497),(963,1182847685964612280376),(974,17625670340792),(978,32936921749),(979,30256759483),(996,605617924786535823077424),(999,34424321711),(1001,34426185964),(1005,2365009626313877659716),(1040,195425),(1041,17419512426689),(1045,33483506396),(1047,65389249),(1050,4992312894565125124),(1051,34425393895),(1052,10527838761962542),(1053,7154040715702963204),(1054,39217809924),(1055,191301),(1056,7298155903778819076),(1057,207637),(1058,310057506400483478959845398),(1059,208749),(1060,1155123526658519496760),(1061,193345),(1062,187205),(1063,199439),(1066,207631),(1067,15491466895053),(1068,33616940734),(1069,203541),(1070,204565),(1071,14868144796308),(1073,4088820295309897),(1074,174873),(1075,181017),(1076,65372859),(1077,8283473964521114),(1078,187179),(1079,5174431337616544794),(1081,1043666891110413513750),(1082,49114783),(1083,207649),(1085,201509),(1086,215893),(1090,261619953289292855430646852),(1091,548755403131451269744648),(1092,203559),(1093,8354461990884038),(1094,215849),(1095,213885),(1096,4187377981426866377),(1101,217903),(1104,67224280),(1106,34022746348),(1107,65389276),(1108,33348770537),(1109,127713),(1110,211767),(1112,215863),(1115,55915673),(1117,2183901962205174328),(1118,999698563033873587408498207),(1120,57750681),(1121,208751),(1126,222017),(1127,17624591612105),(1129,201541),(1130,4439754863674731657),(1132,34426189044),(1133,208709),(1134,7588219999861902358),(1135,57780890),(1136,17626208789197),(1137,33484276377),(1138,16311526184591),(1140,213837),(1141,4331345753984506432),(1142,57767572),(1143,219981),(1144,211791),(1145,32397160621),(1147,174927),(1150,16309915047562),(1151,6836921315431556),(1153,27425327748),(1155,7444104811786046486),(1156,34425396407),(1157,7444245549811274778),(1158,520199608483262426000398),(1159,8388132652801695),(1160,199535),(1161,215929),(1162,201581),(1163,20493049027627),(1168,220001),(1169,15966584522888),(1170,20492642438671),(1171,9024343485289144),(1172,17416277291184),(1173,1053431577325752310827),(1175,203625),(1177,25684435627),(1179,17074705257188),(1181,59061396),(1182,12806296000167),(1185,16311526971047),(1187,9024618631385830),(1188,8918513877615778),(1189,2309813579787561170586),(1190,217969),(1191,32400839881),(1193,191253),(1194,8812411137139866),(1195,64087730),(1196,67224272),(1197,1145809835097247196164),(1198,8777499085992098),(1201,6838365632402564),(1202,34418830032),(1206,4620463244386083017),(1207,8670227165942407),(1209,8670227174593159),(1210,15147331818117),(1214,6849983638754591291),(1259,16107652603051),(1260,16311526185131),(1262,4331345753986341440),(1288,4185544327390588463),(1289,8601641915870372),(1291,8458294292183661),(1301,6874171170127419),(1302,189281),(1304,3507191622838208725563),(1307,2328657486705893898286),(1308,53565575),(1309,1135576565281500757056654),(1323,8883537143519956),(1342,7262026318266961),(1344,4476030499710358112),(1350,17415610668219),(1483,11759150178277958),(1494,9024613790093509),(1495,16587347030192),(1500,14932697746564),(1501,5048292744135714824),(1504,9024618901922025),(1505,66421423),(1510,2183723905202811417),(1516,12393708110519885),(1517,55915125),(1518,3320042724922821764),(1519,33349030595),(1520,8741145934869076),(1521,7614279932783750),(1547,8458008254521933),(1584,34426186990),(1590,16591643570349),(1595,13287603134125),(1596,32936923333),(1597,8811239545853579),(1644,12116667168807),(1645,17618139963053),(1652,17209452237973),(1662,2106899606564699736713),(1666,7931630646825108),(1667,14871640497319),(1669,14664677542548),(1685,7262026296771153),(1686,7895344994361935),(1689,8458432946422353),(1691,49903274),(1693,28507736741),(1698,34425360023),(1699,8740320220344413),(1707,4618489751450712120),(1708,50675353),(1709,16042699105430),(1719,62223531),(1745,2272847611142675662896),(1781,33468265108),(1784,58027679),(1785,8389845798948974),(1788,17135885954196),(1789,34016165047),(1790,9023649162027695),(1792,16447756654218),(1793,17074695002217),(1796,8531211577296034),(1797,4474621125498032664),(1799,14182967221898),(1803,23395376777),(1807,34426189036),(1808,34426181852),(1811,34425111230),(1812,2365533030960457683120),(1817,17349986081484),(1828,6849983638758523451),(1830,25550483114),(1835,8777776389260450),(1836,8531072653024930),(1837,32140284616),(1838,17626208790753),(1839,17626205108379),(1840,9058972856847502),(1849,32123738283),(1868,64072393),(1877,30249680056),(1879,16799417866388),(1904,7893826725527609),(1920,15416546345009),(1921,17273598334602),(1922,4185825802367299119),(1924,600762718349156223351868512),(1927,31326309001),(1928,67238636),(1930,20438651524),(1932,31455796395),(1934,13237654554448439),(1941,2180468999317534040100),(1943,41757838),(1946,12393711870980176),(1947,12393711870976073),(1948,12393708111568457),(1950,9024343484254936),(1951,16038668087956),(1962,31328406153),(1963,2217904611242115961030),(1964,4620569417459550412),(1965,32123213455),(1971,30249676983),(1974,30115967007),(1981,29041701526),(1982,14177456166025),(1983,1211226879289382419394722),(1989,16448965138063),(1992,12815991179626557),(1994,32123735686),(2011,59091649),(2013,2310249455769659924),(2014,1182775522676794748948),(2021,8530729332989095),(2022,23395376774),(2025,1163670360762248829146244),(2026,2310156698747048385707),(2036,31318429318),(2037,49110701),(2042,4619016622739333179),(2050,4402422449830132796),(2053,17074703671945),(2064,31318429321),(2073,4402417356131045948),(2074,11759356201950751),(2076,34020374701),(2077,6867993906843250736),(2084,4566314765645343902),(2085,7085755747341444),(2088,34020361378),(2091,4402422453604756033),(2098,17349582624945),(2099,32397160112),(2100,2328802095574158507183),(2102,8918514539257506),(2103,3507191623460580272700),(2105,4548370463685953684),(2106,8459665843192369),(2107,1197068966796020198234786),(2108,17419645322402),(2109,6777925769841639991),(2110,3175749476343380016),(2138,24473325193),(2140,32405550775),(2143,310076423752631898239430166),(2145,2365586926258362830933),(2149,8742248823246024),(2153,3507191623459914692685),(2156,150293),(2157,33612211339),(2158,13353360888966),(2159,49888918),(2160,17063668138561),(2161,17072545414264),(2162,8319469927309884),(2163,13238136269205017),(2164,2365695513078496330914),(2166,8742592823282888),(2167,34016163511),(2168,3377775690813640562191),(2169,12815647716460587),(2170,17622441763021),(2171,34418825929),(2172,34422226107),(2173,16383207117454),(2174,13354568060036),(2175,27836912270),(2176,2033040360812197000342),(2177,16383070527115),(2178,2328621102750626781750),(2179,8670227179323015),(2180,213845),(2181,1182684710162629171785),(2182,13837351070856),(2183,13353362459780),(2184,8423523453056143),(2185,34423008943),(2186,8847113526539938),(2187,2125489689979423114394),(2188,3429327449848099978),(2189,8460704180427947),(2190,8671395410446998),(2191,22860613667),(2192,15489719176334),(2193,16935246204054),(2194,17689007448750),(2195,32405567695),(2197,193353),(2198,8811239533256331),(2199,8883537141147827),(2201,4548370658686720617),(2202,30915776137),(2203,30254930120),(2204,16520376848465),(2205,34422226103),(2206,10527838493526092),(2207,17625266871967),(2208,27295045803),(2209,13238136269234713),(2210,203557),(2211,187173),(2212,51730597),(2213,16318114931866),(2214,66431641),(2215,203589),(2216,32805857940),(2217,32805065364),(2218,23801450149),(2219,2328621563323487983770),(2220,17626208790764),(2221,199467),(2222,8882986311865004),(2223,61167781),(2224,61170341),(2225,34426182846),(2226,8600684414212244),(2227,39219120644),(2228,27432946341),(2229,9020487663443629),(2230,15696548432516),(2231,64316069),(2232,30646815364),(2233,66450113),(2234,52093286970),(2235,30915776143),(2236,204595),(2237,12885191691885607),(2238,6022413736008782918),(2239,33080047263),(2240,4293623424367744527),(2241,16933632445590),(2242,17279518606498),(2243,6147068119103343638),(2244,50675350),(2245,17625253494422),(2246,33471410838),(2247,32401104579),(2248,5840788570236004868),(2249,66422431),(2250,34423010991),(2251,31319215759),(2252,40026002959),(2253,16589365548230),(2254,17074301002407),(2255,34426185915),(2256,605618015212231013468216),(2257,8777913827689634),(2258,2365587066995849880141),(2259,25146769046),(2260,25953123990),(2261,33202468511),(2262,17624591610061),(2263,9024343210295991),(2264,67236577),(2265,26882675334),(2266,7507628380734623),(2267,2309813578957278743684),(2268,16797136956057),(2269,16524007018663),(2270,17212541867162),(2271,12393710260369481),(2272,26895782532),(2273,4406374609231892),(2274,6777925770116633144),(2275,34426176216),(2276,66437848),(2277,49102486),(2278,2180899547528681525820),(2279,16937396829359),(2280,34410428080),(2281,34410422425),(2282,50672264),(2283,24742807188),(2284,34021687998),(2285,66401428),(2286,66401433),(2287,57750549),(2288,64072345),(2289,34425373343),(2290,17005177570466),(2291,32941109914),(2292,4620497805578428066),(2293,59093185),(2294,6128983214411520585),(2295,48053914),(2296,93855),(2297,33613513399),(2298,33616916143),(2299,34418833489),(2300,16452052139151),(2301,56716953),(2302,59076249),(2303,22841335521357),(2304,8809174867991194),(2305,14661984791700),(2306,55930521),(2307,66421431),(2308,8812404683660442),(2309,16792158029972),(2310,310057459995075708759339028),(2311,8811239547181722),(2312,13081841052814),(2314,16593392079502),(2315,5588619561984089622),(2316,3428939582058291247),(2317,3428939595769740336),(2318,66450110),(2319,17419644029660),(2320,17625803750575),(2321,34020377289),(2322,32257376817),(2323,34418833561),(2324,3848456388410145284173),(2325,59093200),(2326,17625670332600),(2327,66450073),(2328,8670227180917398),(2329,34425396435),(2331,3826243522003241536),(2332,14183645927050),(2333,12814822948522060),(2334,17625120071845),(2335,34426176153),(2336,4548371017213782220),(2337,13238136266076215),(2338,17625667169945),(2339,34020377304),(2340,26888647177),(2341,215881),(2343,8918925657080994),(2344,24473325199),(2345,6795936312805322800),(2346,7498501710496714840),(2347,16248049867459),(2348,13238136269221943),(2349,59087561),(2350,34423030473),(2352,16383207119558),(2353,9018623883505199),(2354,16524007542949),(2355,850138314648433494024),(2356,13238136269234744),(2357,33200091796),(2358,17075643205832),(2359,8918652257928354),(2360,27426903684),(2361,4620604255542019234),(2362,34016161439),(2363,5588619561984085017),(2364,8883537142993620),(2365,3320499284890902024),(2366,39916166),(2367,4620463864881197257),(2368,65877140),(2369,4620463514559541410),(2370,32405567689),(2371,63292105),(2372,34425127644),(2373,65389185),(2374,34418833609),(2375,67224265),(2376,1995748863672387177604),(2377,25543128217),(2378,49888921),(2379,66437840),(2380,17350658479828),(2381,16863704746628),(2382,6836922120737924),(2383,8883537143515285),(2385,1182342260393806694420),(2386,4620356520486739643),(2387,14595962014345),(2388,11757088458445326),(2389,16589230019214),(2390,2310108301124473400),(2391,8883537140631764),(2392,8811239546378372),(2393,8882986311862445),(2394,57767577),(2395,2365749343653547046572),(2396,34424323259),(2397,34424321695),(2398,13764333998724),(2399,33616916127),(2401,63292111),(2402,48053902),(2403,33201667738),(2404,27425578628),(2405,27824827527),(2406,17349582640356),(2407,30655221957),(2408,56732355),(2409,59091525),(2410,17005708940430),(2411,65352328),(2412,8460705125734572),(2413,2217796525469534095496),(2414,17213078738074),(2415,3500503713500958852),(2416,32405548719),(2417,181071),(2418,11697510418520650),(2419,55391380),(2420,41759374),(2421,8493755160682126),(2422,34425402094),(2423,66450158),(2424,17143547118745),(2425,7753916700240006),(2426,7226149638835332),(2427,13238136261874231),(2428,7258927621805190),(2429,11759150178277961),(2430,28507738309),(2431,17622442811081),(2432,33191962760),(2433,3811453721503374023194),(2435,16383207118025),(2436,33080048827),(2437,29584632453),(2438,13764470313604),(2439,26881102468),(2441,610453088393485007579326610),(2442,66437785),(2443,2273100447006618365062),(2444,7367785986208918),(2445,8531072656442530),(2446,67224217),(2447,43646994948),(2448,8883527315939937),(2449,4547521560833221216),(2450,4618172054714206729),(2451,2365622891567865228962),(2452,17208108749978),(2453,6849983638351935547),(2454,4331880818486633127),(2455,50689714),(2456,95927),(2457,2365496718966445665954),(2458,14256552863107588),(2459,17143955555000),(2460,4367909821669803170),(2461,66447553),(2462,4620357760126649506),(2463,16999253881998),(2464,8847732681835682),(2465,17625257968303),(2466,8777846040658616),(2467,17418433181903),(2468,8883537143507109),(2469,17209452234394),(2470,66421435),(2472,43856009),(2473,8495816745784462),(2474,8493686172769934),(2475,31452649643),(2476,520199608483264574796822),(2477,34426180325),(2478,17626208522424),(2479,13764332950150),(2480,3470298135244037990968),(2481,17418428717763),(2482,55939717),(2483,49903282),(2484,128660),(2485,65910932),(2486,34423030477),(2487,1182847685960851025940),(2488,2310249386641485844),(2490,17624591612111),(2491,2092772303757417033),(2492,2365748637694059689098),(2493,17072526474777),(2494,17072536498296),(2499,17418436285572),(2501,8812202961770643),(2502,7426197619424145464),(2503,14250479009434),(2504,15413580938776),(2505,9023792384925871),(2506,17625805062815),(2507,34417771167),(2508,34416722591),(2509,59081375),(2510,14595412521561),(2511,34422232766),(2512,13081846046381),(2514,8460703375923343),(2515,34410428063),(2516,17626208770733),(2517,57753236),(2518,66403988),(2519,25953123987),(2520,8706509854312584),(2521,49888915),(2522,15969947823752),(2523,25550470798),(2524,15761772471954),(2525,53821076),(2526,9023791841514160),(2527,4619794118136651426),(2528,27694538374),(2529,6849983638758520891),(2531,4620076009994681506),(2532,34410422431),(2533,32397156511),(2534,2198916836179791387780),(2535,3898511326529268870),(2536,29712021162),(2537,55932564),(2538,32805857988),(2539,16524806555310),(2540,620110290868098563024445583),(2541,1922197484753781599876),(2542,3735817413582200452),(2543,12393710260367437),(2544,12393708110520397),(2545,9023585142799522),(2546,8458288501137944),(2547,67224277),(2548,32125836455),(2550,32397163696),(2551,605581067188650991722552),(2552,12803068969530),(2553,15418168782906),(2554,4619857605115023932),(2555,17622441762509),(2556,49018590735),(2557,32125834919),(2559,572496795980315240734776),(2560,20493045880330),(2561,30917873289),(2562,31320526473),(2563,1958964517782580133918),(2564,16589230019247),(2565,8385998717784711),(2566,31320526470),(2568,16039725567108),(2569,32125832838),(2570,32125832841),(2571,16039740007084),(2572,8460566881474732),(2573,30646815369),(2574,31317904009),(2575,31320530087),(2576,16037322251431),(2577,15416288117279),(2578,7893140329497113),(2579,25010198699),(2580,3356741605425482884),(2581,22454276740),(2582,2180920910433514787465),(2583,3826102772840827401),(2584,605607921918219961953244322),(2585,1182864974000693092902050),(2586,33603536538),(2587,62217387),(2589,23125344799),(2590,25952346241),(2591,14179611196943),(2592,30254925972),(2593,16861822276773),(2594,24206461151824),(2595,33619829486),(2596,66422459),(2597,14871644696217),(2599,17624583205037),(2600,8668436978551967),(2601,17626205108411),(2602,33471426201),(2603,34410426527),(2604,4259643996797229732),(2605,15969947562632),(2606,16524535235103),(2607,29583836825),(2608,33481130649),(2609,59091652),(2610,59091651),(2611,16522924622367),(2612,4403832235946469484),(2613,65367705),(2616,1154401304171804550554185),(2617,25953919129),(2619,17412250753182),(2620,17143546867888),(2621,17419644025025),(2622,34426188524),(2623,8883530419470945),(2624,25140472974),(2625,4548369845210663060),(2626,4512023838823888015),(2627,4620393150379818146),(2628,16587347816624),(2629,1182631054821037216304),(2630,64087739),(2631,34016166553),(2632,25953123993),(2633,15414409069080),(2634,6838846670842500),(2635,11968745252885012),(2637,30256767175),(2638,59091573),(2641,109243),(2642,8914999500674182),(2643,17626207706783),(2644,28641955993),(2645,14870424922247),(2646,2327141174671534258206),(2647,12806267371039),(2648,1681505132091699915806),(2651,5769118896702912568),(2652,605617869652624759879224),(2653,6556962062936210),(2655,17208512713882),(2658,15420841304653),(2660,15421639000607),(2661,15421658409025),(2662,17338547094081),(2663,17347414390849),(2664,6556824218963076),(2667,4548371083773965999),(2668,52502153),(2670,28368253588),(2671,12252776573075),(2672,33347719880),(2673,28360124552),(2674,14664681468548),(2675,17212933234343),(2678,34016161455),(2679,23395376773),(2681,13414058129674296),(2682,16513104921119),(2683,16522780684400),(2685,4620604874013629081),(2687,50689689),(2689,4331844943832257678),(2690,26887393924),(2691,25952072340),(2694,34424324795),(2695,12527371316255),(2696,14041900461188),(2697,12528191062582),(2699,14588955633695),(2702,32404505275),(2703,16383071558791),(2706,16587346243248),(2709,14821433013219383),(2711,104084)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35573,get4 s35573 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35573 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x361a475001c0067789dee01b9d6675c9d7e1659d7977bdec67b09e3e1659eb9778c00601a80727789d9677a9dee165cd8616551c3470a282772e2f601a807277262f775b806e7a362838a0907a7a89d6e1ee9e8d8a0d0f2440922239087ae8489fb27d2a1163618c7e8bd51c37759e9a847a156224c06a1eec9be1ed404f01d8c06a0ea82e13f8e1e39587023f3889201380ee31980362f18cfd013ce56313804e14c856a470a942a9ea6c61ee8eb5470ea761ee91c23ad48932858ca62a888929584e573928e5615a5c0316ba80927dde2a02ba52a05d459f3c6807604483e670089f62c1826a117859e0f6a282a708866a16459f2c18282167867709282a1167cf1a03d886621688e22ae867616786361db8fe1aadc25221a80f506ed0fe42e81b9aaccf322178c69aabc1028cc815242a912daaac222a80aaa72b082cdaa8cbca319609729ea09601580de21c6a9f418a6e947be92e47b88f57bdca222819ef5aa6c6ee0026a9702ba7819e9c2768ee661b097a61a09552a78f086662f781da2bf8a6609599fa3474e77076a7a506dc18e26f8e4606d92a639d47b706d91ae1ed6a933d5a90a3f66a8f59e95b20b696b9aa2d5660b49599aa1c18e06b6a8357682de57b6927a499575a9fdc8e205a129a9ec04a00b8141a9dc04600a8141a9cca7629b899da9bc89624c6a6b58784d258159df00d804205e59d767599dd437ea5222290dd9f7ca469f76a6704783dd675cff63fc99d5a98c4ca7c36a5b04783cda94c27207f86b60ac6a4f02b80ea00881794a5cf6e4a5667fa42a67da91c28e3dba2fe7ad86798dcca668dc6a4309d91bf2bf91bd0a1c10a03980562308286a6f6a3709da6953c0ca561808f0183cc00a1ba8f5683c84f28e96a332b0827a8db6a2b29b8b35a85c92224a87f605c5e8329f8f3d791de467a083627856a1309d82c598bc66a98b68a73d58aee4088fa941acb0aa2941b341a81b1981cb122b4a605a83cebe17ca42da80cede3fa69fb15f8ede0f78c9e3f669f308282c9a78cf6e3f669d720587ad0e8c1020e846571958671a74c63216266939a48565a6dc1d6a8369ab068a4bd88cc28204c813e88c69a765e8ffe65c69a33148c468c2698f00e804605c69570a0a9a1518d0025185e3b2939e39888cabe88852db29d92d9249c6ea249452f3b5852d1f8ca461f8692f28da92d4ebca7aa554ca332893ad0eec2fa0ee5e135ef9e1195bcb0a95b67ff291a7fd941d02a941510f28d910d993cede99364cf24ea4cd518cae251847d73b190321f565ab96a8fe5a61d68e40596f9a60cd5aa23691730ca915a5ed02a15f696b6948ffe69264435be8ffe5c0492740ea4411ddc03e012879a05c89250f2c62a1dd432f1bc832e0f260ef3d5a3ea8368d6e83b4a8f2568a8d90fc08e90f6943313a941a59c08a481695f1ae99a5a50cc422e4669726ba695a4fcad63e666a7355a6a59a4e6921574e0fa4f9675378ce0e378693f25796898ebc3028eb69375a4a29a5a06933223892946bd0ba46b690f26d89b214c66a7223a6a59aac88e9aa575f139975d496c14a5b6416b03d8c6a491415f05781690cbc32e12e51a74699259086c1ca0864967223896698363371c0a3d188acb9288aa3797dccede1b88fe525bc88e25ba3357b2c88e4a75d5f3ab81ea7578fa572adcaa7b283527dc636f286820e8db65c731aa0e1925e5c62c352af4ab9c11208d1ea9258821921cc2e92168eb08181c6096579b3d5901e47049c75e689c5a1ae90e3f7643f8b6a43e2f5a2d9982c282a1a4fa341ba1968768fa11aac6aa98242ab1e982a986cc1ae86c9079815e6023fa604f8158fc2813579302a9791a37c4d230b9bada36cc2e1348dd1895c3020bf866d207c81e895a389a26caa63f768732f28c5d208c7de24e8821a07c0c20d067d73f6a91a704642f07f86be90b678b2f58bd2275671325287de052a7119d1ca5617d8ebe42267233f78fda35687199c4c6ba34992199c0ce8e14766c3387906597dcaa24a7641b255a419960c0ae015617f28ea6c1250ce6625048b722da70229ca7120b6a58202aa95e9c8a4b697d813e9d195d207fa78a9fea17e30ba7d59fec68257567d717a875e6eb9192399922697b969d85fd6e259a8ade399a17d9e2c13e29ca5f6912674729c8af22ca88ce19967234d5963659693521ef96b628e8ade399a0f61729c911efc666a5487be3bf65ef293a5ed9c4c8b68fea7030b680aa9c148b79c082d21c788b69c2d57e04f95659c1d6ba04f95ed9c0c2d29c866ff5ba96ae1e996c59b9d62613396fd9a7ce6672466232c1a569834cede1c3a0d1982c6ae65265f72ba89822ca4d8b1848d89960caf295a65432ef907992fcaf2476649b86d889d91ac0c205c64278938d56898c97a2a88aa62488a1e3f6625324ea5f5875dcb28fa5ca355a84ce5634d932b78d911eec7ba1995beb2938c2a1f789a24225baf92989ed1b0c6c204c87a9697cade72452d730b8c3669752cf2ba896aa4da4c1) (ReplayFast.packedGroup 6 0x56e9d5b1bb82769cb82a2707c1e2a4a51ff47f83065a0903a189877a1ba92bb0e6961547fd3664d892ba47f9c1d4aec3065a093664d892ba18a9c1f5b98ff682896e94aed3664d8a0a25ba8ff670792ba5b95c1f56183065a08a0a756a68a5b98ff65baaa9a7075d5b5618b1a0c196824d993622a0a5061bb9c1d73ad0429f05c1f0b595b96f8d0323f9a66e3f78f4635b8bc68c257bb1b684e21e0439b0c196820e69ab256e439b47f96e60c196828ea807607586260e696ea4d9936257a813e04b96b62b89be25ee80556f8c0aa29183065a0862675d969e2548b0e48c915aa83a9b658f439b0e6830618996810e6c3065a090260c19682a4796de73a96b62c291fe5b993664d887863d5a40e99da8f658f8e623af9bb25b8839a45d5bb39378de6630518b6ec9a0e7da439b17c85ee5b991fe56143070e696de0c19d5aa6545870c28ac28f7430716195ba5ba839a5b782768f7830659888de7584587a64839b1618fee0e69d6656e45870e695ba2c685865ba8b425b99cea02a96b5412caf2415482b5ba85870e695ba45585a65b9439b0e6882a5a7439b45585862bca3e292d8a6a0e6a3925ba439b5b996e240382760e696628e587063db8a1a289aa12a428fe920adcea45596e68f8963e16196e240385ea3afa38a4b0911e2938c2a09d8af25ad895620a96ea8e49022462482b403946232d966220a8a95161c586943969e2bc903627aa24e4508b325ad96ca28389361f7888a8be458745596e641296ea3fea50e5a78a4e8f8963e3af85ea47a92263c2903627a91422828a0e95da1be59886961a08585412c2762bc9cea923904a462ca022828a0eaa49e5d235ca720888ede1c4a3de6f8a9f22358ab62ca8a2a2439c1d446c0ce0cf4a433a48f66a23458740da4ba98e8af22cba24e97ea112283aa7e1c5aa4e797439b58f839a5b985ea1a6868273aa9725ad439b45583070c196de2b5900658f869a1a0a9960b79586082a52a075825e7618a0628b8a7a5b9969e17a8ebe1c59616131875e464919648992422908b0e79c96e225496ca25b96b50c1d6de3d48682177963e0b7958618b96e63af9092398a996401869a94a83061d784c61c596150c1c20a075a52a1a6918a464915a489911a97b969e1c58a7a585825a131831a03585860e685020c1856947fd3664d895ea761813604b91fd764d02e98e5d8f29ca455762c20a761c1d66fcc62e6fc46f71bda52975fc22286f5d733d8828275c5d7b09d88c975dc20e037a21975cc8ca41a5d6b1b7963d759e63a0b49585758c2de5615d5b09d82de8ee958573ac13e57a5cd73a78bc23ce5cd324fa7c2981923168ecec63f959a31218c0e8bb597b26b89b22ab8ab2a184e7b2ed8e79584d586036969d49cc8ae20487ad41fe2b648b4e7b26fa32241f8e79258cd8623a8961470ce2220e8c69441ca0e16a90b943fd00664c50f321a91a942ec09e0d080ca28a4f0f38286c5395e28e41e400711d847a0014cc7a3f8b97536954e3fe954522dc85aaa8489322488b66648ffa65b48b74018ff665d4893668999640499791eec8ea58447b71d884f91eccff63c3474f404a7dd169cffa22d459f00c802203b40077008f1a30180061b18e0a12c87026b741b300c8022039404f2ec907a43ca2b631e9249001c5a63c686ea18d824a1698f1a06c86ea216863600181b22199c0212c81120bf80763318b62825818a01381b301d85a63c68c063198b5e2f38bc61c0856a03b803614c404f08b9c020018f1a3018a0a1ff88663318b962f38bc631389e23f186ea4a38b3601381b216787b2772806e75c874e75f47b31ec9d7675b91c21ee47b306b90c242391b61ec89be7ba9ee27a89f227bb459f7989d6a79587b506cc07241e90fe44190ba42381ae06c834a76e9da276c9f2276d41b37649d827629f22763404f2828fc62cd86ea2f3859e013889201a81b1331cf1a3018c5e3f18e35167ca0a2e58bce3f186ea2cd804e16788937949ec67ae874f1d38b1e5a1459f41e90fe42e81ae06cddaa0d29d85013e0227a3834a7d2400710385a67008f1a3018a162828762167863608b824a01383fa137a23e3958c6a31787fe219885a2e58bc61c08fc615a8fa627885320628892331800677281b28489e8e74e865a7ec41b31e388ae7eda13a74f9f4e77389be04080a606c4007001927241e90f243f91068ad90ba42381ae68e88ae77d9f2277c5a3b7349d968cc9de949cd272470c8ae7b49ed675c8f8a26f875268e4cc708b91c23319e99470dd5a41e90f243fa2b642e81ae7669dfe8cc9cd5331debe7b89d767b98f8226f8752a4d48934708cc62249ebe7b89d761edc9be01b87b5224c89273a9d5b01a80727795ceb41e90f2440a2b639087ae756a33286348937669fde2249fed331c00673a907a43c9102441a2b6390908e1eb8cc67f99f227f84cc731e83aa33181023e18f8a7585ceb00187ba49cde3e73a810277b47bb1eb8e4249c87ba7c885967b547bb7ba87ba75e4597)) (q (ReplayFast.packedGroup 6 0x26f8fc661782ae811594f40d994e31b9b4a8168a2a26f8fc660998461a6a045653c2ae20a89be6d18fc680f594b9268ac55badd8e07596ea01d980b02b8af203b89720a8811a09d81755e0dd8e02b81d62bc81369d5812e03b897205d56eb7639d9298e903680581d676b9af68fe8af295a903e29c810e01d96ea9d582a27689782037a95676787fa7698c170ab863e1ca98351fedd8e07596e21998af20a8827a2b0812e9d5a3fa95aa63a40f8a728e49d921c68fca1fe8c1687e83ee0918b62a4157836bda61a03b8c6e09180ba0ab8a2a3f19da55dde48298956eb2bc807607596ea050827e0a856eb7638a7298e9d922bc9036043807680581d676b9af625fa61a03b824602ea75628a8c6e3f182ae76956e77e29ffa80f85827c456e3233884e5ade9521f24e8f0d0824619a47fb1c68fca12ca8160cc41b70ab9f85043ce8e01d8e8e07596b68fe810e6ba9d8e98e8a7206d8c1635b8d723f087fa28a4c1729ca63a7638c163f18a2a20fa381305cfea12e8c16a0141b704381d65ad87c2732a3fa2bca56a98e903e29ca392764822e082820612a8b622e1879614c8eb67449d067488bb626f806e06d95324fd85a65344e8f04381d65ad87c2732a63a40d8a728e49d926f2825a3a396de74584aa2d88b861e5a8b63ad9d1274889bea1744ab98e84aa5b28fca5a056df5ef8b765b24e8f07582566f2810e5ad87c298e903629ca3927648e8e748a4f21549d160e19cdd3a3ca728e4813698e9036075813a3469d1a732810e5ad87c20239d0a7448f8a26f992d1f0c1d629ca63a199a5a23a38fca5a096de09696ca1f087bd5b7caf229c8eb219996e27634e8f2bca3723a38a729688eb219981d676396de5b8c8ce67e56df29ca6020968fea12a802a72c44ab081820e5b2a1fa0be84a91fec83e02e87f95b2caf258f56b72b092755a0c2fa0bf84b1043caf295aa3fa98e903e29c8af25a09d0ea7c9d0a1ca969e0759d0e6ba82a20439a0e73b842e1129cfe19c9d1d5a7d95660286b66534583194842e16099495a0d6627978719598c212082871958fc2068db4c870ad8c851c8cc623178ece1c85617585a1ca84b8d7e84c561784da146369a15157ae0c27a9834e7d8558737c8a41508ca66076866645b8afe095825e020aa313bccef23bd8eee8524ef38598ef285353670df836678653633008c8208a51c37d3834e7a4518b98f87ad459cf565e04903015829224051371b88ede28a8ab23f7510f1e9910d350cd4298350afa748bc64714eab247817d341caae9184a93092807a78a44571098d31114c20aa4043073d58b0a09da3924088a022828a0e3f6a90a797400f00383065a086d600383065a082c22a496e61de877e18384c258f8d06585831a3aa95baa8386be4599136a868bfe0028a0a34896ea1158452052839e5b2a7a24628a925b98ff23fd96e289396dd3aac2c200383069d39681341c3065a082c2759877d338caea42b42c300383065a0a9fe0b08ce25b742c300383065a095864d993620b595ba1b4828e0b04ce30c1903e5a042c3a84a75e8d582c2042821e0158136a914a930c19682434800d0e6d06292e41971368771003c39a5b78af20e696de0c1968240f95ea00396161ba99b5003c3065a0839a5b7903e003a73656e96621aea44e2cb914e9468b321df8a022828a0e5b9969e58480f64708c36725400f0e696de0c196829cd95ba40fa44e56186e258f81962b0914e94696e62a49612a83916a003a3be5dd41970c196821b8839a5b7903e91381962cb963e1038eaa5ba83065a0839a5b7903e2828a6a3f6a7d258480f60c69c1a7088f8670343d31048591065c3065a0839a5b7a73656e96621ae903e913958607d8eaa5ba827257a93664d8819633e8ce2341a3ca3f6a3ee34896e20c1968240fa1ee5a7a73656e94225b2a7ee25a8d6a29b96e68658ff20f454231f7a6b1065c39a5b783065a0a73656e96621ae903e913958607d827257a93664d896b6065a50a8938cee335969e5b2a3ca1f7893a0528fda3489219065c3065a0839a5b7903e3aa96e271985160659eb22828b2d065c3065a086e258f840e3aa839a5b7903e57a830e2f0819618a87620ce94225b941972f49cd615881968394eab598839a5b783065a0a73656e827240f95ea4d993622bba91e0028f56a29a07256186961baa8f63a28eaa5b881f65858d0a33796b68f290e6630a6365b252bb2bb8f56a2998c24aea8f63aaa5b14aecf56378a8f547fd0629b6439b57a92ba56e83065a0839a75890325b98a4600296ea2b58fee47f96e24d9936275a8b0e9ef893625396b68c481365b2888e9ed5d6b0c196824ae95ba0e69d6240c96e62918fee47f96e248e92269219d694aec39a7588fee0b595864ae83065a082d656186260e68772759c4da57a439b0c196821bb95ba1ba961647f96e2759839aa8b5d670c196823ff900a5baa2e65b95d630c196824d9936275695baa8b86261de51ff0c196824d9936240e91fe56182d6) (ReplayFast.packedGroup 6 0x4bca95261e91de62787a622e44f7764a63a40d903e04384161ca8a7276390868fe8af28e4820e28881d695a938259b97024e296fa5b0964a2dea5e65188ae2264a95213d92e235c917a268800d1fec03a01181791cac72a105810e98e903e40d8a728e49d8e30587fa16990865b147fb8fe8af295a84c298e8fee1fe9086624a9524308e6662050c360f9892622982261b869a1a085ea30a9bad1fecaf292d93ea4fb8b791cac416043a63a40f90363fb8a728e48af27638b1a22880aa1ca866696881da8f092a63988bde17799fa096820a95aa9521ef87fa50094124f6869a1a0a8dd1cac72a2a5c1d6043a63a40f9036763a24a13f8d7249d8abe2b08a9698087463fa847624c4a9707592762af813676389725e0aa3e03b472b98e8fee2c680aa228810e40f903629ca3922bc9d8e264872a07593ae89284fe12a9416504a5e51cae63a7639d922bc8a728e4903640f810e1058fee2c680aa2a5872a3af85ea24d87c298e9d8e2bc903640f810e3fb8b1a02a88a226481d64eba24a13f84aa4fd93f2979472b228899230587292a5e63a40f810e7638a96305c4aa8924a9798e903640f810e2289d8e2648fee2c680aa1fecaf28fe93d24f58b791f0cada32da17e399a4524b0472b1ca94022de44170439d8e24da63a40f90363fb8a728e48af22c6a56a8fe81d630590c204d813e49da75604b87c209ea24a46d8a965339a3267999be6168b7a0158efe3af85f226487fa105a38a35c87f62688ade45e92bd2a5d1b61f08c2e13080aa4f8986a6078b7a32d8ebe17c87fa2938a9546dd3de02a94c9430c10e98e903e40d84fd305e3fa2bc810e98e903e40d8a728e49d92305908704f84fd305d4e653a8b7a31a84fe68b9a1ea549a361e99a4a6948cb653a94e6075a56a979a5fa00d977630ca1812dec1d64eba5e613f47fb68680aa61547c368a80aa619478b59385a6568472b55694061699551043c1d6043a63a40f903629ca3927649d8e1ca93ae083825aa6c80ba797878a576813e49d89922ad8abe24c8fc266d472b29ca63a40d903e043a39276481d62bc872a9d5878b134872f5be95c216996fd1cac1d698e8fee2c695da04d813e49d9b4a1aad67a02a968d12ee44a57644ab1c5a529105da2202a985d09fd5aa02a9679048c12205e410f10581d629c825a082a63a3fb9d922c6810e3ef827e0bd808a5b28b628b8813e4e2931602a935509fc416075a9c62bca63a0438fbe86da3fa40fa56a29c825a082871a3f2820e1d1a8ea40da3927649d8e09f848e0a887c22af893212a84ba264813a04fa85112eca72096820e9daa8b6023a1f912ac2fe5efa4f2979856a0f68b7a14c427f10581d6a718af298e810e3efa1b68fe903e95a8a72096820a1c68fca083a8ea40d9d9276384ba09f8c6aa06897212a44bb04e896a0cc84ab05d84b109fdd8e8fe841629ca8ea075825a083a63a043903e2bca56a082871aa718fbe86d90368e49d9209f899205da76aa2d808e12a427f2bc897268292460d08b6e14c92460d08b562db8eb615a41b765581b6606869e60041b71a686a6601410f1058a720758746980a8ea8fe8af295aa63a40da3927649d8e0a88ac23fa810e985808e022813a06d887a2648d7235a833a49141b793c8c0215aa772317410f10581d69808af20a88ac23fa827e29c825a082820ea71a8ea8fea56a98e903e40da3927649d8ea5596de12e8e628f0856a0bda5be2d88b721e5a8b68b890ba04f97760fb89922448d7204396e63058bb631b81b61aaa46e53146ab1e2872e391872a51586a91cae01e7c3a04a1918bf610c925512ec1d609584ba1fe872a70ea052811855242147fb80aa03670d85520e19e491cbdff21ca9ff512ee3fa29c81d6096820e2bc82a2a55827e095a8ea95a872e15484ba1fe9e427ff838670c47fb1fe9c3a81190870e19e4d1fecaf20a89b4a1ad865218f947e87e9f8112ed49612e472f075856a80da05280082f618f84bb526a5bd105d6ea0688af20a8827e09e96ea0689d8e65380e2602810e8fe8af295a884e1cca4b6037883e1ff9d9298e9036805903e3fb8a728e4822e2c682a22ad8276a5581421fe977630584ba10582ae807a03e7fda04a2e8806eaa190c242191b645f87ae1a480aa32d96f9105c2ae1cb800e091a0ae5f185521059f0d12ec2762ada962a569b4a3fb872e09197c66138a2a7c3a01e3f0a04e113868212e9805613c72a1a6a02e6138cb660f5b4b09d93e24f7a21d305e02a7ff8c168115b4730c96a96bdda361e99a1d66dc20e4b7594f5ba81a27639d9298e90368058a728e48af201da9b203ba61a043803a00f820e02e80b6797a56a8fe96e2199994e66da5328f3855214f8ab62af8a2a3f18fc28f284ba24c8bd278c840aa1f8c6e80a9ffe811863e5f859b76d5a05e28a8c6e3f182ae814594f8e4994d655c6a21aa594f40f9036653995631b82ae66d9b466bac9be00359b73fb8fc63f084ba813a03e7c3844e26f9969655db4a8168a2a))) (q (q (ReplayFast.packedGroup 6 0x5d3543357684c6635993a63a831a1a084ea7c2542b50680463fb862a57690fe50a900650c542b3b18fde3d99a3a514944e50a54333b18fde3d99a3a50d943a50ace927048e9e3cd541f127a7d1506d1b201145db168a7d1025c0961f242ab92883360879e5d061c62a011c0460aa95ed011d6e60aa804663faa9aa3b40475b982aa57d9902aa68046642862668d404764196e664085da5e195ce9a6941e57d8c363fb8046631942a639aa0e45a8b4aa94814a2c2a4e663e404764196e6640800a1d8aa9a17697865738fee645941e308a77a828803a01182f65069432061831a0529cee0de9cd9641d6e6640aa9a57d900a5fd93ca828590357d8ff657e5447511a0a15b9c2aa682541f0aa9a0a5b999121769902507941a828590364182aa5b9aa9a5739912177a8ee82893ca50d94462918ebea83a6764568e629c656e70aa8fee63f9902648993a75696e65ff59230aa95ee3fd82aa3fb98fe6409d5a5fe82aa5b9591b2d2aa515b9c2d618996e5644c2aa6d585da0aa991a6418fee00287625739166645831a7c684ca6449931646d8de635900a59159170cea7d23b698c1644c2aaaa6862668d9956642c2aa4029a2d641d7860aa8fee6d286ea641990a65059070aa86ea6d28fee641990b138877d641d93e3fd9931640d4365118ff651358ff50e94523fd94495fbc2ca0b18a262b0a7295fac33a92883362dc801e220573325da60d5b9d7425d38ff65d2517f2f18eb60b8cb6e31942ab1768fee0aa871e98e86350aacfee9f385da576a63a2bc91429468b3228b89361a482aaaac9c06209917e5cc89a20b8896a57d96e65f9d7463fc974d5b9cebe07ea4925b942e33fba7ce5cc8af2946917e701a63a2c6a5fa0b897ea3fc974a5f999155fad74664497e70369a1d5ccd92a64b8ff2649517f641990a3fc99010b8c2e2646482763798e23fc96450aacfee2bc8b3224d914228b8a0e946a63a9f391feaa7973a57482aa64a98fe5f997ed0aac9a245f8ebe20997320aa9705209cebe07ea49220995de5f9cebe0aacc360aa48275f997ea30d88255cec276a8892bb02182a145fd74a6519a8e641991664880da1e9a4cd0aac1fe00389a245f97360aa973945fc9a203696e51a4cfee2bc8b32576869243bcaf223487691a4cfee2bc95da4508a0a4ae8b310b8c7a6846869245f90ee68780da0b85a1f1e980f67275a1b1e99c9d67ed01268756e720995e5176c60e57d95da40390121768fee18499fa5b99c1a5d187120b497f55b9e44603da9da3d59bf6a2984ea16885525b9924567ed43a50d9a19176c5da679c60e57650cb432823d235caa68f945db17699fa67945db3fb85da1c486af98eaa89176cfee6eba22657384c61c7a27635585da6f286ae05f84eaa1f9d0d176cede3f78aa64678ac289d8d5688995ce131857e1c782220b384ea235aa4e27e85da14da4361a795d5706dbf66eb5be30b495d96f2d7fa3fe97fd6ebdbae650900e6515baf3fe900264f50ff43f993a405994143fd00243f5b576d2993e64c8ff66505b4b990a64664d5a375d29742402974568bd9320b597f5378cde22cc5a230a0a411682d5da67e99e66829936687d43a50d900e686e0a264c5a0b67e99e64049016511944a828993d67ed0063fe9935679d93a404994566fc2de64e59570b597f9469c2d25fe4ba32f08dda34442b72e8880e36387ae4698c39046c2b6046aa1605f594f65c998e4049006666a5de66758bb2338e0162ccbca967589f11c9f29623ca2a16b97c5620d22234c586f389906561ac076042a9b211f98562598141619c06e8c851af37c91ad617c0b209180e5615c47627d51af00184bd144c18e14447cf02387ce8a9a2d9066ce0a06641bf46b81bd614cd1a3458b0a3d7a1b5613c9be01b92b70638e464ad580b11ba469601ca5e03d580301d80e951fd47ea4b57838f78ac295f577740380a95bae53a28a56e72f196df41b8c65175c61a3b785d55b2cb0a81c54e76d08f8a6d5428702b80760a151ef22291ed525cb0a3ab81ea2799d5e2368fa551fd1f6478a251515cec695c54133b1a575503e73e96a540b095a4d62198589500ca4e399a6ed4fcc6ea18c8a7e6f852ab2c282824aa906946cce9a3d5901a46c53eb2c28f560c1902275e8fad4f8c1ea8a84c97325889d4f7c62a29d8ec699b8f463a78e82a68a1d14f6ca763d153d729da4614f4cec6a26914d171c3020be85c54a9cba2a7552770a38f6e1c18679495ca062888a126ad884231851df7ee9f5210c9d4142cc33a9f490b146dc70690e50c32f08d0d421ca4238a4c178589fca10d9f612dec71605b8fea2ae8ac224c8a220b34a9740ea2251cac2060719bf113dc0c21218335105e96a3fd900a693410f105a63a40d903e0438a727639086075a3fa2bc825a89284fe2a581365e089920a893ae20fa4e22ad97c628a8fc63f084bd105dd9298e903640f810e105872a29c9d8e30590862bca56a24da39213d98ba614940a62c940e62394622de8cb6) (ReplayFast.packedGroup 6 0x633d8ce6429309522c88a522590b0439909648cae226887a628d8ea647391f622c8f7e270590b6429371647c5e2a5b590b64299130b69315642d8ce4c298eb082a319638c222012803e1c2947f05e9e5d208c7a628f947e894823220858d70b49315000c99a00058d31e5879e2c188e1632cec663258cf45582de4dc58cb40aa27d631cf6e2bc82829a557ff3e288b15fdd11e69757e73d48ebe17a90915eec28e9a5574f1e58b861898666075a691249ca66249574794a9e5e1b981795d0d032a2b573f2ac8a2934ecaaa72f4d3734d8b4634e573711ba2ed5c1d18644c4b9f2e7881661956e729b902e3cd43e30f8a835513c8ce5ad544b3fc8941432ca36432a92d077c1de901415b9dd815a059a1b91a2c5521a2a2e1506c626506544780e94430d89f6150fdbee0d79e1950ac62a1e152eb4ba9dbe08e9bdd4bac23608c9c553a5c31a7cb9f021919f6127fc3727c746ff57e902257e86fe3a5a47e2d08aee011956657d914207e8ebe295864a9f38b32283800e79789a205189fe57c8c2a0c1896a5798b121f7a74527fe7ce00389a22bb8b3224d864a9a3a6da57995e22c487de22289fd422c5e617a97493a5d2ea5744a2f3a58fa91bfd5fa98a95fa4ba8b421928aee2c68046aa295da41491429f38b3228b95f656695661bf95d250a800e3af85f62c581f625a8c2a268908a1f795e53e8cf563e852eb57e810e4088f560c2a40e5b9506f41ba196876a2b14b9d2e64ba80e550dc34e80348c72b188c6958542b2c6959a1bfa6da57c50bf268a745278ca668f081da2bf82768f390bd249c1de27848d72bc8f4d1bfc04657880aa57d46af08286fd192c10e577864a235892692d973629a95da0118af29468b2a24da3925d3902e5d286ae8f8972617a8ebe1f0aa425cf49272358a6a192a39224953cf11f847aa84492729a8af22ca8936946a4b657895daaa295fa011902e8f895f657486023af87c2a908829235e50e57c46af5d386931699705192d5de0acca6a8f540971c4a275011c04657686924f395f63fe95f9011c09650a8045025c8d60ac8fee92e95dd011c2b29cd959a1ff88d61ab82b29cd80463fb864a29ca44e9f3a35a2a9800e578809624987a605fa87e74b464b5798b161f7943e29388d61a482b23fba7ce47f95fa559800e57881f62688ada399851a1928ee68c3542b2358d5650d48d74f395f61a488d5025c0969538255235d5f23fc95f91abd3ce1ab95f5209c5ee63746af1a486ae4f38fee01188d66418825235c2b21a486ae3fb85f698e97e51abc6920ac8fee9f3a4ba47f943e3bd8eee17c88d67dc942a63898d263198ca1ab98cd235d44e50f85f20ac8fee37f8b3223595d150fd3ce57d50df09c90dd50dc2b23fb942b898a24d4fcca0a3f646af2b885191a4c2b21a482b23fb86ae4fad14228093e91abc2b23fb86ad4f3e5160ac4ccb332a62d146ca361e9893a1f785194a9c86626751b7084854a174426708482665eea269458ceca30f8f451b6c6da89a42b346d92a645895daaa682b24f2e87656652a745891b65768fee4c7931a83c51b745882b20118fee404901646d993e3b192a67a082de5d152a740590123a6993d46dc2b245891b646c916146dd0125129445458d3ca57e42b34f2993a0ac91b264d42b34f2993a0acaa9a67e95d9322c0664a942b34f2993a46c93ca64e943a50da0a23fb93ca64e8f560ac8fda64d804664c900e576a40e5e195ce635a7d24599e090acd93646d98ea5fc82724f2993a3d5943a50d8fee2878ede3b68ed263586b607f93ce64c900e576978600295ce3f593f2336a6765fc993207f990e439991e50e94364a48c8a24c814645882b14fcd8ea09c943a50d8fa63eb92922a88b02329990ea9690e624c991d4d8cd3e32951b746d97424f2993a9a695da50e94360118fee41aa33e8288bd264c900e64d8ec69778e7e4d8858946dd3ca64ea69a57693ce64c900e64d91b6a1253cf4f2993a50e943682853cb57b942a0118fee3b195ee3ff900657697fe4fc990a4f2a72a1bb9a3a37c8c0250f94428c28bc69cca4594f2d3ca4f395865fd590b5768ec60118fee3d1a73256653f357b93f2a1d57ff57b90065ff59071b88779640cec629da9a23d158ff71a9c261109bcd63edf3e0de9f05639d36670357ff576944f011a8794fcd3f257b51634389162a8353f34fc942b3fd95f54fcc0464c793f2506c1d68eb53f39788ffe57c50ff3b19a3a9a08fdd061cec64fc40473fb80463b1941a50a97fe06195da43fa27e51390065fc862ea11544f3b1a27e51399395ffe51601156e7aa295d9514df0a74284327e0542b0119156506804650a862218795da5b999be506804650a862218795da5b98fee4018586a12542b506804650a8a7e18a95da51496e75d390065d05453011862aaa0542b0118fee50c942a57354339f49a0e2aca5d950ad41a0118ec63fb942a50caa1a1c195da57b9006513c2da5ff5433011862a506943250695da401804618b82de)) (q (ReplayFast.packedGroup 6 0x4c581ba08d828e9cd94b10a3d1d608d93160c498c64eda89255384521b7a3525248a0e3af85f6968952a0a381a21f8a6e10a3d31611491da1b4828e0b1a3562df8b72a91a612a8e9fd635d445363182364c5a892553831247593b63b894da2e5860211494923af81fa266952a85f92be45687069b3850216386a650e9fd651a499b2bf8f6e5ee445343a931508dd316114905a06e82364ce48f73af81fa4834567275855a27642371b4a76e43a8236012803e05e802e03a8b1a0c48ee24d78b722d88566138846e1368c664e6899a4efa2e272a456700b803e03a8ee22dc8b621dc8342319924614da7428b8423708d8e621e593aa1f082360c4800e399856508dd92e4c2800e1f086d20c4a76e1b789ba4d78ace2918236272a2124b0a1ce4cb42372b3814606882369dd93c6a228c1e48c89f23af91e252288f54f1c93e4d547c306e9339114d31606e845252687c2475d9424c548fb47594fd114c28e26e8b1a0c48ee21e5879a1c18f6e5ee8aca8c9a3960b18a0e289814695da2fe4198d2237d8dea21b84520c48a4623e94fa92548ff4f1a2fd23ed35e53e88fa23f87de53d49bb0c481ba3fb901226e949a4f9e5764f1ca268e549bb0c48ff606e87e2aa694c11f8cfee9d343130c4937245593891f0c2de4e843130c493891abcec640aa9e1159e8924e5431306e933a434934606e933a644804a00f831230c90d24d144533db879e26b8282994431311486ae05e41bb1f881ba4d785664f183121f090622bc8b3224da8ca26e91fe003934a4e594024d553cf1baa39d4f1d3c61f0c7c21599ed90c4c7c20c481b94f1c7c2a3381b94e6cc3630b95054b5d52e3999559475ce66545456706e856618e8b860148b62a6d8532075a3aa5d38b0a4098f56a7da836189a97543bd6ca2c2802e26b979a3d5a5611f0d3161f081ba012803e9e584e205e882b1bbaa111f0c1ba1f0a73615981ba1f0a8ca2e18b6250193f620a94163ad8ff239982b24f98efaa38482b501856606e87c22bc90529468efa2bc905294693e630a8b32a47939aa3293f61e580da68790ee4fb47c34c587c206ea31228986ee20a8fe69eb93ce1df482b1598b622dc8c5e06ea32620a86ee8c4863a0148b861b785321c7879600b803e3fb80e69da899a634a272475a16e827863e84b51d747592d520acb7e2d8a5991f0d05a06ed34606e87e251f8af64f1937e403937229a8af2540a4b64c58b2a4cb935624d8ebe17aa326a3293961f08829540d8e24c553c74df97764dca4b64d553bf253937d251c9469a74af74d18af630c53ab297a7a930cc2de4c24af74d1804a00f993e64449bb1e5802e1e6803e29a89866514947172a17d249ca7aa2547e315993890b0cb7e2e18b8e2dc8b6208a9552404953d06ec1ba8c9934664482c24dc41bb0b0856651f8efa4d1935e2df8b862e38b722d8906606e892608a87e2543955e30c868285347e32e18b8e2d882c22df8b724d785664d1947e41981ba249822a3ad8efa1f89502553a18654a47e32e18b8e2d882c22df8b724d785664d1947e41981ba249822a3ad8efa1e587e2545953630aa18a86a89be77e81d64f147e34d785664d1947e0b0906606e892625387e22e18b8e2d88b7e2dc822a3be86822b58b0e48d911e7248e669fa94fd249d506554953e556952e2519012a228e665fd923506ec5664d7879606e9506554953e55689464048ad679b92364479c9239889260b793bd06ec5664d787961e78b7e2e18b8e2dc8b6208a81ba551950e557894e79b8f521a08ad648d911e5188f9a5488caa2bd899a23841bb2bf81ba2e18b8e2d88b7e2dc822a1598efa4d7a8be4ed93aa7058946266a19906ecb862e38b622df8b7208a89ba1598efa1e586022bf81ea279966206ea0e1598c2de54041bb59887968628b862d8a53e14f855277ea0a67b7806e06381ba41e56631e5a18a2ed8bbe86a85527b750bf07ea7450b0d47e4d1856604382c254395064ea900e42fa3260b493e542fc10e4ea950e295a8ca54594fe0b48e6669793e64bba3e2489a0f652142c351f93464d787de0438af21598b12012803e59898e2a8da8ca635817a1c5a1be28381f2450930a3fb938a4df82c24cb8c2a42f58d7797aa122838fbe450566304398d551fd346598810e51f98d7635930951fd036012803e4508a0a283a27e51f53c70b793c5598d372655804a00f817a4d1863a0b79912a84930a09d96620af59574d193720b7991212a9309651c0e621c5943012803e64fc20a97c593b0369c9d64bca5e968592b39994d12b9e8821568ae5649c2729c4590b1c4aaa9633cf96447a4a946dc7120c28222aa940031f580011e0ca32885456746d862a46d903245585664c2804a00f98ce4c586ee68e8782a8493ce05e58cf0b593715d1c6ea8b5505b0829745159d1b641698ce075863218e80522e1857214c855e159a2de3c78785633e8c246d5747012803e5d151b76339345416e8aa4cb4267416863229f8ece6f5826646da35d) (ReplayFast.packedGroup 6 0x93f59bb131875d665c27694ea596a5259770829bf165ce92665c82de0b495bd65cd6860b595a9655cd7e91d59473fa8dfa3f743ab31f84360ea4e7f2d5a831397ce7e39758fb63e996e663900e66459434009995195c2fe195a865372d29a372593f2988a290aec0be0ae592f2f38c5d63ed8fa65c901266658fb402901665d58e3a699006405999d5f0c1ba9df8d75200d7c22008a3228f97cd5fdcffe5fd58d71028045634cf663da9cb29e3589f1ac9815613e112613a089619cf663da9c129e3584f1949fc95fdc95a73aa6555b9d6e670357ef1e681ba5308d5624c50434108f8d5dcc036009825e5dc82555eec02603b56e75b99f51143c50e7d8579b10c84427d6574f7c2844e80c56e70e19e19395cbb23958cc1193c9b226a864d5a7c6024229725540dafe0de9b8d390cf8a6f04b2b168849a92847273e29ad91b6cb2a6c487266be96821539b1a1b6838a6b446db54087266be96821539b1a6c78b2a6c487422a78ab215684063ec9b366cc8f8a5a485425d38ab619f96e61b68e41540c7266be96821539b1a5a795015d3db1a2ca9b120d69b015b9db166c68a162869b22173857618f99b95a7cb2a6c487266bea83a390c38e6cb4b2b1c99afa0fe87266bea2de2ca9b3639095031c99afa0249ad2153a2e26c68bce0e59b2d390c7266be8e428af9b2d390daf21c99afa8a49b2626f8b2a2868a020968a122808b2a308887a6b49b2620589aa08c97952cac7266be8ab22a78e421569b362caa8362f69b1e3ec9b323e295f9390c7266be83fa3909b1a1c99afaa0e9b2e0da9b02a6ea6a1390c7266be85526cd854e6bc8b2aa0da2922f685366c99b326c79b163e28bb52cac7260fe9af91c9d5026c68b2a1c99b2e5a79af2092a6a25d347271c9969e6bc47272ca89aa7aa9b262ef80725409b1a1c9824a01e80f603987fe21980b641e9b2a6c0910239087ae22b9b32100834a6c4569f06896832ada5cd2cacaae2848a9e2809ad25b9969e6ca8b2a2f08bca6cc88e26c9887222b88125a54b2b5b99ad20d49b0230382fa5a796826c495026c6872628097ba5e68b2a31784da3c9a35ea0f57bb3828df265e569f5a09b125409b1a2ac8a165a796e65a09b12388979b6b483526c096826c48ab2285a9ce13e56e76cb83866b456830dd9ad1384cbc23818c6126bcc0226b4b2b6b495026c68a1228083860d49b2e6c08f2e31a8c0ea1c88711c9d6e61c984fe384979a1c98a9e2808e262ca4e135ee979a5b9968239887262ac8a9e3ec8e1213f57bb5fd95026c687265b9979a5ee9b2e38497ed5fdd6826cc95fa3e29b1d5fbd6e61c98ab2285835613ba9ce6c057bb3cba6c15e6cab22858fde3f6872611e96e613b95026c687262ac8a163f78fda37c9b2e176974f0d59b015b9c7265409b1a2ac8a165a7c7621db8fdd5a0db365409b1a2ad8a9e8f347276c487260de9b2d1c9c7260d29b011c9db1e5409b1a0dd9ad2a0285a26c88726679550354083726c449af26c89ae2f0a671598c07602da821553cde63208d75540d5020df9ad1540d5020d39b0289a8c0e0e09b2d54acab291955030d39b022ac8a16a7354ff01d89ae26d810a96054fb2808ac5258c8ae258411b248811a24554db26aa97d530c03e012817152cca368f6549325496f1522d69625696a151fca1e3f5892147cc7a66af491728489162b146634848719197c662197496349c88128a791f2258525b496962551ee636977546b4d1937e133932150ece0a83254371bf95f232d95e139ec06e39e51072899105505cf6e8cd53f74079bb14fbc442aab53d306d969d1eec42a1ee51d740391d53dccade3dc4bb72ed984d146cada14653633da93614f1c6ee5fb45d708485d549ccbae49c50af3b190ad1e0cad21e053bf3b196e5176c49e1764ba33208ba14edd02e4f44d432258d414eacbb6619465712486551ddc79e1dd53a32aba2212cfc4062cf412b04aa4714e6e31e06e535f92b81b90cbd6820cb533b3dba7d54cbcc9a7ea51d717fa8dd43dca3a906505b407a4e53dcca3a8d04e779999f71374d00ea3643330cc83351ddc77606e4b9707a9a152decdd2516a8891b6cc0e1b6a8092bdceca303858914bcf7214b4a7302d989d27eca7229f906527cc4a227e49db1068102a0049d727689d6791835a0da9e59276c9da63e83720e09f19276de16783838e78949d70d2835650d49bb24f96d1266e7ca56248bf2868ac5038ca7a03882591f8d0f644f84d51f0c4967c5450362598ae39998a90e9c41e31f86460e9445335c8b790c4c7169c7428f3d5901e3f841bb14081ba1149eda1f887c239d84521c7828e0c4935e4e593724d5800e3fd8ad629193c622297b28e1923606891d247688be32daa3a4ee47e398887c1140c7c22bd850263194d9140caf60a381ba0c48452169954d114d8c61f0428fa2487c108dca0a63041bb0c491d606e828e4e88a5608d94b24c582762bcaa36114949a1808f568f794c2a32947a3fe94aa3afa3be9b74453)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc9c6a4cb9fca0f491b262a43d307e869617da1ce3afa0c24af876245683d280e48a71cba62a2294e9b06d871a84448a71cba45e229872e3a692e25fc4e9b3a692e387191c702a96b93a6cf562c28fae3378faa2f48e6261893fe4fe98a662aa3ca3f7869647548a71cb88a64b88e9a47152e3a4792e2550d93602a990d4b8cf562c28faea2ea67600286969039786a4796ba4a4cf562c28fae3378bd202a9ac26849542676999209c9c6a07f90e66aa8d6a4a448a71cba91e56f472f1cb88a66194bd713092e1229cbd61cba63a22999335ae80aa5bc48a73a988a6a30863285697466f3961aa0f9f62748831a8824bd71cb8bd6619e63a56f4bd71cba63a5ae80aa87188a667ba159229ca7e619472f1cb88a62f595bd4b8cc2e37548a71cb8bd62294ea7346993285648a79f996ee5ae80aa9be96f66e68ae232da65685692e22298ea52f5e51e450905e28294368568a527ac8bda77d48a73b19eb279e8bd6a9ca12a229a13d5c4d7125c587a65c34943399a9e51cbd9729f39af677e8af2947914e56c95c61cb95ca003894256b5dfb0b49d9a45595916bdd9729f39af6947a5fa77e5af759ea7ce2bca51e97e914e84a80aa6bd5dff89c899284f5dfb616a12977dc0f66d25437947905e50d9dee03d8c6a80e9c8e77cc3928535def947905e03d8c6a77ac3fa6d250d732890d5779e0c27a995ea0df8a7272359ef5bd96ba32d96ed64cd5fa64c8cb664345837fba0aa85d85827df585ba039859607c5f260759eb67a99ee39999f1778c0da59d5dcf139a8f176fd59e13395c176ec34a7a9450f858850e7545db32b08fd966ed00e3fe9ac5647cc6a80a560317f99b9425d00e921909664746a73fe8e6628e8ebe17a86a676c894658084ce59a5db73af894576cc5ea929a0f5769cebe17a8945513c08e51349472b78945421d02a4215cab72a968d115cbfa1155bcb6c9a799655cb9a655496301989614aacade7694d8f36392a9441ca1a4414d471e68d453b0d0326f242374088235397cec2397464f2f1864d49cc06649c50af40c90ad62ec08e62e4d4325d8d4176bcd4a34f8d5606e8b9176ac47e8fc51af70091ad614c12e61449473fe89454f7d0324f750876c990855b8c0825b848f729588f5769cffa9a757eb0be97e94aac4428784f773dd92a9767c93a5005d9b56585a655846a71a686a65805d7b2229d79351cb622e18d454fdd3f63859399765c79a1e79bc1634d8d28f45d9382f9f9e1109d294a2e7ce0035083420928975ec93a95452e726a92e575ad01640196fd759cd56a235d6378c98d5757dd5e40590066a75d5f6a490026a65d2f591831a6635d23660831a6735c1332d9c11487e3467bf4d47351879e48781b947bc7de24e91ed747c31a7cd5d1b84b9e92745c3567d35d1344685d1741d83a1e9983d73fc96a930511b28a866a4465cef1789645727cbca3185b0308486121c49b027275ceb355a429737d0e65b55cdb58895c65be9036961817e5b5814a7545ccb3a2a91972fd9167d85cab72a96f972cc4c65885cab1339621727cede1c4a8a1725c716114a76606e8881114c716114816e28982c9724ca0a283a31571bcf6aa995bff3f99bfe3fa5c6b6308cde8f25c67742a3027e05c3b1c1a1f15d3d74e7425c333f98fe2289aaa55fbe5761c18a2690842b72fc82b53a4c79e5fb451f185902a3ce8c3e3128e928c2851d30ccc324dc4ccb20e8cc9709cd7206e9cb1708e30a9765c1b98d817d705c4ce57f5c132568dcd701caba976428b0a281660155bff3d590653e7cf9e282a1e923ccb123af85f630a894a8e287de4af90be47888f16fdc34a7a448972258ca56fccc2e6cc5bcf18699056f2cec69a158673b19e7a7ac5197a818995463d03a4f9516318ca8c256187853c2d866a1a4da729190162b58f521a0875e4639192465911e48992423e68f0a3698b0d342c6223b39e81099c63229f91620994b032c08d0a1da5bc324c81b96ecc0f671b5baf10084f16d5c49a8bb465f04a865d245e2d215941230318a122b189160485b4b7239ea60e1a14d6cddf9e10c9d296cccebe9f742e32d782e16cbdfc210a9d0139eceea39e5b2b303a81d27fdb2e6caa80a27fa01a0d29f4127fc34e27f5b2f7a19e660e2835a6ffa80a78b5b2b6ca9c6e0dc9c456cac37e9925b271e6879e24881b952cc62a9ae4d5f2b694b1351cd5e06e8d456c8c4227bc48830558881049c3cea9681260af5b1f6ad8c65173ca1a28585cd6c6cb5695745d71b885d54f6cec64f6423708da38d4fcd3f26835b170978206a5d5b132acaa016c0d78227c82c96bec66a89a5af394ea3116b4e51e2645abf157a9760a88036a555a8f2d58b6a9e35a3718980f568bcaba3f48931687caa63f65a1718c8785682ce661e058df3d5901a3eb425b082825960dc96a2ba8b314f4c4d25be41b706d93d263786b21af9835637e95e607569f17f9a09422d69e42298dd682c5fa178977967eca1699f59e7a4282cd66fca763b1902a) (ReplayFast.packedGroup 6 0x214dea67239b9e6d283520df8e227d8a0c2265899e8cb8c0eaac91061f98a2a16b9a0e11c846a50348337a99c8e6e7893649ca12a0239b4a0d4837e62c8bca21488327d8a0c221f8c0e441a3063c685ae3179a0e5f184de35452737a98bb2723806298f92714b8cf1a88e522f2f683fea0d50bb01fa61d2b9cc029324a6f29b895a60b4a6f5af895e5a545037239ea66d283522f0a3767d843b30d5a14d0cccf1a42e41670cca63a2bc81664b8919e03d9c8e1408a6e0eca03a0dd83927a9a2be85343b30ec8e164ac43b329b840e98e8af246780f6723863a856922e7d8846e11a84721169d5219ba1627f2810231d83b244c908e50da292a21a12a2b9a16658489be1509ddd50dcd7a7a99b4a2ec8e2262c8cc284f88ae84a522f0d4836e7a9a2c28534a6f103a63a2bc919e03d9c8e13783b680e94da7f2a03a98e8af246780f6723828218ea15a102922e0bda2d2449a12a8a7927284f897a06e835e0e283927d8a0c28538c0e2f3853688b45030cca63a2bc81664b8919e03d9c8e50d8a6e98e8af246780f613a905e450aa9e9f38b3297e8a0e388a12a5cea14e140aa7e56b54370cca63a2bc81664b8919e03d9c8e50d8a6f80e9b9e0dd835e0e283927a99f62830a14ea0f8c0e2f385aa16b8c6629b911950de63a2bc919e03d83e60fe9c8e7a99b4a0d4837e7d8a0c2a0fa84272652e36e792e295b8d1a856943613f84ba80e543798e94354b8d2e2550a51e5a7a03a98e80f672383760d783927a99f628538bda8dd569f80e83b6102a51e98e80f6723835e0e49f628538c0e93255434b883b6103863a1009fca98ea15a48b91268a2a51e03d9c8e0fe9ea62ec806241e52e398e9b9e4b884f295ba03a34684ba50da159536cb3e4f3c3767a952e34b8a03a98ea51e03d9c8e0e4835e0e2a14e7d8a0c231a8616a0f53a31c784c6a9a52e398e9dee13e4ea73db8fe295c89062828b251cbd2e25c3433305993e605983328ca95be1cb9d5205f8d561ab99311cbd61a05299325b38d561ab4333059872e7f583311a9d6ee13496850ccc3321a9a03a83a96851a9c4fa0ccc3321cb86a65bb8ea6780a0393a9c8a61f986d68448ea6754a9de78a8282a868bfe3db8a0a76a93a2536887d3a9c2ae605843a0f99fc91a9c6a61e195be18c99311cbdb9e95b8ea51a9c2829a68f6e1b5a4023a942671c58d5a70c4167059826609d86a645092b22bca63a9438a0e25e82a286f9e5e042808695e8142723872e11d849a80e835e7d8472f0a8808695ea7820309f62723872e0d7a0391cbce2277a46ab01d9e291a9c16609986a61b7a2261c493ce84446a709981661a9a27e63284aa289a3121cb98ca5e399c269085f61aa544729da20d1a9c2661a9961a590a4a293153ff660997e1e999891a9de5e586821e1a94c873559a2e3f646a75908336931450f2aa8aa61c5a58e3f74167099850e059454b0868055143c2762bc914228382be4ac8a6a86f9b9e77f8c8605b8a5a97ea12a29b83069cc85863daaa667f2854a72a850e003a6fe57f86a658153fb6969a622559a85059c33205982650c4c9565ae416709d8312059968683a85494f3d686599869e586454b13ea039059c1660ccd6ee265a13ea6296b9059c6de09daa9a9cb93c61bb8ea604b82a2059877e1dea76602183fa2a483327a99c8e0f4c3527d842670f4826615252e35e4979d4a4c0da582516355a814a5604fa356a9606052967d1cbd69e1aac636830454b1528af2943a7ce415a5fa84a872e1aa98591cbe7ce97ea12a98e993663d454b1cb854aa608f972a98ac20a88e9b0759971152c72e6e78e9a65c8ec629f8d0a08486226f5854a74447d797899711cbd2e256f450305f9d520038a961e99291099c50241783d214095be1f58e920998ec69f9872e59086b684488a64938c5629d8762853943251148a703d9c8e56280da5a842671f5826629f863245894320bd95e9140c3d214088a69618d7a4508a0a4f3817e7548a9602a9cd92a5d60e05296b128ec6ea1df48a79618af298ea51e4509f6e97e8a0a2cca12a4f3971205f9d52229a03a37f8a3a3f948a700395ae56d95b2229842a2084a3b1d880f6830823a72348a760387a660445030f4850222996ca55048a75b297f1140c50261995bd1cbc6e22a5a1121ae9619140dbce64c98ae4ff93fa612988660a8ae23d487be62a98ae14098963e58a3aa9592ed0f4c72e22983d265c8b423e859370b49861643dd0661158f756c800e1e995ad3e8c72e22983d265c8fa263d82d222983d26bd58f765c8fa2618d59202a957d3e8caee9468fa231ba14d4a4c0aa5aa43d31cb92920f4450f104841a107850d4eccc8e32898f60f752932bba40e5e1800a947905e3e8a14e72f83620da9aae80e43d31cb88a661891b299d8e622c2876a002869690397864a497a66a5998267383d27f293b2323812e0f7529302a95464a49935619d6ba02aa6f9618e6762c2876a2f48e6290397863d5800a6e7971a4ff93fa60a9816)) (q (ReplayFast.packedGroup 6 0x7d8a0c246885da15385362ea9dde822984e144432f0e19c8e29c832d054c062023801a0549f623008df2856a2c27a981be7f28c7a779835272383ce754924a44983aa01c83d109aeab609a43cf01d8df211f80aea6c9c2e78a8e722e7a782216a5262238aaa23843ab84a885a72741bf1198c9a0594153018808e37c801a11c813e13c40630188b3e7a98152853832e85881528539ea62e98062023801a22881be7f288d2236a13e84a807220387ae46892223639d520f39b4906fc42601841537a981be018808e0068e0a0549f620ea835272383e257a41532f08e0a85888a26e7a32e303a37675487fe25981ba1189fca110810223488da84fa12a23a80722ef87ae468909e0549c8e495a80a9a882121c841530288151118e33a30382fa2f08e0a3239286116a2ba7e5a83e2ee852d109c08e116a86d0f8c4f213f986a1d884bd0eac08e0188e0a06f801a6e78c8e0eaa2b90f4e28a95043ab75c9add06fc062100808d03cc36a830854e14d80f27774063858a15a31d808e00688a2018a14e2fc8d7e655926249aa2b6488a29e06f83d2723807e1099f620f89fca305a3320ea8d3275480fe23980ae615a7810f8c3e22f88be6859a12a0da8c72830854e777442701f9b9e8aa80b67f2a332754973611b9e2a03ba16a0848a7a19a43d306fa16200688a2655926a8a78c8a84a808e0fea29106fe16200688a265592628ad808e7a9838672381be7f2a332754832e0f3c46e02ba782259a9b106fdea606f832f0d59f6106fdea60e19c8e023845a00481670f9a6ad018c08e8b0806103ce08a31c8e462d44063856a162023801a0189c8e7a98bb231d88a26e780f27f2816606f9d528cc913257a908eaad8596330a13e35e826b2198b9e80580f63c699b506fcbb202ba9b22e787fe216a13e84a859601c909a1eb41678cb9662754a13e8cc90da16540f37a98bb231d88a26e783e60448b0609a840e118845a7549f6257a8bfa03ca13e361859623a988249840f33888866805a82e18c80f5018dea6858808e03c9fca0f480622eca32e1969d5103cc3d2044808e0f9801a11683cea0f837e83085a2166a231023c0f22cf808d03cdea680e81be7a9801a03c808e059a03a1848dda3008bc232082fa72da26a27ca1fe0a641670238b3e80e9ea606f9ea680e861280e9ea6109808e2f080f2303a80a89a816612d8372168a0c1059c0f202d82fa0599b2602380766b782920cb442780e86120599b2602380f20069b9ea028c0e0be8bc201d810aa6c92c6210886a1c88a2a3348ed6a504167059808f85684260238e3e80ea14e36a8851109c08e20c80f2006a14e22888ce109a03a510807e6e780b6a0980ee039883e249442784aa15a853a03a8588db67d884262fc8c7636a995649cd2624888d2d36dc07e856a03a02d80ee03987fe2e699560e3926a830a29e09294d9023c0f220c808ea0e48337a9a03a06fa03a7a98612856a03a20ca13e36d9ea62ec80f200688a2303a26a49c89f21229d527f28c7a89e89d949ce15a80e883284f8db638d8853006813e57c483380e9ea603c81be7a9a03a59886130d29f610a6c49e5f04167234801903cc0f2723a03a023a2be77c408f04f801b059801a023829a184922e7a946136e7829a100808e01d814220ca14e00c9b9e0e0835603b81b28309f6229e824618448333828bc2614429b2cf808e7a9a03a06f80766e7829a210886a0dc834a8309f62700985e28a429b01d834a20c41bf0dea14d066ce064a9408f2cf9b4a214a13e72381be1009b9e3828bc250e819a6148b0a8a5829a77782322c68a6e050899a0238a7a79f8871214c1be2c68851462d45a9ef41bf2cf80f372393ce80e401b059801a01d80f246283fa8b781428a4a16616781b284a87fe08b81d677789be4ea806e06f518b01da15a6e79ea6462a14e0e083568309f62617a6a202d8252184c6125f1518b2c69ea649ca13e2ec9e1e84a807222b94361ff918950dde1e84a88ae01da4e27f28c7a29ba9b235e8df27548cc29fca16149cc0766e7845685383820d5943516bc5ae28a445738892a503cc01a01da15a0598b1a80e80f2115a13e550a14e0d8838e7d8a0c202d855285980e68f0824a69d9272777554336d8076787a83a84a83ee2eb88ae7f28c7a330926249aa2b68a789da754a9b278a87fe07594db1eb806e777445701d9b9e4819fca115a14e0d8838e50ddf6283080b643cd85e03b883e218988d115cc7a2198b9e267898ea6c80b635e8dee2399d527d8a162276970611540f380e801a6e79ea60dc837a0d2a0c28539f6202da80a70085aa43c807618480f12e7c076a084833a829f61006dc8e20c808a50d83fa8b0a14e0db83968b7a2928b89f62830a16684a8b568aa8536153878e01997367f2a08a7779d520bb81020638b9e028801950dc832723a03a0e4838a853a0c22f3854e1548b96777a1661f392736baa12926ec9ba5af4d539ec899d20cdc8e0599ea620c837680e48338568b1a20ca13e) (ReplayFast.packedGroup 6 0x1a28485276c786018891612e496340499b912ec13e12e47d358896263fd9619026c09a27787d1245c06203c8e2e238c13e8af48531ba9a3920ec55a3ce48331c3a2751f8d68a5be8ffa5bf47af61787851cfe61e76580ee03d80ba98e8a7e18b898ea9b921d1c8ca622bf89151bdd8c216e466b56080da5a6406319a806203c801a38b808e184808a48187221ce86f61e186320399e2aa0582ca587473b98ea51e03d46f70228786617a3121bd877d1c8c72298e84863b18a7e3cd855216247230399e2aa0582caa9a46f71ba9c2e0b2999a6638ff6667466b01880f2006808a023866a38d86120bd9b261bda5da3b18ab2a68870303b80f629f99b51bdcc6a21a8b36121466b2e7886602e80ae03da63a0758721184cd3a3e9855a8ed45bb1059a3d018c06216e861271f836270346130e4835e7d445bb00680f2018808a023806669d8e0252589de38d92ca12140670199c0e71d835a71585521538536165c52e7229bde2ed9c49019c35e0e29f567d29f320198bae154854e14d9f5e7609f26159c9be3df92b5152c5523e944875bf96ee3fd96f9118ddb20a8433325d81baa50406303c808a481801a02384620b280621548fa60cc8e2e152968a121961d152d6fe75a8ffa5bb93be4f4433303c808a0068062154846248182f63038bce65e854e1f38b960cc860ea0f84871ba84b50cccfa6121873a003a00a168833218da63a135c4d65c090125bd44d73fe90065bc44873e98486168833218da63a109d6925a38ff65a1432b7519d3a7339d4e74982273df8bb5018c08a48184620b2808e13d80621c782268ad913a1354227109838a82f9f9e8cc9d29018c75a023968a022920611884860bd9d963038bce0188e360bd808a765a2be04b92060b28bce303997a089832aa0680ca62e808e1528c66217898620e8702099a30a8f28ed216e8ca62a885663a6a691152c08a4818c5627784d659e800e59d913a1e9a2b68479d3a2769fb114bdc823df9c890cac32a1524227303a83e0cf932208985c220e8a42319448712da276a0f4463023852e1548b2a3e9848638b84621df8595118c73a11896fd165c08e1218e2e5a2452f12184f713d9c7e0e2a0b513dc3920e39c55121c0c2303a81a6d5a275118e10e3dfa1050cccc0e3cc8331109dc2a72089da6f442cb6cb841e1069d4903cc01a0ea80f2109a02600682ca80ba0323608c7679284627c299b280a9e1e808807222b8e55118c01a0b2807663581121099b2603c9b4279282fe02d861203980ee015a21e80a8a7a074a9be08183825f1859a80144270b280f279284267c299b20d3a02a8018b9e02b87ad109c0f20b29b427928612196a02a0e0a0050b2c0f270d801a03c98d679283527c2838680a837e80185966688c0e4419d0a0b2a01e1df82ae1cf95a90f3c1d297a40f3006804604f801a02383ce1099e9a03c9e1a66c835a7a59e767879e8e12187ae11844877879e8e7a680ae2e7846338d84627a440f300683ce1099e9e7a68c766bf808e63586127a58bf20e39e761969e9203c9ce210a88ea34c922244e875a13540f302d8076044848613d80e603c80121bd83dd109c01a02398d60de83720d2842619a9f527cc9f567879f4a14b87af2e7886602e80f698e824a1c8c98ea97893119ac01a635808e10983720de807602d861238ba146750950282d865a84b88ea03ba1f65b4465b02d807643c461300698d6a028c0e89a848289d44270d283720de807604480aea6c80e61099f527d59e1e2199f4a14bce361189f4d109d9a213d80f282d85a294a43cf0f39e9e0dd9c850f3c5021448c0e00698d6668808e0f38e361099afe7a69e926fb9ce20e2896279d9e8e4418bca62c92e2317442766883760dc9bd271e9c5610a88ea1659c721ce8d3610984d5144c5126fb83927a545130de837671f43cf140801a02398d6144852e0f39afe7a69bee7388c760e4838a10a9e9679d98ba3039106aac85967a39e8a2eb873a135913a44f922248a8d3632f88e63df8cca7a88f1a1a143cf14b801a140808e635837a0dd837271f9c5616583cd14bc01a144850202398d60bf8e2e62e852e7a69bee7a39ce231d838a2eb842a79d85967a2873a135913a44f922248a8d3632f88e63df81ba7a88bc63c2452f0068e2e62e8512140808e63583760dc9c8271d9c5601c852e165c482a10452f6f48bb271c873a41e842a1f84513140801a635811212180f213d80c20cf82222daa34e0f7450350f83760d29c0d118c8ae5af442746191450f4cbf22fe9f510f3dc721ce877e5a243ab04f8045054c79a6f040f3121a469023cdb2366a151018e49e70f401b03c8b3e018808e03c8de60069b9e7a99de60549c8e29c9f620d5a14e2f0925672d915221a8f1a28a832f01d985d054dea63208de603583526d285027d88c028cba1fe99640f3018808e006a15a054a14e2e688a206f9fca0bb8c7a0cb9ea60fea2de8a4a16684a878e0ea9c8e29c9f622fd80f10eae29284a836e0e58c8a))) (q (q (ReplayFast.packedGroup 6 0x1f3e02a36885651a2dce604fa7d27c2868a36ba02626788662eb468b1f8831a59146575a288ae75745bb2aa90d22aa8b52355941206e87d50adc002006806219582b62e5868a0ad8b9680b87ce16ea0290adcb9663582b62624baf0d49c35262c98a2e54ba70639075195c062356801a01880022e9898a80b8bae80a9e22195a0363ba8f7e5c046572f886552ebc002018801a2e9898a80b87860ccc8e22f383312e9c01a2e5de221094b530bd82fe6354aab6358c9a75840037888001245c9160d283627a54917786837a7d4400300683aa00043cb8afa2e218a8e9e3ce40d35a38ff25a44003034915600041874e89689019df4e22b9f49000c01a01880660348ec60f298d60bd8aaa35c8d6e35981ba265884a24581861ba97c22f38f3629d80f689c80020e4a12d245c91615943cb006806201980d22aa849235c899624583ca1594aab50a86a663884ca15947e3638998d159d6ee75a9689034c066018801a2aa87ce15984862bc808a0bda9661f8a51e450873a1df92b22808a062838fd21b886ea507899224489062b18412034932288747e31f385661f84aab6358c9a2aa8b521f898d636c8dc2159a132276a01612285012d4caf21df8f4e1ba9d612aacaaa1e1848636c8dc21599b927a6a13209a8aeb0dd9c812aac6a60d984174058415298cff269149db2bc98d63268c0288d9d620a089da3f592b22cb8a0295249db3db8ea696ea571262d8d6326a3a2758496304482fe0f6aa7a88a491736c8dc284c47cf2f3926d1d6e51e316456736c8dbe850406700683aa019409b2f98099147c27665c44d73b199be154924d03cd78a5e990065eb406703c942a0188d5606e80f23528d3e006875aa8a8e3e3128c5696784d60bd884a3c2a5e2147941e03d8065135cc563128d3e35698d678c82fe0449ce613594123db81360a785663c98f2298699711d6cd5606e8d4a34f89160bd896235689161f382f637b8d5606e8ec63528d3e348872221293be3cd8d5229f851e1d6a7d21049966658995e65a88225d5491735581ba3528d3e63582fe245896372b99bd245cdee4129c51212c2f672b483b94e9e5d1f3c3ee739473f94e82cd13dc7ee8b640f3018801a03c813e3569ce635584f647f87861df86ee176817e10487d113de6da10940f3006804603c806213d830e195cd5606e82f61cf8785159cd5606e8d4a34fa3ca1958f0913dc01a01880f2356808e98e8af294280f61598d5606e82f600684f615485364ab830e011473f14d85524ab44d735581ba3528d5a1cf442713584251cfddae8c28f0a26c865e4cb46138a793a9106cc1289a44131069d021049cf5106c41a6c845673008bce31940f3018801a6358c9a03c8d5a739a3a2a2c42b7124877d03cc0f22bc98d60448c9a3568d56739a8b23258f6e0a094fa2cb415337b92b103ccd5a023c8921318425018c1520ad8aea00680f2018808e944861287ba02e80c8d8212e991d0adc152023806200680f20ada8fa80ba03236088e2159855280d8f7e5bf456780a8ec6801858a1cf42b7054808e018801a03c82b63e98be2022813e8b842b780ba03236084621e188e280aa266159415300680f2018808e054a36280ba8fa0ad473f0e5836a70d9f0a1bdc07ea1542b70ad862a1e182b780c8d82976854a1bd82b61548ec680d8f363df8a7e6b197da0b79a4d0ade5da2ae8ec680c82f66408f460ad8a067ab46f72ae82f62f3a9a28c2a2d2302a0227ab898a8099a6622b9a910ade02a3b882f6640883a8b4898a768a022809806e22b82b5152d4e2556900654f4153023806280b801a80c8d8203c815280a86f698e84ba152a006494873d12ee63a899a03691e84ba1cfcef669285fa5f546f780ba032360846216e868b152878516ee26691ea03512ec5528014463788836716e89626b090066b3415302381529478c69054c06202380f22f3801a80c8c5e3039f0a301a02e8af83ee7e084360548333153836615487ce808415380ba032360a0061e186f6653883273b408f03c8e2e2388e2e02380f238d806280b801a118a00638b8c3e3158bce38d82f6022873e70d8a4268e879e0549b560cc446362e8461023c0f238b88e203c8e2e38d806280b801a02384ba2128461159c55280d44bb006a2d2118e0220d9c54e1189da1023c78638b80f223880f238b8e36018a02e006808e2f3854e0d9854e768801a212a022118cbae01b855214da0361599ff10d9e6d25b7408f38b8bce38da006023898698e8c6603d8c0e70d83330d99f09023e00638b8bce38da02e80c8c7636082f60238f7a2c28fae8af98ba3d68f5e0fba0220cc898e7e08bae31988e68798bee30392627c2922210d8d31023ce2e38da02e331808e2f382f6310884a8c28fda4848ed2118a03615687323ad44633bb8f7e69485e2678408f38b8bce0bd8f0a38d8c66936898e3028c0e3219f0a42e836670d4063018891627684ba18a801a03c806224589da2c1808e4508a0a1538461023c08e022813e) (ReplayFast.packedGroup 6 0x776878e0ba80a631e818e01b908234b43d319585960f4836e85082278529dd2089a07d0f4df567d79d820899f250aec2ba5b94063006800201884de011433320c846a6a383410aec68a0d5836e6fb4063006806201140fb0a8a4d668740f30db9c55027caa22af92ba05040630cc801a000806238a84e603ca1528509e9a7ef80fa0e19c8206b809e0d59f5503ec8920e1844272081ae75140f304d80020cc801a0188e2a35e80f23b880fa027a5da68e8ec60ae83d229d924e20f832e5cf43d326380ee02e9a2d0aec1526f9868a31d83d22e68d2e4a0927e497922a1828c3a11687fe14ba536195881670aa3326f4409f04b8136139809e85aa48a9a8409f765a5da68e86ae1128ac2263809e29d82ba1c6409f29d82fa1cfa53a0ae809e0ce833621e8b563b284f50aecece1688f450a2dc2a72184426f440fb04b8136139806238a8d7a06b952a68e8ec612482ba0a2865e25d8a7603ea781197cee226388e6243865e1f29be61a2865631d83d22e68d2a4a0925e30e881670a8436703428b3b893226f9868a31d83d22e68d2e4a0927e497922a30e845a33087fe263828a243865619793fe1e9900665a468b7a59c7e0d49f5114bcf7e14b9ea20e1a149197c9aa64f46578469c760db9f4910fc65610f9f5a10b9fc1195dfae84284367d140f304b813600084e60cc801a0188e2a2248cc603c8152112898e195952a0ce83366838b562db8eda03287ee29e8eb6a78863650946570be952a0258ede4b1911a29e9971112c41a0be952a11292123b792c668b8a06446444b027833a3b68c85106d52a89d8fe62829a0d03cc002139801a54a8cc6224812e04d83320188e2a106844a0ae80f20a2897620b88461fe817e6778a2a09d97823b485321958aa222782a22d68f4a4f8a2d9195ca2a4d8a3ca2f7a2020a785690a2e59e26387ca5138b662bf99720a2827607382a103cc01a000806238a81ae03c8aa22ae8abe24281223f6a76226341afa6c8976aa540f300084e600683320188e2a04b8136224844a10680f23e5866103cc002006806238a812e13984926f983d20cc8136224844a0ae841a54a8d7a09d978203c829e2b18fce06b89769e080fa29e8636152843678d835270a454b7d49e1a0e09f3106bc276263890e88081ea0758a8103cc01a5e0827631d9dca0a88aa63f68a0a287a60221e863626392ea23980f234a928249fa28a42d922a1168cbaa5d907a06281ae75b44939288096602444b89da4a2112a9b225d89f5112dbe6124843f112843e7bc44938409f460db9c71116cc7632f8e5a2ec9e95106d52a0a0a1f249da9e20ae88c205f8a0a287890a88099720a7a6010ccc0020f9841a0f981120cc845e8ca9e063f84063018a1527a6845a12484e613894727f49f560d4834e720a0ba01d862603944937ef9b9212484de51c854a7d586560d4834e720a0ba01d80ee210886a0cb91ae28a465761a85bb0d49c81152e226a06449313a8e2284c9b9204d854a7d584362248c560d4834e720849282e454b8cb8c0e89a9d4672080a223a93ed116c0627a683e69388076720845a1388b22135445b7209e9a0cc845a135c3527d540630f6806112ecb1e5864063018a5da109449303d80ee3c68f3266d441b1388bfea1343330f984e9018ce222ae8062315a60e3138c420cc841a0beaa7613984de22487fa054c1527d69ef21109cf5106db268c243332b08aba2a98c9e0f98961018ce2262c833200e82fa00a80ee4d4806201943330cc83db13980450ccce226c995861094153054979a10d9d490add1c282c41537f0844e740406301888ae7a3835271d406371e83527a4400302680022bb9c41000c152026800200680622bc914e80b82b680a8da212e8af26d098d632681120cc813e04e83da739433380b82b680aa26680d8af26d0833210684910ccde4a80b8b9a2bc9b4235ca5fe2aa98f20a08f6e8088ac601c89068b3a02644088ae203a6690adcc020ad8af26d098d632681122768d720cc813e04e83db0f682823e78f6e23143332bc9ad28098b2629aa2710adcbce1d64153026904a018809a0548e3e25e8982261800280a801a3569b4280b8af2124a2d29f3a0220cca03615482b680144936358aaa0a0865e4a543333ba8f7e0cc91f26a8441b635848a66c9f090ccceea3df9a81054c06205480990adc36a0e59f0a1069c35026c2b650a809a006800278883321f3a02d0ccc2b6006806200084920268ec6788a02e2d48c022f38c62238833229d89de3cf9a763a0a02213589968098dae19544d7358a63608a8549026c01a01880020ad85ba35581ba3b18d4a34fa02a124a02e135884a026a0363ce8f368088f7e29f80f670d854e2058e7a76845bb00080620ad801a1248c56026a0222d488e21c8800e37b939a34f8c4a300884a80d92ae150a0f9124c68a63585ba1229f0a12481123268b525158d6e35c83da5f0813e265a02689c99b2314a0291a2cd5a16ede4a635a02e2aa906a16e90d215f868a)) (q (ReplayFast.packedGroup 5 0x1f9844a124809a00084fe04d812e00681be7888d72331883254a82ba03c88620cb884e18da46203786660928eda3b484562fa856a0c0a3ca8c28895115ceb614f8b66015a21e067444b000899e26587e60268456112849335c9a3a976847668b445f11798e67cc445f11783524d99e75117dbee0d39c55112c002006846235c844a3609e9a16e9f55112df5a7a78352721404f00680020139e22159844a84c8da284b444b36b8dba850404f026801a00081be0139e221f6844a11e8d7206e845e31490fe0c0845a124a98a84c9fb683fa07a32d865252f449375794c9117c426006444b000801a6c9844a1188c523119c22116d55654e9006537444b112a136360a131112cd9636ba15106fc1be0f981121178fe287c9e05013c002013844a35ca272746444b000801a02696161128461013c002006809a62c8c6a112847e35ca2727a49f4e84c9fb68459d3e01c804d112c40e9769a3a2ae847624aa2727d3a13684c9fb674f8d822fe8c7e41ca331111c00213f809910ec62a03c442f14ca69103cc54a03ca0b60d39e950eadc9665c400300683aa00043db01180190f4d29255a4063030a781000c00200683da018433b0f4a11a2069c750cac33a0ca43d3203881271f436b6cd9f31018c36a00083fa0188d5a13a436b00680020f6801a000836a01843cb7508356738436b0da8d5a9f48a727888df20898616109439784b9e920e19c790dade220da8df20ae84263b199be3cd8a7e03d436b37f939a3558d5a7888df20e5aa9606f84260da9e920ba84b90dac4ea04b80760f2a5d20f491de0daaa8d0f4d61a2c79d1684b43cb039997200e88390e5cdf20ae436b03c83563ca8f160cb9f566c1806628a883663c433b0ce9cf610b9d010cec44610e9ef10cadd367d184327eb42eb78d9e1a10c9ce103cc0f215240637888061089c2267a59bee0e59e75089c2260df838271f422782d8386715418f8519fba1109d4103fcfa634ea3cd03cc36a0d59e7501bc33a0cd8b56007a2e1018c0620bd80020fe808aa9e9472050a21e010810a01b84e28b8882a2d58b5e0cf9f722ff853203c80e6075862603e40f300083fa02283ca8ea80020fea2928b7801a8b083d2153a6fa3bca0b603c9f3101bc06202280020fe814204280fe0109472a9ea4e200083fa13a80028b0801a0fe808a0bd8d7a103833209988328caa2de8a4a2e265c8b5e075a5e214c832a871806e8508226846406f3ba8c26857a1267d79fc6821a156) (ReplayFast.packedGroup 4 0xad804e13c812e0ca91962ab8aba7dc93f1032cc12033899626787e60ada7d20cf80ca00f82fa1b88ede99391363f788462178aa62b0877a8f38be9027c09a0338002265899e1f982b601384da11c846e465a20602740cf000809a006804e0ad852e0ba8c1227ca7d20cf86e23b780ce3f78aba32494750badb26026801a01382b614b82fa000809a13c812e04d82ea9a880b685a80ee29e81d218692c609742eb0ba80990cae4a21b798090badf72106a83e1d882250adc00202684fa0068002112804e026806711c846a68e404f000809a013849211780660ad899e219845671342b7006862a0ad8dae7a69f560d3a0b9019c45e01384920008066267886610e4067117804e026854a0f9813604b84f6000806658784620ca40670f9812e1d88456787961e01986ee23040670da82ea0d39f5601996bd117c04e1178491152c4f600084f2026452f1368045117c62a11744f7026804e13683d9124c0020069e2212484bb12e900a3fc96f512ee4425bc44930009e221218019118c0ae039a52a23044571d880f1013c002026804e13e444b1189e22105c4161129a424009ac9112d00e29841bf06f9002405954906fd4d63ff94ed013c04e000809a2678996))))) (ReplayFast.packedGroup 2 0x9b304a7f6026833d019c06613e40cf303992d032df7285a409b00c857e19c404f5f697ca3fd97d5000c09a013813e00084f202680ce12480ca18a9bf9033c49221480cb013813e111409f1839905013c09a01383fa0f6404f000809e01380ca027809a0338002))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,34421719100),(1,4457767540835573385),(3,108628),(6,67174460),(17,88193),(19,2328765783780654112792),(24,27694550671),(25,9024342667125415),(27,12530343825061),(35,4548369567645762097),(37,34422222495),(38,17624309782183),(39,67207863),(50,9023580439924361),(51,17074703650469),(52,8883530000294464),(56,13833189533829),(60,15967658264636),(62,9023579226714772),(63,17626205108409),(67,115353),(70,1182790753762456314403983),(72,8811238062109839),(73,6556273527832214),(74,27702433451),(84,8385585185585199),(86,7297278595907215),(87,3735818307338051204),(89,31453437099),(90,4476028847214119064),(97,16518489890865),(99,4295601320978577455),(101,13288408702637),(102,8354737942796425),(107,16589491084937),(108,39917193),(109,6768205737049151),(110,105667),(111,8881880741773937),(119,28636689046),(134,93843),(137,15967657726012),(141,66444513),(150,14864787777672),(153,17624578473614),(154,8460289180005001),(159,3681703570264342592),(161,3501068108042411657),(162,4293417964946873864),(163,34020383934),(166,620105596207973013126991522),(170,24473325215),(172,59085505),(174,15965241806908),(176,8742247068402241),(178,8385581942858287),(184,33349817032),(193,34016172191),(196,7895333312963145),(203,48574089),(204,2365477506235143898246),(206,8176261616931388),(217,4548370671457075824),(229,8177090023170108),(230,32405557953),(232,20486200776207),(233,10492578945065515),(234,7894517018079364),(236,9023159368961573),(238,1144918902468562336425092),(242,8174063393459726),(243,3699788615755828356),(244,13767289101321),(248,2217903236985716821129),(260,5992769762910767),(261,4548370671457075825),(262,17624179760295),(265,17350652952705),(267,1192328116904623322245266),(271,8386960118282287),(276,54353567),(278,4548088092666167920),(289,8883536467657328),(298,45956761),(302,8883536467657329),(309,8314933757364745),(320,11429480527921),(323,34417761951),(324,15964965992497),(326,4088545417140809),(327,30115182232),(345,8882984555971184),(352,302628881540954731460433602668),(353,67202719),(359,52500105),(361,16808968735),(363,3898512427521494678),(369,25549696675),(371,14525359287986),(373,25952079001),(374,32128201383),(388,27297354648085),(402,59070536),(403,17694792733395),(406,14459190201993),(408,2365695228162574212254),(410,14183095639049),(413,15143155610249),(420,3104046136590369304),(425,16522789568561),(426,39919241),(427,33483513019),(432,4439050419108933282),(438,55399466),(445,22457692297),(447,59070588),(448,8777841879618180),(457,7433265167522312),(458,65352339),(459,1173032064096485639229464),(462,67224201),(467,1118157381336402264632),(477,27968494750),(480,4511584128113225),(482,8878989949305398),(491,9020485775725188),(492,2256065247200976952),(493,16518358590126),(494,7259952758678031),(495,14664679900313),(496,32126883471),(500,8883534307066414),(512,17072550654041),(519,158749443360238033407196039224),(520,3876132708717081),(521,8738254339731993),(524,34422222511),(526,6836922118378628),(544,3501490389229839492),(548,4548369567645762094),(553,4619581082105331772),(557,17073763355273),(559,17209450116247),(561,4511354648416826500),(565,59081403),(572,1182775346340869467673),(573,7444210364093853209),(574,4547101281371875912),(575,62486175),(576,1182384384219665763208324),(581,15965241767985),(585,14458119876249),(592,6867998037942250040),(593,2256065243031828024),(601,31998188233),(603,32400841414),(614,8459669884412440),(619,16455825729186),(622,8458432923353681),(625,1182775522469694706201),(629,15967660887204),(632,55918233),(636,62738063),(638,9059733204205721),(639,4619896645981653120),(651,9024618902173909),(654,34410422447),(656,8777502049010850),(667,16520107311697),(668,32124522121),(675,11689679224095309),(676,24869412489),(677,7262022797377039),(697,16524813635749),(698,8312872173068837),(701,9024341457063577),(704,34010923693),(714,25684168335),(719,121509),(734,1182631125189779562544),(743,31327588998),(744,17349448422060),(745,3662869445675231742980),(747,6201803402137125),(757,6635535097712138320),(773,4620071603609303087),(780,30115967041),(808,27295046827),(817,8883534312603777),(824,30255718093),(833,8670226777215638),(834,17625670315673),(845,25166390008878),(848,32408182473),(849,16587612308639),(855,23380213668425),(866,29039080084),(867,12885122160547343),(868,23381431069204),(873,302803951645029260378009648),(882,7660102774241140784),(884,12956179180855361),(888,4620499048849588956),(899,8458018991940160),(900,16317849117384),(912,4403690527253647421),(919,17419647444658),(925,4619722306284252834),(927,16524544678060),(931,1996037905285858529926),(932,32397679774),(933,2364395797137394003503),(938,16450709961871),(944,33474577071),(960,6777925770117415449),(962,9023791301229730),(963,17074301029553),(988,2310249386641492024),(989,17626204841147),(1000,7261198185168911),(1040,6363594879814129756),(1046,8918237114631330),(1051,4620604877784077000),(1055,26746521410603),(1057,8777502049804450),(1058,8738254348124729),(1061,2183724109747746871),(1067,33480344217),(1068,17205418351783),(1071,1182775028582410907161),(1072,8882986311865036),(1074,785376304128700459016),(1077,4241138667688122010),(1079,295422652465552198423297550),(1083,66446019),(1085,1182775344622614114324),(1091,1071787896534285455880),(1094,8670227172249238),(1112,7259958248484879),(1113,17626208264425),(1119,8883537141147848),(1122,12991844585877581),(1123,32397162143),(1129,8737565265920537),(1132,129785),(1133,34407792270),(1135,109210),(1137,7895335332790303),(1141,4265295665724476),(1147,2996110820124686),(1151,32405560001),(1163,31856085641),(1174,8880641364999695),(1180,12850007319825454),(1181,49108127),(1186,67224148),(1194,13378667591008827),(1203,32002907853),(1205,4548087268424084080),(1206,9024342274187465),(1209,4439297467235512457),(1230,2365623385046991337122),(1239,31734471363),(1258,22280832846357),(1259,27017947271),(1260,4511953470075002027),(1261,65389246),(1265,34410413710),(1266,23126945889),(1269,8777841881485974),(1270,17625667179192),(1271,8775160610521762),(1272,64073941),(1273,67204767),(1274,34426176159),(1275,7638342180358),(1277,17418436305570),(1278,4042487292420735057),(1280,2256062974621686345),(1282,4620461316474221204),(1283,17624184224910),(1285,9022893382786722),(1286,50677401),(1287,32128199847),(1288,14663335101593),(1292,9024339443276967),(1297,8777841879891591),(1298,4406376756714057),(1299,28104034969),(1300,3176526907431739439),(1304,13378666515169851),(1306,16518897294385),(1310,4566420392318436514),(1311,17001682408639),(1314,7895344994361928),(1316,8741133568219721),(1324,17626208522433),(1328,26218151055),(1337,8599510254410288),(1342,17209454072986),(1343,28362481289),(1344,15971281565745),(1354,67230931),(1363,8425382369387182),(1402,9019865961660476),(1408,5769119446458726447),(1423,4511353542591983236),(1432,31327604361),(1440,108180),(1453,14045668520580),(1458,66445997),(1464,28103225993),(1466,1163698193149439382459524),(1473,188203),(1476,1959036856861661084696),(1484,16593392080073),(1485,30916562575),(1488,33470902431),(1489,17618138390189),(1491,4293630721252155439),(1495,16587347030189),(1500,12664958429331),(1501,4265087228740127),(1518,26882151046),(1520,1211143742593697291271330),(1529,1155105334888185755191),(1530,13081173905055),(1531,34408840846),(1533,2255782325351905339),(1535,1568980704744424811825213),(1536,26883461766),(1537,29181161609),(1538,12185803234954),(1543,3465178943475184158),(1549,34418826957),(1559,24869933700),(1560,4474758904823168536),(1562,12186880646793),(1563,4638583951253143729),(1575,2069175407332450659870),(1585,59082427),(1586,33483480735),(1587,310076433066994231655051324),(1588,9022893383573154),(1591,34022480092),(1592,4548085891218063918),(1594,33471413913),(1598,4476030498631123502),(1599,2198483185216870440456),(1601,34410426551),(1602,31991873166),(1603,1959036858786611754014),(1604,26213925441),(1605,17626190929063),(1606,29488588799502),(1608,610339731838715503605279),(1609,2038411621419466262),(1610,3825926647516031552),(1614,4186245950955882521),(1616,2328331109514275226158),(1617,17212950019249),(1618,4511847916963993754),(1619,2217904610207278096430),(1628,30115183768),(1629,33461973652),(1630,4295746193206367394),(1637,4564939341284840580),(1640,31317642895),(1647,33484301001),(1653,2328621102753317699638),(1657,1182799977204654135915670),(1658,2328764796423772602426),(1662,2310300989856180420250),(1666,2310249383822924361),(1669,17625656942745),(1670,2143357926891024847368),(1672,17211727897774),(1677,26894234249),(1678,34425134270),(1687,6849983638756688443),(1711,3969724634148972676),(1716,9023722183040204),(1724,6839052829267076),(1726,7614278859041929),(1728,48053913),(1732,31999229111),(1733,3897667040111047316),(1734,17350658477780),(1735,4475784486135107734),(1737,62496963),(1738,31320526479),(1740,1182775028789914136631),(1745,17069305291369),(1771,32274473646),(1772,4618735557663551496),(1778,4294759441364491396),(1784,25814908441),(1786,310057506562612858984886294),(1788,1182775345449262936119),(1789,7329630141833767),(1791,4476242710562439358),(1793,34425134283),(1796,3396511158398372583984),(1797,6415528092789809),(1798,2236369509554433113231),(1799,13357122403989),(1800,4620463313242916002),(1801,16662251265698),(1806,34422224543),(1817,4293630996130062383),(1818,2365749274455447263906),(1819,17273598858895),(1828,34416721055),(1829,23530651268),(1832,8456226908430872),(1836,17065815605809),(1839,4620600194898098214),(1842,66447035),(1844,1182792796278001277466),(1845,17625668504248),(1847,600601122867312135287616534),(1850,32400839310),(1855,16385488820934),(1862,8177090298945596),(1863,3429221057035267631),(1864,4042415408353941543),(1867,4331349471951634471),(1878,17618274960543),(1881,33619829455),(1882,17349554258497),(1885,27026076295),(1886,22962928652814),(1887,49901215),(1889,65352342),(1890,65355417),(1891,59089049),(1892,4293912471106777135),(1893,62490254),(1894,8877339876557336),(1895,4406372997044809),(1897,4406372993365559),(1901,2256062972603166775),(1902,9018486444548647),(1903,8456227713737246),(1907,17143546867885),(1912,13769681941001),(1924,1173364539139404697521248),(1934,25854794043959),(1970,32400841417),(1981,52265625),(2012,34422227639),(2069,8812473799223432),(2100,4548441589957095087),(2107,4565396740944779938),(2143,6777926045398510136),(2156,3520983056262148),(2165,4512129939542990498),(2197,49903267),(2313,34423030479),(2315,10915271776427551),(2319,8918855591237829),(2337,13238136268435511),(2351,59078292),(2384,39209683460),(2417,2365659270283100475448),(2427,25855734878775),(2429,32404512457),(2434,65631907),(2438,7613593002780804),(2440,53835417),(2468,4548370807283344532),(2473,32400841358),(2474,16589230792334),(2480,4638583952465035441),(2489,8882977827226161),(2495,8881057728362565),(2496,33618242231),(2497,58769484),(2498,39884824),(2504,2365695513004939504798),(2530,16317309628629),(2537,66403993),(2551,1182775521852833964088),(2558,12804940923453),(2559,1118157804649053200440),(2567,30917873295),(2601,66447585),(2627,28368792755),(2629,2309826278006493744),(2635,23376050819604),(2636,16383207119502),(2639,6849983639568040508),(2640,4367979984651125922),(2645,12531010440324),(2654,33483486903),(2657,8742242756128865),(2659,23396695183),(2664,8848419869525154),(2666,59078165),(2669,50687641),(2680,34424347835),(2686,9023579097749130),(2691,21319292575263),(2692,49888910),(2700,3970004593670434436),(2704,109215),(2708,19661703626254),(2712,3428939588905229862),(2714,16518489858606),(2715,16386830994574),(2717,53565603),(2718,53577388),(2723,15420593617996),(2724,2365749554759779562639),(2725,27694538377),(2726,66421407),(2727,16591650660033),(2732,16524004139705),(2733,31329710729)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ec396103808e00084fe28e8b3e144854a02d807693eaa0a29e829a0458492099a22638e97c61969a8a0908ac203e429b0e580022cf808e0be84fe28e851214b808e00084a62f6a836337829a104456716a85ad152d5026d0452f3569d9603c44ff023839613f852e02d952a20c8ec693e82ea162452f02da826140e48a93e44ff000839613ccb3e144439702382fa00083963769d9613f84f20e5808e0be80023769d9629044ff00083963768e0a2f0808e15286ea16544f726e96ed0e5c0020238c0e1b18bc20be83967659c2113cc0f210943972f08c820a6433b5aa94925b041bf0e584f606f833a69c44ef1879cd512ec2fa3038bc2a688c61129c08e3d59a8a129952a20ca5de6309166282851202d97c5129cf560238002320849e0a68fde9ad8edea0a8511105de9e738844278d432b14b98c10bac0b629f8e8d0a6cc120be8d720a6411f2818a1e79e408f02380020478dda3798415066c61ea92411f000811e06684fe105419b023819a1298001066c11e0008b3e066916613f8619066c0022cf811e0ca861a000811e0ca819a2cf843a19780760ba8b1e1a9419b2cf88d206684390cac4020ca84ed129cc82430813e2e84487159848675a8689121c6565a1445b6999a726a4893a6a9417705d845a402a985116d68640396f1047c11e116843f6eb8001047c08e000843e121836612988da1e1863210ea4fa01d811e00e89ae11544a74548619121c48602380024548415121c08e00084a61868ec632090c21219cb5129cc822f68d0e52c8ec62b9848729d904510fc002023843e1058c021b1443f00088d212180020238c8252c843e34344873b1845a000808e3208bc23008d762448e1287f885e4118d0d116c0020238c825e186ea35c8d6e1168a3a1368ba234484860f88002a3092da03d82b9121d7860008a3a13688d2346445b32082f62f697c1105c36618642c369593f9020ca76020886d047c0f693e8a7602e886d023c002023811e2ff9add047c0020238c8e0bf84160a3845a047848e47e91ca3dba9e29768ed23b681161858d020b0445b1058002023845a0458ec6a789add116dd960bf98c21858ed23b68cda11644170008416000808e04491fa8ca8a89116dade3238d162f4a33d111c0329af443f18a9cd510dcb0a54644170fd808d104c1166308eda3b48bda0bd8cde18582c308a82c253843e312e84850f3c92251f87f299e408f02383672cf80010add6065869006589428f68ea2c604541bf36e8d9685141775a296fa40496ed045c4160d940f393798c1023c0f210e8076186811602380021eb81760a381be0ba84566c1834a6bf41bf186843a2dd86c680581be302865e53f9aee6d09b9624b87b90a3c08e03c878505de8162e7817506fc6c631a886a6ad40f3045800210080f22f081be8ae8b6a2e08b7e7088f0d06fc002045840213c978602340f30ae83e203c415304c83cd045c152186843a023845a023815210e861a0008e0605d80761eb81168c49c2d045c0020238116054843a1868e0605d84121f4417701d84b212b86e6a05810aa6c9e2a05d88421298aa22af86761e14153000808e3828e1613884e60ae80f2746876210f8b1e51980766c98f0a3f98cea2828a1e51c911603b411733c8cce33d8ce6054843a186aa76a9e947201d8b0a88780ee9c38c42a508116927a379054ce0a03c87620a3408f054808e0ad810a000843a1868bc201d84362e79b26a6c9e2a21a844606f94fe01582066ad9c221b14447186a5de45942b710484b20ad443702ba81610482b50bac61a10e9b427c29e4a1158445023c002054861a3819b262f085021c882ea10d84c6023933e29044377c29f8210da0310bac89230f82ea290472300081521868e066c9843a33c8cce33d8076a9d947203ba9423b498c1140c152000861a3818502197e0266fd9f4d186c9167c299b280a4503054843a12c8002a6c861a24d8e3a315842510ec43a1409f09186ccf6011415300081520f246173409c690f2c40213a415319781521378002382986a0ae415305486160f282b765398fa97782b50f2c0023858e0a1869d1a1c888ea0f247230008e0a3859d1a2c7946666193f624a9c062244617185865d1a2d0025bd465f13f8001195cffe5a444ff10084fd185c00238286160f2c3ca73d46170008e0a38582ba01d9d1a18688ea1378b1e4da86165b3461b7d6a1460d59e9d185dbca9aa804205045bb69e9a7e3fd9a71165c4b61064577928a7d20b2448b303928d026c09a2ff9f7249e409b12280990b2c2ca71945131449e4a70d838680a454b6689d9630382fa8c28f0a4848482a0f452f3b79915112c44a34244f72c78395124cd5a22444633d5a75102cc0b24b7445faad985e6ad44131049451116cc5668580f5112cf123c88449115cf1a3cc985e112d1aa1c044470d3834a801443b1408bae79243db15d8652669436b0d49c8d06fc1be116432b977847a90e42eb2e28b8251b945e40194650add8e2650996d) (ReplayFast.packedGroup 6 0x88746cf05290dd19bc52e85345cb172982a1ae9951172c6b6627416b4148aee18a860e189800a5e19916a298762946855205a4337589964ea839701008e69a00841671729619008c8d605980224dc8679059c336059463328f89c9059c6d618a860e05945cb13296ed0f1d7ce5c680aa5e941670f18b062a9802242c85ca059877d172cfee40e87ce56f80aa14e99821729a9114ed9da673863202a43c739b91d9008c0220cdc6ce0eda7a219b853a47640230f186d21b78336008467b04da3522888a1a283a3561b4a25604b96e9008e3521b4a76e895a9223db90d2997918e1eb802214d813694e86aa5ef92450f1c60e19e83c61b1c2d6572467b0f183f718995950f1c62a0fd81671d882823db867a0f181650fdc6c60fd87d70b595a10fdc6c608ba6fa177a94604f82821b58f6e99790b21df867a14f903a0038ff639983f51b1c6c6189956d1b1c6c604f84e61c78626266a946200a6fa1f4cad63fd8b3a1f446c718986d63db90b204f956e1b586261b147d3921873f4ee97a91b1c71e564956a558957e3fd873e9f693b90fdca323afa17e4af92d245692420fd86c6587a7be58346c70c6aa0e7df95b232d95c1008c04a00c802201086c51f3dac262a99da17299911ebc76e4f945cb1af831a172873d18cc632675475ba8796411cfc6be0c6aa611c8d5a202a96351b9c2123b7911a17546c789589011a9c0365ee469357195a257285f285f468b571900a570467739a8cb118cd6463ff900a67842571ac9d1d077c1de095863200da976a0d842f2d7842d0bac6e60ba465f30b9b45195c4ca0c685f27c146330978a7a03b802601fa975187c3022d982f62e28eb6158461b4a7967d17fc7060cc45db2d6830e33ba8b1172c76e7da45af1bba91115dd27a15d45ab13286b290c433323f833249d445b2b6910d0c7c5fe60740f340780f1080c2020c742cb17d82c90b0c2c2116406311b8061167cb8e35145974769abd162cd8a6c5411b0468929055c16e06e8155152cffe70443379288336087a421000c00280e452f3fb8001143c95259d450307f89a209c8a361f791ba2a690e223baa5113fd5960b7969100acec618b902a493802a29f84f3075a61900ac02a00ba5e113bc4ca13ac94e3498b7908fc23e4338b0d0c7cebe17c831e16444e30038e6274c44bb5658ff256444a71c58d7205b940d126cd7220c44933fe80a9122cff202a446b1619631112c7161439c922cb444717b962d10fc88a1f7893a48391ce22c44170b495b1104c88a24e99210ffc18e3fe80f90facf520d943cb3998ade85f85ca9e143972b7800d00ec1ea003401f007803e600401f6008446007803a02b88390d9c942045434394ea1bd0cfc0da432427f09f968d0ccdeb69db432b2c49be90bae76622042cb3afa4ed0adce66003429b0038227089a26d0a3dd9a564428b1a49749099c266090971d099c2d256342430b495c1089e8c62338d1d06fcdde6c9419b0b495c9063d5ca0b49595045cade83740fb56480cb0b495c5026d6aa0369591023d862558408316995b5019c95a59e401b00680030238082019800211b83ca0238066020846e27c9f729284083023806603089f203e809a7f48082032819a0638115066c1ae38e418f1aa82fa53f80760638212112a489063c6aa0be94fea0782ea2bd40fb0238066030809a7f4836614440cb023806602689f20ca409b023806627c8832023806612682faa078b562dc98d1020c7862ca877d01be3266654067023800203e806602d806e0328a7248ba26a85a9fd2306809a13e84ea38583ea0208892105818e10683821689d91020e48a03d808203940cb01b806603e808e89aa16a3048c1a02680ca22482ca54aa9fa06c892616740cb023806603e80b67f4850285a409b023806603ea26a30480c901bc08e01980fa090a269019c00203e81be066809a023a33a6eb8066106806e109409b03e81be019819a02384261f4809a0b2419b0238002066826601980fa06f86ae4a18e0a08984ea0ad83fe0a284160e1818d089c0021068e0a01bc4e67dc876201b8225099c19a03e843d066c066765808e0be80020668a4213c419b0199d96023800297684ba13c406703e8002019819a3799bad066d15213c406703e808e304833e00fa7d200082fa0668de65538266019419b02380fa9f480020a38dda922819a46d99710a3c0fa0238c120cf803e9f4800232081be0be8d76121826713b8e7506fc08e0be800206f93f600081be33d8cf203e808e2cf94727f4851106fc0fa0009bae00081be023848a13c41bf03e808e00081be33c8cf651c833e090cc120ca41bf03e808e00082fa90e832a6458f563208c1235d85da16c833e7358e5e00f947903ec08e03e8472765846a0be800210081be0cca7c633a947106fc0fa06f808e11c846a0a341bf02380fa11c9d960be81be02d833106fc0fa138808e11c83960008b3e09088da234887606f424303e83960008b3e1388226136808e1838e7e51c8341)) (q (ReplayFast.packedGroup 6 0x1a9409b00281968ea9ab2a7f813e7bd871ea3987861a58fee40e8fca85a82b2592966e026970107fc406839409b008800e5b096fa57189a228ca7be09c81fe48c917a02642b30ac850359396fe30b85f21d842b30ac8502591800e56884e258d458332d90429ef45033af800e1d68e66140865658344e329184e10acc2b2003962a5968e663af850317c9175138e7be22a923512ed0d60f743f75708ff2571439b5878ff2588425717b82550e5c00a40f97450cfc00a40c97450cdc5ca61285ca65686be66b42eb00284e616b423f002975d06ac4ba563419700286ea065416b1759d7629e9f2a6c486e5026d6c25be9cde588400b026aa9a00240ff2b48c1d008cace003400b0268b0a002904e33d80fd002c09a46c809a05a809a90380225908022026a67608f8b0a40997863a2876a00286962c081a9008c09a9038626a898626026a6763ab823e2c290265e1a40e645853e04b80221da8cde0f78e622c085de00387da0ba868a3a5959d0bae9ea3af8ace9ff82d6266423f0268626008816a9f941ab34096ee56f93724da96ba586827207f8616439a6365b3410747195bd026c106139a79618a809a5728106139903a1df86ea833809a0088336593967245a8b4aa94925a96196f60b583f5026c23e04184e6189860e04f809a06a95c656496c29bd8af2aa7839a7db858106acfee3fd81aa56c95be2bcaa9e0e68b327db95b656b89360ba41ab3fb877e1ba86963fd8fee3d4833e1388af2aa7839a2cc9f6e24d83960038e6606a963658c841258e41ab26881f63af850206a8b165a686ce582450309c8b165ac8a965a587de1409219138cff614b961a5908f82a83916a4568b4a4afaa5278e814605296a273a96cd0cfd58a55f8af2aa7839a7db95820cf9579026c106139813e183862608f8022177903a1df86ea17684e2571959258882d65bc8af2aa7839a1ce96d605f809a0529bd9138d03a1df86ea1a5859256895625678ebe0c682ca45692be97ba1ce1a484e256b459340e877e1ba85921c880aa3af960e5aea42e2bcaa9e45a8a9664645930b58a4655a957e55baa0e457915a22a92be003a4b22bf81ea398a2c9160d6d65aa833f104800d076c1da9b286d108fc106008862608f966e3fba7e62bcaa9e0e691fe9f38b3224d9656597965a0bad402003423f18980229f8903a9f98af2aa7839a47fa7ce2cc893659b823e60f984260e9402611423f02a9659041c62a04141f32b58a4a08f4107041a73607c970204182761b780220ba8fee14b833e3e08f861bba3c64f1a72e136a7665fa8f6671ba3ce14c840216042eb07c96fa0418136189aa4207c82ea1bb813e008877ea8484da78a966e86f8a262888a0ea84a7661b7a3c63f98f6671ba74a14c887e0ce9fe90bac10604d81f21b780221d9876e59b93824e2964a0ba96225fa85a907cc1069cd81f10cfcfee9e441f31ad810609d813e177aa4218981361648fee1bba3c68c4a7329cb93c61df8f6a3d981f22888a2608782a28f38a9213683fa1008fe69e081a235aa74a21f8c6a97e8bea1f897da6ae9a9e0cf85b91f8d00a5528229164c6b604f871e164810604f86b630baa421b785de1d8d64e00396f65b18ebe2b3895a9f746b7041a736041813e1c786b61d68fee3fd953a54f9d591d6d3ba5af46b7041813e008aa420e581363fc86b63d48ff204f8396177800e399a4d24b0911e3e38cb64d5935204b9af11adcc2e1b785de58a966659686772569b31197c99a55b87d256241071838105164d3ba6a7458f62b80aa6a642b34ee9a05041c1067db82b2189a6f90acc1067db82b256886261d682b30419f6e0ac95be0ac96f65bb813e141c48a5ae42b30ac82d6116d5c2295900a116923a04f8321116d00a295922692143239ef95b10acc6261c7813e0ac97d25f28ff20f142b32668a46080c7d2565410704196fa18981061d896f204f800e0ac9a360268c6a97e96c25aa865e68641a73fc964d041c2025bf813e189876204181a63fb8c2e5bd8af22cb8b32947873aaaca5fa9bf993a5ab420304f800e0418ff218987620698fee39996ee2bc8b3294789365af96a606acc360368459069d5963fc958d041c022177810659181a660c981a6098f5230b8e662b789ee4b0813e447a1a660841a7041876202a813e58d41071d886261f881060698ebe04f81aa62b98a262d989227182b261f41ab17781aa62698a66228e6695682b261d41ab0e5800e3d48ebe1778e6685f92c24478f8e32d95b1069c1063af85de5c697225c58f7204f903e9479711041c7e217787ee04f80aa00396c626886b607f82722c58ebe3d4a6e23998ade3dca17e06981aa1e392be4b08182456921644796be4d3aa5208085921638f8e19d81060c8850632b47ef04f808d1f8c022569802202a813e596476318987621f6cb1a9be476318985de2c683e2a8987621f3c6c656547631d895c256e87af3af8e6645d813e56c47630b5800e1b5cad63af8b1a3998c1e04f89991b4d3ae) (ReplayFast.packedGroup 6 0xac81de03b423f2c1a5ea0a88b86a55a691080c09e08f9d8a08095da0b6959908fc09e0af823e57642bf18a974204942b32c281d61da90268ea86268e9922e01d85950a2cf564068a2d097c1ea2bf8a661998626506a6161e5825ea8c91bd095d5da027823f0b7956507fca322b38581056d31a4c795e257995de87f8146a94815a56641274f2809f57b809e576812640b81fe04386fe0a291a61bf85a656641ff0438af217f82768f882a242281a257d86fe01181fe36489ce43e98be087d2ee4aa412702795da57b8af21bf804608785fe09d91424ac9c9211282a22808a0e573812602182be964810a231896a05e8fd29fe80c2305421f087809e57695ee1bf804608f82565fe81fe18082b25f78ebe2738946068a4be5f842b31bf81fe011857e5f886823d4836630d8649095d15657b423f087809e6f8421f02795da57b821e0438af21bf914e0a2421f0438af21bf85fe161972a5c9a7ce453800e5d2908a76d409f57b810e55995ee40f809e417821e1818825087d5ee41795f657b903e02795d257b86fe7db800e399903e4508a0a2bc804687389ce4af81a245682a22b08fde1a586ea0b2831a57341df08381dd080d0d218a81d68ea8a7e42ba83616241ff003864a1ff8225076cd1e233a88106ac8362158a29069c2da4c3419703b8745036cf669c0404f29b96a20c496ed002c04e00290261e18b0a1008769023e98e5309c19013c00a0139ece023804e00286e2036408f023804e1b7a9b69be416ba979cc1036d0321de408f023800a0138fee641408f023804e00286de1b2a9b6a7b408f01386de04f808e1638d7a0028ee230b80da2678a6e31aa0d6181a9b656540db01386e200286de04f808e16398ee05a87cd023cd7a04f81962678ee20028c2e31a81a603d808e181a0d671880da52241a7a6d804d065c13e013800a63b86de3b786e2171816a02381a60658a5e04ba5a21ea41a7002804e1b898ee05a808e1718ede04f86de04d812e0658afe1cc82a21e59fa5065ca560038e668a192d2490819614195bd065c2d60c8408f01386e2002877204f8d7a3b886de0f1899a2919e6a48f929a2f58cb655f404f002804e636808e591905e06581a65924197013808e417964a013800a636808e591819600298da417903e947860630ba5c5065c04e023810e55b408f013a736002804e02381963fba63a94787861de84da1a595965ab96260f5823d065c08e013905e5c0808e0138b1a57280aa04f96c5023c00a01398da4178b1a065813e06a808e00298da4178b1a0e5903e755a51e1a581da0e683f608f96965aa848a5a941db17b8c6a002821e83896aa30b96a506ac10e013408f06a808d065c00a0f5804d026c1da45b404f065964201381960029032a2b95be07f90d20029032a2b833e0cd809a58682025a8823f17b80da0c680f67169c0a49e941e92898fd080d61a4da937240c8a764f7943205f96ce17b831a0529cf107fd0d240c809a5624197065804e40c800aa2b95a24349032026aa1d065c04e434800a40ca8ae02687ce013819607f8ffe40c800aa2b82d677395c107fc04e06590d240c809a277800aa2b833e00381fe567820256b821f00285ee0369bb1080d3164c390323b193da49393de30895c213b95b507fc2d6065d0d240c809a0658ffe0029dce56341972b590d240c809a002a8ae0cf956a773878656384c20c6819655ea91632d823d065d3024c2956240c8a764f7943205f916273e409b0028a7e07587860fe8589013c04ea9082c6013aa4202682b20f8409b02695be138809b06587d6065809a55b419706582d60ac8459065ca46026871e0ac813e9f28201013c00a0658feea2b82c601396f6065804e3fc82b25bb404f065809a3fd86c64028fee002a89e013419707f809a002821e55199da5f382c61bba31219e81962838a1a68499926838255087c1fe002861e02684e604f86ee0baa31204d8196a84a7662838a1a288821e68380e6784a7ba265887e31a82c27709f3a835836e71744e707f95be138c0aa04f96b90b1c09a9be41ff002861e02688021c781fe04f82761bb82ea8c4a7660b1813606587722838a1a02f84c268380e613884e6002964a4e2962219e825659b44e709d82c604da76604f977a4f0899a5d8831a19ea7ba59b86b22659f65138c5021388606003875a399a2864b092d28849242364a7be08c960e93d9635138c99a1cf87d230b939e5d4976e13aa7ba5da41ff026a6fa02687ce0ac81fe0b587d600395c217d87ad0acc00a47941ff026880207f970a5c584e6026880207f970a5c5800a1e1903a13841ffa87800e07f82b2139c4e6138c5f21b542b39f9800a1e1903a56384e208fc13e55f41ff1c7813e08f865d059cafea2f8efd026e3aa50681d6002a9fe0659ab270b82b2a3987863f29d96508800a075a3aaa7f82b21e1903a3fb81966ac813e07f809a5bc853a85a816616385f2164453b14e9829164df068049d2e32d9d210acc00a0fe858aa5d8a7a))) (q (q (ReplayFast.packedGroup 6 0x708434700286150d0c00a94e433f002963d0cdc00a50543330029d590a1c00a0a1432300287bd0c4c00a87542eb002a0d90b2c00a83b42c700293390b0c00a82842bf00290590acc00a70741ef00281ed0a4c00aa52425f002a369095c00a98d423f002a5e108ac00a94842030029cad074c00a07441df002a3c906fc00a88741bb002a22d06dc00a2e44057002805502fc00a28680be0a4a25a0154183383968505cc00a0d0416f474911e2a38f99050c4f6a62814225396b9050e98a5ac412f33d8045049d6ca01140df3dba609023c40a01140533d8a60900cc00a0d180320308839012c12e011403f2bca75500bdfd6011400b00b800aa32937100bc02e00287961998b1a049402fa90800b014800a080802e00f90023fe955100fc02e080800a0508052557900e556402f00b8142023939500bc1ba05c804a98e802e00f8af297f80ea2d88b7208080523168b860508eb61e5a1aa731a1922059349012c17206e80de012897a06f404b037804a2d881422dfa565037c172014935e08080de0978ef9037c00a050805208081724d78b862d88eb606e9122037816e541950e5458cb623e98c68558682528416f05c935e080814203798c64e5800a014879605b86820608cb68e6a11e1e99531060cb860148b620508eb61e5952e060a06505bc05252d94ba51294a9037cb6205c81ba448800a2e180520508eb6549823e548951e53d8c2a852868263194a5023c0520ad9389012c0dea9e400b050808e53c800a01280df05c81422df8b624d7816e344404b023814201294f1023c08e037800a2df8b620508d1205c935e01240df023817241880dd023c08e014992a53a40df05ca42606e408f05c822a02380de05bd35e33e8045037c09e533408f05c8b860148b620508eb606e8b7e1e681de023935e73fa24206d816e9cd8d12a1b8fca037840249da0368149f8e1909499077c1de08a81722e180522d881423ad8b7e5338d0e09541df08a81720148fee07781b65488ff254741b706d817108ac17206ea58608a80520ac94ea3fc94e10acc00a228aa79097cb6205c80520ac81b908acb62228820205c805206e825e08a82b35ef9121097cb620508b7e34381722e180523ad8257002942ea34422b01494ea53494c651294e1080c172077e58606e4173050805206e879e0278cc64dc813e05c94f253a94d25338e661e094c64a78142027817253c805253a94d2399813e5338cc62e18b623ad8b7e34390668d294e105cc1de4c8820205c81de4c88052050809e06e906608a955216984a6501423f01482b6548422b05c813e2d881422df8d0e2e180523ad97be4e293560038c2e32d8e6686842034dc859e64441df050939604f935608a820206e879e08f97320ad8052050809e33193720778a466c989362c3923a489923644792fa83d82561e094aa148948d095d4a2148948508fc22a35581b908ac23e2df822a348805202781424198b6204f8d0e4dc820229181de3318b863ad81ba1e585a6095952e060951e501a19286b88ae2c3a19e48d891244797ee4aa94b5095ca461339356462854908fc22a34893720808a4604f8052050809e331955a549a7be256923e4a68dd108ac1424e58052050809e331937207782024198b6204f8b7e3438b863ad800e1039d965308a466c989362c392364478e664aaa1ae08a9c3a529422b32d937d080c0524e241df0508ace2b5953504fc13e011418305080524b5955105cd396050e326050818205c414305081ba0778d7208d41df06e902296180de2bb8f563eb8b7e2d8a3260238d16056802e00fa63a03a8b720148c5a10184027999c460e1a061023c1ba2e18b8e1e68b6273fa242709808d060d0eeaa69786409800a2df8b627888d162348775056caee97f414343b8141012c02e0128181050c15a050937d06dd83606e41432dc8b8e2e18b622df822a06e8fee0509836014952240394cd050c1ba00b804a00292b225a8141056c02e01288a24df815a4d181830028141056c0524039389014d156056805230c9345056d05e014812618a9741049deda4c5405306e815a0498a7e33881ba3b0805205cc1724d1415b06e802e0569b26060897229f862e13c4183012802e050800a4d1812601481736449371055c75214b405300b80522e38156974415b0498d7206e412706e879a1e7803e01298ea05c89323a480de1dd862ea2a81d6043804604f899e0498fca50241270028e9213e8ec62dc803e0d1812669ba5720fb856e3c789d5049cb7200f83464c88b7e01283de06d9f867c3843274340df51a809f0028047080809e01180de049827646f800e2b382561b781de57d931a4c795d2aa686ee7568ebe17d95fa0cc903a85f8e6657595f24af8c1e257894e45d818205641df55980df07582be576a9fe097a3aa189941aa6d81de03780760ac8a7a08f8142162804210ba2e10afc09e0b695f656682769e9a3e223791be57e95d2575a7fa0038e665f941df075a9fe8ea8626a6d8076) (ReplayFast.packedGroup 6 0x120817349d870605c44830e9957204f957e0a295963d482763fe8482562814600f958e06881ea32d8591120cb1a1c7828a56583f246f956e0f6dda600343a70a2809e55d828e45584e50a2c09e55d9302049958e0e9997204f81367259ca20f681265638f562c293023eb828a129843207743db0e9958a4069592291809e55d90163d58b0a55fa7be48e92260f68fb2398a0f655b83f38f899710f6c3a6562901a5648a460279576405957e9ef923e4a68d7a9f29ca255a8caa3738d26560809e4c09972012813601b428b02795760e9958a4058f562c28d7a3eb84c26308caa55fa7ca3488dce4a892429efa88a291800e0a295910e9cf5602795762c683c24089562130957e5dd8b42564439f3d5901a6378ec6232aa910c3c0ae01541cf2ad80b206f4093073809202782da4d041cf4c481ce4e1830e02793410c3c09209d90120c39306237a3e24cd932a17a8ebe9e993921a083ca45b800d073d31207393424bf833340c83310c3c2de02441cf4c4809276282de4c140930249386455936d024c30e4c18a56027934202493923fe878e0e98ebe4ca81ce0038ade39989c243e92ee697933643a839d073c3a63af932a3ae830e4c1809e4d0936e4bf81ce0e743a702793420c3930618080924e48ffa4db878e3dc800e0e993120eec1ea00f43a7027934202485a64e4430f043936d024c0924ca809e4d0936e043a8a60c393050e7c2d24c4430f2958e623af92fe1e389a61e48eae0b0800e4de900e3c092be4b088f68848a86270409302793424dba4ea04393120b49305005c09200542f39b99691024c9aa04f9a75005cab62ac9682153855a150809e0fe82f202483a60c39b426ce94e60fb86da19f864667c868e178801645c430f5a0854e15685420fe82f202483a632a830e0bd8ab626c8a9e0e7838e0e2835a13c850630381b60f6a26a0ee83be65e43db1c99ae50eecc0ea02a26a12785cd0e7c13e5a0854e15685420fe82f202483a60fb86da027838e0e2875668c83ba0e79b5e6d99ad622b88666d843bb6e183da6b688ae2199b890e9db726cf9b826d68f8a0e783ee1b6439f0278ab62ac839e191867e67c868e131907e45c42f35a0855a2ac8a9e2cf8fb1024c3fa5a085421538a16286809217385d20bc86da0fc84826d39b7a0e3838a6efa0426b842f35a0854e150809215c83fa027855a0bd8ab62ac839e19f857a0ee9b726e09b7a6d68e4619185aa0bc89ae8bc9b7e44a83a515ecb3e6d343bb5a0854202483ba2cf9b910f6c38e6e343bb15c83ba2cf9b690eec74219180168ba40930fe830e0279682150855a15382f62ad8ab226a80921b6867e2cf9b926f19b4e6de9b6a1d086460f6838e67a99f26699baa6ef8c4615e997a5078505024c3fa0c3968215380920fc9b4e6de83ba0d69b090eec9b226d8a1228083baa0fa16a21e45ab6e089aa2858a023d0874a67a459f0128055165c52e85945937dd800d163d25a572458724d814287d804d11dc2b200f43cf11d9f990f1d10a3b983cd047dd662ae902a3559086248811e0f141ff3ff81fd152de3202344f701ca54111ac2fa13d428b2be828910fc30239481b50f3cb1210f43c70f383c50c1c7a647391f65ff8d5d052d6d6571814a588414740da7ce00385922bc803e913809e15281a2943814655e860216396ae3fe89ce11a414716489ea027854a05185860c196c5161caf2913957e180803e0688ffa273858658d41471648af22cb8a0e7978146943a44e00789ea00f80869f387ca9ba809e15281a2a4b87a647d91e275e858e5b68ffa19a9ca5164c9ea9438af2415a6ea9f38af22cb8a0e7978146003803e06896aa5b091ee5b5458f27a8305152c9ea15283065a4454b2bc90565a3a50e59d8276152858346f800d152c9ea59e9d9e961967d14ec1a200f450f7789575142c6361bc9c99141db0a6c38f8a6c144f32ac8aae13c8e426e3450387d86a66f243af07881ca01540178ad8baa14282f20058b4e0eb44f704280c201544f36ef8ac513bcbc66c744eb00396761e99679139c09e65c41e707984b501ec07a03944e30b79579137c50e5a1406712c806606044b35a1895a5a2406712c81ee259806668a41ef07b968912cd6ee689896607bd686253967d079c5a212c40c707989aa07b83960318399136d7b6003446314b9b9d0f0d0224fa41730f0813605c41cf00f822279781ce079810a89180c6015404711880450d1c34601144c39d480450b2c2ca01143bb0ee8045129ccde01143ef0fb80450fec3fa0114403100804504dc13601143f30fc80450f9c3e601143bf0ef8045116ccd6011444b137804510ccd02011442f33b80450c3c30e01143b70ed80450f0c3c2011440b0c082f6075862e15744070aca7590fdc10e419415304e81510f4c4420f441b306c83950a7c52e856409b0a799d1002c00a026415f002815d0f8c00a9ee43d700286c10f3c00a0f340f300280f1054c00a05443c7002a7c50e6c00a5ba439700288390dbc00a)) (q (ReplayFast.packedGroup 6 0x84c88ea36796d287d892ea4c804e1fd9d8e03a4163001a02e7a6816208ec34a7d54163001a02e7a696620dea141001de9a6e4823a720800684c816209a9f56598865a850838282e426b6e4834e0d5a0ba09aa141058ce260a7898604380f5001dd460f99fbe8cc9132461844231f823a72088ea363a1420018d7a1128d328108bfa7d5400708e9c820f99fbe751a33244c9186363a142449a28a02780767a684fa0eb8d968568006a82885a13da11d001cd226e49f5612f834e82e832eaad816200191a90ebdd4623a83e67efa33244c91861108c7e3488d322fe9f5604fa6a2043858508ec0d60279c827a69d4602883ae08e83e604f9fbe4fb88e623aa132389899508ecfee0288b1a043825e0f9813e7ef8102110a33244b90aa08e8386053a0ba85082a60b48f2e09f43af75183ae112829e02883e604f9fbe4fb88e623a9ad284c43af0a78af204384fa0f9919e0f49fbd0c3c85a7aa81620c3439f3fb8b3614b43373f2a1050c3d2ca0a742cf0bf8f6e2bb902272e850e2f48336a1b414b1638ffa05242bf13f96f50a4c44a9c9426f01d810a0c3423f110a33223a970634d423309d88be0b342172d98b82343804106ccfde630849e7ca419f0f78672202417b30a8a4e207416f5a496520fa968d058ce1e3cb8c6904ec48e1259bfd010c2f60bf808d009c13e0028f7a5a1933e59e80265a3842614e8042003832214791bd010ca4658b8ebe2688e661e096760108aa24a7967e24f85f21ec404347682a2594826e2af8f527348619009d67a5a1933e3b189de08f800e65c813600980423e08f862c7816205b8ab201283ae431813905bd33e08f825e759a88e59f8d223528d3e208820266f9675058c2763b1933e0a8804a2a790c6015813b5119675010d33e0098276277800e40a8ec659e968604e82a20128a9e2a98056759944613a84de2638fb5002d6864cf852e002968e277800e010902a08f825e65c81360ea827604f967a04e9dde0a882322a99c8e759aa9606c413b40a8ec6068816259d99be155924d010d686277800e28c933e5a28042075997205c96525fd8541010d686277800e28c852e4cf804259497f659e8b0604ea7760a899722b0833e76140432b580424768b0659ea7be05b9235010ccb6150400b010965258b8ebe14b9686002825e65c85f609d83ca160400b3d48a4658b8ebe2b5933e05ea3c20028e6259d8c36633417b58b8ebe00385f20f240433de962e3af852e5a18ad64cf828205ca94665c800e0108e6617c8c1d016cc820774043059853a5a182a22a88b0659e893e137967e4eba8127e6a55500dc55a0594027010803609d933e0a4827607282a23a8802600d933e0169c9605e405b5a48b0659e8afe00396862a9827608581ca06782be59d84de016968e1099a09016c02600d9d8a759825e03a8486267805a08c81610afc21a08589b615e968e09d82be59e8b067b2a41e3d581650afd62e08589b615e968e09d82be14e816697d82a10afcea226d803609d933e2c282be0a8839e074825d15ecec64f5455b2c2813665c8276097933e0fc9c963d5962e012813e049839659e84b2048839e28089b626a94fe0f8a43e2659bb621c84e90e7d6862b484b25a28f562928ac60e788865a381763af85f69ffa7be39892363ec91d2972419302f81928e5453b14e803902fcf6e1c1a39602faa1114ec1a23b884265a48e66364a2124b081d6097997287382768f7962d059d68a14e8166150c13e59e453b3b890665a284265a1853a4f9997114eca4614ea7be988967914ed23a489857e921962d059d6922b88cb62288ff25948f5235e933e14e810e5a184b22918b0e48d911e04d8f8e05982b514ed6922b88cb63fc96523d48d7a0978a5614e968612ca7be48d91d24478f8e3988e660038afe07aa3fe279453b5a48cb62288ff23b896522c6827e14e803a00f453b3d4853a7dd450f4089c41039e816039450707583a9057c15e6f244f30b796a1130c08224f81065bc40835b680825b5448329d8f361fa8201111c52e7a48e267a943a7111825d0ccc25e07d81fa56842b303d817e3e8850e6f440db4ed825e03682d217982b21a695ca57186823fe8ebe0f2800ea3181ea771823234782262139c710acc276051803e06882b24e393764e091be4008313273800d036c25e03693260b4847656840db2bc825e1c2828e57295c64c38f521a086023fea5c20cc8a5a07a8eb2036a6d60c4433357095c6572800e30b83650a3c2d2097c09e55d828a56583325648ffa0aa93020a3a3e21c5956e097a1be17a8ebe0038a262b78e667de8946068957200fa9ad0ccc09e45582aa4c0997204d9c950aad3020e984820aa833255d42ab12082aa45595890aac28a56584c255c868255a869e12089de00383a64018a3213c902a844871255b956a12084c255c828a56590060e989de0038a3213c902a1a0831a0aa9f6113cc28a56595721a0958e5fda709130c3a64c08171120c4820279575120d5920e99302) (ReplayFast.packedGroup 6 0x80a834a7a54063015807e02583160308062023810a0288439018c07e0158096030852e35e800602780eaaa588e601883167a9a16257a80e62a492820b99ddd03ac3160ae8e1e0da9ea5030c31614b8d560308dfa37c9ea60d5866d025c05601f852e0258d5627c9f6237e80c3aa58439025c056025808e04280a210e99a21444097015807e14b809602780638928e1e03a82ba042a4a25cd980a0188d4e2aea57d025df6292880c210680960f341530f99e35052c3e670a41030f99fc9039cc7603940ebaa59c2ea6c86aa29e929e1f9886e0828aae06a8fc694a40e72fe8d29028c04206baa96230a9b238c8d4231380e5015c44a0158ac201f804294080860278505026cc762fe92723304057356a3eaa23844a02383b60ef809e044804201f812604f813603a80a238c810272599720c8814a04a809a05480564eb917e0b88cfd054cd5a8fa99720c88c22a23852e09ea716a6f8aca897856e177800e05ba1c6aa381061e284c26cc414b356815e09e81c20a88aa2975a60e0524103a43864e15a8562075863503ac44a01f80ea1189b42386950103ac44a04d8042725844a04d813e02383be0278112010807e65c832203a810225d8a7a04a809a15a856e4eb822a01596e2091883e2e7852a28a8bea3b681b5040cd5a01f809e65c844a04d813e02383be010898e5ad814e0a48bea0778fea12381d60408169053c52e386a12a165800e26f81d677740eb01f809e65c844a04d813e049808e0ed8d5aa2381d6112808e044804203a898e040917e0a4816a052e9b2123a055040c7f606540eb0758a7a4eb858a06f805614fa9bd039c3de077a2fd028cd5a1128e3501fc14604380a202480a240d807e6e89b9a2bca50a0438146961809e27a825e180a0c202995b256d95ae24e87de84f80e603a82928898c2242f95a103ad5a605f959e754869e844871a1689f62108844e80e8dfe85840e70439156027a17218d40a7043828d028c07e051915602789ea2c6827d01fc09e96181460438af2942807e0019036788969227a967a0288f7e59f967624e87de02991ea5cb8d2238b8c221468299029d0fa3579289028c44a0ac409345580f901fd036788810e05191560ff40732bc850d017c09e5a4400701c915601c809e043825e02885fa82e8092001a15218d805e5be84d280b84fa11e8466142870a841966e1a895c5017c09e01c810e09780a217ea0ba18d8af20248006854807e14396fe3fe82d2856805e57040a301c809e2bc8092001a1525a29156143968e5a48c2e8508c021a18c6a8558a6a4f882b501fc4d280b8006854809e02484fa11ea106403807e856409301c903685680068548d5a9619156027810e2bc8146788a50a05f82b20529d4501cc09e001a1520a780720cd807f001a1521cda02e37e84fa1cda02e001a152103847e11c84667519f567ef82ae029810205390a64289112182924a0e88b461a6832501cc29e001a1526e4933e3f28fba841807294a95aa0ab9d4601f8b0a3ec82ea56a960605f86ba2468436594407f3f2a52a3f08fba5a4800a084807e128a0d218889d101fcfc205f8eaa35589fa28a40734cf99720fc840600282bd01acdf69d2405f3f29d7d001c05e0fe8005017c06a751800601ca0ba0399c8202880920fb854e7ef853677582ee040a332820805e01f40e7001808a80b806a75182f634880ea1bd80f67d5836285083ee21980e684c85021ee40eb00183ee01ca0ba0948006022985e80b806a3489b927ef80ea85083627d580b66be81e65f140eb01ca0ba0929dd60948006022985e154a15601a9d466e48bce11784568cc88b66c7912684787fe1844073001808a80b806a3489b920e3838a0d6a1427209f560fb86f6a028c0ea82a26a12d8a7a08488421708a2901ac00601a8072720407f2e9912501cc0720fea02d01cc08a0e4835e8509f56030a81a086846901ac0060fea02e04282f609b807e85083ee7ef841e0278d2201c806901fc07e78a820602b80ee29e9b920e3836282e9f562ca97c69d985661f99ef901cc0060fe807e78a82f609b820602b80ee29e9b922108a2a348810e086829e6ca8fc612b406b0bd826e02b807e03b9e2aa9a9c2eaa597322a881c69d540077a6800601a807272080ae6e48b9e85083560e080ea7d540730e183760d4815101ac00601c9c820589e9a01aa02e023837a0d2a1426689f5501ade9a2a4806a85083567d582fa11ba4a2166828501ade9a2a49dd601a9b92aad830e8478bbe01da9b211784561ff839e8568e1e1a1a15698f93a9058c0067a6a0ba0dc83820d3815380ba1428cb9f5501cde9a01c8386850407301ca02e0019e9a8cb84d501cc3767a640077a6800680b8aea001a02e7a6816201c80062e7a14280b837a7a640eb196a0b901cc0ea001808e80b80427a68d2238c8072062815293e418b001a02e0589e9901cc1127878072058c0b608e40738478bbe01c8076015818a93e822e074a1b277540eb01d800680b9d463488162)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5906d00cc2560d1401f00c957a04b801e03a814613c403302895ae007802a00c812e2789b029e9809268080b667f4093007a7a65ab9b02278802a04b96aa0f69631007c01e5a940330248152024801e04b80322c6810e563915604989ea5e797a23fe872d024c706895847600cc10204b401f04b809213c809200780321c1815100cc09200c8476054409303a801e1c1a52a55e401f007965500cc01e037949d007c01e03a80f25a883c2455810e04b95124e9950a0898099007c0ba03c96a2043915600c80ea0f0812e00786825ab403304b85ea03b401f027801e03a80f25a8803e0219c96057804a2bc827618e8d7a13e9b4280184ba153808d007c13e03a80f25a883c2043801e00f8086455809235e8a5214584022cf8216725803249140f303a812e03c815e12a84e103cc0f204b80ba1a680f65ab96aa17a8ebe36940f703aa7a604b82de0a240f304b80ea0b79d8a55e40eb02895ad02ec09258c40a304b82da5a8810e04b82d255e409304b80f602e85a603d812e02e8ee24008d7a8f880925c3860205396a203aa66260e8f5208980a261c40eb04b86829989839024c09e8f880f604b80ba0248ee23de8d7a04383f690280ea126987260e980e39986821a791d502ec0f2052a3e261e812e5a8a8d602e414b455a3e261e40f303c9156043814903cc0f204b415f04b84ce58240f75ab80f693aa9da56b812e0b4810e0aa40f78f880f604b414b052979d054c14a56b414f0b7812d052c2d204bc09e59d411325aa52d042d022011410302580f756b80f30b696a103bc5e65e740eb027857e0989065039c68251884ce81d40c304d859d024c09256b40bb0b7970d024c0922789b0223780b758c83da595409302480b68f899ca0b7976502dc27617a8ebe02580b625191be69a82de5e540b767d82de5df40970378171024c092025809a56b40a331b8365026c03e06880862bca3e202699c65208d9206490fa08799a9026c03e06886023fe8311025c10e9ce8ffa5e5970e399803e0688d92884a3e24b0a0f65d9409307a8d1e9f381da40d899101fc09e18d407b10f81b9018d9be3528d3e0804057027a1c5006c09e05d91b200640433729201006c09e121401302790360188caa0108af2467810e097814627a8b1a961915601ea7ce00387c628f807e889a32a3568332004809601596c65ab95ca5c0801a02a405700391562bc919e05189ea0158ffa57196c25aa841259b405700391562bc919e05189ea2c680923998055025d4ae3938e4a9c8407f455807e3db80de688845a10b85260778eb60b1407f27a91562bc919e05180fa003818e3998ffa1f18b1a01594ae3938e4a2bc8de1015e1668648682015990d01ed156961806232a8af2467810e097814627a8b1a59e968e59f95aa09f967629581f601e40630108af2467810e097814627a8b1a961915601f806259e96925a3967e56a827e59d8a5607d8f8601ec01a4a240639f38061015c0565964063043825e05189ea105800e268807e455a5860108af2467810e097814627a8b1a2b680a657195b656b95ca3fe8b1222287de24e83061a088f6569a1721c8405712480f9010caf204b850d006c93a22287de2688ada1e983c5004c9ea0278b1a5b5935a5ac967e05180f256d84925b6400301f80620008012006901e40e80420158dea144405701f80620008012006901e40e8042015807a0259d0a0dd9bd1025c07e01580620008012006901e40e804201e8096721837680c409701f80560188002004801a407903a010808e144901e40e804201e8e1a0259c3671e87ba24b843a1fd9fd1025c1120dd837e10ea006a0fa8423b78522067407b7929ce27a7842a5899622581851210e85a6a0f990a567404335ea6c237e986e02e80a20e19c866f49c7a08f8149006c07e006401301f902a0064003015807e14b800201e804240a9f62026a16a004a97a152407b3d5901e72f9f623b780b606c4043015804202d807a7ca8095010c002018805601f852e7d89e1a73d903a0309f0a0de9f5237a8e1a0109f5a1ee9f4d030c52e7d88d7a37e986e7d69f4e08f83e67bc407b85aa26a3b78b562db8c1a03099462a98ab201e9afa159a89616d85624b98eb501ec0b601e80e66c6a415039ca6660140c302d85be16885b215785628d9a3063ad409b14b84627d88a7285a80b689a841a3b78c1a16f85a216c8a2a157807b0938079025e16a0048522152400301f852e00080960268dfa01f852e025809a40a901e0188d7a027986e028835602ec4467389e9e08f8151028dd42851a12e08f83e67ee409b0ec9ea5025c06201f852e35e8e1e3888df28589d5284f823e040400301f80960008dea025807e0008e1a01583160188d7a00180420289e4a5d3a0328098bb202688a222b9e1e80840a30d29ce27a787ba7a4400314b9dba000404301f8056023811201d8042018852e9a9850290a80f603b944ea72820e02eaa6e24c83de2ab86ae0988e1a27faab613b814d025d9b2) (ReplayFast.packedGroup 6 0x5bd85a68f895bd01cc10e09782d28f8930e01c40c7031825e0b780de01c96f6169809656f40733b8805602680721698041031c2823b8810e237916e062800e460a6229988aa2041878a3af85ea0b6a99e3dc95b239987a645d80fe130801e4a795c102ac2d6097409f56895c256c8c2e19d40930698169015d38e015407b0b7964101cc01201c95c204ba9460014073347a7ce3fb80022c680aa169814625f8225010c002003804200f81a236490fa4bb809a037816a4aa9331010c10e097800204b860200495c23fc930e003804201ca66201e4073097812e18080125708ff24c395a6036959e1a7809d001c0a602480720018cb6026813e56c409b010847501cc6820ee95a5001ca5a26a8f7a2bc8012001a78a01c95a609d813e8ab407301c80930ee930d01cc0023fe810e0978602004804211d80da5679dbe1a7a93a3e44057010805a11d810e097819a0174043043825e00b8042015819a01080020158072403810e09786021a580120248ede1be870e026800e0b4809f5699dbe1a0a0764aa409b000900e043825e18080120b495a65679dbe1a080e61d795b246483d64898c6ea4e89ed024c0721a5810e09780920b4810e0978a5656995a21a09095024e946003810e403825e18082d201ed5a2a6a89cd01cc10e09780120904057043825e0008042180802e00487121c1807a0038056591966a76d96fd015c07a003803e06887161c18712043825e0008042180802e1a58af24038072015a51a00790f604f96c5015c03e0008696010810e09786021c487061c581a201e800e01c802e4039672589964e07281fa3af801206c80863f28fbe3f18056286a90e79783e25b68d266d49b966db926619186d9015c03e072808609d8af286d83960d083e204896da28a805629a801d01ec03e2bc89aa296a7ce3ef8fc686d80c501cd00e36489ce4829c1658a919a1a0875d010c02e043825e0048002046809e017804200f82761c481a205485f62738581010c012046802e02780420008b1a063a4b6043825e04b81f603c80120468af2007807205486fa0539926040896a223809a60d4073043825e04b81f6004811a2bc857217d8ebe03b82823db8056040896a223809a53ea7ed010c012046810e0978b1a00087161c3818e0cc815217d8ebe010a4b600780564b38101015c32a25287de003a5a605e40431c38152004811a3488fca35ca1ee04088f2007402f010810e09783c2015812e07d8012046802ea2980722f48f5640886962bc8b1a000807a03c810a051818e36f80fa05380ca040815a095809226c8e8639493b25d681aa8469fda191a09903ec012046a8a601c8bd2398a1de0548f0673292be09591e281a8101015c02e0f0902201ca8a600480a657084ce0d182ea567402f00b8043a2982ea08d402fa2980722f48caa39883c24088696043825e004800201e8d22015811a04b80f207d802e05380ca040815a09581120078e860518c2a00389560108d5d032c272004811a64990e6007a1ee051402f000810e0978012877815217d802d01ecf563f6952a05f8f76077405704383c20048266043825e000860201c8caaa298e620f090222bc801240382d208da51a4ac8c6e348893637140030578002043805601e871203e407b000810e097938205784760324057000938206581c2015402f01c90220d184a610ca8a6042802e0a08af201282ce100a6f201e853e35a9b3e07141c31c18475036c05a0364197592966e015815e1a68002043825e1798012070938211d83c21c5813e5c096225b090020394057000815e04380f9000c0565bc815e0b7800206596fa057825e04988de0749701000c1965be80020499701000d6f2057800259282de6c0825d000c09659b8f5205796f214b81965be93820b7825e278820a04f800e5b08a320008006a4f842e11692f20779242a2297b20ce96d629e8d064a740035bc815e0b7825e12a962218e857206596fa32a80020fe9cb215d831a7c241db0b7825d065cd7a06541d31a0966d065d6f25be815e87082de09d825e45b88de003966e28c81965c086825fd813e5b0419705796f287082de9e9825d061c196051417705d84ca06141c7343889e10d4063315902a66f8ec629d94320188e9e1208b6a0db405b01ca8a62f490228ec805a8b141c345596f9034c19287f8181027c09e03441bb02783a506dc09e0ea413b027813906cc09e0bc41af02783f100dc09e00d40270278025002c09e0024167027816506ac09e13a419f02784dd065c09e12c419302781ed019c09e01941830278181063c09e09f41870278185062c09e109417f027866105dc09ea9a4173027aa8d05bc09e824416b027933d058c09e13e415f027968d054c09e58b414f0279651052c09e5a14147027967904bc09e56a411b0279689040c09e59f40f7027906503cc09e58140ef027871903ac09e0af40bb28ca54502dcb0646040a302781d629e82da362831ea66800e5689db6569409b3f28fbe0464093)) (q (ReplayFast.packedGroup 6 0x8181d6005a976177811a05481866fc4017002825e0018f560bd808a2c2833d002c01200280063d58b0a00c901e00e827604f80420bd804600f80160098ac6022834222681422658049009c04608b802a01f805a08b802a000801200180324078036011803a04f81421148042180816205d802601e831a0b79f060338055016c0063d5803a09d8b0a002801200c901e04f804201180162b1804a98c8995015c00600480324078162011802a00096ee5868806590404b004800600c901e011802a000822e00d8602012807e82c404b011804200a800208b801200180324078036180800a3d5804a01fa06e2cf8546452404b191807e7e8401700586daa43804e2679b621919b89011c04204f803a09d80060048032407800a3d58b0a1c48222962a57e67987c201a80160138045010c03a09d805a012803a0108056001808601b405b8ed8005010c22e00a8002004800600c901e0108035015c03e04f803a09d80060048032407800a3d58b0a0508996015808e129994a1b69b8a01186461c4a90e6d84057001801200c901e0158161009c02a000822e004800600c901e0098035015c03e04f803a00a800208b801200180324078036180800a2c284521c58142265805a83fa0c67f38646015a08d016c00600e8b0a002803e1c5801200c901e04f8452050899600a800208b8036180805a7ed865281e8302101405b190863e7e89f92015c3020b2807d011c6da6e986426e2403f04f803a09d80060048032407802a3d58b0a00f84521c5812a08c8ac6285813900fc0063d5803a09d8b0a3288ac60bf813e00a800208b801200c901e00d86026b7914a01281360a8806e15581422659b7500ec22e139801300a80020018b1a00483c200b816a4c3813e4dd97764d4403308b84e60018b0a3d58faa3a2822e00e9c422f4804200c80062c2804609d803e3d5830a049801a71084a60028142265a7166ee85324ec9fe9010c2de4da403f3d58716a5399fa8b1403b001802a000816a0b08035002c14e00e825e00f8002455800900fc03a097933205380063b8800a00bc02e016403b053810e59980060b6a7a6569402b46c8005009c2de586400b0b79665001c02600a82d2001800a00a822e139915600980c6000400700a802600282de56f9156001402b097803a00a800100ec03e009800a01585a600e80c6569403b00e800a009805616995a23af85ea3d4868225184da424402b102802900fc10e00f80023b18a7e075a5ae1ca8076010403f002810e56f8026169805500ec03a002a8d600f84e5010d36a07382a22a780b2030403f455803b009800a01580023fe80721698b1a2b580c656981ae902a3f600380a228192aa399801e4bc878249081728df9e72570896e02040070048026015800a09080a60018041009c13e002812e05a8056051803a24d80260579156052818624f811e0404027051805e2c6893e061819e04080261f9929e2ab892602a403b051800a04b805600e800200f805f052848a004811900fc00229180563fda7c248d8b1a0598026002812e998814e22a800e90280a900ed156052800a04b816a0b5825e00add861ca820e030400b015802a15c803a05a805e009813e061805600e802a15c816a0178026046814632d814a059815e277800e006a88a48d91d2762825e07e800a00f8a8e07f403f26f88b9002c1363b1816a01780260028066061819206080d200f81322478a7626d8399002c9de003816a017814a762825e009801a2b5800aa22923688486323e281ba052800e006a88a48f929a2b580ba1e8825e046816a07c80d606d813e03c81aa29da5b630884ca375403f06181920f880d100ec05600e9156026403b015802a02b809600f966600e868214b869a4da81a215c81d6078825e17989ce00081b658680625bb80e69c1406314b936a018403f00f966602d825e27899760039da600040b71a6857209d822e17980b60008ebe251858102dc03e1a0852e4da80b6632806340a806222940b71a0852e4da96ee02d92f6466875e83a813606d40b714ba6569c140af076802a01588de278800e075a7569dd8aa265d800217a8ebe39983da1ec965a254895a0a5801e4a79669026c2760a991be010402b8f881524c9802a09782de590805f455809900ac152017962a09d810e94a81561a584aa57f802a02d963500ac10e590916e0038a3205480561a08f525fd964600a800204592f64669601017d0ea054805e0b788de097405f43a93260709641015c05e015815603a80de09780564e3805ea6780ae974820a075977209b40af03a80de0978056017a99e97480ae082a52a0369626032964e4e3824a094a756aa594fe9e78aa203ba9b20c684c64a780f61ed9f1d03bc076974aa960828ec615e870103ac0de097a5ae032964e01596f601780023af85eaa6782760759182096a7762b28a7a5b1801e2548c361d340df01780560b796f5036c05603a805601784aaa6740cb8f8805ea678057455805501cc072) (ReplayFast.packedGroup 2 0x31a8c3604f8012001800a0978126267804e0078b0a8a68f5690f800e9e9a17a1e98171008c2a24eb80e206f401704f800a09782060758212005a97617780068a680120828a2605b801a00a8002041802200982da0274027002825e001a29a004802a000820a289821205b801a0418022))) (q (ReplayFast.packedGroup 1 0x2c282a202180528ee81ca02f84e5000c00a09781d6001a7a604f8016004802a0008b0a049801a041800e0248021003c01e001812600a8002) (ReplayFast.packedGroup 0 0x18002014800a2d0802d002c0060008282))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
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
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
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
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  intro h8 h16 h20 h22 h70 h72 h78 h84 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35573 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [61,55,31] (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u70 Z1137 70),(zp true [14,55] [16] 1 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1840,(zp true [14,22,26] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 17 4 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1254,(zp true [35,47] [32] 0 1 (by decide)),Z1254,Z1254⟩,⟨Z2022,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),Z2022,Z2022⟩,⟨Z2778,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 41 3 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1432,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1432,Z1432⟩,⟨bk107.1.2.2.2.2.1,(zp true [28,35,61] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2877,(zp false [9,53,63] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u127 Z1613 127),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk109.2.1.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3075,(zp false [18,20,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zu 63 1 [61,59,47] (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1164,(R (zp true [21,55] [32] 0 1 (by decide)) u22 22),Z1164,Z1164⟩,⟨Z1873,(zp true [14,28,38] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2660,(zp false [3,23,51] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 23 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1341 90),(zp true [47,59] [16] 1 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2052,(R (zp true [21,55,61] [] 0 0 (by decide)) u22 22),Z2052,Z2052⟩,⟨Z2816,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z593,(zb 47 4 (by decide)),Z593,Z593⟩,⟨Z1468,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2893,(zp false [17,23,24] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1636,(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),Z1636,Z1636⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3102,(zp false [18,27,63] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 0 4 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1185,(zp true [26,35] [16] 1 0 (by decide)),Z1185,Z1185⟩,⟨Z1889,(zp true [14,37,41] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 30 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R Z351 u72 72)⟩,⟨Z1371,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z1371,Z1371⟩,⟨Z2089,(zp true [22,37,47] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2842,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 54 2 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1523,Z1523⟩,⟨Z2294,(zp true [35,59,61] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨(R u90 Z2976 90),(zp false [17,27,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1676 u80 80),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk113.1.1.2.2.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3171,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 9 5 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1201,(zp true [28,61] [32] 0 1 (by decide)),Z1201,Z1201⟩,⟨(R Z1969 u6 6),(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2757 u22 22),(zp false [3,51,63] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z486 78),(zb 35 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1404,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),Z1404,Z1404⟩,⟨Z2176,(zp true [26,31,47] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2860,(zp false [9,27,53] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zb 59 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1593,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),Z1593,Z1593⟩,⟨bk109.2.1.2.1.1,(zp true [47,55,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,33,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z1076,(zp true [11,59] [32] 0 1 (by decide)),Z1076,Z1076⟩,⟨Z1775,(zp true [11,41,59] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨(R u127 Z3242 127),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 0 [59,47,31] (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1149,(zp true [14,61] [16] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z1850,(zp true [14,22,41] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 18 2 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1279 u26 26),(zp true [35,61] [16] 1 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2032,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Z2032,Z2032⟩,⟨Z2782,(zp false [6,23,33] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 42 2 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1442 90),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.2.1.2.1,(zp true [28,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2881,(zp false [17,18,24] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R Z932 u84 84),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u127 Z1617 127),(zp true [11,14,37] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3080,(zp false [18,23,33] [] 0 0 (by decide)),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 63 1 [61,47,31] (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1170,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),Z1170,Z1170⟩,⟨Z1877,(zp true [14,28,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2668,(zp false [3,24,51] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨(R Z323 u8 8),(zb 24 2 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R Z323 u8 8)⟩,⟨(R u90 Z1348 90),(zp true [55,59] [32] 0 1 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2060,(zp true [22,26,47] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2820,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨Z611,(zb 48 4 (by decide)),Z611,Z611⟩,⟨Z1477,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp true [31,59,61] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u20 Z992 20),(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u16 Z1641 16),(zp true [11,22,26] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2505 49),(zp false [23,54] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨bk45.2.2.2.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 9 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1189,(zp true [26,47] [32] 0 1 (by decide)),Z1189,Z1189⟩,⟨bk109.1.1.2.2.1,(zp true [14,37,61] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 31 2 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1385,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),Z1385,Z1385⟩,⟨(R Z2098 u72 72),(zp true [22,47,59] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2847,(zp false [9,18,63] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zb 55 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk45.1.2.2.1.1,(zp true [37,47,55] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z2983,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u20 Z1008 20),(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [11,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u113 Z2521 113),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3180,(zp false [20,24,39] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,(zb 11 4 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),Z139⟩,⟨(R u20 Z1219 20),(zp true [31,41] [32] 0 1 (by decide)),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u70 Z1985 70),(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2763,(zp false [6,9,33] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z496 78),(zb 37 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,(R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1410,Z1410⟩,⟨Z2201,(zp true [26,41,55] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2865,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z783 16),(zb 59 4 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1601,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),Z1601,Z1601⟩,⟨bk45.2.2.1.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [17,39,57] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨Z1090,(zp true [14,26] [16] 1 0 (by decide)),Z1090,Z1090⟩,⟨Z1781,(zp true [11,47,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R u127 Z3252 127),(zp false [20,30,51] [] 0 0 (by decide)),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u127 (zu 63 1 [62,61,47] (by decide)) 127),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1154,(R (zp true [21,28] [16] 1 0 (by decide)) u22 22),Z1154,Z1154⟩,⟨Z1859,(zp true [14,26,37] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2628,(zp false [3,18,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨(R u90 Z1286 90),(zp true [37,59] [32] 0 1 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2043 u111 111),(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2787,(zp false [6,23,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 44 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1449,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72),Z1449,Z1449⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,37,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2885,(zp false [17,18,33] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u20 Z945 20),(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1626,(zp true [11,14,61] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2456,(zp false [20,30] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3092,(zp false [18,24,27] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 63 1 [55,47,31] (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1177,(zp true [22,31] [32] 0 1 (by decide)),Z1177,Z1177⟩,⟨Z1881,(zp true [14,31,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2677 u84 84),(zp false [3,27,51] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z343,(zb 26 2 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z343⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2072 u8 8),(zp true [22,31,37] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u127 Z2827 127),(zp false [6,57,63] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z615,(zb 53 0 (by decide)),Z615,Z615⟩,⟨Z1507,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1507,Z1507⟩,⟨bk107.2.1.2.2.1.1,(zp true [35,38,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2946,(zp false [17,23,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u20 Z996 20),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1656,(zp true [11,22,59] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.1.1.1.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 6 1 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1193,(zp true [28,35] [32] 0 1 (by decide)),Z1193,Z1193⟩,⟨Z1943,(zp true [14,41,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,33,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z459,(zb 33 0 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z459⟩,⟨Z1391,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1391,Z1391⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,59,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2851,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2851,Z2851⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zb 55 4 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1575,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1575,Z1575⟩,⟨bk109.1.2.2.2.1,(zp true [37,59,61] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u90 Z2988 90),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z1063 u22 22),(zp true [11,28] [32] 0 1 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1731,(zp true [11,35,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3205,(zp false [20,27,39] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z182,(zb 14 2 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),Z182⟩,⟨Z1236,(zp true [31,55] [32] 0 1 (by decide)),Z1236,Z1236⟩,⟨Z1990,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),Z1990,Z1990⟩,⟨Z2770,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 38 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u20 Z1418 20),(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2205,(zp true [26,59,61] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2869,(zp false [9,33,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(zb 61 0 (by decide)),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u127 Z1605 127),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3052,(zp false [17,53,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z1122,(zp true [14,31] [32] 0 1 (by decide)),Z1122,Z1122⟩,⟨Z1807,(R (zp true [14,21,28] [] 0 0 (by decide)) u22 22),Z1807,Z1807⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨(R u127 (R Z3261 u111 111) 127),(zp false [20,33,54] [] 0 0 (by decide)),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u127 (zu 63 1 [62,59,31] (by decide)) 127),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z1160,(R (zp true [21,38] [16] 1 0 (by decide)) u22 22),Z1160,Z1160⟩,⟨Z1866,(zp true [14,26,61] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u20 Z2647 20),(zp false [3,23,24] [] 0 0 (by decide)),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 20 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1306,(zp true [41,59] [32] 0 1 (by decide)),Z1306,Z1306⟩,⟨(R Z2048 u111 111),(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2810,(zp false [6,27,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z576 16),(zb 47 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1458,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1458,Z1458⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,37,61] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2889,(zp false [17,20,24] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z981,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),Z981,Z981⟩,⟨Z1632,(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),Z1632,Z1632⟩,⟨(R (R Z2485 u80 80) u111 111),(zp false [20,53] [40] 1 0 (by decide)),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3098,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1181,(zp true [22,61] [32] 0 1 (by decide)),Z1181,Z1181⟩,⟨Z1885,(zp true [14,35,41] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2681,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z347 u72 72),(zb 29 0 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1360,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z1360,Z1360⟩,⟨Z2080,(zp true [22,31,55] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u127 Z2833 127),(zp false [9,17,39] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 53 4 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1514 u94 94),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,47,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z2970 u26 26),(zp false [17,24,51] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u20 Z1000 20),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [11,26,47] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨Z1197,(zp true [28,47] [32] 0 1 (by decide)),Z1197,Z1197⟩,⟨Z1964,(zp true [14,55,59] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2745,(zp false [3,39,54] [] 0 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨(R Z481 u14 14),(zb 33 4 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1397,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [26,28,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2855,(zp false [9,23,53] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨Z750,(zb 57 3 (by decide)),Z750,Z750⟩,⟨Z1583,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1583,Z1583⟩,⟨bk109.1.2.2.1.1,(zp true [41,47,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u90 Z2992 90),(zp false [17,30,51] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1068,(zp true [11,47] [16] 1 0 (by decide)),Z1068,Z1068⟩,⟨Z1755,(zp true [11,38,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.1,(zp false [30,63] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R Z3209 u94 94),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(zb 17 0 (by decide)),(zp false [27,54,57] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),(zp true [31,61] [32] 0 1 (by decide)),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2017,(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),Z2017,Z2017⟩,⟨Z2774,(zp false [6,18,27] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨Z512,(zb 39 2 (by decide)),Z512,Z512⟩,⟨(R u20 Z1422 20),(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨bk43.1.2.1.2.2.2,(zp true [28,31,61] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2873,(zp false [9,39,54] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zb 61 4 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1609,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3067,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z1128,(zp true [14,41] [16] 1 0 (by decide)),Z1128,Z1128⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3275,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 0 [61,47,31] (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨(R u70 Z1140 70),(zp true [14,55] [32] 0 1 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1841,(zp true [14,22,28] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.2.1,(zp false [3,18,24] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 17 5 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk1.2.2.2.1.1⟩,⟨Z1267,(zp true [35,55] [32] 0 1 (by decide)),Z1267,Z1267⟩,⟨Z2025,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z2025,Z2025⟩,⟨Z2779,(zp false [6,23,24] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 41 4 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u20 Z1433 20),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨bk107.1.2.2.2.1.2,(zp true [28,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2878,(zp false [9,57,63] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z883,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨(R u127 Z1614 127),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3076,(zp false [18,23,27] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zu 63 1 [61,59,31] (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1165,(R (zp true [21,59] [16] 1 0 (by decide)) u22 22),Z1165,Z1165⟩,⟨Z1874,(zp true [14,28,41] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2662,(zp false [3,23,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z300,(zb 23 5 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z300⟩,⟨(R u90 Z1342 90),(zp true [47,59] [32] 0 1 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2054,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),Z2054,Z2054⟩,⟨Z2817,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2817,Z2817⟩⟩,⟨⟨Z599,(m.conC 10 (by decide)),Z599,Z599⟩,⟨Z1471,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,47,61] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [17,23,27] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z988,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),Z988,Z988⟩,⟨(R u16 Z1637 16),(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.1.2.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3103,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(m.conC 4 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1186,(zp true [26,35] [32] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z1890,(zp true [14,37,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z352,(m.conC 5 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),Z352⟩,⟨Z1381,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z1381,Z1381⟩,⟨Z2092,(zp true [22,38,47] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2843,(zp false [9,18,33] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk109.1.1.1.2.1,(m.conC 3 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨bk45.1.2.2.2.2.2,(zp true [37,38,47] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z2978,(zp false [17,27,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [11,28,55] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3173,(zp false [20,23,30] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 0 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u20 Z1206 20),(zp true [31,35] [32] 0 1 (by decide)),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u70 Z1973 70),(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2759 u22 22),(zp false [3,57,63] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u90 Z488 90),(zb 35 2 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1407,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),Z1407,Z1407⟩,⟨Z2177,(zp true [26,35,41] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2861,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2861,Z2861⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zb 59 2 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1594 u63 63),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [47,55,61] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [17,33,63] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨Z1077,(zp true [11,61] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨Z1778,(zp true [11,41,61] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨(R u127 Z3244 127),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 63 0 [55,47,31] (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1150,(zp true [14,61] [32] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z1853,(zp true [14,22,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 18 3 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u90 Z1281 90),(zp true [35,61] [32] 0 1 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2035,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z2035,Z2035⟩,⟨Z2783,(zp false [6,23,51] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 42 3 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1443 90),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.2.1.2.2,(zp true [28,47,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2882,(zp false [17,18,27] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z936,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨(R u127 Z1618 127),(zp true [11,14,41] [] 0 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [20,24] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3082,(zp false [18,23,39] [] 0 0 (by decide)),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zu 63 1 [59,55,47] (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1173,(zp true [22,26] [32] 0 1 (by decide)),Z1173,Z1173⟩,⟨Z1878,(zp true [14,31,35] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2671,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩⟩,⟨⟨Z340,(zb 24 3 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z340⟩,⟨(R u90 Z1349 90),(zp true [55,61] [16] 1 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2061,(zp true [22,28,31] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u127 Z2821 127),(zp false [6,30,63] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z612 u80 80),(zb 48 5 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1503,Z1503⟩,⟨bk43.2.2.1.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u20 Z993 20),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u16 Z1642 16),(zp true [11,22,31] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 10 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1190,(zp true [28,31] [16] 1 0 (by decide)),Z1190,Z1190⟩,⟨bk109.1.1.2.2.2.2,(zp true [14,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 31 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1387,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),Z1387,Z1387⟩,⟨(R Z2099 u72 72),(zp true [22,47,61] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2848,(zp false [9,20,33] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 55 2 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1572,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(zp true [37,47,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2984,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u20 Z1009 20),(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [11,35,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3181,(zp false [20,24,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,(zb 11 5 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),Z141⟩,⟨(R (R Z1225 u8 8) u22 22),(zp true [31,47] [16] 1 0 (by decide)),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u70 Z1987 70),(R (zp true [21,26,47] [] 0 0 (by decide)) u22 22),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2764,(zp false [6,9,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 37 2 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1411,Z1411⟩,⟨Z2202,(zp true [26,47,55] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2866,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z784 16),(zb 59 5 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 Z1602 127),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,24] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1091,(zp true [14,26] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1782,(zp true [11,55,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R u127 Z3255 127),(zp false [20,30,53] [] 0 0 (by decide)),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u127 (zu 63 1 [62,61,31] (by decide)) 127),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1155,(R (zp true [21,28] [32] 0 1 (by decide)) u22 22),Z1155,Z1155⟩,⟨Z1862,(zp true [14,26,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u20 Z2637 20),(zp false [3,20,27] [] 0 0 (by decide)),(R u20 Z2637 20),(R u20 Z2637 20)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 20 2 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨(R u90 Z1287 90),(zp true [37,61] [32] 0 1 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2044 u111 111),(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2797,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2797,Z2797⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 44 2 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1451 90),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,37,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2886,(zp false [17,18,51] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z962,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),Z962,Z962⟩,⟨Z1627,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z1627,Z1627⟩,⟨(R Z2482 u111 111),(zp false [20,33] [40] 1 0 (by decide)),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3093,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zl 63 1 [61,59,55,47,31] (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1178,(zp true [22,47] [16] 1 0 (by decide)),Z1178,Z1178⟩,⟨Z1882,(zp true [14,31,55] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2678 u84 84),(zp false [3,27,53] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z344,(zb 26 3 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z344⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2076,(zp true [22,31,38] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u127 Z2828 127),(zp false [9,17,20] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z616 u80 80),(zb 53 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1509,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1509,Z1509⟩,⟨bk107.2.1.2.1.1,(zp true [35,38,55] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2958,(zp false [17,23,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u20 Z997 20),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1658,(zp true [11,26,35] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.1.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [18,30,39] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 6 2 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1194,(zp true [28,37] [32] 0 1 (by decide)),Z1194,Z1194⟩,⟨Z1944,(zp true [14,47,55] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2731,(zp false [3,33,63] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z463,(zb 33 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),Z463⟩,⟨Z1393,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1393,Z1393⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [26,28,31] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2852,(zp false [9,23,30] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z724,(zb 57 0 (by decide)),Z724,Z724⟩,⟨Z1577,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),Z1577,Z1577⟩,⟨bk109.2.1.1.1.1,(zp true [38,47,55] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2989,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z1064 u22 22),(zp true [11,35] [16] 1 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1742,(zp true [11,37,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(zp false [30,39] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R Z3206 u94 94),(zp false [20,27,53] [] 0 0 (by decide)),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zb 14 3 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),(R (R Z188 u72 72) u84 84)⟩,⟨Z1242,(zp true [31,59] [16] 1 0 (by decide)),Z1242,Z1242⟩,⟨Z1996,(R (zp true [21,28,35] [] 0 0 (by decide)) u22 22),Z1996,Z1996⟩,⟨Z2771,(zp false [6,17,30] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z503 78),(zb 38 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1419,Z1419⟩,⟨Z2206,(zp true [28,31,37] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2870,(zp false [9,33,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zb 61 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1606,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Z1606,Z1606⟩,⟨bk109.2.2.1.1.1,(zp false [3,57] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3057,(zp false [17,53,63] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨(R u70 Z1124 70),(zp true [14,35] [32] 0 1 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨(R u127 (R Z3262 u111 111) 127),(zp false [20,33,63] [] 0 0 (by decide)),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u127 (zu 63 1 [62,55,47] (by decide)) 127),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨Z1161,(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),Z1161,Z1161⟩,⟨Z1867,(zp true [14,28,31] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u20 Z2648 20),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 22 3 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1335 90),(zp true [41,61] [32] 0 1 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2049,(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22),Z2049,Z2049⟩,⟨(R Z2811 u63 63),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u16 Z577 16),(zb 47 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1464 u84 84),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,41,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2890,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z983 u84 84),(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1633 16),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2486 u80 80) u111 111),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3099,(zp false [18,27,30] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 0 2 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1182,(zp true [26,28] [16] 1 0 (by decide)),Z1182,Z1182⟩,⟨Z1886,(zp true [14,35,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z348 u72 72),(zb 29 2 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨Z1361,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z1361,Z1361⟩,⟨Z2081,(zp true [22,31,59] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2836,(zp false [9,17,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 53 5 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.1.2.2.2,(zp true [35,47,61] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z2971 u26 26),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u20 Z1001 20),(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1673 u94 94),(zp true [11,26,55] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.1.2.1.1,(zp false [27,39] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 9 2 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z1198,(zp true [28,55] [32] 0 1 (by decide)),Z1198,Z1198⟩,⟨(R Z1965 u6 6),(zp true [14,55,61] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2748,(zp false [3,39,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R Z483 u26 26),(zb 33 5 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z1400,Z1400⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [26,28,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2856,(zp false [9,23,54] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z764,(zb 57 4 (by decide)),Z764,Z764⟩,⟨Z1584,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z2993,(zp false [17,30,63] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z1070,(zp true [11,47] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1756,(zp true [11,38,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.2,(zp false [33,39] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R Z3210 u94 94),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zb 17 1 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1251 u72 72),(zp true [35,37] [32] 0 1 (by decide)),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2018,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Z2018,Z2018⟩,⟨Z2775,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2775,Z2775⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 41 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1423,(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,35,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2874,(zp false [9,39,63] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zb 61 5 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1610,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),Z1610,Z1610⟩,⟨bk109.2.1.2.2.1,(zp false [9,23] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3070,(zp false [18,20,30] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u70 Z1131 70),(zp true [14,41] [32] 0 1 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3276,(zp false [23,24,30] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 0 [59,55,47] (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z1143 u94 94),(zp true [14,59] [16] 1 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1847,(zp true [14,22,31] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 18 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1275 u26 26),(zp true [35,59] [16] 1 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2026,(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),Z2026,Z2026⟩,⟨Z2780,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2780,Z2780⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 41 5 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1436 u26 26),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk107.2.1.1.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2879,(zp false [17,18,20] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1615,(zp true [11,14,26] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [18,53] [40] 1 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3077,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zu 63 1 [61,55,47] (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1166,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),Z1166,Z1166⟩,⟨Z1875,(zp true [14,28,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2665,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2665,Z2665⟩⟩,⟨⟨Z320,(zb 24 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z320⟩,⟨(R u90 Z1343 90),(zp true [47,61] [16] 1 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2055,(zp true [22,26,28] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨(R u127 Z2818 127),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z605,(zb 48 0 (by decide)),Z605,Z605⟩,⟨Z1472,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Z1472,Z1472⟩,⟨bk43.2.1.2.2.1.2,(zp true [31,55,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u20 Z990 20),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1639 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.2.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3104,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 0 5 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1187,(zp true [26,37] [32] 0 1 (by decide)),Z1187,Z1187⟩,⟨bk45.1.1.2.2.1,(zp true [14,37,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z406,(zb 31 0 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),Z406⟩,⟨Z1382,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z1382,Z1382⟩,⟨Z2096,(zp true [22,41,47] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2844,(zp false [9,18,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk109.1.1.1.1.2,(zb 54 4 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk45.1.2.2.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u90 Z2979 90),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u20 Z1006 20),(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1678,(zp true [11,31,37] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3176,(zp false [20,23,33] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 11 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u20 Z1208 20),(zp true [31,37] [16] 1 0 (by decide)),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u70 Z1979 70),(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2760 u22 22),(zp false [6,9,23] [] 0 0 (by decide)),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 35 3 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1408,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),Z1408,Z1408⟩,⟨Z2178,(zp true [26,35,47] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2863,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2863,Z2863⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(m.conC 8 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1599,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1599,Z1599⟩,⟨Z2329,(zp true [47,59,61] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z1083,(R (zp true [14,21] [16] 1 0 (by decide)) u22 22),Z1083,Z1083⟩,⟨Z1779,(zp true [11,47,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨(R u127 Z3246 127),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (zu 63 1 [62,61,59] (by decide)) 127),(zp false [23,27,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1151,(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),Z1151,Z1151⟩,⟨Z1856,(zp true [14,26,28] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 19 2 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨(R u90 Z1283 90),(zp true [37,38] [32] 0 1 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2038,(R (zp true [21,37,61] [] 0 0 (by decide)) u22 22),Z2038,Z2038⟩,⟨Z2784,(zp false [6,23,53] [] 0 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 42 4 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1445,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1445,Z1445⟩,⟨bk107.1.2.2.1.1,(zp true [31,35,37] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2883,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1619,(zp true [11,14,47] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2435,(zp false [20,27] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3087,(zp false [18,23,51] [] 0 0 (by decide)),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,(zu 63 1 [59,55,31] (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z35⟩,⟨Z1175,(zp true [22,28] [16] 1 0 (by decide)),Z1175,Z1175⟩,⟨Z1879,(zp true [14,31,37] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2675,(zp false [3,27,30] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z341,(zb 26 0 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z341⟩,⟨(R u90 Z1353 90),(zp true [55,61] [32] 0 1 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2063,(zp true [22,28,47] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R u127 Z2822 127),(zp false [6,33,53] [] 0 0 (by decide)),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z613 u80 80),(zb 51 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1505,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1505,Z1505⟩,⟨bk107.2.1.2.1.2.2,(zp true [35,37,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u20 Z994 20),(R (R (zp true [7,38] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u16 Z1645 16),(zp true [11,22,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 11 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1191,(zp true [28,31] [32] 0 1 (by decide)),Z1191,Z1191⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,41,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 31 5 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1388,(R (R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1388,Z1388⟩,⟨(R Z2100 u72 72),(zp true [22,55,59] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2849,(zp false [9,20,53] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zb 55 3 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1573,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(zp true [37,47,61] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2985 90),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u20 Z1010 20),(zp true [11,14] [32] 0 1 (by decide)),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [11,35,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3182,(zp false [20,24,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(zb 14 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R u20 Z161 20)⟩,⟨Z1229,(zp true [31,47] [32] 0 1 (by decide)),Z1229,Z1229⟩,⟨(R u70 Z1988 70),(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2768,(zp false [6,17,18] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z498 78),(zb 37 3 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1412,Z1412⟩,⟨Z2203,(zp true [26,47,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2867,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z787 16),(m.conC 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1603,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),Z1603,Z1603⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [17,51,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z1093,(zp true [14,28] [16] 1 0 (by decide)),Z1093,Z1093⟩,⟨Z1784,(zp true [11,55,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,6,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R u127 (R Z3258 u111 111) 127),(zp false [20,33,51] [] 0 0 (by decide)),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u127 (zu 63 1 [62,59,55] (by decide)) 127),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z1158,(R (zp true [21,35] [16] 1 0 (by decide)) u22 22),Z1158,Z1158⟩,⟨Z1863,(zp true [14,26,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2645,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 3 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨(R u90 Z1290 90),(zp true [41,47] [32] 0 1 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2046 u111 111),(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2808 u63 63),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z559,(zb 44 4 (by decide)),Z559,Z559⟩,⟨(R u90 Z1452 90),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [31,37,55] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2887,(zp false [17,18,54] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z979,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),Z979,Z979⟩,⟨(R u16 Z1628 16),(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R Z2483 u80 80) u111 111),(zp false [20,39] [40] 1 0 (by decide)),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3094,(zp false [18,24,51] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 0 0 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1179,(zp true [22,47] [32] 0 1 (by decide)),Z1179,Z1179⟩,⟨Z1883,(zp true [14,31,61] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2679 u84 84),(zp false [3,27,54] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z345,(zb 26 4 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z345⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2077,(zp true [22,31,41] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u127 Z2830 127),(zp false [9,17,23] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z617 u80 80),(zb 53 2 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1510,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),Z1510,Z1510⟩,⟨bk107.2.1.2.2.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z2963,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u20 Z998 20),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1660,(zp true [11,26,38] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.1.1.2.1.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(zp false [18,30,63] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 6 4 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1195,(zp true [28,41] [32] 0 1 (by decide)),Z1195,Z1195⟩,⟨Z1949,(zp true [14,47,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2734,(zp false [3,39,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z474,(zb 33 2 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),Z474⟩,⟨Z1394,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1394,Z1394⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,28,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2853,(zp false [9,23,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z729 16),(zb 57 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1578,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),Z1578,Z1578⟩,⟨bk109.1.2.2.1.2,(zp true [38,47,59] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u90 Z2990 90),(zp false [17,30,33] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z1065 u22 22),(zp true [11,35] [32] 0 1 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1749,(zp true [11,37,55] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk49.1.2.2.2.1,(zp false [30,53] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R Z3207 u94 94),(zp false [20,27,63] [] 0 0 (by decide)),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 14 4 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R Z189 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2006,(R (zp true [21,28,47] [] 0 0 (by decide)) u22 22),Z2006,Z2006⟩,⟨Z2772,(zp false [6,17,33] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 38 2 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1420,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1420,Z1420⟩,⟨bk43.1.2.2.2.2.2,(zp true [28,31,41] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2871,(zp false [9,33,54] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(m.conC 7 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u127 Z1607 127),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,23] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3063,(zp false [17,54,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z1125,(zp true [14,37] [16] 1 0 (by decide)),Z1125,Z1125⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2574,(zp false [3,17,23] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨(R u127 (R Z3263 u111 111) 127),(zp false [20,39,63] [] 0 0 (by decide)),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u127 (zu 63 1 [62,55,31] (by decide)) 127),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z1162,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),Z1162,Z1162⟩,⟨Z1869,(zp true [14,28,35] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2649,(zp false [3,23,30] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 23 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1336 90),(zp true [47,55] [16] 1 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2050,(R (zp true [21,47,61] [] 0 0 (by decide)) u22 22),Z2050,Z2050⟩,⟨(R Z2812 u63 63),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u16 Z582 16),(zb 47 2 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1466,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,41,61] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2891,(zp false [17,20,30] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R Z984 u84 84),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1634,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),Z1634,Z1634⟩,⟨bk49.1.1.1.1.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3100,(zp false [18,27,39] [] 0 0 (by decide)),Z3100,Z3100⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z1183,(zp true [26,28] [32] 0 1 (by decide)),Z1183,Z1183⟩,⟨Z1887,(zp true [14,35,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z349 u72 72),(zb 29 3 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨Z1362,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z1362,Z1362⟩,⟨Z2083,(zp true [22,31,61] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2840,(zp false [9,17,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 54 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(zp true [35,55,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z2972 u26 26),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u20 Z1002 20),(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [11,26,59] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.1.1.1,(zp false [27,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3158,(zp false [18,51,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 9 3 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z1199,(zp true [28,59] [32] 0 1 (by decide)),Z1199,Z1199⟩,⟨(R Z1966 u6 6),(zp true [14,59,61] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2751,(zp false [3,39,63] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 34 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1401,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z1401,Z1401⟩,⟨Z2155,(zp true [26,28,61] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2857,(zp false [9,23,63] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨Z767,(m.conC 2 (by decide)),Z767,Z767⟩,⟨Z1586,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1586,Z1586⟩,⟨bk109.1.2.1.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z2999,(zp false [17,33,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z1071,(zp true [11,55] [16] 1 0 (by decide)),Z1071,Z1071⟩,⟨Z1768,(zp true [11,41,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.1,(zp false [39,63] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R u127 Z3239 127),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(zb 17 2 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2020,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z2020,Z2020⟩,⟨Z2776,(zp false [6,18,63] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 41 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u20 Z1430 20),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨bk43.2.1.1.2.1.2,(zp true [28,35,55] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2875,(zp false [9,51,63] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(m.conC 6 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u127 Z1611 127),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3073,(zp false [18,20,33] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u70 Z1133 70),(zp true [14,47] [16] 1 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1833,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1833,Z1833⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3277,(zp false [23,24,33] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 63 0 [59,55,31] (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1148,(zp true [14,59] [32] 0 1 (by decide)),Z1148,Z1148⟩,⟨Z1849,(zp true [14,22,35] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 18 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1276 u26 26),(zp true [35,59] [32] 0 1 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2029,(R (zp true [21,37,47] [] 0 0 (by decide)) u22 22),Z2029,Z2029⟩,⟨Z2781,(zp false [6,23,30] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 42 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1440 90),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.2.2.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2880,(zp false [17,18,23] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u90 Z927 90),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u127 Z1616 127),(zp true [11,14,35] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [18,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3078,(zp false [18,23,30] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zu 63 1 [61,55,31] (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1167,(R (zp true [21,61] [16] 1 0 (by decide)) u22 22),Z1167,Z1167⟩,⟨Z1876,(zp true [14,28,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2666,(zp false [3,24,39] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R Z321 u8 8),(zb 24 1 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R Z321 u8 8)⟩,⟨(R u90 Z1347 90),(zp true [47,61] [32] 0 1 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2057,(zp true [22,26,31] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2819,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z606,(zb 48 2 (by decide)),Z606,Z606⟩,⟨Z1473,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),Z1473,Z1473⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,55,61] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u20 Z991 20),(R (R (zp true [7,37] [16] 0 0 (by decide)) u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1640,(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),Z1640,Z1640⟩,⟨bk49.1.1.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3105,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 5 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1188,(zp true [26,41] [32] 0 1 (by decide)),Z1188,Z1188⟩,⟨bk109.1.1.2.1.1,(zp true [14,37,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 31 1 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1383,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2097 u72 72),(zp true [22,47,55] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2846,(zp false [9,18,54] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk109.1.1.1.1.1,(zb 54 5 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨bk45.2.1.1.1.1,(zp true [37,41,59] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u90 Z2982 90),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u20 Z1007 20),(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [11,31,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3179,(zp false [20,23,57] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 11 2 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1210,(zp true [31,37] [32] 0 1 (by decide)),Z1210,Z1210⟩,⟨(R u70 Z1982 70),(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2762,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z492 78),(zb 37 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1409,Z1409⟩,⟨Z2179,(zp true [26,37,47] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z2864,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2864,Z2864⟩⟩,⟨⟨(R Z776 u111 111),(zb 59 3 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1600,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1600,Z1600⟩,⟨bk45.2.2.1.1.2.1,(zp true [55,59,61] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z1089,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),Z1089,Z1089⟩,⟨Z1780,(zp true [11,47,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R u127 Z3250 127),(zp false [20,30,39] [] 0 0 (by decide)),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u127 (zu 63 1 [62,61,55] (by decide)) 127),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1152,(R (zp true [21,26] [32] 0 1 (by decide)) u22 22),Z1152,Z1152⟩,⟨Z1858,(zp true [14,26,31] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2626,(zp false [3,18,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨(R u90 Z1284 90),(zp true [37,55] [32] 0 1 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2041,(R (zp true [21,38,47] [] 0 0 (by decide)) u22 22),Z2041,Z2041⟩,⟨Z2786,(zp false [6,23,54] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 44 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1446,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),Z1446,Z1446⟩,⟨bk107.1.2.1.2.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2884,(zp false [17,18,30] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u20 Z944 20),(R (R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22) u72 72),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1625,(zp true [11,14,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u16 Z2455 16),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3089,(zp false [18,23,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zu 63 1 [59,47,31] (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1176,(zp true [22,31] [16] 1 0 (by decide)),Z1176,Z1176⟩,⟨Z1880,(zp true [14,31,41] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2676 u84 84),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z342,(zb 26 1 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z342⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [59,61] [32] 0 1 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2066,(zp true [22,31,35] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2823,(zp false [6,39,53] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z614 u80 80),(zb 51 2 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Z1506,Z1506⟩,⟨bk107.2.1.2.1.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2942,(zp false [17,23,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u20 Z995 20),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1647,(zp true [11,22,55] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.1.1.2.2.2,(zp false [24,33] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z88,(zb 6 0 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z88⟩,⟨Z1192,(zp true [28,35] [16] 1 0 (by decide)),Z1192,Z1192⟩,⟨Z1939,(zp true [14,41,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z455,(m.conC 11 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z455⟩,⟨Z1390,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1390,Z1390⟩,⟨(R Z2101 u72 72),(zp true [22,55,61] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2850,(zp false [9,23,24] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(m.conC 9 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1574,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1574,Z1574⟩,⟨bk109.1.2.2.2.2.1,(zp true [37,55,61] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u90 Z2987 90),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1042,(zp true [11,26] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [11,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3184,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z176,(zb 14 1 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),Z176⟩,⟨Z1231,(zp true [31,55] [16] 1 0 (by decide)),Z1231,Z1231⟩,⟨(R u70 Z1989 70),(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2769,(zp false [6,17,23] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u90 Z501 90),(zb 37 4 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1413,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1413,Z1413⟩,⟨Z2204,(zp true [26,47,61] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2868,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z796 16),(m.conC 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1604,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1604,Z1604⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [17,51,63] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨Z1094,(zp true [14,31] [16] 1 0 (by decide)),Z1094,Z1094⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R u127 (R Z3260 u111 111) 127),(zp false [20,33,53] [] 0 0 (by decide)),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u127 (zu 63 1 [62,59,47] (by decide)) 127),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z1159,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),Z1159,Z1159⟩,⟨Z1864,(zp true [14,26,55] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u20 Z2646 20),(zp false [3,20,39] [] 0 0 (by decide)),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 20 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1293,(zp true [41,55] [32] 0 1 (by decide)),Z1293,Z1293⟩,⟨(R Z2047 u111 111),(R (zp true [21,41,61] [] 0 0 (by decide)) u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2809 u63 63),(zp false [6,27,33] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z565,(m.conC 4 (by decide)),Z565,Z565⟩,⟨(R u90 Z1455 90),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2242,(zp true [31,37,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z2888,(zp false [17,18,63] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z980,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),Z980,Z980⟩,⟨(R u16 Z1631 16),(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2484 u80 80) u111 111),(zp false [20,51] [40] 1 0 (by decide)),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3096,(zp false [18,24,63] [] 0 0 (by decide)),Z3096,Z3096⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 0 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1180,(zp true [22,61] [16] 1 0 (by decide)),Z1180,Z1180⟩,⟨Z1884,(zp true [14,35,37] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2680 u84 84),(zp false [3,27,63] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z346,(zb 27 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z346⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2078,(zp true [22,31,47] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R u127 Z2831 127),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z618,(zb 53 3 (by decide)),Z618,Z618⟩,⟨(R Z1513 u94 94),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.2.2.2.2,(zp true [35,41,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z2968 u26 26),(zp false [17,24,30] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u20 Z999 20),(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1669,(zp true [11,26,41] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨bk113.1.1.2.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.1 127),(zp false [18,33,51] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 0 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨Z1196,(zp true [28,47] [16] 1 0 (by decide)),Z1196,Z1196⟩,⟨Z1955,(zp true [14,47,61] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2736,(zp false [3,39,53] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 33 3 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨Z1395,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1395,Z1395⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [26,28,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2854,(zp false [9,23,51] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z732 16),(zb 57 2 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1580,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z1580,Z1580⟩,⟨bk109.1.2.1.2.2.2,(zp true [38,47,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u90 Z2991 90),(zp false [17,30,39] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z1067 u22 22),(zp true [11,41] [32] 0 1 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1754,(zp true [11,37,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.2,(zp false [30,63] [40] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R Z3208 u94 94),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 15 4 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1249 u84 84),(zp true [31,61] [16] 1 0 (by decide)),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2012,(R (zp true [21,28,55] [] 0 0 (by decide)) u22 22),Z2012,Z2012⟩,⟨Z2773,(zp false [6,18,23] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u90 Z505 90),(zb 38 3 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u20 Z1421 20),(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨bk43.2.1.1.1.1,(zp true [28,31,59] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2872,(zp false [9,33,63] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zb 61 2 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u127 Z1608 127),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk109.2.2.1.1.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3065,(zp false [17,57,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R u70 Z1127 70),(zp true [14,37] [32] 0 1 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2575,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3264,(zp false [20,53,57] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u127 (zu 63 1 [62,47,31] (by decide)) 127),(zp false [23,30,33] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1163,(R (zp true [21,55] [16] 1 0 (by decide)) u22 22),Z1163,Z1163⟩,⟨Z1870,(zp true [14,28,37] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2659,(zp false [3,23,39] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 23 1 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1337 90),(zp true [47,55] [32] 0 1 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2051,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Z2051,Z2051⟩,⟨(R u127 Z2815 127),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z589,(zb 47 3 (by decide)),Z589,Z589⟩,⟨Z1467,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1467,Z1467⟩,⟨bk43.2.1.2.1.1,(zp true [31,47,55] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2892,(zp false [17,20,33] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R Z985 u84 84),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1635 16),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.1.1.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3101,(zp false [18,27,51] [] 0 0 (by decide)),Z3101,Z3101⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 3 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z1184,(zp true [26,31] [32] 0 1 (by decide)),Z1184,Z1184⟩,⟨Z1888,(zp true [14,35,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z350 u72 72),(zb 29 4 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),(R Z350 u72 72)⟩,⟨Z1365,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z1365,Z1365⟩,⟨Z2086,(zp true [22,35,47] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2841,(zp false [9,17,63] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 54 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk107.2.2.1.1.1,(zp true [35,55,61] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z2973,(zp false [17,27,39] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.1.2.2.2.2,(zp false [27,54] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3169,(zp false [18,53,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 9 4 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1200,(zp true [28,61] [16] 1 0 (by decide)),Z1200,Z1200⟩,⟨(R Z1967 u6 6),(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2756 u22 22),(zp false [3,51,54] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 35 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1403,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z1403,Z1403⟩,⟨Z2175,(zp true [26,31,37] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2858,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2858,Z2858⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zb 59 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1589,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z1589,Z1589⟩,⟨bk109.1.2.1.1.2,(zp true [41,59,61] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z1072,(zp true [11,55] [32] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1772,(zp true [11,41,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.1.1.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨(R u127 Z3241 127),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨Z194,(zb 17 3 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z194⟩,⟨(R (R Z1253 u72 72) u84 84),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2021,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Z2021,Z2021⟩,⟨Z2777,(zp false [6,20,23] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 41 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u20 Z1431 20),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2225 43),(zp true [28,35,59] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2876,(zp false [9,53,54] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1612,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),Z1612,Z1612⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3074,(zp false [18,20,51] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z1134,(zp true [14,47] [32] 0 1 (by decide)),Z1134,Z1134⟩,⟨Z1837,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1837,Z1837⟩,⟨bk49.2.1.1.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3278,(zp false [23,24,51] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
