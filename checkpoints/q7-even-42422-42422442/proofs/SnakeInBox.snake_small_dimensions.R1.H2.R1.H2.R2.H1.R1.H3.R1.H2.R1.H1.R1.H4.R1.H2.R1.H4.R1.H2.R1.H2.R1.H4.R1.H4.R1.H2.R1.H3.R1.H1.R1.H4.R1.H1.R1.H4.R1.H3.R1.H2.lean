import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s40315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 114361021759536) (lf 57349)) (node (lf 12282290311) (lf 900827139132686376) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 112161460944936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 140752454795278) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325703) (lf 3490073) (lf 1153029267752779812) (lf 92919001325703)) (node (lf 12550758539) (lf 1080971125435793466) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 954863188104085558) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 950367286131720252) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981044251920580612) (lf 3490121) (lf 8707709976285125509168) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 113259898847256) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 123159127523406) (lf 1827033) (lf 1827033)) (node (lf 9372026984762366017742) (lf 6936723444023752441864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12550627475) (lf 3219847) (lf 1153055660595642472) (lf 12550627475)) (node (lf 12953559213) (lf 1008900885134966814) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9372080998813587701818) (lf 15101305045) (lf 15101305045)) (node (lf 17114783987) (lf 8560136005003482988558) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597575) (lf 17249067261) (lf 882808891795603516) (lf 1597575)) (node (lf 26940786647049) (lf 12214255651) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460469257547055112) (lf 8264979106917989695528) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 127557510103144) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3227943) (lf 1153018272770555942) (lf 5033517067)) (node (lf 15906218149) (lf 1135020366734786638) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125297862) (lf 1080977171810222158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 129756533751916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893331) (lf 3490135) (lf 140751448457266) (lf 10268893331)) (node (lf 12282388647) (lf 7527109335172172431384) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 7822257256844736544822) (lf 5973385289) (lf 5973385289)) (node (lf 141303419363537) (lf 1153018270757289992) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960965571011592206) (lf 1335363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12550856863) (lf 7084369466302363254814) (lf 12550856863) (lf 12550856863)) (node (lf 2089183) (lf 8855446067257749012544) (lf 2089183) (lf 2089183)) (node (lf 16443449529) (lf 6936714443421567451156) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 1071984265401319528) (lf 11074084997)) (node (lf 101716705222823) (lf 14228414548) (lf 101716705222823) (lf 101716705222823)) (node (lf 119311039013001) (lf 9298059825442386935848) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 950356289538883622) (lf 1908841) (lf 1908841))) (node (node (lf 5301723147) (lf 3326259) (lf 1153049059096592422) (lf 5301723147)) (node (lf 1400975) (lf 86871619387416) (lf 1400975) (lf 1400975)) (node (lf 1080978823360118984) (lf 138550679928886) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9298240007368016167084) (lf 720654014831771656) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028832560988180) (lf 3228003) (lf 1153029269363392572) (lf 10330573028832560988180)) (node (lf 101717107875993) (lf 7600977376260437671960) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 9371864823832450269238) (lf 1007709) (lf 1007709)) (node (lf 9445818463007429755056) (lf 936856483759947784) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 303139) (lf 1134996726496591896) (lf 303139) (lf 303139)) (node (lf 175926222979120) (lf 7822284265248361283614) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397716005126304) (lf 9371900865823608832078) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8523833403) (lf 1062963871201722388) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355786375) (lf 3293455) (lf 936842191987621924) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 878304194132918326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 9372080988917983051816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 140751649718314) (lf 15638241449) (lf 15638241449))) (node (node (lf 149536802717704) (lf 3408193) (lf 1153049059365027882) (lf 149536802717704)) (node (lf 16174686381) (lf 7822176175558769311768) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 131954281152576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735787) (lf 882793497022201864) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6789122479188201341064) (lf 3244399) (lf 9003056050843736145988) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 6715371534432717832222) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056415) (lf 7527172404258653405242) (lf 2056415) (lf 2056415)) (node (lf 16980549875) (lf 801728704132038670) (lf 16980549875) (lf 16980549875))) (node (node (lf 774711505958748292) (lf 878307491057238046) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 828737103797354504) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 846768000148668454) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155655) (lf 1720444884832075870) (lf 1098975076840013872) (lf 155655)) (node (lf 1384489) (lf 1144006675268616232) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 131952670539816) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 116009483894820) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3440927) (lf 140751448342564) (lf 110511187370117)) (node (lf 130304007577771) (lf 954870336271843392) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1080966176693944378) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1062965523153518652) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408787) (lf 3457357) (lf 936856486444302384) (lf 14295408787)) (node (lf 11437512781245968695334) (lf 138548666662936) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1728711) (lf 123159530176596) (lf 1728711) (lf 1728711)) (node (lf 62129856913457) (lf 8781397851398063046664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684894363) (lf 3441021) (lf 12684894363) (lf 12684894363)) (node (lf 1135012671898730668) (lf 100066161770526) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14832804045) (lf 8265060184905422045248) (lf 14832804045) (lf 14832804045)) (node (lf 16577781943) (lf 1153029266276384782) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 17249067249) (lf 1071960076145508412) (lf 1335443)) (node (lf 57727112224777) (lf 12482723875) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 7527136365566029725736) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 950352990869733412) (lf 7986798631) (lf 7986798631))) (node (node (lf 1663115) (lf 3162411) (lf 8707691956389057855526) (lf 1663115)) (node (lf 1450155) (lf 1144030864524427348) (lf 1450155) (lf 1450155)) (node (lf 8781650092016033906830) (lf 1080987067414872160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 17181597904) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546515) (lf 3473755) (lf 1153024871048380472) (lf 10671546515)) (node (lf 16577388711) (lf 7379562404179991855128) (lf 16577388711) (lf 16577388711)) (node (lf 5973286937) (lf 7527136373262611120182) (lf 5973286937) (lf 5973286937)) (node (lf 132507057856689) (lf 6936804508817045258248) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805829783) (lf 10939990040) (lf 10805829783) (lf 10805829783)) (node (lf 17114292383) (lf 8264961087021922041886) (lf 17114292383) (lf 17114292383)) (node (lf 1585320401457348696) (lf 9372026958916594040896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 15638143161) (lf 936842190913880084) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1613957) (lf 3252619) (lf 140753327358060) (lf 1613957)) (node (lf 128105521160359) (lf 16107044899) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 9298077839840896450600) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 140751649685542) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593097067773902854) (lf 3178809) (lf 6936768498711723900970) (lf 9961593097067773902854)) (node (lf 1958055) (lf 7379409281792660979736) (lf 1958055) (lf 1958055)) (node (lf 1728595) (lf 112162668904506) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 720657313366704136) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954929289) (lf 3211625) (lf 1098992670905106492) (lf 88520954929289)) (node (lf 12953526441) (lf 9371864807339775852568) (lf 12953526441) (lf 12953526441)) (node (lf 1007699) (lf 8265096208204882935862) (lf 1007699) (lf 1007699)) (node (lf 16846332147) (lf 1071971069651173384) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351843) (lf 756694358199435294) (lf 1351843) (lf 1351843)) (node (lf 12953526433) (lf 9371810767442782191646) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 9372081009808703979598) (lf 876647) (lf 876647)) (node (lf 16980598971) (lf 1153052356423565332) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 8560081973902582349860) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 1008906378532012067) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249124504285601153092) (lf 13423181896) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789159081) (lf 1004406082808283184) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1204243) (lf 3522881) (lf 6789203556619568693296) (lf 1204243)) (node (lf 1080969475564863656) (lf 11543969816) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729159) (lf 113263120072776) (lf 729159) (lf 729159)) (node (lf 132507192058063) (lf 1098966279136378888) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 1153055658179723332) (lf 7969822190145161576584)) (node (lf 16845856939) (lf 7527028273677414498334) (lf 16845856939) (lf 16845856939)) (node (lf 1728667) (lf 7600977394952135344186) (lf 1728667) (lf 1728667)) (node (lf 16980549845) (lf 1062937482520002574) (lf 16980549845) (lf 16980549845))) (node (node (lf 1026915284114751620) (lf 918841536971112478) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 9371954882630858309662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 114358336774152) (lf 1925283) (lf 1925283)) (node (lf 141304224768245) (lf 140748629737510) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1106053) (lf 17249067259) (lf 1044932980823097394) (lf 1106053)) (node (lf 57727112241189) (lf 1597612) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 7084369471799921393704) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 122607358967856) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3178789) (lf 1153052357497307172) (lf 900803497552822404)) (node (lf 15906218155) (lf 918844288233209928) (lf 15906218155) (lf 15906218155)) (node (lf 12322920488879339913230) (lf 954873083708735560) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722712141) (lf 140751649865788) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295408773) (lf 3440975) (lf 1071971072335527984) (lf 14295408773)) (node (lf 12416639155) (lf 7527091320773662916632) (lf 12416639155) (lf 12416639155)) (node (lf 2023647) (lf 131956428636256) (lf 2023647) (lf 2023647)) (node (lf 1657386792662171696) (lf 8560054936911655288840) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12684894357) (lf 3359103) (lf 12684894357) (lf 12684894357)) (node (lf 17114341563) (lf 112160789856286) (lf 17114341563) (lf 17114341563)) (node (lf 1810637) (lf 7822347334334842257472) (lf 1810637) (lf 1810637)) (node (lf 17249001705) (lf 1153049057485979662) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1409359877) (lf 17249050849) (lf 1062957274937262148) (lf 1409359877)) (node (lf 57728185999369) (lf 12886237248) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 8855301938875533361192) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1004406082002976804) (lf 15638257863) (lf 15638257863))) (node (node (lf 1679499) (lf 3309867) (lf 8707709970787567370278) (lf 1679499)) (node (lf 11879637135) (lf 1144037463741677664) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573321) (lf 102266795671606) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091597) (lf 140753059438696) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 3408225) (lf 140751448506424) (lf 12282159239)) (node (lf 35737953558553) (lf 8855301930079440338968) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 9298023804341949300790) (lf 14564368537) (lf 14564368537)) (node (lf 141303419314385) (lf 8707691939896383438856) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12953329823) (lf 878304192119652376) (lf 12953329823) (lf 12953329823)) (node (lf 2089119) (lf 7379535385880762466334) (lf 2089119) (lf 2089119)) (node (lf 141302345474257) (lf 9371954905720602493000) (lf 141302345474257) (lf 141302345474257)) (node (lf 1108019664322756792) (lf 8560081965106489327636) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1105927) (lf 3350935) (lf 6789149506826970382372) (lf 1105927)) (node (lf 128104984289445) (lf 16912449571) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 9371873823335123632168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960348811304) (lf 950362886877184042) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671480967) (lf 3391803) (lf 936846590436851754) (lf 10671480967)) (node (lf 1450033) (lf 9297870665461944008728) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 131953878499386) (lf 1990867) (lf 1990867)) (node (lf 69826572574799) (lf 1153002877594271752) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715631349909) (lf 3178861) (lf 1153049060572987452) (lf 101715631349909)) (node (lf 1531963) (lf 9371873814539030609944) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 9371954895824997842998) (lf 1007643) (lf 1007643)) (node (lf 9224480056519836713138) (lf 1153049057083326472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 10603487262) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 9298059819944828796958) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 9372081019704308629600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315707) (lf 828752502127525924) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4899020807) (lf 3195157) (lf 8560118002699601379364) (lf 4899020807)) (node (lf 1342130966965346338) (lf 1135014320695902262) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1495254456089550916) (lf 15033794656) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 7449976939) (lf 122609506582576) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3227973) (lf 1153019372953288752) (lf 12013707411)) (node (lf 102816619585683) (lf 918828892184739864) (lf 102816619585683) (lf 102816619585683)) (node (lf 974931) (lf 138551887888456) (lf 974931) (lf 974931)) (node (lf 16175194319) (lf 6789140484234552836104) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080595979) (lf 3539313) (lf 140753059315816) (lf 2080595979)) (node (lf 173727132655674) (lf 8855193846986918133790) (lf 173727132655674) (lf 173727132655674)) (node (lf 9224371956932425629850) (lf 9371864826031473524794) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023543) (lf 6936714440123032567822) (lf 2023543) (lf 2023543))) (node (node (lf 10847144904496058220550) (lf 1080953531370700830) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840344261) (lf 11544100904) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1044951121154342920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105067180221) (lf 114360619106346) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1597573) (lf 17114816759) (lf 1044936279357980728) (lf 1597573)) (node (lf 31338833174537) (lf 131952939393136) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 7084387486198430908456) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 122608164274236) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294652502148) (lf 3309861) (lf 6936768496512700645414) (lf 900812294652502148)) (node (lf 130304812916909) (lf 1144024269602144328) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 927853684967718988) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792429645) (lf 122609506746436) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1677910023) (lf 3391829) (lf 1153049059767681072) (lf 1677910023)) (node (lf 12416639143) (lf 9297978751853001097240) (lf 12416639143) (lf 12416639143)) (node (lf 2023575) (lf 139654083887216) (lf 2023575) (lf 2023575)) (node (lf 141303419363565) (lf 6936768480020026228744) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1548437) (lf 3473791) (lf 1548437) (lf 1548437)) (node (lf 1581215) (lf 131951999451166) (lf 1581215) (lf 1581215)) (node (lf 1040479) (lf 9371873836529263165504) (lf 1040479) (lf 1040479)) (node (lf 17248985305) (lf 792721505279934484) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630683653) (lf 17248952545) (lf 130855843659886) (lf 4630683653)) (node (lf 97318121824421) (lf 13691543628) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 7600959370658021179432) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1044951123033391140) (lf 16040911015) (lf 16040911015))) (node (node (lf 1679533) (lf 3162419) (lf 1062963872409681958) (lf 1679533)) (node (lf 16040468623) (lf 1144052854756982908) (lf 16040468623) (lf 16040468623)) (node (lf 132505178579145) (lf 113261912113206) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590573) (lf 140753461166163) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 3514795) (lf 936856487249608764) (lf 31337759285257)) (node (lf 1405154423445192728) (lf 7600959361861928157208) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1777865) (lf 9371846809433940754486) (lf 1777865) (lf 1777865)) (node (lf 9445818464107210014896) (lf 936852085713371144) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15100813465) (lf 954870333587488792) (lf 15100813465) (lf 15100813465)) (node (lf 1441187618913452080) (lf 9297996769550045495326) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345375905) (lf 9372026965513663807564) (lf 141302345375905) (lf 141302345375905)) (node (lf 8523849851) (lf 8707709960891962720276) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4765048839) (lf 3227913) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 101716705222793) (lf 17046683683) (lf 101716705222793) (lf 101716705222793)) (node (lf 5167996939) (lf 9298167911833444024360) (lf 5167996939) (lf 5167996939)) (node (lf 15638257833) (lf 1044951123436044330) (lf 15638257833) (lf 15638257833))) (node (node (lf 927828394254614662) (lf 3244349) (lf 936856486041649194) (lf 927828394254614662)) (node (lf 7583834161) (lf 7084306412609045069848) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 112163071557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143666995278) (lf 792721504474628104) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715631349897) (lf 3309933) (lf 1153052359107919932) (lf 101715631349897)) (node (lf 11585104750433446281242) (lf 9298239960631389061144) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1810635) (lf 8265006138411358617658) (lf 1810635) (lf 1810635)) (node (lf 1675407238955417700) (lf 1153002877996924942) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10773348921001831055364) (lf 819744752982736926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 9371864810638310735902) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1004393985495842824) (lf 1876163) (lf 1876163)) (node (lf 68727732084797) (lf 1062939682751217700) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2751668233) (lf 3375385) (lf 8560136017098110894116) (lf 2751668233)) (node (lf 12550774955) (lf 900827140340645946) (lf 12550774955) (lf 12550774955)) (node (lf 15906480331) (lf 837769597792239670) (lf 15906480331) (lf 15906480331)) (node (lf 7181262891) (lf 140751649767472) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220629) (lf 3375433) (lf 1153022671488221232) (lf 1220629)) (node (lf 1089971177395601554) (lf 102264782405656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 131955086458956) (lf 581655) (lf 581655)) (node (lf 140203773452495) (lf 8781388844198808289288) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 3277173) (lf 140753461969006) (lf 1269899)) (node (lf 12953559227) (lf 819749700785061918) (lf 12953559227) (lf 12953559227)) (node (lf 8389402717) (lf 9298167921729048674362) (lf 8389402717) (lf 8389402717)) (node (lf 2023667) (lf 936845489046159374) (lf 2023667) (lf 2023667))) (node (node (lf 11342766215) (lf 1144021518340046878) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 100066832859176) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 140752454746120) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 801737501433020464) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90117) (lf 9445872510601273245884) (lf 1044931881311469616) (lf 90117)) (node (lf 15503646887) (lf 918841537642201128) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 113260972589096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 950352989795991572) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3522841) (lf 1044949473765949476) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 1135014320964337722) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480325) (lf 1080963977670688822) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 116012436914236) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243039678052057092) (lf 3375437) (lf 8781496952580097933360) (lf 1243039678052057092)) (node (lf 31339772698647) (lf 116558433779736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777863) (lf 131955220676686) (lf 1777863) (lf 1777863)) (node (lf 1974385) (lf 936839991085285384) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 3375485) (lf 1153052362329145452) (lf 12550627467)) (node (lf 139101174472877) (lf 1080958479173025822) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037)) (node (lf 16577880247) (lf 8707709957593427836942) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 141304359002353) (lf 114361827065916) (lf 1204363)) (node (lf 57727649128485) (lf 12215148598) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123534344) (lf 8855274917277769089064) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274535) (lf 17181597856) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171595) (lf 3309863) (lf 6936804525309719674918) (lf 1171595)) (node (lf 15906349229) (lf 1008922877850550356) (lf 15906349229) (lf 15906349229)) (node (lf 8191291231262545068174) (lf 1135020367338766414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 130856045379694) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671562903) (lf 3359067) (lf 936852088934596664) (lf 10671562903)) (node (lf 12282388631) (lf 8855274908481676066840) (lf 12282388631) (lf 12282388631)) (node (lf 5973385241) (lf 8264979114614571089974) (lf 5973385241) (lf 5973385241)) (node (lf 132507191877809) (lf 936846588155150344) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1288081172555055126) (lf 107214597963811) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 17114292407) (lf 7527091324072197799966) (lf 17114292407) (lf 17114292407)) (node (lf 1826975) (lf 9298167925027583557696) (lf 1826975) (lf 1826975)) (node (lf 17248887001) (lf 936838892378947604) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 140753058922600) (lf 13221568645)) (node (lf 97318121824393) (lf 14228676692) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 9371846801737359360040) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 950362886608748582) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2080497671) (lf 3359031) (lf 1153051258119880742) (lf 2080497671)) (node (lf 1958059) (lf 6715326495137909162008) (lf 1958059) (lf 1958059)) (node (lf 1080987069898670284) (lf 139650191573046) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8855504637150434525356) (lf 6789041405042750504968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028832560988168) (lf 3309923) (lf 1044949475376562236) (lf 10330573028832560988168)) (node (lf 12416639145) (lf 8265060162915189489688) (lf 12416639145) (lf 12416639145)) (node (lf 761883) (lf 7822347328837284118582) (lf 761883) (lf 761883)) (node (lf 1990771) (lf 1153029265873731592) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 1135014318682636312) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 8265006123018195828766) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877)) (node (lf 17114833147) (lf 140751448211476) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10134610055) (lf 3375377) (lf 6789194542823244169252) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 900827140072210486) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 12215222326) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 950357389721616432) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 18254004238) (lf 3440961) (lf 1153051258388316202) (lf 18254004238)) (node (lf 16174686377) (lf 8264898033328603856920) (lf 16174686377) (lf 16174686377)) (node (lf 8117540287063797563540) (lf 138551351017536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192090831) (lf 114359947821064) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 1153049061109858372) (lf 7969714099905612644488)) (node (lf 12550824107) (lf 6862945487022662680606) (lf 12550824107) (lf 12550824107)) (node (lf 1826971) (lf 7822320309438543102010) (lf 1826971) (lf 1826971)) (node (lf 16443662549) (lf 846764700405825550) (lf 16443662549) (lf 16443662549))) (node (node (lf 1026915284316102818) (lf 900809546275553310) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 950360685572194312) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675216444) (lf 114360350670886) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 155659) (lf 1720444884563640414) (lf 140749300826160) (lf 155659)) (node (lf 26940786663461) (lf 1409059) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 138549740404776) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 116009618112550) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 3473695) (lf 8781695104366632828964) (lf 110512261111941)) (node (lf 11611234469) (lf 1080969474624847936) (lf 11611234469) (lf 11611234469)) (node (lf 12322920488879339946054) (lf 1144016571477246010) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15772246187) (lf 1062972120223285308) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876933) (lf 3490125) (lf 1153029268558086192) (lf 10268876933)) (node (lf 11437512781245968695318) (lf 139648178307096) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023635) (lf 131955623329876) (lf 2023635) (lf 2023635)) (node (lf 62129722695729) (lf 1153012773199069192) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269909) (lf 3473789) (lf 1269909) (lf 1269909)) (node (lf 12953542839) (lf 102265185058846) (lf 12953542839) (lf 12953542839)) (node (lf 16980353237) (lf 8855355995265201438784) (lf 16980353237) (lf 16980353237)) (node (lf 17249001717) (lf 1062963870799069198) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597587) (lf 17249067233) (lf 1098981673909780540) (lf 1597587)) (node (lf 31339370061833) (lf 12483584058) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 7600923341861002149928) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 950356289404665892) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3195179) (lf 1153022670817132582) (lf 11476787339)) (node (lf 11879669903) (lf 1144030866671910996) (lf 11879669903) (lf 11879669903)) (node (lf 114912858317001) (lf 1135039059036438640) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091621) (lf 17181573215) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159251) (lf 3539291) (lf 936856486981173304) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 7527136356769936703512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 7600923349557583544374) (lf 15101272277) (lf 15101272277)) (node (lf 141303419347153) (lf 7231952413996934955016) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805829775) (lf 13087473688) (lf 10805829775) (lf 10805829775)) (node (lf 1499295) (lf 9297978755151535980574) (lf 1499295) (lf 1499295)) (node (lf 1585320401457348696) (lf 9372081002112122585152) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153056760913527000) (lf 1153014973027663892) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 140753461575790) (lf 11074183301)) (node (lf 128104447402121) (lf 16107462768) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 9371864816135868874792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040680) (lf 950356289807319082) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480971) (lf 3211577) (lf 936845490925207594) (lf 10671480971)) (node (lf 16040386703) (lf 7526983234382605828120) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 113262180548666) (lf 696403) (lf 696403)) (node (lf 1957999) (lf 6493920521460625080328) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349911) (lf 3228009) (lf 140751448539196) (lf 101715631349911)) (node (lf 12953526425) (lf 7822347312344609701912) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 9298113876334496874550) (lf 679963) (lf 679963)) (node (lf 16443662515) (lf 1098992667415445512) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 878294296917508126) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 7527172388865490616350) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 9371954912317672259668) (lf 942183) (lf 942183)) (node (lf 17114816755) (lf 747687708834709540) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13356032135) (lf 3490065) (lf 1153018272636338212) (lf 13356032135)) (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 1495245658989871172) (lf 13691617356) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 15638012073) (lf 950367285326413872) (lf 15638012073) (lf 15638012073))) (node (node (lf 1543675923) (lf 3547567) (lf 936846590839504944) (lf 1543675923)) (node (lf 1466419) (lf 819749700382408728) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 116561655005256) (lf 974937) (lf 974937)) (node (lf 16175194343) (lf 140748226887688) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 1062977069367787624) (lf 7969822190145161560200)) (node (lf 9224218816401005428890) (lf 7600815249972386922526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 8265060181606887161914) (lf 2056395) (lf 2056395)) (node (lf 16443547861) (lf 1071944681774759950) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368103) (lf 954870333990141982) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9298239963929923944478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 116012436488200) (lf 1990851) (lf 1990851)) (node (lf 141304224768237) (lf 792727003643379754) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1138821) (lf 17249067255) (lf 846777895753318456) (lf 1138821)) (node (lf 31339370061863) (lf 100067102187574) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503777927) (lf 7600878305864728363048) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 116010423418930) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3195173) (lf 1153055656032239652) (lf 900812293645844612)) (node (lf 11879686309) (lf 954873085252239432) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644899552838074382) (lf 1080973873275338824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930661) (lf 140750105600060) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954846693886673028) (lf 3457359) (lf 1098992670099800112) (lf 954846693886673028)) (node (lf 101717107957927) (lf 7600878297068635340824) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 1657386792662138928) (lf 8707628889501600137224) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14832378005) (lf 3383707) (lf 14832378005) (lf 14832378005)) (node (lf 1581239) (lf 113260301500446) (lf 1581239) (lf 1581239)) (node (lf 2072797) (lf 8265069192104676802624) (lf 2072797) (lf 2072797)) (node (lf 17249001657) (lf 1153051256509267982) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483101701) (lf 17249050817) (lf 140750643003460) (lf 2483101701)) (node (lf 89462576903014139050622984) (lf 13087801408) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119311039013061) (lf 9298023796645367906344) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 114360215822372) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734475) (lf 3326251) (lf 1153024869840420902) (lf 13758734475)) (node (lf 16040468647) (lf 1135039058432458864) (lf 16040468647) (lf 16040468647)) (node (lf 132505178595529) (lf 105565330604086) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091565) (lf 140753326932051) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6715326495144419672198) (lf 3440993) (lf 1153049060304551992) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 9298023787849274884120) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 7822320307239519846454) (lf 15101272265) (lf 15101272265)) (node (lf 132506789224625) (lf 8781478916191355863048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813471) (lf 864780748853870616) (lf 15100813471) (lf 15100813471)) (node (lf 1144019870952112286) (lf 7527109338470707314718) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 141302345441489) (lf 9371873843126332932172) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153056760108089528) (lf 8707655917696434176020) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 6936723459416915230756) (lf 1006706695)) (node (lf 101716168319113) (lf 16912769148) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 8265096200508301541416) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 1004406082405629994) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113810124955783) (lf 3506491) (lf 936852087995072554) (lf 113810124955783)) (node (lf 4362477609) (lf 9371657641756916432920) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 138550948364346) (lf 1728659) (lf 1728659)) (node (lf 69826438324303) (lf 738678308946083848) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307817394325) (lf 3195245) (lf 8781713131959281877052) (lf 119307817394325)) (node (lf 33539064487979) (lf 9371900836136794882072) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 9372080996614564446262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007157) (lf 1153051256106614792) (lf 2007157) (lf 2007157))) (node (node (lf 1315073083908046852) (lf 10940039198) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 141300197695665) (lf 8265060166213724373022) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 9372081028500401651824) (lf 1892581) (lf 1892581)) (node (lf 16846250171) (lf 846766900637040676) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1677795333) (lf 3227925) (lf 8707691955289546227748) (lf 1677795333)) (node (lf 1342130965958639626) (lf 1144014371850010678) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027432139) (lf 16107536496) (lf 14027432139) (lf 14027432139)) (node (lf 7315742763) (lf 1044951123838697520) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 3260741) (lf 6936804530807277813808) (lf 12013723795)) (node (lf 133603213598867) (lf 927836091439497240) (lf 133603213598867) (lf 133603213598867)) (node (lf 679959) (lf 139651399532616) (lf 679959) (lf 679959)) (node (lf 140203773485263) (lf 6936714436824497684488) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959676955) (lf 3178869) (lf 1071986467645800556) (lf 3959676955)) (node (lf 1423205656265465914) (lf 9297915704756752678942) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810525) (lf 9298086856935755857978) (lf 1810525) (lf 1810525)) (node (lf 8523800691) (lf 1153011674090078222) (lf 8523800691) (lf 8523800691))) (node (node (lf 88859811120682653817520134) (lf 1080971123556745246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 864785697729937448) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1044957718224109576) (lf 1876069) (lf 1876069)) (node (lf 141304224719085) (lf 1044928582776586282) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138823) (lf 17114816751) (lf 1062950677867495480) (lf 1138823)) (node (lf 57728185999399) (lf 131954482970736) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 7379535391378320605224) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 116011631378500) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3326245) (lf 936845490656772134) (lf 1138699)) (node (lf 15906250925) (lf 1080976073842098252) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967751) (lf 1008918478260535372) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 140751649931332) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3691192343) (lf 3424597) (lf 1153051258790969392) (lf 3691192343)) (node (lf 12416639127) (lf 9371765728147973521432) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002143725928598) (lf 139654889193596) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507192107217) (lf 936845488643506184) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1810581) (lf 3506559) (lf 1810581) (lf 1810581)) (node (lf 2089153) (lf 138549069316126) (lf 2089153) (lf 2089153)) (node (lf 778271) (lf 8265096213702441074752) (lf 778271) (lf 778271)) (node (lf 17248985273) (lf 846764700808478740) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630814725) (lf 17248952513) (lf 134154378543220) (lf 4630814725)) (node (lf 101716168335525) (lf 13691805772) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 7822320299542938452008) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1044957720103157796) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729888388) (lf 3195187) (lf 1071971071664439334) (lf 112161729888388)) (node (lf 1400999) (lf 1144052856904466556) (lf 1400999) (lf 1400999)) (node (lf 132506252353741) (lf 116560447045686) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307497500845) (lf 140753462091886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48932092846101) (lf 3539297) (lf 8560172059089269456956) (lf 48932092846101)) (node (lf 1405158271937216536) (lf 7822320290746845429784) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 14564270233) (lf 7600977392753112088630) (lf 14564270233) (lf 14564270233)) (node (lf 8892402629997261095088) (lf 8560136001704948105224) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15101075617) (lf 1008913529116033048) (lf 15101075617) (lf 15101075617)) (node (lf 1441187618913452080) (lf 7379562407478526738462) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9445746397716005191888) (lf 9372081008709192351820) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8389615731) (lf 1153024868632461332) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 8781397866791225835556) (lf 9597689991)) (node (lf 128105521225897) (lf 17046986878) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893214411) (lf 9371954888128416448552) (lf 13893214411) (lf 13893214411)) (node (lf 16175145189) (lf 1062965521945559082) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288457225) (lf 3277117) (lf 1153029268155433002) (lf 3288457225)) (node (lf 1369155863667154984) (lf 7379454317788934766616) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 102762089264516544363790356) (lf 113262583201856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584177088541573198) (lf 801728703729385480) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 119307817394313) (lf 3342701) (lf 1153055657642852412) (lf 119307817394313)) (node (lf 11585104750433446215706) (lf 9372026936926361485336) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 2056413) (lf 8855301948771138011194) (lf 2056413) (lf 2056413)) (node (lf 1675403390463279188) (lf 738678309348737038) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1315106069256880132) (lf 878301993499017246) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 581699) (lf 7822347315643144585246) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 950352988990685192) (lf 1876131) (lf 1876131)) (node (lf 68727329366077) (lf 140748495519780) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4899151881) (lf 3408153) (lf 8707709969688055742500) (lf 4899151881)) (node (lf 11611234443) (lf 918841538850160698) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 900819992575541302) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 140752455073840) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 3408201) (lf 7231970450385677025328) (lf 46730922074131)) (node (lf 1089973376418857106) (lf 105563317338136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974871) (lf 138552156323916) (lf 974871) (lf 974871)) (node (lf 17114718439) (lf 1153011673687425032) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532059) (lf 3252619) (lf 140753864622196) (lf 1532059)) (node (lf 12685107373) (lf 837764099294576670) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 9371954898024021098554) (lf 6241820749) (lf 6241820749)) (node (lf 2089207) (lf 8707655914397899292686) (lf 2089207) (lf 2089207))) (node (node (lf 15503532199) (lf 11275624488) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 102265856147496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 950352989393338382) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131196) (lf 828759099197292592) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 548869) (lf 2089087) (lf 1062946279820984368) (lf 548869)) (node (lf 15503515783) (lf 1134999476013858856) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 116559507521576) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 950362885400789012) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111943) (lf 3359007) (lf 1062963872275464228) (lf 110512261111943)) (node (lf 97318390292645) (lf 1144021520219095098) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906611405) (lf 1135007173199233078) (lf 15906611405) (lf 15906611405)) (node (lf 16040943819) (lf 122609506680892) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039678253408260) (lf 3391821) (lf 9002857881465015205936) (lf 1243039678253408260)) (node (lf 65424767508519) (lf 123155503644696) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023641) (lf 138552290541646) (lf 2023641) (lf 2023641)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805797013) (lf 3391869) (lf 1153055660864077932) (lf 10805797013)) (node (lf 16980123837) (lf 1135001674701570078) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 8855337980866691924032) (lf 16980386013) (lf 16980386013)) (node (lf 17114783975) (lf 1153024868229808142) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 141304359002337) (lf 1044938478381236284) (lf 1335435)) (node (lf 31338833158153) (lf 12214362166) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123517960) (lf 9371783751342576058408) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449927751) (lf 17181696160) (lf 7449927751) (lf 7449927751))) (node (node (lf 1269899) (lf 3326247) (lf 936849888703348774) (lf 1269899)) (node (lf 8707709976289488486564) (lf 1080980469741125716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 1144027566593523790) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639757) (lf 134154580263028) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268893319) (lf 3391835) (lf 8560136028093227171896) (lf 10268893319)) (node (lf 16577388723) (lf 9297996766251510611992) (lf 16577388723) (lf 16577388723)) (node (lf 6510288969) (lf 9297996782744185028662) (lf 6510288969) (lf 6510288969)) (node (lf 141303419347177) (lf 8560090965708674318344) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1288081172555055118) (lf 734173610880778264) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1532063) (lf 7600878300367170224158) (lf 1532063) (lf 1532063)) (node (lf 1843297) (lf 9371954901322555981888) (lf 1843297) (lf 1843297)) (node (lf 17248886969) (lf 1153011674492731412) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1071986464424575084) (lf 1220741)) (node (lf 128104984289447) (lf 15033720928) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906121) (lf 7600977385056530694184) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454227497) (lf 116012436733990) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5301723143) (lf 3424567) (lf 1153055656166457382) (lf 5301723143)) (node (lf 16040419471) (lf 6862900447727854010392) (lf 16040419471) (lf 16040419471)) (node (lf 1080987069898670280) (lf 105565599039546) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9298240007368015970476) (lf 936826796945555464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330573028832560971784) (lf 3342691) (lf 1062963873886076988) (lf 10330573028832560971784)) (node (lf 12416639129) (lf 8855355973274968883224) (lf 12416639129) (lf 12416639129)) (node (lf 1007711) (lf 8265069186607118663734) (lf 1007711) (lf 1007711)) (node (lf 7852679219) (lf 1044949471886901256) (lf 7852679219) (lf 7852679219))) (node (node (lf 352291) (lf 1144003925751349272) (lf 352291) (lf 352291)) (node (lf 12953559217) (lf 8855301933377975222302) (lf 12953559217) (lf 12953559217)) (node (lf 876645) (lf 9298167932724164952142) (lf 876645) (lf 876645)) (node (lf 16980599027) (lf 1153049057888632852) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3408145) (lf 6936768495413189017636) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 918841538581725238) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 12483657786) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 950360688256548912) (lf 16175145161) (lf 16175145161))) (node (node (lf 149536802717704) (lf 3473729) (lf 1153052357899960362) (lf 149536802717704)) (node (lf 16174817457) (lf 8855193843688383250456) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406036) (lf 139650862661696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194347) (lf 1044923083607834632) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 1153051260133146692) (lf 7969822190145161576596)) (node (lf 16845856947) (lf 7084306415907579953182) (lf 16845856947) (lf 16845856947)) (node (lf 1728715) (lf 8855337977568157040698) (lf 1728715) (lf 1728715)) (node (lf 139104664576213) (lf 114359947870222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412490009117514285188) (lf 900827138461597726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 8855446048566051340318) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 828737104602660872) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 1044926383753330726) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 548875) (lf 14093884496544902529118) (lf 828760198708920370) (lf 548875)) (node (lf 31338833174565) (lf 1409187) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 139649252048936) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 116009886548010) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 3490079) (lf 1153049058962374692) (lf 110512261243017)) (node (lf 130303739125925) (lf 1135012670153392192) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 918844286689706056) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224444023324234301610) (lf 1098994320172548156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295441557) (lf 3359055) (lf 1044949474571255856) (lf 14295441557)) (node (lf 11437512781245968597014) (lf 6863008534118911098904) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1728663) (lf 138552693194836) (lf 1728663) (lf 1728663)) (node (lf 1657386792662171752) (lf 6789167505832317108232) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12684845205) (lf 3506557) (lf 12684845205) (lf 12684845205)) (node (lf 1581243) (lf 105563719991326) (lf 1581243) (lf 1581243)) (node (lf 1810645) (lf 9298077853035035983936) (lf 1810645) (lf 1810645)) (node (lf 16577896681) (lf 1071971070053826574) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 141304358904033) (lf 140750106132540) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 12482797626) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035271) (lf 7822284270745919422504) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1004399484933111844) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3244331) (lf 936852087726637094) (lf 13624500363)) (node (lf 16040468651) (lf 1135030262339436640) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573325) (lf 1144046258291196016) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057823949) (lf 17181696208) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546503) (lf 3318163) (lf 1044949475108126776) (lf 10671546503)) (node (lf 1515577) (lf 7600923333064909127704) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 7822284278442500816950) (lf 14564368585) (lf 14564368585)) (node (lf 141303419347121) (lf 936849886690082824) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191075032088930599054) (lf 819744752580083736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2089143) (lf 9371765731446508404766) (lf 2089143) (lf 2089143)) (node (lf 193520556818524) (lf 9298077857433082495048) (lf 193520556818524) (lf 193520556818524)) (node (lf 1153056760913526968) (lf 6936768486617095995412) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 140753864228980) (lf 13221666949)) (node (lf 101716705222821) (lf 16107044931) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262138234951729288) (lf 8265069178910537269288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 950357389318963242) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3277113) (lf 8707655929791062081578) (lf 113810124955787)) (node (lf 1958031) (lf 7822131139562495524888) (lf 1958031) (lf 1958031)) (node (lf 1745107) (lf 116560715481146) (lf 1745107) (lf 1745107)) (node (lf 69826572574827) (lf 6789068426640514777096) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715094462601) (lf 3309929) (lf 8707908141265799938108) (lf 101715094462601)) (node (lf 12416524441) (lf 8265069170114444247064) (lf 12416524441) (lf 12416524441)) (node (lf 1007691) (lf 9371900852629469298742) (lf 1007691) (lf 1007691)) (node (lf 16577880243) (lf 140751448113160) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 94568940027934) (lf 1400995) (lf 1400995)) (node (lf 12953460897) (lf 7822320294045380313118) (lf 12953460897) (lf 12953460897)) (node (lf 942187) (lf 9298240000213807661152) (lf 942187) (lf 942187)) (node (lf 17114816747) (lf 765702107344224292) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 6936804524210208047140) (lf 7305658333200028598407)) (node (lf 58827831861259) (lf 1080963977066709046) (lf 58827831861259) (lf 58827831861259)) (node (lf 1495254455082893380) (lf 13825835086) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8855486620552901755048) (lf 114361021128752) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422724115) (lf 3178821) (lf 8560090987698906873904) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 837764098891923480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729111) (lf 123158724870216) (lf 729111) (lf 729111)) (node (lf 140203907735759) (lf 6125057697579801018376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 3482023) (lf 1071984268622545000) (lf 1269787)) (node (lf 1548349) (lf 7822176178857304195102) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8855355991966666555450) (lf 1663131) (lf 1663131)) (node (lf 139104664461525) (lf 1098966279539032078) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10846928731713944436742) (lf 1008895937332641822) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943859833552900) (lf 9372026940224896368670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 114358336872456) (lf 1990819) (lf 1990819)) (node (lf 139105067245805) (lf 828755800662409258) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1204357) (lf 17249067247) (lf 882806692772347960) (lf 1204357)) (node (lf 26940786663433) (lf 107214598930486) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 8264961092519480180776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 122607493185586) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 6567806593440074252326) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 1008916280780783688) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300615) (lf 1135017068803883080) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722662989) (lf 140752455172156) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1237015) (lf 3539279) (lf 140751448440880) (lf 1237015)) (node (lf 101717107957911) (lf 7822239225953552613400) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 139653010145376) (lf 2023623) (lf 2023623)) (node (lf 1657386792527921200) (lf 6567833598545164107784) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1548449) (lf 3408255) (lf 1548449) (lf 1548449)) (node (lf 12953510047) (lf 116558836432926) (lf 12953510047) (lf 12953510047)) (node (lf 794719) (lf 8855365002464456196160) (lf 794719) (lf 794719)) (node (lf 16577798329) (lf 1153052356020912142) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630585349) (lf 141304224686305) (lf 127557308776552) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 13423108168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 9371810772940340330536) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 116012436717604) (lf 16577847527) (lf 16577847527))) (node (node (lf 1417349) (lf 3178801) (lf 1153029267886997542) (lf 1417349)) (node (lf 1450127) (lf 1135039060579942512) (lf 1450127) (lf 1450127)) (node (lf 132506252353743) (lf 109963377180726) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057627309) (lf 140753327775852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 3473761) (lf 1153051259327840312) (lf 1253401)) (node (lf 35737953443865) (lf 9371810764144247308312) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843417) (lf 8265042165009354391606) (lf 1843417) (lf 1843417)) (node (lf 141303419117745) (lf 9002839845076273135624) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 123705863954585) (lf 878307490654584856) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 8264979101420431556638) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 8855446073854818779212) (lf 123709622460577) (lf 123709622460577)) (node (lf 1153055660596461752) (lf 1153018271562596372) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 936839992964333604) (lf 2617319431)) (node (lf 128105521160357) (lf 16912449603) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 8855392010868080934952) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 950367284923760682) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892706439) (lf 3178813) (lf 8707709972986590625834) (lf 13892706439)) (node (lf 62126769446953) (lf 92369177608216) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 139650460008506) (lf 1744981) (lf 1744981)) (node (lf 69826438291535) (lf 747685508200841224) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715094446217) (lf 3244397) (lf 9003074060844199149628) (lf 101715094446217)) (node (lf 33539064422427) (lf 9298167903037351002136) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827037) (lf 7527136375461634375738) (lf 1827037) (lf 1827037)) (node (lf 68727329415253) (lf 1153052355618258952) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1315106069458231330) (lf 10603749406) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 9445602263833815416992) (lf 8855355976573503766558) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925349) (lf 950349690455752712) (lf 1925349) (lf 1925349)) (node (lf 9372081034555501134010) (lf 114360216453156) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2751537157) (lf 3277077) (lf 1153022670682914852) (lf 2751537157)) (node (lf 10994736881380117200906) (lf 1144021519950659638) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871749) (lf 16912842876) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255299691) (lf 1044957720908464176) (lf 8255299691) (lf 8255299691))) (node (node (lf 12013756563) (lf 3293509) (lf 936849889374437424) (lf 12013756563)) (node (lf 837769598262853778) (lf 1080958478770372632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778263) (lf 116561923440716) (lf 778263) (lf 778263)) (node (lf 17114718443) (lf 936838891573641224) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302683) (lf 3195253) (lf 1099008065410072684) (lf 1302683)) (node (lf 173731159187514) (lf 9371702681051725103134) (lf 173731159187514) (lf 173731159187514)) (node (lf 6510321749) (lf 8265096210403906191418) (lf 6510321749) (lf 6510321749)) (node (lf 8523800679) (lf 6789194530728616263694) (lf 8523800679) (lf 8523800679))) (node (node (lf 10847144912192639614982) (lf 1134996726899245086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 1080958479844114472) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 140746615840776) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 1062942981286101034) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204359) (lf 17114783983) (lf 1098979474886524984) (lf 1204359)) (node (lf 57727112241161) (lf 138551552737404) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 7527109343968265453608) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 14161674400) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3162407) (lf 8560081975002093977638) (lf 2885804043)) (node (lf 12684992677) (lf 1144026466477916236) (lf 12684992677) (lf 12684992677)) (node (lf 114912858267791) (lf 1080976072298594380) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144652) (lf 140752455237700) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2080563219) (lf 3473749) (lf 1153052358302613552) (lf 2080563219)) (node (lf 101717107859607) (lf 7084387477402337886232) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 7379535399074901999670) (lf 1777753) (lf 1777753)) (node (lf 132507192107185) (lf 8560081958509419560968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990895282853200020) (lf 3539327) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114341535) (lf 139648580960286) (lf 17114341535) (lf 17114341535)) (node (lf 1843423) (lf 8855392024062220468288) (lf 1843423) (lf 1843423)) (node (lf 16443580633) (lf 1062937482922655764) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1122437) (lf 17248821441) (lf 17181573280) (lf 1122437)) (node (lf 92919941079177) (lf 13825761358) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 8265042157312772997160) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 140751649669156) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3227955) (lf 140751448358950) (lf 1171471)) (node (lf 11476983951) (lf 6198817661073102192664) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353737) (lf 123157516910646) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127393965) (lf 140753864646772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428896601853558792) (lf 3162467) (lf 8707746011679214305340) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 9298059816646293913624) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777817) (lf 8265060179407863906358) (lf 1777817) (lf 1777817)) (node (lf 9445818464107209818288) (lf 8707709954294892953608) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1008911880453079192) (lf 1080953530968047640) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223011896) (lf 7527136360068471586846) (lf 175926223011896) (lf 175926223011896)) (node (lf 8302034753247350751392) (lf 8265096221399022469198) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8389615675) (lf 936856484565254164) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 1153012775078117412) (lf 10134560903)) (node (lf 128104984289417) (lf 17046683715) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 9298239969427482083368) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 1071972721200316458) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 149536802717704) (lf 3350935) (lf 1062963872678117418) (lf 149536802717704)) (node (lf 11879686313) (lf 7527028270378879615000) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 116561118134336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541540430) (lf 828750301493657608) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 119309428072601) (lf 3162479) (lf 1062963874422947908) (lf 119309428072601)) (node (lf 12685107379) (lf 9372080980121890029592) (lf 12685107379) (lf 12685107379)) (node (lf 1810587) (lf 9298023806540972556346) (lf 1810587) (lf 1810587)) (node (lf 13724936101522781798484) (lf 765699907113009166) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95119098552453) (lf 878304192522305566) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 9298086841542593069086) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 950356287525617672) (lf 1925351) (lf 1925351)) (node (lf 68727329235005) (lf 792724804620124198) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4899282953) (lf 3424537) (lf 1153024869706203172) (lf 4899282953)) (node (lf 15772000427) (lf 954870335869190202) (lf 15772000427) (lf 15772000427)) (node (lf 14027432133) (lf 918834391085056054) (lf 14027432133) (lf 14027432133)) (node (lf 16846266603) (lf 140751649833016) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074117) (lf 3424585) (lf 936852088397725744) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 109961363914776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 139651667968076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16040911055) (lf 6494001586253917896712) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 3449251) (lf 1153051262549065832) (lf 10671579283)) (node (lf 139100906021037) (lf 900814494077878302) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369941) (lf 9298239979323086733370) (lf 8389369941) (lf 8389369941)) (node (lf 2023655) (lf 1153018271159943182) (lf 2023655) (lf 2023655))) (node (node (lf 100616656707719) (lf 878304193193394216) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 105564391079976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 122609506304014) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345000124) (lf 846773497706807344) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 90119) (lf 1720444884832141406) (lf 1071953479075741744) (lf 90119)) (node (lf 8486322021408760414342) (lf 1135014319756378152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 123156577386536) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 140751649538068) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 3408159) (lf 1071971071530221604) (lf 92919001325701)) (node (lf 11879686315) (lf 918839888039215168) (lf 11879686315) (lf 11879686315)) (node (lf 8707854109071898132676) (lf 927843789363068986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1044951124644003900) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876947) (lf 3440973) (lf 1153024870511509552) (lf 10268876947)) (node (lf 11437233557518980268054) (lf 131951596797976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777815) (lf 139651802185806) (lf 1777815) (lf 1777815)) (node (lf 62129856946225) (lf 8707610875103090622472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1319067) (lf 3416479) (lf 1153055660998295662) (lf 1319067)) (node (lf 16980091053) (lf 1144008873956327454) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 9298059838636526469184) (lf 1843421) (lf 1843421)) (node (lf 17114783927) (lf 936856484162600974) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 141304359002305) (lf 1062952876890751036) (lf 1597579)) (node (lf 57728185999397) (lf 13087719478) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 7379562412976084877352) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1004393987374891044) (lf 7449927719) (lf 7449927719))) (node (node (lf 1400971) (lf 3424553) (lf 8560118003799113007142) (lf 1400971)) (node (lf 11879669927) (lf 1135023667417153620) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125265038) (lf 1144030865128407124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 17181573203) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282175639) (lf 3440987) (lf 8707709980683172020280) (lf 12282175639)) (node (lf 135801968418983) (lf 9371783742546483036184) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 9371783759039157452854) (lf 6510288921) (lf 6510288921)) (node (lf 132507057856721) (lf 8707664918298619166728) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288081172555022350) (lf 878288798956634136) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 2089147) (lf 7822239229252087496734) (lf 2089147) (lf 2089147)) (node (lf 1585320401457348696) (lf 9298239982621621616704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248755897) (lf 1153012774004375572) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1351813) (lf 3227907) (lf 1099008062188847212) (lf 1351813)) (node (lf 101716168335497) (lf 15033983072) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 8265060171711282511912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1044957720237375526) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301854223) (lf 3506487) (lf 6789194546121779052586) (lf 5301854223)) (node (lf 1368207) (lf 7084261376612771282968) (lf 1368207) (lf 1368207)) (node (lf 1080987069898653896) (lf 109963645616186) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 1152999579059339272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462613) (lf 3178857) (lf 1071971073140834364) (lf 101715094462613)) (node (lf 106115288604825) (lf 9298077831044803428376) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 9298086854736732602422) (lf 680011) (lf 680011)) (node (lf 16577896691) (lf 1062963870396416008) (lf 16577896691) (lf 16577896691))) (node (node (lf 417827) (lf 1144021517937393688) (lf 417827) (lf 417827)) (node (lf 12953526449) (lf 9298023791147809767454) (lf 12953526449) (lf 12953526449)) (node (lf 942181) (lf 9371954909019137376334) (lf 942181) (lf 942181)) (node (lf 16980599019) (lf 1153051256911921172) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3440913) (lf 936845490522554404) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 954870335600754742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59929625468997) (lf 12886310976) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145129) (lf 950362887279837232) (lf 16175145129) (lf 16175145129))) (node (node (lf 18254004232) (lf 3506497) (lf 1153055656434892842) (lf 18254004232)) (node (lf 132503030833321) (lf 9297915701458217795608) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002017000365523092) (lf 112163608428616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735783) (lf 1062937482117349384) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 1153052359644790852) (lf 7969822186296669536392)) (node (lf 12550758555) (lf 7379454321087469649950) (lf 12550758555) (lf 12550758555)) (node (lf 2056403) (lf 9298059835337991585850) (lf 2056403) (lf 2056403)) (node (lf 16980549861) (lf 1044923084010487822) (lf 16980549861) (lf 16980549861))) (node (node (lf 1026913085091496068) (lf 918823944785068062) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 46734412128261) (lf 9298167906335885885470) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 1004403881100640264) (lf 1925315) (lf 1925315)) (node (lf 14020088509751603462204) (lf 1062940782262845478) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358985967) (lf 114361155977266) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1409091) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 6863008542915004121128) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 116010289201200) (lf 15638241445) (lf 15638241445))) (node (node (lf 756688309476966532) (lf 3522847) (lf 1153051257985663012) (lf 756688309476966532)) (node (lf 130304812884139) (lf 1135014321366990912) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339945998) (lf 927851485944463432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 140750105501756) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 3408207) (lf 1062963873080770608) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 7084369463003828371480) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827015) (lf 139652204838996) (lf 1827015) (lf 1827015)) (node (lf 13577312605488510992432) (lf 936842190108573704) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1319061) (lf 3539325) (lf 1319061) (lf 1319061)) (node (lf 12953542815) (lf 109961766567966) (lf 12953542815) (lf 12953542815)) (node (lf 16980353229) (lf 9371864829330008408128) (lf 16980353229) (lf 16980353229)) (node (lf 16577896633) (lf 140751448162318) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1089541) (lf 17249050865) (lf 114362363936836) (lf 1089541)) (node (lf 57727649128457) (lf 13087752250) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 8265006128515753967656) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 950362886474530852) (lf 16577798375) (lf 16577798375))) (node (node (lf 1417355) (lf 3260715) (lf 8560136018197622521894) (lf 1417355)) (node (lf 1450151) (lf 1135030264486920288) (lf 1450151) (lf 1450151)) (node (lf 132505178595533) (lf 1144052855360962684) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823917) (lf 140753059340392) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282224791) (lf 3375457) (lf 1062963873617641528) (lf 12282224791)) (node (lf 35737953558569) (lf 8265006119719660945432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777877) (lf 8265006136212335362102) (lf 1777877) (lf 1777877)) (node (lf 132507057660081) (lf 8560117987306438590472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805829785) (lf 878301993096364056) (lf 10805829785) (lf 10805829785)) (node (lf 17114259615) (lf 7084387480700872769566) (lf 17114259615) (lf 17114259615)) (node (lf 193520556818520) (lf 9298086864632337252424) (lf 193520556818520) (lf 193520556818520)) (node (lf 1153056760913395896) (lf 936845489448812564) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 97318121808009) (lf 16107724912) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 9298086847040151207976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 950360687853895722) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892706443) (lf 3359035) (lf 1153018273038991402) (lf 13892706443)) (node (lf 1071953479747289230) (lf 8855148807692109463576) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728707) (lf 123157785346106) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 936830095480487944) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954912905) (lf 3342697) (lf 8781695117560772362300) (lf 88520954912905)) (node (lf 864792845495894168) (lf 9298086838244058185752) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 614427) (lf 9298167919530025418806) (lf 614427) (lf 614427)) (node (lf 16846315699) (lf 8781695088973470040072) (lf 16846315699) (lf 16846315699))) (node (node (lf 1466531) (lf 107213927727134) (lf 1466531) (lf 1466531)) (node (lf 17248559265) (lf 8855337962174994251806) (lf 17248559265) (lf 17248559265)) (node (lf 876611) (lf 9372026976508780085344) (lf 876611) (lf 876611)) (node (lf 17114816699) (lf 792723705108496420) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1122313) (lf 3178773) (lf 936849888569131044) (lf 1122313)) (node (lf 1342104577679573002) (lf 1080971125167358006) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1495254456089550922) (lf 14228488276) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1925227) (lf 116012436815920) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3195205) (lf 8707664940288851722288) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 900814493675225112) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 680007) (lf 131954818023496) (lf 680007) (lf 680007)) (node (lf 17114734831) (lf 6493992579054663139336) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080595987) (lf 3506545) (lf 1099005866386817128) (lf 2080595987)) (node (lf 68723839311931) (lf 8264898036627138740254) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 9298077849736501100602) (lf 2056347) (lf 2056347)) (node (lf 1135041812513980628) (lf 140748226936846) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10847144912192706764834) (lf 1008913529518686238) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111747322053) (lf 9372080983420424912926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 122609506254856) (lf 1597603) (lf 1597603)) (node (lf 139105067245757) (lf 846770199171924010) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1335429) (lf 140204578889967) (lf 114361558630456) (lf 1335429)) (node (lf 57727649128487) (lf 112163273670732) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9371765736944066543656) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 116011094507580) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294652502150) (lf 3260709) (lf 6789194543922755797030) (lf 900812294652502150)) (node (lf 12685025453) (lf 1135017070347386952) (lf 12685025453) (lf 12685025453)) (node (lf 131405666967755) (lf 1144024268058640456) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 116012436979780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080579607) (lf 3375445) (lf 9003056039848619868208) (lf 2080579607)) (node (lf 135802102669491) (lf 8264961083723387158552) (lf 135802102669491) (lf 135802102669491)) (node (lf 1630359) (lf 138554572243056) (lf 1630359) (lf 1630359)) (node (lf 132507192107241) (lf 6789194527430081380360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1810593) (lf 3441023) (lf 1810593) (lf 1810593)) (node (lf 17114341559) (lf 123155906297886) (lf 17114341559) (lf 17114341559)) (node (lf 778319) (lf 9298086860234290741312) (lf 778319) (lf 778319)) (node (lf 17248985321) (lf 1153055654555844622) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483200005) (lf 141304224686273) (lf 129756332032108) (lf 2483200005)) (node (lf 89464347826477860678565896) (lf 13423370312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 7527172394363048755240) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 122609506484260) (lf 16040911047) (lf 16040911047))) (node (node (lf 1679493) (lf 3211569) (lf 1044949473900167206) (lf 1679493)) (node (lf 1958065) (lf 1144046259834699888) (lf 1958065) (lf 1958065)) (node (lf 123709085556937) (lf 112162400469046) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590605) (lf 140753327874156) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13745439023113) (lf 3490145) (lf 1153052358839484472) (lf 13745439023113)) (node (lf 1405158271937331240) (lf 7527172385566955733016) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101272217) (lf 9298059833138968330294) (lf 15101272217) (lf 15101272217)) (node (lf 9445818464107210014928) (lf 1153022668803866632) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12953329817) (lf 918841536568459288) (lf 12953329817) (lf 12953329817)) (node (lf 35738222010417) (lf 8855274911780210950174) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345441441) (lf 9371954907919625748556) (lf 141302345441441) (lf 141302345441441)) (node (lf 2056315) (lf 936852086518677524) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 8560036937906308562980) (lf 2617368583)) (node (lf 128104447385737) (lf 16913031292) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 8855446054063609479208) (lf 7181279307) (lf 7181279307)) (node (lf 15638257865) (lf 116012436766762) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892837519) (lf 3195197) (lf 1153024870108856362) (lf 13892837519)) (node (lf 7583703081) (lf 6862945483724127797272) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 109964048269376) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584177088541573222) (lf 765699906710355976) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 119309428007061) (lf 3260781) (lf 1153051259596275772) (lf 119309428007061)) (node (lf 67624059232299) (lf 9371954879332323426328) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810643) (lf 7600923351756606799930) (lf 1810643) (lf 1810643)) (node (lf 68727329300565) (lf 1153055654153191432) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10773348921001831055364) (lf 13087522846) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 9298077834343338311710) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1004392885984198664) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 1044925284241702948) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852209157) (lf 3293461) (lf 936852087592419364) (lf 40133852209157)) (node (lf 10994736881380117200906) (lf 878307492936286266) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980293) (lf 17047060606) (lf 13758980293) (lf 13758980293)) (node (lf 7449960491) (lf 1071972721602969648) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 8560118009296671146032) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 100065759117336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974919) (lf 123158993305676) (lf 974919) (lf 974919)) (node (lf 16040943823) (lf 8560027915313891016712) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 3228021) (lf 140753327751276) (lf 1269907)) (node (lf 173731159212093) (lf 11544018974) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510321741) (lf 8855446063959214129210) (lf 6510321741) (lf 6510321741)) (node (lf 8523800631) (lf 6936768483318561112078) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282306727) (lf 1135014319085289502) (lf 12282306727) (lf 12282306727)) (node (lf 125907571875973) (lf 1135001675372658728) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 140751649439752) (lf 7852597349) (lf 7852597349)) (node (lf 139104127525053) (lf 1071950180540858410) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1335431) (lf 9445881521099734106334) (lf 140749837697080) (lf 1335431)) (node (lf 31339370061861) (lf 139651064365182) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101532535098123534404) (lf 7600896320263237877800) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892455) (lf 14966980768) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3211559) (lf 8707655927592038826022) (lf 2885902347)) (node (lf 130304812884133) (lf 1144026468625399884) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 1144026467081896012) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590604) (lf 127557510496360) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691241495) (lf 3424599) (lf 1153055656837546032) (lf 3691241495)) (node (lf 135802102669479) (lf 7379535382582227583000) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 7527109351664846848054) (lf 6510288981) (lf 6510288981)) (node (lf 132507192074449) (lf 8707655911099364409352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 107212987195422) (lf 1302559) (lf 1302559)) (node (lf 1532087) (lf 6863008537417445982238) (lf 1532087) (lf 1532087)) (node (lf 1827023) (lf 9298113881832055013440) (lf 1827023) (lf 1827023)) (node (lf 16443580601) (lf 140748226986004) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000343173) (lf 9482770506746634698944) (lf 1062977066146562152) (lf 10000343173)) (node (lf 128104447402149) (lf 13826023502) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 8855337967672552390696) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 950352991003951142) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 3277107) (lf 8781695105466144456742) (lf 2080497675)) (node (lf 16040419495) (lf 774706007527112728) (lf 16040419495) (lf 16040419495)) (node (lf 1008921229322191048) (lf 131953610063926) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298240007368016167116) (lf 140753864745076) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573011789929414664) (lf 3195235) (lf 8781532987974186729532) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 9371846792941266337816) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 9298077847537477845046) (lf 761931) (lf 761931)) (node (lf 9445818464106941382832) (lf 1153024867827154952) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1335331) (lf 1080971123154092056) (lf 1335331) (lf 1335331)) (node (lf 175926223011888) (lf 7600923336363444011038) (lf 175926223011888) (lf 175926223011888)) (node (lf 9445746397716005191840) (lf 9298113889528636407886) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8523833459) (lf 1153029266679037972) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 128105521160329) (lf 17047249022) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 9372026945722454507560) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1098994318964588586) (lf 15638241481) (lf 15638241481))) (node (node (lf 18253725704) (lf 3375425) (lf 140751448391722) (lf 18253725704)) (node (lf 12953460909) (lf 7600815246673852039192) (lf 12953460909) (lf 12953460909)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503584176538450182222) (lf 846764700003172360) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119309428007049) (lf 3211631) (lf 140751448604740) (lf 119309428007049)) (node (lf 16845873339) (lf 92369580261406) (lf 16845873339) (lf 16845873339)) (node (lf 1827019) (lf 9371810782835944980538) (lf 1827019) (lf 1827019)) (node (lf 1675407238955302996) (lf 792721504877281294) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 125905692598437) (lf 864780749256523806) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1004399483054063624) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 828753601639153702) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79791760605869319544422404) (lf 3473689) (lf 936856485638996004) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 1080966176089964602) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906513101) (lf 927841590339813430) (lf 15906513101) (lf 15906513101)) (node (lf 15906726091) (lf 140752455139384) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243006692703223812) (lf 3457353) (lf 8560136023695180660784) (lf 1243006692703223812)) (node (lf 1499191) (lf 112160387203096) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 116562057658446) (lf 1777875) (lf 1777875)) (node (lf 17114718415) (lf 6789149491433807593480) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579275) (lf 3187075) (lf 1153052362060709992) (lf 10671579275)) (node (lf 16980091067) (lf 918828892587393054) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 9372026955618059157562) (lf 8389369933) (lf 8389369933)) (node (lf 2023607) (lf 936852086116024334) (lf 2023607) (lf 2023607))) (node (node (lf 127005875314855) (lf 864783498371137576) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 109962437656616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 140751649488910) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513899808129212) (lf 882802294725836848) (lf 9445872513899808129212) (lf 9445872513899808129212)))))))
set_option maxRecDepth 524288 in
private def p40315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d14311820908a23c6c146925d9e8e1c2c2fa864aa4b7070c0f8805705823b1292ac62724a9496631092578e12192a924c1951dc5467e1ee88b98906100a441c3d90c06135c1f64481890211d42b841e1808e078242ac97f1171200e0a181e790aa220a0f0d2431e96492479c92511e8e1f6c2fe88031d9e114478d81c903c2173491b81e71e82183c26b8f450e161a6c4aa884912ee1d7a0f0d2431e96492479c92511e8e1f6c2fe88031d9e114478d81c9246e07840f38f410c1e135c7a2875d0e1625dc424828b12aa467c787525585863d22929c8bd12f622b2926c75d08c649325f9c1c90c1e079a401d2491e72490c7a584511e3607240f3860f0c2a3d147a387db10061d0439d882f1816085c1648f029007490c7a592491e723d1c3ed84511e361c2c68b8c09042e3c0c5f988330ff71fec2ad880297e72fcc7968ee3063205441a752518c2a493e0e481e6a49b135426b84031e81492e033851aa48f0f7420148f391e62fd64b1897897e7114478d92491e720edc9218f4b0392011c5f982a11e8e1f6c5fa81e697ef1a6c16d924712a52fd67a384511e36183c7a2870b045a30245fe924b18152fce2288f1b24923ce41db92431e9607240f2860f0c2a3d147a3870b045a1f6c5fa8bf317ee492e41b8740909723cc42589790eb549260e48047053a0782923c981116d491630c81e38392078a921c6192483072402381e6a47f174444f8981127d47be0e491eea47b03c4900523b9e92256e1668ec490a321444ad523992fe227291bc1c9009e186c0f3523592a21a72919c7191e99228642488a0928b17444288944a46319cc138522f8d7e48b633e922b8cfe15c2914c2db244f22744bf88b4a44b072430c874b03d2005417c52238f363d3290fc271243b19cc90bc2a11e8d485644f920b930222aa228c45104720a4c0e4804703c122fe42588bea3e3484446a51cb839207a2476c1c9117511462288f4b11930a4c0e486191177011c0f448718e5a3d32360c8b912fe2322228cf030526072422886c11e8a094490b46c1852622ec79182ff23fe3cb44768f390386188c10d88710fae1f6c7a38f4d0c2a1cb4360866f0d023c3c15a8ec5013a47b444f8845115609ca476c1c923e121c614991ff1e5a17dc9058ecf0436188c476864f082e472c3af8979109623cc3a98deb10e2486c90a8c6ea4370f74027861b07fd21c69058ecf08c621c47a083d900720fb2438d20b1bd60f74027861b10e210028e5c4d509ae3d044bac3dd009e186c20048ed852617dc9058ecf0392252442289750ebe135c7a0804f2395114678181c324163b3c90d820904a23d142fb862308a2135426b8f4107ba013c30d8401082e193c90e894688a33c0c90d82511e8a188c2fb82090ea6482c7678deb11da3d041ee804f0c361144327841708020ffc438c5890a5e1392228c1c3128e25244218845113a21c42288001243d23b690d82511e8a188c2fb82090386482c767803911da1c0c32589471292210c422889d10e2114490fc009020523b69058ecf0072486c1288f450c460a4c10481c3243a0f642fb88ed128e25cc1f6864b0ebe118c34b87d72449486e9058ecf052647fc79691fb1e820f64301803909ae486c7a286230436487c3af87d72446227442188ed128e0fb432584630e061a5c912c6c51e8d488e796821b0c4648860e181eea43f086c31181c312e64876421889d03dd486e14992198392485e30781e2a42b1634273521392e648464bf88a89177070c9058ecf052647fc79680ed0e8a0c0417688b9108625cc45d91fb1e82180c26b875a91770a4c8ff8f2d0602070c3a2920b1d9e03b417688bb108a227c10482511e8a188c0f7520f9e8e18540f4520d913e260445d520b831e3b8a904c00905d9481e3bf832b0a0e1ec2902c52d2407163427248f192f623c2900c74b05f547fe023824d23fb07240f051fb8392013c30d81e4a3f325548fbc97b112947d6300803703b547ce30a873aa3e30d748f7c2f505ee00542eb81e88d93160429585bc8d8b1b142ea86c8a3db071402b81f0a3d7218c8f4c9931109479e27e888912fa247a8f1d1e32301479602a862303e1478e8c28705230d47862ce85b70b6a207c2b584a091ff25b447f51df8b3a1334295851aa3bb085c1058ef6a3b7167429a88390b7d47660ba81aca3af167c8d94439887210a428d51d5a3921c028e9c36b23a31f4c3e885f088a3188c0f9444b88a2140c22551cf87ba137c30b8402a39b07248e5c61b03d1472634286830ae1471e22e85710d0612a28e2c53b02cd470e0bb81790059470629d8168a37f24c4329c9871231194632985c30ca146f64c38930a377115423551b988be12a240cc5a10a3620642b844f589f613d440351b78b3e102422d84ab094546d62ce84b12367102425351b18812167425884a2a35f167425b85830b7546b63e48800a357116c24351a98286469e442899310f146961a2853d02d1468e2cd81730f8206948d0c80702d7223449c899a82c305ac2838160a33f19cc34d46b78c4219dc36c466383be198c13146a58d4a1adc2f8519d8d4e1ae42f8519b8a2a1414046844ca333165428f85750b55465e08f81a2a32b15dc23551939e923d1c3838f1aa323165429385aea31f15dc8c6c5950b4f149c2d340a5814a02a42b8518b81e20be28c4c1c103ad) (ReplayFast.packedGroup 6 0x3a407a80f301e23b3c01b866f1bda0bdc2eb85e50e861d3c3a6874b1e9618140ec8895112e25ec4b1895510ea25e48f78283241a3ce41478f47020602cc77a86051bd637bc26a84d71e821004201843908c63d14385869ca41b02cc77a8605241a3d1c3ed924d0d3d48360598ef5006e37ac6f7810309aa135c904cf4123e7120420151ef9e1e0a7c311919390a63d126f6c35101663bd40e082711bd119be0598ef51152227478181c10b9207c400380571d8a19bc1a888ed1bd30d8c787495b92f623641b848ed838209ba337c66f0046073c4ad8f4717ee23b47874bf785220a0a4adc6730ce23c3c1628f48929702cc77a81c105fe0c4c781820b03dd22ee00e82f490a71e947a648458a5a146a421c4390cd918a63cf8f2c88a307042fd81da851b01ac10341e9809a473a0f0c2cb1d8902ce2288f1b03c202cc11d8f2d108a3ce41db81e9047e3d141468f0f038a08240e482a11e8e19cc38585f517ee0b6c3ed88b51e96210c4548629243e3c8c1a883210e960bda422c29d03d11ed638582da8f5b1eb428287b483d302cc0f0823f1e8a114478d81c905923d24023870903d247cc639426d84e600342e8413b92f6252a059c28d1e1e07140f082091bda3c0c09d832d04aa3d1431180b305d609b418888bb18c647bc1a883a5074e09c45bb8c771156047c3bb88450616227c46291ed10a622240d348bb83c208241468f0f1e06114409d82551e8a188c136829f1086251c78d82a124b909b61468f0f039219cc7a3861511760a3490e8f0e81673c0c0f0813b04aa3d14311828d1e1e0824791826d1156211444f91ed1d8a23b47918f0303c208241468f0f038a114409d82551e8a188c13688ab108a227c8f68ec503e201444af80b31e360b347a487090db2122492f80d884db3c0c0f0813b04aa3d14311828d1e1e071410481c90c5209b41a98f391bd22274421886f232609cc001800b008e06640f48ecf0c361864081895b1e81464e1468f0f039219cc9318f469bd33c0c0f0813b04aa3d14311828d1e1e071410481f123da001c762827311db0b34932426d838a09c413785cd000e002c0f8920d05dd04ee14684511e063c3c0e281e104123cb4133860f027609b4791830103de227c42288ab11da18a61468f0f038a487c1a9862892b7135c7a5426d84da483a424c60f11d90a7e0e2889d115207c4003827284db04ec796828d08a23c0c78781c503c2082478d826d1e9219dc42481ef03e247b417f80071d8a09cc45488ab1086211445a895f12b60ed41db8f391dc60a7c1ae81ab23260ecc40286d692b7078422882091e360b6c15091929093078410484511e36227442188b5053a0a8479c919306e70edc16d426d851a3c3c0e28849243e256c136837292b70a3478781c510924874139484983c204ec1468f031e1e08244558845113e47b44ad413b88a23cb478d920f02760edc314c29d1e710dce1468f0f038a482209dcf2d1e0621241808f2306060bfc90786271e9218a431585c9051a3c3c0e281c91bda37a41668ec5013a09cc77188a9053a0a844218f391e8e23547a68815079e3394405899710a6247c27e813b05ea0be41a8874b06e61f6c7a5413b8a3a3cb407880f31d9e059c09d8afa90933c0c3138f49051a3c3c42481e11e06189c7a485c9051a3c3c0e2820904e622ac422889f03da015c4ad520f808e483a904c273109302744ad40b3a4ce48244248f230166008c009828d1e063c3c0e281e10412072412a8f4503d2188c2eb81ef05fe0be2933c0b30026483e22881e10392099c30781e8a41302cc04d8013051a3c3c0e281c924112126059809b00260a3478781c503922124904c89f108a22ac1398673241d212604d92090166004c14684511e063c3c0e281e104123c6c0e481ef03e247b417f830100123b1479680cb04aa0b347a28f490e1219dc13988a9115622b44218845109222d44af88bd05b61b5c1da880507660d44177874503d218647a55209851a3c0c78781c503c208242e485cb0c4609cc7a288ab115a095442288491e5a227c45e92088167026c1468f031e1e07140f0820901663c8c93388ab115a2114424889f117a49a42e586231e8a09547969209860248240f65269851a114404d80b31e46499c4568849117a22ac422895f113e22a44218947116a3c0c78781c503c2082478d81ef03e247b417f830100123b1479680cb04aa0b347a28f490e1219dc36b82db100a0ed41d9835105de171c3255267851a3c3c0e2921f04e60d4c3398f39053e3d1a059c09b051a3c0c78781c503c2082405982a11e8e19cc05182731d8a485e45688a123d902ce90b81e104120a342288f0f038a026c2e482731152210c45a8f1b24ce3ce478186231e8a095479683b705b622ac422889f11aa008c0e48f4d014602cc762805703da3b8c17f83cf05ea33641a8869706e5499e0f0809b00460a347818f0f038a082414f8f470ce609cc4558845113e499c17f81ef03da189c02b923aa4cf07241ae82f4a4cb19dc7a448419082003a146c28b03920a3430788ba851b0a340f084510576099a92ac05724aa07c2931c61511750a360f0820904763c0c12a8f450c460a34421889d24b549864bd88d8a4bf06ac771428d83c209547a284511e360724146804703d218547a382c30e161cec639428d928e078411d8f0304aa)) (q (ReplayFast.packedGroup 6 0x3bd444a894105320f1415782b71e063d2410682110cee189c7968f4500d607043a2800503b50f1614f80b31dea3c6c10f822323263cb214cc8bd053e00bc79180b31dea07042e386010c0a17ec7a38f4b1e8a19bc76780ed05de0d441a98f3905323c6c10f862885331fd414c83c5071119be0598ef50c0a3d2c3008f470c0e3d040268483239d0a7e0598ef503820a7c78182bb05920b1c7878f491d8a252c456897b112a22e214fc29f1e1e02cc77a88b903aa2244762897f059a19ba002c0050ba10a7e1618f490c4e496c4bc889c805f02cc77a81c1005e3cb44558f1b043e488c448897f113a22a4781829f1e1e0b0492a8ec4853f22a47819223112225fc0178f2d01663bd44558f1b043e0a7c0ea923a9153488c448897f115202cc77a81c105760b241638ded1e1d2fde34080a717ed488e0178f2d01663bd44558f1b043e22e2455c2a91e1e488c0598ef5055e0ad44558f02a3c30adc93280b31dea070415a91e0a44700bc79680b31dea08341578f02a43f498444a520f8a72146a906c53d02cd482629e877b0f6147861b08ec49bdf073c91e4ded9e923b144a5c67706c122ae76281d580ae070445581f10b8617240ea88f506c122ae0e0889d113e25fc4c08891115607542e2836091b7018c28d48538a0614148f0447992c6236a201c8931302232a1b0c09d04e50c9e3bf82f38a7219ac3d84275864e146a0f7c5930ff900be188802e80d71e7c7a5402f88f23d1c0598ef505e637ac7a5860503de0d4403581c1005e0a1c787885308f23d1c035802f050e3c3c33982f31bd63d2c14b8f390fb602cc77a860503de0d440e781c1000600dc13a8ecf115a462c4bd874312ee1d62017c4791e8e0bcc6f58f4b039e02cc77a8361005e00ec01b8f411d9e0f748c585d70e9e066479c87db18ea20042c7858b08050d8623c8f4701663bd41798deb1e9618140f783510382076c44a897b11b237b4787836112963ce26f6c89112fe22a423c8f4701663bd40f78351038248c2429c67310a6076a47ad211112111e60f788f502f611e26f5c1cf0e960be247ac2f3039e1d3c17c44799bd637bc1e9847890ef24b447a447980d60a6c23c4871a4722242429c89112fe22a413844858382076a23cc2f300d6073c17c85d70bca21c436143d388f212142b842f381663bd40788ecf006e07bc17980f501d200ac00a835100d6073c0e08deb1bde214c79c8ded1e8e0f4c7a5861110ee1f5c3e4837511b225ec44a887303b6040c30384d5241121de0598ef5006e07043b7879f09aa3d1408185fb10ee076c496889887a702cc77a8037038218140ed8895112e25ec4b188d910ea040c07f837109aa135c1e98135076a3d0433e834f0c2610042f8853904b647ce205844e9bdb03c405988531e723b3c0f783511dea07048fa889512f623649118f4b12971f6c1ba485381663bd40788ecf006e07bc1a8806b12960d8478780b31dea07040ed889112fe22a4138826f0cee02747a482b91d890f4e6f58def09aa135c7a0861323e507be03581ef07a63d320f7cded06263c0c18b831505fe073c0598ef5038237ac6f7920d05f648042eb85eb0e9e3d2c30281ef03b60754017803b006e08447a08ecf1e8a10e40cd818b07fe11dc2b841ef81663bd40e0889112fe227442981eea41b37b41898f03062e0c5417f8015005603a40788ecf241a488c7a5520d81663bd401b81c10c0a076c448889712fe258c44e88750206135426b8f41241a18340f7520d81663bd40e08deb1bde100421c81ef9e8a188c10881ee9bdb01ac0e780b31dea070417b82f50bae17ac3a5801501d203c47a58ecf0c0a00dc0ed8893112e26044b1894910ea040c07f84d509ae04d47a0834f0802082412d8241082e3d147818de98c46193a476d2491e7122ee339869e83c3103401641d987b2135c1f5406b9e3602cc77a81d904163c0c1048313039e088c7a28633040e01a4035801d1bd637bc0f082f884db070404e826f115a25ec44a81da83c31d343d4851a83b3073c0598ef50382076418988bb06a237b47878de9241a081c124894b1e8a483c3a1921f112225fc454893d11da09b404e81e11e91487e0598ef5243b07040ea520f81663bd40e781c12316483c7678f49006e0b2c0eb8ec5112202744bf88a904dd48360598ef50bbe18e43198f491e8a17ec9074de986a201949068ec50e9637a47a5520f839e02cc77a81c10cee09c4456897b112a075c01b918b1d9d483618991ef839e007417c4de981663bd430281c1013a09bc456897b112a075245dc1d90626073c8f788bb1bd147be0ec8313039e177c17b4de983b20c4c0e780b31dea070410382491e8a17ec6f68f0f05ee0bd43a180f11d9e00dc0e9889112fe22a449e8de904db19dc310826c9bdb0aec0ec4de985923d220ecc1d912f325fc44888b8929702cc77a86051e9602cc77a85fb0f3e3d1245cc0b31dea07041478f4b11723d1c30081d4917302cc77a81c103a618440598ef5005e00ec01b8f411d9e0f7426f88b8851f070430281d483b33c0c78d828f03b119be7a4829f8c4e19dc14f428f915222740598ef503820bfc4a581ed0b92189c00380571e923b1413982c51e1d076678181cf03b20bd40598ef506a207046f488a9113a09c413785c9000e07c20ecc8a91e063c6c0e780b31dea070401180150056) (q (ReplayFast.packedGroup 6 0x167c254481f8b42207a17dc1cf05f50bf60e782fc85f3073c17c42f5839e0bd217bc1cf05ed462e0e7918aa34b049c8d241ad8b4606b294fc53326891e063c0929e97ef07345fb51af8a6646ba9b0c02d237a04840b1535f8a5e1da43d7535d8816146a9adc3e508414d6634b9176a6af06842a7848ca6ab1a5c8245353803a044a9a8c11b0b4f149c2ca81432562169a401c5272332200c49d52fd807a023a4adc4cd0eda4bf23c2c78512b51a8635092dca69f167c204851aa69b20143dc883f0fc619943a987b0a6970874829534991a2221a9a3c4310a354d162ce8583096e16f2485c93912154af62ce92bca687183c3365341824e059a99fc69722ad16ae2ca85aaa67b166c08b81a2a6774abc0a153398cde0f0299bc8df077d4cd63e387c50be14cce2ae856f100123f64be88fca6634ac409e5261869e44a243ec87d12fa238c1de488d911a49841dc532f89d648ea984c585261146ce37891b2a65b208c3e192749323264c2cc8991100d49d62d09274917b25ec45e532b905e1f0c2d0877b24e94bbe3bf853d2002383c97791a4a6531f0491e5269a4d24c9e27684eb23414c963bf83450f654c8e269851aa367168c06b91b289b7132c26d44e189c24a5c1f986c2a5cf166c97353218aca146a98fc40708454ae629792b88e2f1c5c3fd531d865e0b541e0531b8ed231ba98cc7b30c62146a98bc821262b1dec3d7531387ca107a426c00f125a213295bc59b256d4c4608b8140a61f082c7fd44e5899a162c27251978b36465a951c40925454c3628b816291ff108c47f887e91d7039c436c8eb10d94c2e19a8ae89e134abc4334ef99e9e3be41088f08921b264c486414580f201f4577413d828a13b409e5309906a4782983c7ab253e22e2982d2af11c54ae626692b8a52f133494b429f899a0a7a981c93b11d20f0a4b5c96d12d54c0628385190f5d4bfe3be86550f554bf61f984e0a5731da495c48c39186264c97dc8df07814be63688712a5ef12cc8eb47f58b361fd297ac117077a1b2478752f39e4623828d0c599234148ee2cc923aa5e3116c2b852ef885e146a967c5950af21ee496752ed8da240a28d0d1a103454bae08681270a620592974c36f07794b9e0d186c907814b9633783bea40b133490248d1930e2342971c4cb07ca1362970c03d01754b7e4c988c2a493163492452dd8f021e142f84885910a4a5296dc2eb06154b6646a8374a5af498c1e05203899a480a96ac5512479139629884e4a3c3167425e85330b752216442836f23c123a647588e8a5a72664489c96d12254b4603d8142a553166c95452cf900e49742d552cd89a215c2965c6330cd94b2603d8004a58f029401652c589ae04fa961c7c50ff94b063bf87aea57f1ee491e52bd8b0612ec2dd52bb80f604fa954c7b92552465a2d4c5250b514ae62c584e4a503264c4c8923c926f237c47389931272221449b928103454ade2d381171276068c447c8eb111d4ad618588c592fa2312959c141256324cc957c97d10f94ab63be87790be14aae2c392989bdb0ef43e0817311be264c6f652a982d648f2953c5930f920dfc3fe47f58fea068a4c2c987130a1f92952c8df11ce264c49c8885126e068c2a185aaa447488c91e466f8cde26424bbc75911b225ec4bb52a38dda1282935d26b11094a863e687cb0be14a7e26887cb0ea14a76304866ca537223493083bea5331334272529787de138294ac11f1e1d4a4e2bc92918b2a24bc2d6528f899a1382946c939126d4a2e2c987f88e2f163c33d8717005d4a2607882f4a34f469c0a05287822e3c3a04cc40d0a35025e04b801101314a162c287fc9173196c45c52838d961c4a940c4ed0b5549fe320927d865a1eca93dc7630ed649e637a86fb0be149de03d8420a4eb1bbc40f526f90521dec2d087610ece1f0c93752738f7a0dbc3f152718b261ffa937c81f0dc21b9c2f8526d8a7a0592934c59924d149ae4c9892e9bdb16646f652698b5624bc4c98ded910a26446f648ab8a7a22aa77ac5991de9499e0dc8587033949968cc83bd24c724dc930c93911cd22062ce81b91101497e29c86650f6524662ce853512314976497925b9326264292ac7c90b1e1ac43ff524d925e4662924c10d033948f62cc8777100d24660dd8918a477201c911c99123c3264c46f83bca39f166c77ac5790c7a3bd44c284eb130e24c42d551bf8eee3bd28dec10b020e00b28c9c59d11013d2e2ce85870b7d3d26204844e9e8325043f14f23930e2612787c59b02e6068a48cc587107a16fa47dc4251232261c47d491b92fa246a781c4cb0a3e13748df91989deb16643dc863d100e3b3e4c2898713293b1648c898710f537b60d184fb100d220629a888092f3048c0b2495b8c5a207a4a0d1bd130922e63bd85a10caa17c43e686e1103d22ae0938164915313343b591c90be122763b087670be1225649c888c9103161441885be8feb0ef4364c8850cdf264c46f463d8f721f8a31dc59d0d9118a629787ae83af00ec0eb43c58a5a1634271429f8b120fbc27142998c7a18ec28d428d839618f414640f58bca17a407a82fa83b7256c45e40b392722202035c855112100be30486c2800b00bc0028f0e805f0a7c0598ef505520aec78d820b1e05001614f80b31dea0704002897b115a478478d820b1e060b241638dec800b0a7c0178f230166) (ReplayFast.packedGroup 6 0x4b52a39c1730f8249a2a38c1f704c551be0fc8260904f209c3e18593070a1ff2a36c6110cf617c2a35c07917e124a6494887707d151a633587b2a8cf031c06f5465818e0682a31c22121f1518634b8c6aa8bf01e4a2ec1170b4d516e03c8802a3eb01e48fa545987d21214a2bc8f71135515688584d71f691be633387ac8de71be437985f0a8a7184c1ff417f82fe03340d65451882a146aa27c11f26c9513606393a0a89713649c78470a893242c4cd54478f7a2482a22c77709fa265aa02d4050341510e30b83faa88320ac98a543fa51a16aaa1ec125012550ee436898e8d571ac435583fea8731454227543788121282a1ac54d08dd50ce4c69431a51a16b2a17c081024a5042350c6ab0d4150b6282851902c550ae02483fca85314640b24e21818e0692705c40726a138267048e0b04223882a13c53d0cce0d343d954258aea147c1f2938ca847199c1a687aca843032c068802ca72b12bc22d9394a83f16448e1819ca35712bc8d552358ba248d2a0ec82928371dec3d9541990421f0ca0bc77b103d4dd62c99374a82b140c28b8166a82719842f85283817a036c94184a8a82314f41a68166a81f186c923540da06a3f8c1088fd4a81714640b45409922624d2a03c12302d1501627c848ca8070f8c22654018ef20bda9b0c12526c14ffe248848f09f2153c0d053fd8812130a37dc6fb0dea22729fdc67b0d854fe602f8262a7ef251c49586d688ef13342b884e3009211dc9da53f59226266440548fb87ca15ec47d84daa7e701241ff53f18b32046c3bb884f133620329f7c48b27db4b4c40653eba3ba09a29f4c117018e04fc9f3d2af12214f960f3898ea7c7034c8ec53e1897a161c29985bca7bf101c063891111fa108a9eec8fd08414f6e237854d0fbd4f6627c8142a7af1dfc3d953d5808602429e9c52d0ed60fcc94753d18cd619841ff53c382f60dfc3e493c2a79f016c04853cd932e046c27e53cb89aa0f949ce9164a793207c36581a7091e4f1e489888a8133018c04c53c5a66a15c29e1c7ff0ffa15c4308867f0d854f063dc880ca77f190421153bd8a2a1eca9ddc54f08d54ee62a6880ca76f154440353b5814a02ea9d9d1e924b64b5696a9196932714ac4c953b18ce217d4326869d127a25229d7c03f01212446444891112f54eb69cd923ca75720bc95c876903221fea9d4c52f25721da407c928f027e0f8c9d3c4f908414e9601e80bb0036024297fd2ff266a1ff29d1c0b100594e86203848ca73f192c4938948a73b010c1fe49878262261a9cdc99b112a069a9ccc535107216ea9cbc535106216ea9cac6f109491fc63f88570a72749742d5539188d24e3e484891ca71b136c32989310b554e2e094802ca7131ee440353878d2e1c429c2c50723b14e0e32087b0a703185c1ff537f8a6a4df62c385bca6f7115424653798a9e12329bbc5fb23114dd60bd837f03394dce09480f6a6e31e6c94c536f909a24a29b6c60d07fd4dae0fb8266a6d3050c95789330b5d4d9e8f4892f0b5d4d5e3e1881ea6a31154245534d809a0ffa977c6d109154a9630683faa5471dfc3d852318812111a8fac33326a147963a987dea3bb00fc02184e2a39b04c48e3c0610a353c0e1fc928e932716042dd4987825600b24c0c46909162434481497f8fae4d324bec12725dd22a63b188a892f7165c9ab44e1899a13824b6c595254924de2ca8936917320a445c49658aea3c0a4b1c59f238d257602391cc92a712cc95141d78c0e075a1b0c1c306c1253e10a91dc928708748f2493f838a48c249cc1c123e906962cd81a483db070c0f645af8b2a16ba176c1c705d90bbe0e382ee83e3070c0f841f5838607d2139c1c504e509be0e2826e84e307141384277838a09da1f4c3d907d10fae1ec83ea87db0f641f6448d8b2e123226ec4cb09b9136626584d88b5b16542d648078b32201a0d0c59b0341069e2cd81a690131664404480d8b322032249c597092512462cb84908917165c245448f8b2e123a0e9c1c103a5213e49c884e90d724e4435490192722402423c97b108d21ce4bd887290b325ec42c49279302249a477c98111dd235e4c088d691272604449493d9302254a484c96d121121a64b6886889fb25f427e48a792fa229a48fc987123d24164c389049243264c49048cf9326233a46ec8dd12c924b646e894e91ef237447b4861925a218242dc92d10b523364b188cc90eb258c43a45d192fe1742420c97f108124ae4bf895c90bb25fc42e45d1927a1742494c9430ba1249e49f85d08aa724ac2a949259252154a491c9270aa524864918552923f24942a944fd923e13f2427c92109f9003e427800e908f211c00753658f8205cc8d053638c4607ce0e181f28b5316542d441a38b36068a9a2c74b01e60c5417c52978a5a162494b480b8b32202a4adc58b12b51e162d08784a64b14f499251b3896646ca455c34511554a260e79288878b13341e248838072220a4a5c1c512950c9e1a18326a3b3168c8ec5201839e48028dcc59f23710fee1ee83fa88030f74200475189a21d4207bc4d301ed07960e481e4840f072c10345c18b3a17022dfc59d0b7d16f62ce85bc8b7716742dd44e7899a139a271c4cd09c511861f0846087fb0f741fe43ff87ba0ffa251c59f094510561ef84148507073414144a58b3e1292250c59f0941129e2cf84a68953)))) (q (q (ReplayFast.packedGroup 6 0x133c2c981750ae158164848934ac073bf478e9069041e4272a53c3dd07be529ab00c251243157fe29795fd8b1a138aafdc52f09c557e629e84cf07be1dfc093851aa4d749ac0d155f7953e2a641f28aaaabeb20a4a0b55f3ab0e1afc33e881ea46312cc91855f18b02138aa09c769254d1f9e32c94128d0718b434185f08fc31f842a087e6ab23161cac8555da6ce069a8cfc5410aa24ada75bc88f133a2022375c0490c26467a372c6eb0dca17c2723c1f7065538ee2cf859d2ab9389e03780e69be7167c2ce8ead2aba3ada6ecc1cf039a0daa187c777061d250e0e1894280d701ac1774dd79bb2389c71d821d1bad37667238dd9042237ca723c20f0452391aae6c05f011d38b6ae68e2cabdf547432555ed8aee51caaf5c51f2a85577eaef9188abd30b041b555e78cee09c2af2c59d0b46578e0ac81bcabc3199c41f55d38496574aaefc85b1131577639982e8ab9b57346f982211c75573611195ccabb718e410355d988aa1ee4abc4e758886024a102c5e1040a00b2716ce2d1bbe08a473a55d780be016c1674e7f9cfe3a52aeac8ad0c4e015c45081f4aba718ccae8c05f040d573e3398272ab9b08bc6eb55cb8ce21a72ae4c03f01255336a668e94a89f1ddca2755c790e256aaae2c57928e539fe73f83b71cf5570e2b185610b42168ca6083b2ab831ee493455bf8aea51caadec0552b4956ee04e8272ab7301540f955958b3e168caca55b788fe541aacac0a32b2956d633b8272ab6711fc25f55b181365652a8fc5fb0e121884a8f921cab5f1c24ad6c6210c990d8e1b183b2ab57015cad255a980be00b2ad3c05703e1569631381f0ab471c0cac346a98d5217c2ad0c0a301b1567e8f692151295567602b959b8c4607c2accc64d2b2f24b4452559580b60362ac9c8f504e5564629b85be861f047c463830e861314f43d94307861213ec183558f844608a478b40958a7214f404a558d80664622ac5c4372435170e2e185c90d395626079832305f1561e33d86beab0b14bc2c58769251d1ba6374840f09414f162c793c4ab0710f43068043080156060dc93e0a8971484a25557f8c1218443d5557d8a4a54f2abdc5250b5d55e63689577101a13ac27b85ab2812122aabbc9991336244c946848b09d216aa9fac6d125de1ddc9fa55758a4a52aaab9c6610f6155c6021860d087a0ffa87ad12f21ea1c2c8965041a08a401c3859040aadf0434271556daada41c482b82191ded55b6ab6820d044a3c12ab6cf2f041e429aab5c96b126955a62c5858f248d555e30986170ff53bf677e8223042e08bc7764efdaaae08a41088efcaaaf555c77755678dda12fc3a055659dca3f941078fd6aac703c417e556184224872aafc211042e4192938c7c324e1557623f84c2aab721b449d5559895a16eaaabc21d209d555612791fc83c718540f155538b0214ac2df5551891e52e629f85aa8cd319a4a5c554f8aee16aa069c0d3019a00b27b7c0db1edd5536aa584be801f003c1f5554b8e82127c39c55498396072413255478096013c27155458b1a4a3aaa1d4950b5555062bc857719f554fea308c74a9bf537c49843798b1a0de2a9ec5790b5554ee44589131112166c063840709fa151c24655398a9a122aa24c4550da211bca24880caa6f46743ff55359e7e54ce06d8f84aa6307ec31f552f8792402aa96c45f00590a7e296829eaa5719fc23055298a5a113aa93c0f700595496022804909c5535602394d4aa471ef43f155218bae0bdaa8fc64d2a3b24b444d551b82ea16440ce55199ff23ff41a98feaaa2f141c28b844caa2b49ac8cb55138bf6462443881f0aa234d241ac550f8eee0c2aa86d45707d14dce0be9372aa1705d40ce550990b62532a83c49f0985541622a848eaa071acc3ff55018da2202aa7fc11b022e2e229c5c12d27154bbe22a840725dd53f606d813ca9f71a5c3de87e4a9f305dc2308570a9ef05dc0ce437982f60de40ce544b8af60f94a2551a7823e469c8cb53e9880e4fa2a7ac0ef02654d4e0089352a397012c30c91caa9e7004c0118112a9e31acc15254ef822e469c99e54ed897e1cfaa75c04d248d53a603d85a6a7d301ec9f454e78a8216aaa72c43f085a146aa71c6310c5e146aa70c57509b9537e482846ea943182ca5054dd838a075aa6dd21d243f487c1bb54d98d621acc05d54d78eee52aea5585aaa9ab185415091caa9a74acc8c754d182360502a67d2b10b55533675b87db1d7d532e1f284daa9931d348c554c78e96462aa62c09d04dd170625a85c0a987150c2a091a0a98309e41b554bf808a044aa5ec5330b7d4ad63bb92b5132d52ee1b6819ca9731024259844ea96f047c4b683bca38302341a08127238152d61fa8111078952ce25385030b7552c6a488446a95f214434e51ab8d6246aaa56cecf100d52ae4c8892ea953163c3588486a94f14e43328446a94b3c8c44354a38026024247bc33f2581003e47b800ea94318243fd549f81ae12a2a4ec69708dd526e33584c6a93315642dd473d895e1cf2a4bd199292b4ecc497549380be4bf2a48c043248d523e1f08570a91b24b40075483a8e6520aa45c07d01c9522641d925ea90f0e6c63354858dda1282935d26b2331520e1c68aeca9031904389547f8eee4b3aa3ed2a1103d51ee8cc947982e624bc8f49196a8ef0e4463b48c7918e231444a9475932e) (q (ReplayFast.packedGroup 6 0x2e41c4574d91ba226aba5c49b0a355d263788738a8071014a01574785a60f02ba2c11f2e87101cb35574186f60672b9fc6ef0dfe370a48ec3e51a91153648b891d24b624242a68806ae7b0234334535d8f124d72b35c0c708aa59aa3c1c4d10f06146a62bc2d318ad5cee145969eae7347740b357378c260feab9ac57f24e55cce1b791beae630dfc8d6572f8a6612c42dd572d854a1a3c237566bacd6069ab95d27325e60ef2345c68b08c15ca60618840ae4f031c22a857f0b3605cc3de81a509de221c279891ea89b1154a265725862a146a955c52b25555c8e2998409096211220f0c3df03c15c569579714ae4320d4a8153db920a3c8c9ed571f90c60392b8ec86301c55c6e1f195f0ae3314aca9296cca96312c42048533296259c2b8bc6130c12111a62ec2d918b95c5647183c0ae2702bc4c35711a3d6038ab87c2dd18cd214e05e80e28b8320b437684b50b82214c2dd44ef8b361154063966d034213bcb86c91f110d5c2e41691e0ae130f8c3a98efcae0f1ee43de8d5eae0b047c3fa570388aa58d2b80c719059d26161698c5a90470ef43fa88e10aa22612350c7c310461a8499656ff909a228ab7ec87707d55bee4c38470adf3159425456f78532081ab60c5d32d81422e2f585e707c2422ab7ac3e108be46f20bcc1790ad2049cb22964f239a46f2b79c4a90e42128a2a6c54d08d55bc614486c4addf0a4caaa4347821a42fc0db834702c20234021964caddb01f4570540f809e503ab75c3fd07f6486c021860d04d15ba638d881eadcf01ec775492389fa248ab72d55707f54dbe07d936eadc705b499e4f099e120392b70c04b249d5b7e23284d8adbb231c18556db82723ba2b6cc5d50bae1f52b6bc0f105f55b563c4878323395b4e2c684e7240a5a949f956d188e2146cb67c41109815b3629592ab270257c2b65c43723ba0ffab64c18b0ae111c6206884485071a04141446d88da14fc23856c78a0a141c195561fac3e262ab62d6c30c2615c43e986bea6db10d49b656c38c2619fc35f56c18bba1afab5fceeb1edf3dbc80556bd8fb645f2b5dc7490fa95ae60fc8264ad6f031c24656b580b6023ab59cb5307ca2cfa7cecf9d20355ac615086c49f3b3e7409c8ee6ad5f0a1cb4f56ad8c2e5aae0249246a8cb045ca3243258f7a1ee46bf4323864a0c8c28d56a985361b12b53c5010ae15a96308861309cd5a8e2eb85e50d7d5a861b5969f814e02eab4ec619249d5a6e2c6967da40a59f2a3ac88928e95a6620884a887930f2481656978f861ffab4ac58d0ae15a4e2cf84091089037643480dcad230354016568f8e721bc425f53f9a7f209a2465c8d711955a3603d8d36ad1702f4b14c4b32c515a2635185f0a7f34fe40485567aace1ce2b43c4b30e75534e2c995028d431a843ff4a6f8236534a536ca6d14de00b29fec44d27fa112ab1fc4092c7d5a161f2915ead07090cb40c05f012559fe25284a90812131a61fc07b187d59f690d84e6acf71d4cb15c5312c55138629684e0acf3462c6f585d70bca1b0c4005677a62259d6958918ca6cb045c9b2567386de4bd2b38c53309623d22b37c2d317e1249e493895eacdb115406381a12cd74f1c2465669acc2446a891d1232025599e97983c2a9830e1c0bd87c92981469e3fa85512475050608d8141234e21e42a89280accb447c80485b92225598e0b992e6acc340142dc910e9f8345d47e084d722b9597eb289026acbb259c4b4925b120a201ca1ac5412869596e08481110059596634b87e0acaf3ff4b2ad1070b7243f2b29c36f18e959468ab85b92289448e89185b922512e1e5c380c7194952fea5f819cac9f0f7c267851aa9f3008c26994f8ac9b42fc29893812c554d862839360ac97048407b564989fe14340b254298a0a50a2b23c12500d959160e781cb0655590e28584d105f60caab20d0fb220a135c7d6530d8a064c32b1fc44f089258f63069246ac5b1634298962cac77016cb1cc03d012558de86f912106a6452ab1ac4cb0af6247a969c6d110164b4ca8251b9819e46e2b19c9d913b600b2b18c9f513ee00b2b17c1250106058ab16d0bf2c56185ca9283fe85030a0413c80baac57043490156298de2475ab13c533096216f2a65c57b2995547e111951ea9f715fca7d53ad823e4eb247dc52111f508160e58204ab1f089cac755618bf65582b0dc5a12c3558961219492abcb0f44af255598b065562aaac0412aa9510629a944092a716844a941d78382075aaf8c52b2be156460dc9590a72f16149cb495b8a5a256aa9cc6d12a722022469c35911a6234444a89952c25588e94d81a4aa5b129c25284112a5958860ba81af0339587e4b58714908b1334422561da3d2166c3de8f0f02e613cc4904979835e25e24c0c4551301586e26783df0a7a58663bd851aaaf31f04abc560386de53eaab7c4d52c11287629385231545285e50b8a1ca2db14bcaa24a17942e1a5c50d50bf8b1a55ba77ec52b0b024a3a77ccefd1df20874114905aa1171f542b84f4f8b3e582a782d16b221a1c1c8b641e5849e079277ecf4f217e083c845494f9dfa580c4a7905704423c12b0bc3dd07be14ec22656158f1e146ab09c1732c23201cb07c4fb0345583603c85a686cf0d9c2b8560b8b260f84267817b0f9215c2b04c3dd2b0a290aa54c3dd07c252a2ab7c5312add581e3e185a107c2) (ReplayFast.packedGroup 6 0x135c67a585b8f86161441287fc861b1ddc18658598b26615e3e4837f0ffd615617097b58dca1ce2b59c90d23d250129f6c5770b594ee6b598b48a3cf1334268876e89f3124424784f7277106862498807132e266c27e88950a960682249c5510a92479c0d041a5834e069427c84fb0a9e15449f68492aaa34de4aa8892f2f69614e2c381bb0b7d61463e7881eb09f005400882f90bbe081ac26c41d07d1612e97292beb0930f947ff58478a6a20ac2df58458ef620a4a13530385b24c0c2d6584382e60692c20c7c310421bfca0b583fa52a32cac1ec12730771dfc1a29644b063197c32b92a0a64f05cc3e093270b5d60be92d91e9306160ae6af86d11ab55ed60d381a509da5ed29ffc90d23d24ffaa45c2d32915554644595513053244c2748490b04f15e42d65825a6f25ade49796b6a9c3018ca7a4f038ed614bc7815367a6ce4a1a178c51f29c106060c082f0ad8711d4b6154cb8a42532ab17c53b2c5d4ea62c593a888ef163423b53cb882e4f2a9e1c593278525f6708897cb04715e4ae056038afe580ac06c1172fcf031c0d357df812e0012b94c6570f55525627b880c91ef14bc47b53bd8e961dba978c0791835376605f972891ef20cc3b488f69b83140c9de4d4382e6496c8f487c12c211a961d3839f1b8205eca4a87c906fe3764bef85912fc2350c2cf92f12c16134437e86f7113a1a92af4c11f2fcd530e9bc924c9b835254bef839f2fc20dfc3e4817b0b2257a46a1d80d23325adc6e08d430eee047ca6185acb01b24bcc138cb92766341aaf4c59f25e257a4bab56b7818e60a42d785430a7e13a40d293c72d6d57a6bfd95e8afc3043495c5777818e5ddc2475495874e5f7cbf0980d30460e7ca4a8cc1276624bc8cc8d0ca92b05ec2c884cd2eb2525497887b7304a60ac08f87772342150c2d65825925e4ecc66054959a8e5254c175823873e6094c1d851f259e02e4c11583b8af216b449793b319756096bac9824b07316b44979837a76632cac16d76112754a469d99290b01b60dc1cf9379301a24bcbac982cb06f15e4c145835ab06010c20086170f6160ce0c78166b06306940d3855109e960369bc892f233260346a5582faaf636bac16d8290a82031c9d6982baaf634dac14c5ad304f4de449758258172608c967852518d1608e3bb8c62a973164423e84e2a4ab0dfc92a497b818e14942d48407125e52e4486897ab043199c3d9581f9322237ac0ed1e924b6202440585512c1d606e3a598198c321dbac0bc8df11ce25b492d928d29ce13d2c0ac32d0f61604e1a187b0b0231df43d9580f8c8e3d42c06c0c7275a4de42a09290b01700ac00c8112a5674acc8c858098fce09a2c03c07b187560160fd8266b00720cca0958018cae1ecabffc6110edd1f463e887d30fce47443be87b0affb1ee43f257fb89a6134417c57f9865e0f02bfbc80b09ee54e2bfac6ef2be95fce946953ca6d7199c9b554b78a4e0cc4a5b57f18f722022bf5c879255e47a449997eaafdf21e40a1433380f20ccabf6d28d112a5fae8c6854326795fa629381170eee550c8cf854323415f9e3bb91a092ff497c29c897eacef149cb3b57e58af24afcbf1d43113355f8605c8c7680ef01dc07e813e86670ccc0a157df833e16941c681bca6f324348f480c7034e069427c9378afbb045c0d357db8a4e54f2becd2630b5d5f5e2ba8cf4afab135c88457d3808e5ceabe8c53b269d523e267948eaf9f031c6b957cda38615c2b74c72b2dd15f2e09383411c8d5f262bc863c85e30bc4b2557c781064712be2c45b09495f0e3de85792a7a25043f2575788b65d5c2544c8385b2320abe0c4b90e754bc62cf92f0af7f4a5457b57bd80f64da2bddd14b0fb645dab48c0cf2d215ee628a806caf6f23bc4a448d791ae227a9ffc0c727fd12ae22d84ab286d52e644591e9122624bca5c848c8dd3167c37492cd8be2474496657b58a8616aaa02c0c72809554644591e9122624bcaa8548588b612bca4253dda7ba16a27a2cf452106083c85b52c78a1a049496357b383d61b2c16757b1821a0582a05c50528155ebe1a98ff2af5b190438657ab8c26491abd4c17b1bb15e9e7ed820b1fd15e9601997a38c024622bccd799203d5e86300921caf3f01bc133579d83fa01b2b3cc0f12cf15e6e49b83beaf33402c1db902caf2f24bcabd495786ea11e44ab579591ba22929c0c4e327024a62bc9c4072af624bc4869350af2350fc473578f809647f2352c6a510015e367758fdb041e3fa2bc5c7710a355e2608f81a6af0f55ac3895785842a56f2bc1d1e91e1d5e0640a903caeff555c923577d80965a728dbccc9236e332abbdc40708415de63098611251d5dde48a888f03415dd6a5287e4aee708a47ed57718f72248246dc06711b54ade2bc92b6acef15e4b3b5349a6920d6abb7c05b00595db690a8276aed7045c08f8b18aed311f4a155767823e4b9abb2c5d112e546c62ac91b0a3d747ac0725711ae220692bb1c5d900595d8647483beaebf0b641df486f90de03fa2e3c2ef0b8e1212710c1731c415d763038484aeb70294230570988d25c243ef529ba536068a2e0c5c10dda12d42ac855b0942145440f575987de42fababc5090ae15d5645095a4adf70a7c05896faaea715f4939562385b2031cb115751895a16f21fcc3f91df94f769ee8932adf752d4b7d965aae9f))) (q (ReplayFast.packedGroup 6 0x20e48c98a5314ae345c2478cf11cca341436884070922244c4cc880910161f043bb8cd307423302732c1af0a6e048c8ec93e3019a46f49368163069a58e2247d29f2c4e33ec68284550da24b4c2478777122633044cc83a110121f0466940dd835e161c8ed98bf2b22037452d983b148258ac3cd96ca81bb0eac0d7853702464764c9189790216041cbb1992301b9398e7328e6306023902ca2c1750b46133ca47835f211503760d7812323b214dc0b4805b00de25e448c98bf017a028c8de8a5f149e28cc95f82d901ba2662c91c9190fae06bcac885370246168c3c9964f074a648ac1dc919035e4df409191d9017a05d45188a4b3076288c95f9945133a03e4474926d24ce0cb41a6836d07760b4c4fd59458eee4afc4ca89990ca6244cca28a3d25a61b4451c8491253e101c51a5945895a12c451c94cb1469650e0d7812301ae4762b65d0bf03724df423e96cab2830f8c210593f81220012c9ec7db08d964ee3359914b2730b4c0725937823a1b02c9ad4e30cd91bee37d9418aef70f94bbd46c987721b24943522b8b2605ec9159858b26701ec073593182460ad4c87592f8a6a16f433584c0b25b184435f46858d0a1182c95d715027964a608b9927866a46a2c92d62b0f365b2ac91c5870a6a16fc2de859d0246643c06580d1237a58844bc816307120d343c980b5012650842179322b24321ac473591f82e64adac8ec60d0f55646e2e9862d0ede1eaac8cc539269d645e9b08168b22b14e4227584d8bf26132c4ec6270cee6272c89c29b05264212909c3530e8a53149098758b22348e490891ed0b920d827a2c25b0cd907460e89055043a3d120e8c1d104523d12c87c1af23b164360f895970c95642e08b966ab2133d548bf841d22cd641e30486be8e6f631c39b57578b3e1644bab55e18c5257843d85905aff6462c3a78570a7c704949f15903a852502c07c806f11f5640695c958502220ffa998d3310b554a5e2619297098963fe5cd836f171563f633985c4b1f72e3c1f28b94b1f3134417d441f88d21c1420f58f7824606b2c7ac7070fc163ce16b8d8ab1e359bc633574182f65d02c77c5a1101e0294c718570b1db191c80158eb824a471ac74d75b0ae1564eac98938b1cf1814ac658e58396073416752c782424b1ac71d1c9092e1182317c3c101b6050a21cc62f29c610e4c70c52f0801483e336877f241d637e8a391430e0a4512b5ed12920fa083485951a980f2148c8d49286a3035af48c0545980765162371c6e3286d637638f98c68d830ce436098a4af6f00c42fb841d09ae0facbdb864e82bb05740a5851aab7300ccadc88712311636e36887b9270e259c9a8c90d24b652549a858d98a4e4b3aba8c5832ea15d96bf9898ca87f2504aa748d38f8205cc46943d590660b7c1ea526f89d650fa3add7650eb51bd63e194170b0a4e5c937877b0a6a1bec37a985b0ff20e1cabf86c2af97049cbe591c101020bec2ef84d10e9e146c2b884950829635e25a9398b1ab12b4be258d38a6a20c4c6558d18f82601ac67c839319563361258092b197161c0d985bea4df1f0c3bd96e924de1fe2c64c1173129631e45c87cb2be9626e2bc85272f22626ac62c5df0edd630e94a98c1a3d24a4ac5fc82b2b214df629b937cb17b0ad4166873eb02f237cc0b893724b64ede27593b6b1771ff43d687af0c5e4cd2c03c33124454c9e9938d43125d5bb63e4837d0ffd4f7642688b0a42f149420393dc925318243d645cd87b224a22e2d21706c101ae2e285cd00d61212b52d6a509ce4a64241852d27e523ce30188f296772cec03c980696775bb459d55bb8ce656eac5cd211127d5bf630080372dfa24e2479c4d703b223cc3af484b89ae212c0ec48bd8a0e0c74c5945c7915a47dc45e85c6ad571834b5558b78ce609dac5ac633316549063079240888b11149a358b3851a081c034851aadfb226426b96fcab8f571c8c458b189521302009c01b0026023ac57c601090a224490898ad8ce60d82c55c7072b953efe01b803b1f7d62a618f95d2b14f057c2228096b14b1d1417658a38c0a00dc8c4485586022152c50c20d2311627e45288b3313b07c40038272b1370cc497454d186625342968c52925a1626629d81e1005a020c224417d82fa06b2c4bc46309aa0f94a158ee0a87b031c9ff971c82cb0594a1e8160b12b05cc94d56cbac5642fc30b810d0b1a14c40dc81612d9618ea1bcc10d036e0de2b6ec7772db9624e07680feb123083c11090a0b11f62249fe84c6b11b3cfc20e9140b117185c9f958898a7214d426358879126075ac42c45d0951620e384870b23054bae36892ea96d32dcc5b8869716d161fe2bf987eb10348dc927860f089961fe22a94df8d2e537c2d65861a7da556c071585fb0be618242ad23910aa56e42e582ecaec7289c51194208fef0724bb1924e8fe31fdc3f8587da22a1c248b8587b8e960bdac3cc3e508d561de2fc894307d223bc44f587582b2023ac39c52d2a4948fe366923eaf9b05840b4810b0a1a144c09297ccb0e3387470f8570a91f168c0ba948eb0df13ecc0f52eb921a496c27c416b8f7220240b5933c867b06dc19e92eab0db1bb43e195f4b0d714d42c385bab0d314f43d75867abf61dbac32c04117e5618e8319071042e4142c30cfcf1fa208b47eb585fb0be088c10f9018b0bf400c1138ffab0bb) (q (ReplayFast.packedGroup 6 0x20c49cb85350efe0e7c63287c1250e05cc9b28d431116223c27b87730eea31cc5058a0f11f2218c43c8913133a54e416c880918da4b9c36684b1065a31a43d78077263549de16c8c72a49b06cc5bb51c187562dda7a5c20d21ed32be2b88473276932ae3bf8343191132963bf866706861eca651d2af25a120b603793fc8b8320b42e04ca1b03a493264fc87925a1231e08f88c7061932661f29276992b4ecc19892fa991314d441c9820990b350c99b487190e256f25c2d25b121a1b44bfb4b7d8a6a3d2a4bec52f2405037606e929f190a62fc2c3962712fa2e1464f8ca519162df4b939193195d2e1664280dd1232319c4be85872c4e560494f8b7d170a32740d28c98970b2e146448ca12e4e464c6554b8585b2069464399232326328a4bed58118e625f45bfc91918cd25f6acf85872c4e560494f83b505b22dfc8e082e912f92dfe16c8c9518da0e940d28b8531b62dfaacfc5872c4e5604c5f9591253e327c48c8c6705b20e945c391930d8a32bc34b9661056a3da264ac17b0f920dfc9ba967902165a82647c6970f725ff43688c8da6a2260a5bec48f16ed13e6091990e834b1b440d240dd990a62fcac891a1192e20e46498c8d095a323c36880dd16fa069627c80c7034903768c98c9501ba3212646c91918ce3214ac8883919260b64c5f8c972326325464686c50d2e598417482b7056a0abc15482092b3d6666481846eb32f161c8ed592f8f720dbc972559f9ed241147fa8fe70d9e1b342e24c8598d22ba4ccb891923261c0c94f86c50b0e589c63382d918d6321434b966905d20adc15482af056a0824c9790451fea3f9c7b4903f0c42567a642cc670b0e328cccc8c8507562e1408b80c7034e611c27c8caeb3330b642c383310782237c92d9847195e1b443bb880aa5cb4b94404487190e25632ccbd3e118e5524629a91e1097a199492f85810f5a1454a4852bb8a524aeaccac40732154f9e0638407022e4f9c96853df8a5201ec9ef5993839607241315915803e009406c98e4a923111cc8a8617292166464c992ab1dfa1834026936d086a12ec33651ab8886131a2c7c58f235513762be84dcb31f1df432a87b2a33714648cd808d03d24712c26c03530996636010802b0266593acc5c52f0f65429e3bd853930621eca84bd0a70446425a26ec52109b966263bd98c70611661e26984cd0ad252facc2c3ad07360d3acc1c03f02255fbe08d92d099232fc4b37814533062bbc6478c91022e4de429197eeb307660c57980c726f2218ca455983822e3c240638c6cb303149c199c11b06654bfeac287690b16555c97f4aeb95d6047c55f597f98c6047c5bb5901818e4ffcb8f5653aca631929d5d5852756184cc804f0980f63c24968597d81f25342cbdd2b129a165e664e84b519311c7633d871d0d8565de29a85bcb2eb11f49b659738c1a4fcacb8c1391dc165be09c803100fd65b620b864eb2d7146c18f96f6ab2f188cacb59698c460874acbc64d2b2e47b2420c1c5013a014c420596792561b62cb2c79531d5658e1809220b2c30bfc17c41d98072076242ac0ed10a9657e02e814d011d65763ca851ab2b710dc9b78090b1cf135c81945cb8c0a107411498e7112e226c5fa892d0eb2172c32759598c1a655e02483ff240a491a017c729005d6436311990c83cb01040f259558086514aca9c5150f5565462f2876eaa13193ca84807eaff3105c04840a58d8a1b0c2c987c70149593616997f8a8371accb76537d9042506a9b7d64d07f946860dc937c89e713cc27891a080ef148c08b807b00ee0394211813f017e030c321936e89f3223c4ce888b1226031c36884f8ac27265444387c12c25653e29c877f068651a2ca6c60707d6652ea2b81d6b29313ac0a15947807a0242a81d8eb2b9120de41b83832a0564e69c5851ab247350c1b79336b07705cc1b7929aa62f1dec98b87c3283220843b087b30ffe19ec3f357c9821a14c40b357638a7a5f221dcc1af0246476424783b90216041ca8d8a47148a5082767cecf10115b2e3e08808aa370ec4a8d83b9020e042c0d7812323b2297c52d9420aa370ee40868107021606bc09191d92d960ee4083810b035e048c8ec9199125e496c1d583a52ec6546c9948a2eaa3715d428f88052a3650843e08a2aaf930d340b456cb94862904a1053078ef64c1aa8dc3ab28425d8ca6b8a5aa78b14f4969c77b1052631c3d543b987320ee2732c5750af234321dcc48f1cca0ee41d88d14877339940d781230a7a058c037926d069a0cb48ec80bd02ea0ec46728c0d05a6039443488e5126a0ee48cc836d2492343a732c123035e49b41a6832d1156650c1d28e6519b632e46018ccb05a64ce49944e65874a4b4c66281af115632cc7328175265226544cd8f23251a466466e92b92c564924671875306da5f22969c1af024647641d28e650a7a058c03780bd25a64f14aa080df2ab616b29e2d74f2a354b4e0d7812323b2032c1d2853d02c6016c936834d065a22ac05e81750b46164cbf0819d06da0e1c01e80bb278a4b4c9328a40a78b499452152d38a7a00b4269964b05ee175c2ef8779278a146c229966f080a0eec46f890d0919399609181af24da0d3429e81631156123c8ec8cdf180e32f41d28ccf26522664434806f017a64e2247c48f317e037468d81af2325123e06e81af2b22161c09191d9017a) (ReplayFast.packedGroup 6 0x523a2b9c48d13de06244d3859d2bf20ed41a884f3b17e0eca25dc8392b21123624689d7147e12ec9938a5f2c36045478791e92d6d12ee2468189134e05cc25d85793046271c2d6892f075a47a48cb89ae8977062424689a702e60f744e19585264e26e44e3926b023e0eb44d7448d831212341eb89aa891b06241a885e70bd612ec3eb87bd0af21f54a8d89c7291e16344dc851f091912ee2d1818906a2179c2f584bb1576270c3ea95f914e24ca44cd928d0b5a15cca4744bb83120f74ac2951b138e26e43e0851f0aea1236a6b83ab135d0f5e091961a83cf12f4a534189b33e28fc0f3848d14be0dbc3de9807143e06241eb8173256e291a1ebc4bb066a0cb43de836f300e287c1eb899f13de272c293953d259e3bd44978933127613ec3ba87730ea6496c47e92af11d20c9c4048a07077e279436989f305a247e40fb86672f3d12ee1b787bd2ce60ef491d89ef11ce13acbf94189899e079c3eb8351333e167451f8587211605b42468a5f06de1ef409a85970032008425d84550afe323c27989f3107232ac8ed89cb011e062403c8f3e89e7584c279891e8977133c0f387d706a2667c2ce8a3f0b0e422c0b68535091a297c1b783dd0bce178425d8a0313d227ac4d184e30e0227cc0c2818d25d9280eb39816b066a1b445278cab1346280a50fc0190056009c01099a12c6628763b89364897715f425d89e92ce652a419a8a9b1956280a25dc4bb134714d441c92bc897712ec4f986d105b264ba25dc57d2952293a246c5eb333e0d442f381e70fae1f541b78a3f291e15cc2c3858d0b2212345588aab153e626c53a990f0a722a64afb9265284a04e490b448d947e667c2f583510bce079c3eb87d5291e161c1b787bd091a601ccd2448d8bd60d442f387d70faa523c2c68587143a16442b9836f0f7a0ed41eb953d31364b3c4978931126624ec3b884fb09ee1dd43b9890d24b63c8c47e92af11d2202450383bd077e1b4c19683ab134659b4532897f08aa298c24680db23f1079eccf83510bce17ac25d8a1f0f82079c4fb87d5291e15cc2c3858d143a2abca6b83ab14e1079e25d81e713ad1b561a182e326d5079e50f81e7133a24ec99483dd2b0a634c50e85af31a666920f3c1e707ba561450f9609288a1b545499199125e496c99483ab14c51b5651f83ab0da947e620391f88dab1f041ee958531a628742d7892f24b6201c3b988090da61b5427a8a07265224cc47e840707ae268c03d91f9a3f2050c21085f9066a4e7aa22ca1f2c120f74ac28a3f31a628742cb99a3152a132c2039445334b0eac535544582365114994560983ce0f74ac298d3143a14e4c878a470f8228fcb04966d324f266c94685aeacdb4ca45038cbeac1314e41ee83df105e19942d7844d125e01bc92d880709ea1dc40a1832d24bd287e25d999f07ba0f7c4fc8abb334e148cc698ab1233224cc49d92af11d2582455b882f143e199429c844d321e01bc53a811b0662050a50fca99026a0064010807b0122287c7a680b9097d5826ccf82d907820cc41d58a74940f1f04368880889774a1c8f4892f335612ec50e85af148d12ee51f999f14be14d42ce99ab250e223c4ce8173022e067c09a87c126ca513c40499a509ee1b44cc69609140e293cb369929195612ec5014a07822e2ad46559927140d66ae1ee958514ad66a629a87aeb34f0f7455595851575668e1ee99a2b34b1dc43bf880714e9668e557958515455826b048aa6b33f0ec4ccf99a302e64adc5238a3f004e00844158587308e03641b780c7032a3e12cd1c3b113ad668609a80190056009c010813332f26684b19989b13dd66861b7817325ea4adc1988a6ab33f0ec43bd85a1026a00ac01083ad02666634cbc852f144e667c4fb8aaf28f62a9accfc5a107c2133c3e185930ae2291c0b689d72a2a290accec3dd07c2164424354a986de350cc918173130605ac38397fc897712eca54599b82f60ecacccc59d2c1565e62ce85352c9d619612b9864b21f1dfc2d1812f2c9d60863f986bea63f159c2b0851aa3f3149498f46dd8ce2180434d91f92b191b6e36d85c90db9160e2c185baa7bf045c9ef56898d5e5a22bfbc5f7083a0762b8ac53510561eaab50c28503c959e6129969cab3f11f49b746df8cee1b7aac0c59708aa2484ccc556fad3a1eaa9d5ced71db60d4c76f532da51a609a97fd56f25fd4c26a9e84eb27114bfe29792fea4ab149ca3f4c878386189c4a24a1baa42493a50cc21f2141283e368935080ef31d4c6980768d63046c99b4077941e06ec5bb8a0f00ee1ac463a48358ed21ff2358c1b9190e318c08f86b115ea4c24577883515e24e5c25a974315e520d641a92bd24aa1414576932d289e31da358cc6710621ac4639930918d11ac608f83310b0a282c9f392d110f221ec95791e9120a238c94a9197077a150c2a7836d27561a3c23795810d62286c50c8cad0df6616aac0d979272d4eae3ff98590f86322a643cc6705b2321c63153058782325e98292d0990f047c5748331266e598c1e088df23d24eccbc480c7272e325ca0c86ff074e321a64bcc9709622e1a99bc07b0a520cc497dd7150285324616c8b8525f5283e8c98c749417045c9d98331193d01de03b83ad18ed01de63a888115d2464c8e0888100ee4c240dd8c67272e32ac25d84b517e24eac9858c9080ef47040dd8c67022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1174371509784be629a0ecc60303b13c0e02096788d170a4cb0041e38542078a056c0ad0d1516262c48f0292ff52244bf508b8a524ea20bcc56302f129be2938a6ea0af118c9e55051823e5b72827c4cf2115410628696429f1b149c9884f8b8b0a5c827a5c5812e313bbe01d83ec9c03662c3b74dfd85b24a6c1df84ed2fb132460b9857906de5e6a55bc2d92ece0f042a1943111cd2ad609c807e953f16442c692469537181ca8681d6950b45f484782291ea52a0e02486eb090654a4a294a81a0e208748284a7ba8aa447a425c603109529de53d8a7730c6084c10d906894f729ec84b821f044e427253dd051209e08b482b4a77841608447a54a6d8baa6542532d04114c329843838709207d29868028705200528fe29d808902c527de01b95c693bb0b6c9139220938745c48bb870522f126c63599858935f16143e4837d2e41267e29998528723135c7e341e780f628da0c4c189133e275a0c4c189146624641c84189831226bc0f389dd075a2a120f3c9c3072226bc2ce95f9031228fc4ee89b11502268c0f38a7b332a29e24eec39f135d270e0d28a3e935f0e440c48a3f003200ac0138021138629844d78a6d074e069453a49af934629940f38a631072101cc859591135d270e1da8391133e270c1d985350b3a1dec41595913319270e1d383910b3a28fc4ee89f71386220452b49c3b332270c19889c727ce2ad40f38a9693ef582c55d49dd94be4afc4cd8895023e5f9c51f43918722291a4cfc391148e0e944cf49c78662324229fc535319d131695794d0892315dc94843d7845a089c7774391898a062451f83d7072212444e3853f0d9628fcaa889e913ee5414a0498268a7f14fcc1289f68a7f14fcc1289dd13f2285e3bd882930a114fec12853f13b9271e06389dd13ee0e9c29f89f88ae715dc22a957726a2203449784eb0b5514fe00c802b004e00841cf97e52c6512461c88021004e03642d28189147e0f7400c83df105e124425f85390cca1134037853f018e2774a6c98588a7f14fc2b989dc92f724ec43680de8a7f0f74ac2853f0ae720bc700960a8a7f29f48cc893b10da519a248c3dd2b0a529c24880c71f0e37f4b058a7b14fa0f9453c44918fae0f744f489dd0da627941f28e992c150e4651f85a503120f741ef84c3072212443eb853f018e27a44ee89f313c21b4c1d382d9083e46644fc89e5126a1b4429c844712d6520229fc4910b4a130c010802701b228fc0c485e70bc237f429f8f8f10421c047c686d12c162a1229fd60b150112461c885a50986008401380d9147e06244bd83a70bb2179c35f85a50986008401380d9147e2a6c248883f26b23e3c06389f2872316942618021004e036451f81890bce17842b9897b07221c044e380c713d227cc4fc853f13ed271e2ec85e70d7e3e2c7c68a17138e27cc55b8ab50f724eb44fec39f197d271e38382df1ef125ee2ec85e70d7e29ec54189dd1502031c34b8f8a8ae716942618021004e036451f8189106625ec2b989dc92f720cc2d284c30042009c06c8a3f07223e3c06389f3138e27e21ebc4c5074a0f5a248cabb107e271c55a43d78762062453d8577092226c48c6892f24b62a144bd8a8307ae20bc1ee958514fa16944fe8a61321e14e453c84bf2d0927f691e87b70b26523a248c189150a25ec54183d7105e168c2d2853d024657e4b278a610ee20e6453b9445125e24ec92d88e91016593436589fd0cce269c17194ec87af28fc2d2818907ba00641ef802109862a04248944514f224d429c8449088e25ac320866b011e27f41eb82d725f22a1254dca9b107e271c54f497b947e06241cc83a512f5284629c844c92f7168c53d8a77288a24bc499925b11fa4abc4bd8a7d0a3e2844530990f2bf214e44d88a7900f65dea508d2bf07622a124bdc3dd0a5e42fc2c6990f136257ec530852732f914fe2bb95d8898b02e450844918b4a06245408a3f082e1314a5489b12f2e101c48694ab09224e84368853f150a25eca3454aba4b6243406389dd07ae54e454254a9882e0064010813500f664fa4bdd445125e031c4bd982f022a586c542544587ba609ca22546987ae2772a32c32d0f5951168cc8a832b0a29f29b5d25b257d4bb63e094aaa353045c8d452bd85b20f0295bc6d125c949ae2758806883f466449988fd126224142ba8525080e11541f2841f2f2547e619892d094e302f48ec4573818e3e3a0c4c1890ae628ca500c07b00f2280250fc539069251a2501c9c300f62a5a4e3ca3f0bce178438186d10e02130c8bc448d818e1f0424649bb82e651924dcc57f0af6668a2b9ca3f0ae60e64523982513ad26debf19328934f023433596168da70f7400c802b004e00844f595852c6115ce0c48919146513be08b84ee891b223c4ce888b12261b44a4a8490831306244d58573134e12342ce95f9110229c22b9c9a7091a1b4c2b98189136e62fc440944f157526de17f85350b3a66343bd944f138d269e24686d30ae6062451f89a706de05ccb9389b71346588c4df49a7891a1b4c2b98a3f134e0dbc0b9859d2bf2564441c9623197d269e24686d30ae605cc51f959113724aa44d349b986de05ccb1149a7905620e455b448d891a291a369c48d03120d4436989bb133f14d42d184cf0b0e05d4c6598d31056422a369c48d148e0f5c1a885e70bd606d48c987d50b0e) (q (ReplayFast.packedGroup 6 0x2ad641c86f893bb1f041de923b24de239a4bac159012d257621b939c92b3256411182211be125666ea822f1c71253610b959c906f098c53b8bf08f6b133428484ff2f565cdc021844e8b8f3a843ed8ea48b871c6cac3433b8c0a1212180c21332c501ae03585c704ed0946020825330e90026a868008849b21dc4ac894d0b8619320f9c7032d61002672885690ace1344269824d06d60be417f832106220e2c71f81f31c96393c1db8213001238a4a6a8e5b04a2619472c870b0c462772128c0091c52011c0f98e4b1c9e0edc26684d31bb609440898e0302722bea128c50d09fe059c0c78168849b134426982fb049a393472880091c52142c286804704a2376c1808e4f06560cec11f8bf2867707cc72583b7001238a4023883706750c060048e2929aa396c02382ff03e6392c42b83191cb238fc117870b0bea576402a86232b324d8a126c4d109a60bec72682511bb6002471494d51cb6011c72881f31c960c0472788571cb21ed4117870b2bb233bc663824d106e0dbc730882f19e1215e12a8bf2860309446ed80091c52011c0f98e4b04560c045f9824c860339440f98e4b076e09440048e29106e08fc71f8301196654e470648379bb607cc72580091c52535472d85670aae396438595d90f6a335c6778c69106e077c8f38cf10fb6397a3dac4cd0a1213fc226844f08fa503a128c1f31c9639440048e2929aa396c02398651cb21c2c1288e4f076e08b419d823d1c7e188c18089dc86770024714969d2a51094672d8e51001238a42b384cd0aae094c781833b246e397c4008e031caa1f6c26b8d0c849b396403780091c52142427f92371caa113420e8bfe83e700247148293001238a44ba92450f6a376c0048e2912ea472c7018031041208e412682511c7e393c72c80550c46257472a841d156a215c91c81f305fe0c049128e4c92bb00244ae8e2892eb0024714850b09fe397c4ba8dfb049a09443d84dfb80125e3c7144975801238a44ba91ff1c9d25d63da8ddb1c0600c40048e29099a143427f832d0272059c6fd82090472094471f8e5900aa188c2fb97b71caa25d420b95089bf71ed46ed8139001238a426691fb1caa135c57082192c011ed60048e292aaa00241498e288677010426684d302aa044a004c4cd09a60cec7278e5d0012582470144018e561afa004c0090f690d7602197aa801300dc1ae8e590bf612140048e552b7238fc1ae8e590c46084472e8043112248e426695a71bf659e420084371cad59e62ed9504ab733974021833b1c9e091c02f95b9011d593e2fd82110c461932004c03706ba39642fd8485113221dc44b8875112248e472e833b1c9e134426984d703b2105cb278209048e38fc081800901da4d8ccb08e4cac9f025c09a8104ac87105c04b5633882e5bf2b0bc2b70951397619d8e4f2c66376c72c95d91cb2376c01982292c2e226c49685fb2c863974310864eac87590c15b8e4aac87376cb2195d92c9d590e6ed96432c9d59b638f9506ac9f0d7472c5643844200ccb0b80db1bf6226c4968891247217ecad78e5d0596250c71f56338f4a3982b0dc6090e4e19b2b0bc33b1c9e462430285fb1cbe1e7c72c560b913e224c9bb55d9899a5762b04c15533054f8e20e93e28f6b397c19d87b51c9d56e60ac8e0c8f6b1e6c73044cf86de31921aece6106761e94727433b86ba38fca8696091c96087c26787b5112e233419d5539879e398219dce0d1c9654e419d8dfaaa73036c6ed8e5728db00f402f824b1ce90cee0e58e511c960edca82818f1bb6380c09c833a8f6b5824725821f03a64874a3686011cb5133eb048e4b043e543472883b71cb217ec90e8893116e133c3da8e5a899f133c706546d899a00ecb0544cf899a1bacadc8ddb1cb239541ae8e3f039654140c78e03099e105c72b847f2a723982267d6091c96087c2fd921d113221dc1ae8e3f03961344267951f03b2397472f863928d956e672c96091c961334adc841d2c171bac72a560986ba58061578e3eabb3105c20e8e552ed2395aadcc35d1c7e547c06d8e5d059637eaabbc72b098d55462e1864aaa73159428485b9097e5bcc2635529865a142c27f87b0aa1b0654706435d899a0d7430386011caa1bac72d435daa520ad4a8695390602393426882ff09a60bf41ae8e5106a2225c23c9550aa535434a9c83011c9a134417f84d305fa0d747288351112e11e4a9495519c960edc1b85529841a5434a948e55007637ecae382b71cb954e6a8688912472083491081ed0c4e015c72e82cd1bf554a644d892d041a395c02484cd32ea11f472c83fd0c4665b2a86d50d0c0a17ec72f8e590f2e3982a86d8a1006e380c0c78e0caa0b00f426784d301465dbaa76c4ff2d4d535e31395ab297b5e5436c54ab899a5a52971c52125c552a6c17892e903b145440e84a08cdf0f043378808a94f16e426354918c4e56e2a44d755115948568e284c686d307b490a893e86cf0da41b35481907e1e5c40054698b0e52f2a2ac3fb28866472379c6f32831511603d8f42a86310747a35409883a0faa90fd21f09094fa6391950691e700e447948bd8a3222f29f1c03530ed4f2e29497bc953700ec54d52ff905e4bfa9d4c52927d147d62bb91f4a6b320e4a4852f98076653245dc6011175410626990409ddf181c77749b98aee26e2913c77b2e2942760d793e28dc7) (ReplayFast.packedGroup 6 0xb4c64241fd826207f419557e3a89e333abdac0791db95c0ebda9702afb30b6499c57cb91d25d7a95bc2d9256d34e603c807b188632ac69c57c780f20cd40a14c5785b2315abdfc7530f5557d637695f4abc31dfc29783432bc15de62669779245d5ef63cf873eaf6f128c0c457b586620cd460a57a787ca4502b9ec53b2e795adeb449854a3371df43bc96888973145433384b92335527eb5b8cbc8dcb1b941f0949f0311485e26b9216af37199429c9230af2f509467957938ea66052a25c75328955e4631b91d4a36f46dc66352818f6e4a02a30c33128c15dee05182ceaedf433c2dc90caaed344242dc910aa0d31b445c29068a36346c4b975383a7061c52bb1c2d930955c7e037971eae6f072c0e482608d771dc496d44258c8e1092354c6bb0d511976173865cae43184c22557199f36408426b902aa6af4d5c35392dca8a33f74801821d1db14c1e1a281890a7a20a43bd85a10cca1e7c45c930709a2514417a5715a4820a92a28c01d02425142b84d243054957beaf7921ca9d3046ca745703ae062c5a7a0cf412a795c0e1978ae28ff355fc2c287670ff149e637f818924f15b769509416ad6f0cbc60356b18ec21f9ab53c4ed2f055a5608f929a8e831f343f3465d8d5e19743a056858fae26bc03b56798e7616e439c565d9f323ed42dc8faea677238c27d933aac93260cbfe468d88ba1a32b0fc29b2091583e0928168a78f51349e38e20ac0359749c355d98e1640d2ae5c77b2b7355fcaf9559dacfe130aaccd2af066555563d687790edd54e643180e6879b0f3c1e69106aa530dbc3ad5429868a1dfcc344aaba85216b2554caab155200b2a88c777170a5404368892f133260a42d74a19943229da25cc4b9011a64eaa86c4a903115426996898caa071ad439c54618a4e0ef4a309806a8c7149cc93923ca8c31504bc852bd836e40b2931c5af24c64af2a1fd10b083a3c82a14c2d93059500e0d7902ca59f031c9bc971e8eb71ee42bc85271dea54f4967892f12621dcc3ba925b1e462024bfe85fd0ce21d6a99cd23d06624ce29fbc2d3066a01e41df923b11c613ec275933aa7e34deca0191ba95c32b8456d53eb84223bfa1b3c0ad06cd4f66aa393ea8a8f4fbc2a393f0a7631b443dc857f0d2e11549a8890313065c220dac537036a048c0b14eefb2963bba9a5d34b1de54e7610890a2a6633cfc83e822922a142ae2939330a0eb1f241b54a19a0ea4e74ae98a1921f2082c8554a19841a286283ad07520d608ac1098efb2ba641729d1d39d20ea41ac1158efaa73b4e7479b821f1e414e761129462a6e30f7c1f084a10311486612a9218a6c7140cca952e38af64b8a9a6c58b0f8a1d943fe46e58de2062437245978b2e5c0a9a4d7a720154a3e1f2846ca4df31dc632944f16ed49163e081732a224a1a91ac655113947fe0b993492529472e3b087670cce5ed239ec6f10e793b5676982111da92d9e03d8b66a1ef554cac88112a0e315dc4db506992ce1c427a7cc4b18be1a5c6304ae195ba0f945704ea58e566082730c1252f8d397e2b5881b0951397672e8225045641a272ed0f7044241c272dc5fd246939663e188210ffd395e09181af02c525ee4bd91989cab0efc46f88e71ca3496c9469308926f05cc49b83bc9c9f164cb984e4d8a1647249564e4b9dfa4d349554e3f8a5223f495793d9084138e638295ca9c531c149d84e0d8bf608a48c447518ec21d42701d1e70f5537ee297851a9be31ee49d643f99dfa0fe41f984c09bb7188c2e24dd5af7e2b02653d43f29f50d7ebbe835e99035de435f4b87a6da3bf255ac52f156a1dac3d5494192821f7a55ac60d0c164a3a50ac56f0ab614bc31487b30c5a22a2509c015012520de2fa867127ee192a26ec77b0a6a510430587b282a305449b844cf859642ca1afd2370c32619a0bcc4d331f1032e7a78188810f62fc63b81b9099e2fc404381791155021e06584cf17e20d343a983b9037203744028077076a0ecc0438c6309ba2ad49d98916810f05ec8d081b90b0e16740b0964924ce021c1af8cae89bb03e408684dd18dd133e25d83b504120ba4c7880cb099e06e4ac880dd0f2e20dcc768cbe906f06e406e84172b221e6c3cb88ab234a4914ae48201106d133e03b83b5041263c41979339257d032e0dc80cb17e2037403e8a152cde284c19780770fae0ed42c384bb05d22ad426783891e3243cc0aa962116ed2ad61d28b76942b032cb378bf114260cbc0cf811f25ce0f042a1854f11be23848f493b3120a5e240dc98bf2c56468406e8b87194e12b4c3c8cfc9427318c065966f0b3a14f41da877f068a1ebc41c82e90372037445591a51c1e105ca814a0d8d2e587cb014419ac1e4e22065c0cb083250bc955834d156a14f40dc926d11560374a1481610242284c50a8c811906105c3d89835010e09747ff93a307ca31f2065c34d156a49dc1a6944118ee032c20c8b7700ee4aa49d9816d11be0efc1b69266883306e4065834d28822ad450682ff01ba03e403b810d234231dc2cc92bf0eee37544ca89970ca665fc63784cb0afa148426d841909f937566398077257e26644b582d90e2a1c4c3689461095a31b2506cc6302f30d34093877f03ee0e7c19580f1234a1dfc1a6859d0a7a05e42c397cb2341032e1a68123036a5d8c040812324da048c0ba81ad141a035c0c480cb2379))) (q (ReplayFast.packedGroup 6 0x27ce5c685350b0a1f0c3bd94191cb21fe49fd8b2313e227cc37a4b2385b20a6c8834a1f9b0636243b494432f4e366a1e6d8ed073615141c983cd1b9e35dc5f2944f197d0f368168b97079a3454667944f162e4d9416b87712296305450f84c68e830acc8594545ab22151207ac0f50ae115162a292bd0766049c3bf8e912296131cbe884c28a8b564419285930a7a50643bd87c30ffe1ff4abf8761148a49e2192c545257a0c922a2c3250a8a56445cb45458a8a0c94ac888050e822c8c6d08d771b9a5c9c3de8dc32e7e4564a0b83ad0db615ac65f896112be59fc44291ff1142482c163832f313a42ca591cb231662455c29e95ca96631a5c6bc82d902e65a545984b2396b6368a3a0cd891ad636d416c81732d2a2c8a2a2c3252b2240b41d981272baa441c2a28da11b9e35dc62b88d306820bac3bf8e468a8b0b646c48da30a8a4cfa192c74107360c925b8c6c51936455a5adc69722ae1decaf9957f3112452a5a2cacb159a0f945644b31875a353a591c3ad1a791f8eb0194a5250d1d06192902d30561d043f18b9930562e445918b9a8fc7161c3f18cd116622c1a3f1c7e316462d1459282d9022e5d7c46f93791ae65cbc6b383ad266e34925a2c17305b24a6c1d6976a8fc71f8c5a28d6d16634bd419883ad197d1f8e3f18b471ade2b3e16c98c88fc71f8c59082d9022e441c15a8f85018e35a4b9783ad1ac24cdc68f47e382e61f8c16c9695075a2c423f1c11705b260ea3a0d82b0b0e1d040c38bc518be455c7488e95245a48bcc838611244d1d06c158cd90e822cc46ad8da7022e05cc3de857f30d614d42778d9509623614294807b250e221c4448f23255e1f8c0a18753065a4c52547c4c122951d062c38acf16462a346c38b331aba2a3c3bd986b0a6a01ec08b928709823cfc4448097255e4b4437f832d282e1ecc3e5874096471a5c8ab877b0a6a56e2567c5332e5e06245678a8d166635746cb877b022e05cc22a80c727925ddc7c29831056a45443849106959f1a5cae59156864b63e4a4d902d1846575488383b331e6362c5918bed17d62f5456782d3064a4d745b88983131a653c92d89010a6a0d0c3bf8bcf100e1ecc294807b277d2c8e5918db916b6374c6bf9287064a15fcbba4b23a2ae161c7488e9519f259245918d7d26ba14d43bf89832afe47a4b71922eac93350c4c1935d1a2d362e6c58da91ab62f14b248da6b1e7308c8ab95d50a8a441a9dfc4f7277d4d762bf97fc9acb63cc6144c5f977a1a5c5e34c23abaa441c7488e95076664346118c5f159e2f3c03d914b1e7e16d48d14c5f9d1e3a4c62f8d651b722d6c6e98d7f25ea4a1c19688870a6a1dfc3d78f230ea65cd26b2ce911d2a32745918d6500f63cfc29a91a38efe4734ca34c9d8d1e05cc6a187c12c26237c4c188d1077a0d6c196826b234601dc57a8c9d26ca5cd43b887533351468e152818f24363d2c8a08cef1a160f9467c4c5f9b162cc46d48d5b1b0a369c2bf852926ca4a1c0b98d430f8201ec27b888711f21084232891e98475754883990d0766308c5e282d3329e2dc2611c5870a665cbc34791071d223a3c74a991d329e63c461191a305a6317a8d1c7c12345308e1698c22a347062446981732c260bac468835b04d60a94057818f030e02d40e4898701ee4d740f0802d23aa146c10082cf0ee2468ac8ecd8b1b52356c6d38d9502e61f042bf940588aa5012c86c3b305fe1c1c8ac82cd05920b0c7c290b321ae015cadd88ad11420b5c0f655d587660aa415b82b5055e0bfc86b91591f0a42ccaea894ab1f3526cc76c1bb2059526ec15949b0d8a1a3c81682df220e63b42a2c6c51d223a540578197030e48bcb6c86090ae2454438491590a8a452ac76cdcf1b6a35dc5f28dcd2c9315fc6a19648a937526cc1558cf82e65c32a4dd15719360b7c88398cf1b9a1c2c16b914b22a2526c62c58cf99ee1a5c6884c9b993631d2c15c1bd20595256297977899531c2c2fa990c993732a434b8c9a8d131a243ea45978f82165c4ca8a06a74f355cc159350921f01ec29488fd255e4e9a245c599123e243c4ca9495091550162cd891f110e243ca0244818c261204c6753f9807a4fe2c71c21520b9633e91686c2addb01e45fd43cf879e0f261e583c8879f404c1e79128a6330df4b768e9126324672c53d44f19a5628634b8cd8984f01ec03c8c26b05760ac6ab53a7a74e4aea2a3c5290eee1b442038546af83619479f5693930e5a4aa81c2e12a051ad635a97c0b12f19dc02a862703e25e5436b5879841e38aa643cc87114961de2dc8004b0eb01ec03e8ad6ab3f0124acf4c8f8afe323a39bc8290e6d618e31386d8909700e442545458aca1512a96d3712a5938e62fa8e38a81317e4a0458538aae661a45ec50d11791b961ef86e49c1b00cc70647518ef21d4226ec82b09b94d664d193588dcf0124cba46e389661b8a370c6e70dc21bb40c485f0814b02bc05244398ba610e237ac8250de9614620b9896834316640d05809ae6e6022c1ac82933111cde9b88736a58f144c96345458ab2638a249c5450925215610c885483a301bc0e8522b8fa648aa714c6211c5160b60639710b0531bc4683582780f20012b8dd71b08d54e56c9b83588e7b1cf415a9394b02b03e49c051a3817a468a24ec49d0a351b962ec85eb0dc95fce16c8c84aa1b0f7c1f0950cafcf) (q (ReplayFast.packedGroup 6 0x48b4c83922f0c221eb21b4d12921ae441c34782a5031e077c90d8fbb09c60da43d687b30ef2619a1b4d21b228224fc45688591142082411f825721663cfc172805532de04e41b4841b27722d14181830501b6124c9d646f985860aec36fd159216619c4a6b463d9f0a09c4166867722b115161048351056a0adc15782a91f0a456485990d70cee56ac04e976c892b125428d44b9913e224cab041ef8bf657ba0d8c0c1074a03040f781b0879b2c141988cbc85cb18ac02c81f084ef253485941ef873e09dc1c6982b074e07bc172834d2846509c25c962d2dd645041e685451a7a247469a4545a8ea246c67b9423069a509c25c87531a124b8c67643cd8ff236da172c1ef220e0e3413b982b0a7a0e9c17283cd2252663c2a2949f185d1516109822b2166574479f43cd865a0f346178c15023e1ddc8d343cd85a615144638d2e85cb26146d24277871a60ac1d381ef220e2f4c5e18be905a62e045b789b117ce15fc13b91bf073e2ea213bc753284507be5cb870306a20ad415b82a9055e3e148ac90d72166027433b862704ee22cc46e80c70db106c606082e5071a60ac8838325018206c413c90d706a20f347c282cd058e456485995e7115a2284bc281ee879b441c19280db03dd0c9662b8da105ae30ba172c1b105be09e486b83cd091205ec1a882b5056e0abc7c291592cfe42cc04e94c50c4e19dc2b580570c7a22b445985c506d6032445088dd05d607d436f9051065e337a0f7d14b1e7e023426341b19d223a549e18b70818b135c59d40c1864a0f2419283ab10be0c940f7896112be3e140d882e5220e1c0c16980db22963cfc01e89bd0182024425f81f909121bc48599159059e535c5fb867122ad03061729107205a063c7dd819701b63cfc01e81b122960b4c3818e911d2a105c8d98437088645041e2915107b200e458286f901821edc3dc87c1276a534c6bc40c1b00e29a46a48d450ca203ec06280c129191be66a88dcb02360cc429186f8937b316c60a8c2131a22b8a0d8d02d0362337a4b0d40306490b9615a82e105c60b9427c89612e0649824b0cc2f165e01e479f801325c1257e0d5902c922f00f4b5a487da74a3cfa42fc3b106491be643e81428deb1bb472f881e8c7b19dc42f920b04e50f3ec46915083df0c940f783c9836640b20f7c3cd064a34448a583b107923a4426380d709f20eac66f9889205a2c140d4934f079e35ec69182d90662612cc0391291af21edc3c781ee879f1dc468a87c1100e5f2c4ce43cd8986452a1e4c1b120590c9619283c9079e161cac891e1079a0bfc37a86f90c7a61ac65584b5012e3cfc4af807b00f234e461b8c39122e306a4afc0971e7e257c03e987515be4f1c56e495f967e2c7cbf38ada922f4d9427b990a8c7b161c8f095911956025c31e8f3f0fc32ca403e8ad88df3161c8f095911956025c79f86d78dae2b2403e8abc8deb0eb41e646d780f22d9a1e6c3b3079e161c8f09591205a1c0c40285c10dde06248ac853528321b5c37a83cd322a631c969941d2cf21d4c196868f077a237c47091e91e461f84bb58f0f2f9e069a37ac6d70dde5fd4a0c877b22b217040c488050e061bd408b863d0412199c1719151244e6454b3c8621106e1d4c30892a103f618fc37c84051aaa59ac6ab46f9a50e221c79187e119c51bd65948b2b161e5d1459646d78a6a170436b86f5158a2e7c5d8811b0662257a37ac1890dde1bd448b98c70df250745d18bcb065a046c4afcc970779245e4ec89e3322a0b4435846f9a832631c969941d0ea60cb41de88e111c63c8c957973517a25fbc5d546f5a8322b2c4d28ad10afe631c969941d0ea60cb4b9546d78dde50643bd85350b8206245638ba1177a2ebc4ef8bbb178e18f408d857f25a632243a9832d2a464f94968463d812e309c79f43cfb05614f45cb83cf076650a49928ca50cca195431e95d5220e0b4c62d966f2296586c61081732c261f04468835b04d65c5231ec7531b1235646d28a1f1a86368c4c1857f0c790f3e66f982b100a1c0c3779159079a441cc2282d3180d0f3616882b505520abc1df8f8521ae42cc46f8057013a19dc31391e90dae25844af88a1241607d494a827687930e6c19286f505ca40b40db8393220e24641e783c9079a199c37c8753137a333c68a8d43289e21e448b8d3d1a6a2c5c971852900f6045c6a4813f0b1a14bc9ec9814937b497c3b88ccf1a2a513c9b28b16879b0f3492f86650ee245441168c2115c64d9462d49b3844641f23fccdcb07ca36c237ac919172d151610b820b042a4544be0907c879b025c79f822b15c601ec61e4325864a15141e6982b13e626cc37a8b5b07662c1c66881170efe464c29a87d725ea625419683351a32292c6048a4f05a21ecc3d7994f00ee19643b08c9d233a455a37ac7f90a6a161437a8cd125ea0cb419a8a4b1812293c98b46f5937e26f437a47f9a8321dec29a87c30ff2161472c8b2327f526ce6708cc513e661ac5e789b307661dfc8c985350b0a3a4474a817319ca4a1c3e08887111e23444ce835b101209ac36595d5220e0b5cc86915717fa653c1a181f7151e1ebc16787ed093226d60c38570936714d459a89b513662c74a278b0f0efe2cc416b990d15b2319c8ab83430d4e1eccb5887ae979f0eb43bd85351d2a663451886f493e72e344f98b9916b70b64598d5d5220d) (ReplayFast.packedGroup 6 0x42ca005cf3f018209142d2914b00165a3c263400b818241f4883822122ae5e948a588911256484491c85a51d1e3a4ccb9914100162a6c97c857708ca466449784c7097e1c0c38f848922b25e1436e90b305b6435cada809f2ee21b6a005d9732282030483e8033220e08848ab97a52296226c428889710ea224490886010b4a18b486b82a50ce656ec7c280a30176131c02287030e3e3eec34e915907ca56d4005807b020118b688382212f4a224491c80c10b4a131c38f91592f0a42cc16dc0db05b50916122915689270124b574245a0fa180479f85a522960a54bd282451122226c3738049125624b48a896af21ae124c20b863d22b24fa47c299110e81124e8a585a5098e12fc381872309121adc8ac4295a0fa3cfc7488e9504124cc410782250e6642cc89484c3098e18cc3d488bd08126572122d14107b2452c3008f3f006616940eb88911132226c42d892d052a131c20b92f90c5a02d40228bf11f7609148a8863d22b24fa41568f850926435a31ec7052b590916122825b216644a402a996e8c5b45048a585a51e7e18040eb889b125a0a5426384172d5e18b486b449380a6210403f80fb092518b697c9199127621b40eb889124220b4431690b3056256ec7c2462db222038a14ac7030e661c8c8a89159083a56b20f2c615052a07922e4c71b2a0d133e7c2894b115a47dc242441ba7d20acc7c290b304220a26c88889103ad0a0e14496f127860ab48dc82828793010402d954b04ae024a1b3c62d04ae4d0a16dc2bd1f090a8630993f284ef1afcc83972083631e54c5940c1836256442c380c106ce09dc8f080971e7e0a8416d910717e20884115822f20fa44a490c915085b70a84ac8858723c2025c79f8bf105b60abc85942db841e087483e868b22a10a861d395910b0e478404b8f3f06a20b8413c910721ae0b6c150822103c641f2150c3c91122452c150872720fa38348a843c9a4724844a62826f04e23e1400385c90cee07c41b4c4cf22b10b6e86b91072b22161c8f080971e7e1c0c1a89157054a24fc33980af243622cc908914110a222d42ff869d229612d43639591012e3cfc7488e9501b60b6c7c2902d0366063c2da86d701b23eec7a5806700c62cec570851b07ca04dc09c8771234e310a13bc27731da0ba4c78910684ef161c0bd8e911d2a106c8838277245a0da420b94692e5e18f4c83922f0792454430a89b28c7b05ec91687c931d10f260bd8e911d2a5b1491791410c2218543fc436984ee441cac880971e7e0da41108215045e41f485991510c2a4b2a1b4ca8f04ee09e486b858702f60d4431e87c9254e078c1e48369112118f6ac880970b0e05ec7488e95245a641cb62922f22a24504308988d22b63bf461d84d709273eec0c7902c84ef441c13c90d7074e56442c3835122ae6164152893f016a22b445084930a66267c2dd863d0df23cfcb5a808f08863e1402f827722a11be613c91070d8f08bcb8a91508c7b3d3c31e8d6518621a5c619463d98ba0b643dc8ae5300e27f2249d591012e486c79f91412296124c10a822f2166454431993428927564404b8f3f151e036c8168f85031e127c7a5915915c21c1c61f441b84f20d4414d90d72b22455c49f88ad23ee106ca34829320fa063c49c8fba8837025c79f829320fa18040198484879341f40eb988b22810da67488e950ae24844a628f850932452a1b3c0c10362106c1b482090792161c0bd8e911d2a48b41a8839f06ce124c30a86c7254e489483a4493a1ae41f403b87d70d8e184c8a081d711224844a62863c86cf0b041618367096a52ca1e4c1b10182106c1b482e3220e161c8f082092b220d448ab83c922ae441c86b893f115a47dc249907d274a011c79f80bb01b615160518f8489275e9443e43c99d223a541b384890df10da61e4902d04f2435c4d782e3220e0e9c2c391e1041256441a8853530d6199c8a8836922ae1c6c8ac86210cee09c4456813b24ae17ec2fc907d243645021b4c49306d1106e0d880c1071a106c633902d04f256442c383510a8a455c3af858702f63a4474a922d05ba09e43e480cb254e5304bd485710e9646740fd80af08c21bf4167849930d51d7e0bd8e911d2a48b486b820910b25b149179907082e45040ef915120fa6234a6e80b5279e024402f88911f0a6444859454585ba441c86b82090d1e24fc1529211116a0b6c385870722a2456412b82cd2a69106e816839f0a8a441c104858706a23a4474a841b082e5cbc1b390d70cd6454442f93c30d8a1d7c8ab485fa1ae441c104858702f60d447488e950ebe455c91688590f924a9ca60876129f20be242cc20902f63a4474a96c5245e45040ef86110ff341f48ad92f9031e135c7dd475f927e1c2c456813b0ca1106e1d38545220e0f24ac88587151e14d4c35841b19060b646568b8315ea282c64946f985820b0c7c291590e0e1be220dc17b06a23a4474a827908360cb41de88e1120a124c3af87c9254e53043b085710f1e562424a475fa2ae435c104817b06a23a4474a97792d8a48bc8a085f303be184483e915b29ba063c44888971f7648445fa985d09ae09bc3af84590afe11ba249d0d70d1e24fc15288ad0476095412988a1216645444a18f3e883709e41d3817b06a23a4474a841b0f92032c9539859245653043b086b92f524ab4ac4931888373a4474a836922ae)))) (q (q (ReplayFast.packedGroup 6 0x42cc108989c813f002c2318e3912aa47dc83e8e0d1e7e04ec4a892390e0a073404f90b30422593cbd195ab03ae105c01b8f852282029c7dd805b07ba46f49ea40a5814a1a2c00340a5a2ae456400380a51e7e09743388e911d2a030486b81ed2166189c1268f850b8a5af484b914b04a3110c16d9965012d093602d82db229507b6a36914a818309741438bf1054e5af48a5825d088657741a58096814b41f43009159000e030486b80a50066180415884ce8183180404f80a5a166083c438409f854e001e8a580c12296093400380a50016455c8a8846308fa027c2fa91070e16118c16490b3042e188c0f682c321ad027e8a0915722a2441c8ac82512166085c31085f50e16027c71c42518082455c883805f047a024c04784170bea38a471c822d12aa44a4478815507d1093600398650149091602d8092805f110c01741ed8ce652bcc4f409f92aa04ec3254007a296455c883907d0c020294005846308fa450401d800722a21c2c11197a3113621444969550800f41f401d9157220e18047478e9328da42cc10597a315363bbc448889b0a4248e490888513156456416190d7054a2fc4ae782e504be001c04f9128814b02940f2d14b018311fc00540a5a296455c0608f3f220e002c231847d228217fc052884922a21c2c117988d049a613204fc6730bfe224444c889b2472484443b885103da573c49f83ed0d3e0c14181809f014215f43de89228183002c060847f229503060058463220e455c83e86011e7e00cc11097a311362144c559159059a54ca052c0b9001500be38f836680170304005802f048a02940f2907c814b452c122829b005e00f405d80a31f0a02a4b5790d70b4a3a4474a872f04a2106c05296a909864544aab967f22820acc01d90b30c46582c8f64245a9aa00bc122914a83e3088c000c5fb0c46593c4a389492472224c0f880012311091683e9107007a1a3c2d2810122a2088c14a969f0176435c04d824522b21c6c9fd84c70d8a555c20b8282852b1694080915104461a3c14890d7048a456438d9507098e3e1420b8437013a0a0e8a094dd25f22a6c4488575233248444988273120a19e42374245820245442fd8223048a105c21b95af2282252444994dc848b04048a88709044612fccaa848922821adcba694dc82031c9c8d5402f9d223a54080802f008e18548a580a585361cbc05280ba805f452c79f907d02020a6c168868f0b4a3a4474a872f052a131c26196a9082e1024141859321ae00bc8a885fb048a1b2c9f4871d1f0a555c8a0844d0a3a0acc859996927c61c44ab5954e848b3cfcb548593005e454414d82450c22555c8ad87fd228215acb3f80a3017601147dd98a328ae5fda122d6a90b260a6c7488e95048a1b0a017c29b1d223a540178245a45a061c8164101a9aa452c79f910720fa088401985a5020245442fd8245082e46242fd8221113624b406d95af1f0a17248ac4245a0fa17ec79f91070442131c38d915905424504c4695af310e2522080d07d220e1b9c8a086070b4a1c9c263841704421a3cac692f9153622442ba91992472484449880db120a3e1423785c908b24564ada97850202435a005c0c100160914b7785a520fa0f248a5841b841200f47488e9504a245441138211225242cccaf962500be057c04996f7085e0c7e18f851a8793455c2d2914b007a5abc86b86010ce609448a883c9082e10dc8a0841b03ae456444d892d0c790f261289151007a5abc86b84c70e46456431083c92c76024c7c2805f0b8a42ca1e4c03d2d5e435c12182e7216602ec2e2854484a31ccc8d54245801603048838245079261948a88217045a42cc894805f04a240b21f4c3e900723eea222d95f012610bc220996a879316948a59107007a455cac591410bfe5cec86b83c9082e110c31691511f0a1c2cadd9597115a42cc09d95af059245621e4d157098e12fc24483c91f0a5d24381825705b61c7c02f86de848b441c0058e911d2a41f41228209043e088c105912922a242cc02f95d331520c74222963885b700f473a4245a2ae441c83e800b018209148a58417086e110c8a0915103ae1c2c44d892d0ca109168a5915720fa00f42d284c7097e1224ba487032ae21c7c8a0915903ae19c4448892b30c642cc02f98cc8017002c023824505260b6c10491fc85b7455c34591510526011cb5780bb21ae028c3398f8517e208e46ed90b2848b002c0238f3f0182441c1228209045e2fcc8a842458b4a09148a591071e7e0b6c20b95330c5b455c8a885f5220e1c2c02380a301760a2c86b867306d242cc16591590e7256bc31084c3128e1224cb343698c461934496989e85b7441c79f95332a9a131a122d1572296441c79f95330b4a3cfc122843f085a105c3739141006a17fc1ec8047014659b405d91590516435c16d90b3047e620216dc1c50ce21c1c02a97850c4e625c44f88a3114a251449e885b0ee61a6cc6c807e848b54cc3078047098e12fcb368703091245643388245216608fc9274245af0a5e54c31400b9e7e455c060907d0c02091488382212f4a226c496800b082e036c7c282db22a21c2cad7964f06d10b6e8a582212f4a105c06d8f85112248442d28e8f1d261b9c8a08a9b25f215dc2329199125e59b48ac87070dba0b6c86b95b5013e511c49f42db84425e9406d8f85112248e4bc28101857a) (q (ReplayFast.packedGroup 6 0x6d66af93a71aa9033e0ca882b1232033c41c8ce1019e246459581b5165a0eac1b6838719c6339466c8ac795c6260c92d92bf196506d648c80cf107233844158b2d165624641c380cf19c6033c48c8ce5019e06d448c832d165e2b1cc5081b505460cb459f4ac786f60db458e8b23158d2d16b838d8f1792357c6cc857f02e613ba59fc1991f392cbe0cc8160965702e459649bbae0e2cd4404899b112a26ec5df92871aad26ee66289bb17192c8e6a18b2b13062b8a14ec5db0bc65cdc33641b5905606d40678839052f246467041b592322cbc4188b230f4a033c0da829718cd06d65948199036a05d42c3859d0712413c05780b5053a06cc1d5834f2a920994163869c965f20c45974b358da2336a597cb2312321e940678b2d06f606541518297053a0ecc1a28343165e2ff4598ced9200608a47e74b2f85a20b5c56c8b651866306461a9707250e298475b4b2d9232033c6334b23819e24645918b2986f6319a591c831032a24640678ce31232033c1c480b90546628480d4b0f891a4a1a4f9c3352f690eee1a29340819f033c1dd87d7076a20e41b6882b1a3227cc1c48cd52ebe23847919603017233f2572ccd513e70dec63b49df8d2e277a067c0cf06f60eec41c87b906da27cc1dc826107425d8c6314ae38d2e4d7256dc1b9234927ce1b688390776033c1bd841998e627cc16c837b0f720db41df92e511be238436591e924b63c8c20c8b7695430654ba84419a71213ec3eb8419034e150c05e97fd31aa54fa4f9c2d90f724b943688c6c819f0eec55080cf06da27ca564c5dd0bbe1f524f9c1b30a6a2b24ba889f32ec60eac5348cb695931ee4bb183ab256e32e2559ccb7191e32e2550c0cf077614d41b68a71832a26ce4da975113e626cc5c88a69aebe4bccb0149f399925d7c34b88e11e464d724dac7b9136a4adc4d98b92936b2e2c0d28cca93670b64c9140cf9072033c0dc91a5197e0ee45cc944f19a1033e1dd88390f720db4067826193e62c1a067c3b507761f5c1c4883906da2e646688a4f32460b443dc8b07173233445259807248a59ccb09936502e60b4c65f82eb065a23443b8816b18120d6c36581f704ce09ac13086410cd60b3c0ee8cef0b924f7c0678d0287872c1c5cc928719a10eee41883c30b0e62fc41c89b3036a13e40858107328a0eec55c9420877762fc2c39945036a041c08581b909f214dca0389b5017a0cb41b682d90776237c975942101ae2a824dac1b5020e042c27c8ab3284126ce1e18839317e345c68d836d137e06e48d28b9b314e5fcc69243c3906226fc4da89b314d220ac68d82d90366161c1b68a8f1536589c1e183312ebe23944349933075634da1e1c1b30b0e2a3c54d962705b20f0c47188e5255e21a45648d6700f64b44072811514e12b2616c83c311c64abc46f925b0f824ca491d84fb09d6050c1d5968c953735cc3e098070756351a547cb8511be5d7a534c9b5136620e41b68d7d1056374c50fc7c113e7601c4f1c3ab197d26d641589bf1369277e03d8ee6937f0dec03b49b59a3626d41b689bd85b2334c6428b9a936b20e468b49b390622c224d8ced91ffe107480149af8b321ddc9e692be933f15fc67a49858b0e06cc9c285bc863f02bc8e1818f2a4d0c7618e831e92c311fc263495f806a50224aac5030a2a55fa478c29111e1254607982f4928b450c79c841d227124f6020924e82fb14bc3b187aa825304a40be492982ea666a491c3df07c25eda48ec01b2945246e00a82f491e3029c970481d89422074207947c87db4b741f648bd8c2224a220dc03f083522d605891bd283d22ce35c93569107110c04b487d82b2524a141c28320ca3c6411490fe90e307b487e485f847e110c0209680849b08a4126485b8a325ee242cc07b1dbd0a5614a8ffc9093105c263481780ba471a3fcc0412d391d7e3ca87a932be4d1c1b34741856e505a399c2b728311cbe8e48635102e1c02391c33115fd1be637c8723224a083483c47238df2086c108906c8e3b13346fd46f9a15e414c11390a28c7b161cc23881b0c791b7e0c391c90cf11b760ad81490a3518a63b186288db7177c31a991a8d8f54ecc0646c3831e065c8f398670e92030234fc5a332711a769c591d88cf3065cbad80c08ca323c40ec41ed83da3ce214ac2951ec51936aa9818f1e95192e9fc82688c7b011c05c8187195d18b61a193d68c2b0104ae645c9930e0caa2a2c047017247f2267c77f069d116606c8063249511162858567103d106e9a9808e87db18fca3e43e9830a57c21e4c7ad282e1dec3e58e0086cf024c04b853d31d5018e03180d8860b06ac0de43039d1a3a0426b8e0485cb4844c4e42a7a4525e1214ac0db1dbd06c631987a903610a1602f803d08890a0e1418ef3045e41e2141c22304423cea128c489049f105c260424d883a2a6a11cc41707fd07b606d8f7e83cb189ca5e95bc8183065c4da400b807a657a003c00b056e001a04fc03b013d029684b825080170794005409fa3ee5d72005d15922ae001c0058463014a454471c895112aa4844478809f01823cfc0f690d712960ad47c241ed849e5a8414286190c36456c8a088832f1e3eea060c09f22b2002c2318e3912aa23c44a89239309a45040608943216503060038239052647ea04fd1590016118c71c8951242248e4003907d013e435c4a58f850562) (ReplayFast.packedGroup 6 0x34fc6a78d251aa657b45d54c39986e2f9c6bc944f1ba130de08d8c3687972d545928ad1264e2d721e3c3c707960b5ca974ac3962e30e45614c3ba64e2c2a61ccb1b264e2c3261bc52700f24da2607cb0d181e34845cf811728b5308eb1791c294374a24a7b82f49237246c50d4be9a65256644cb4b3196622fa4769822f1fad30866118c213122638a618c40b081e1302611cc211df6082c7854c219e4262448354c1b8aee583260ad6751f192fde8fa8bd897db047c95a92be97d32cc411182211dc92f96090816697ab195c3d84ae3aa122b8a509cdef2402284c0b3490f921e24ca5e9c67b0e012f3e6a193b319612f2e5c58b89158e2e72509c01d14252f2668c93b3197d1bce3798d02977b5e1c2d54bbb98c6550c63b4bb1aefa1fe40b0442580fa10925d7c791268d1c5e3829110854f1f0c41094190ffa1c5c3d64285aab664ca10ac215054d092612382848003084400041b1849206c25d4c04332b513fe28584fe906f188441b4ba3819e597a5d0c0cf2ca12e06067912296e304c4bce417d8ef205f230ac23d0c29002e12c800a8c531de43144b67819e3e2a5adc0cf24cd0a8624182a08dcb17bc37247518f8a1d425a2c0cf30b5195632a9306967f20bc8e5497fa6b225fa50ac561142913fe27f8e028a23144472648378e0a20da59ac0cf2cad05462978150965b083ca4843f987f24a5a594c0cf2ca92c8e06b818928412b3e71f8932958f4e4c9944a19943257449d14ab3930639444c64aa191be605c8f4925b0a861504b084a9b8ea64c02547c75311bb49cc46e873c8d830d64276811d0d821cf2545c2d3272929c626b8ffe943f15e47a0473d8af25d94a9146ad80f6485c95d445b8dde116c257881d0d5a1cf24dfc22d04263f924dec2590f650bb61768cd69377510c95287ac88431014b3541b588ca1082067c0cf0b0e14d40da490b84223c2a41ecf9f31ce4132243c407289a59ac48984fb13324e22176c16b19b506d60ca85be82d74f9c93f93de819f20ac48581b5324a06d48d081b90a6e242c0b58587107a033c2ce836d143e20e441882ed0982121c6728cd919c62b1c67042ed906220e450f81b50372468429b890b02d6161c41e80cf0b3a0db40449627088610bc1768ce519b226ecb838ce115c62cd476749bb9aba369c6cf8d970b2e2f1a176c18909f20bb416682b52842176c2f48a8b0d7e2992485c831107a287cba741b5836a05ac41e8afa836b20ac5388587107a26f441c8535019e2a6c8ee89bf022e26ec0b5836d154215fc34b8a8f2e0e1f944c1898d0166242c0da96272d9a03e495d8cd6836b5c1c0cf8b451a8606d2485c9bd154215fc1b68a710d2e20f40b58a8f2e0e1f944c6890b130647a44df853515360644afe83e308d2153c99e4a8f953614d44dd81350b0e033c1bd819532ee066454793a4954326ec0b5883d19b12a6e4df89bb107226f40b5883d06da267c66c8ce10d2e2ca4b838ce50fca260c6a18cc4937f20ac4df4a8f886e57f24dfc9bf02d620f45388b8d107a26f42c380cf137604d40b581b3123a589c6728cd92762336a538c83d107205ac6704a69a65232fa4dfc82b137a26ec4cf8839026a05ac2c3883d019e0db45c68cd903662474b138ce10d2e319c1bd970719ca336c3f28b351919267e2be899e937714d441580cf026a26fc41c883d02d626f46708ce5143e2a844dd4a1f907a05ac59449bd906226f24dfc1b3253e24724dec83d02d6338a4dad6452b5217224d9c6972cd123064158d1882d720ac0b548bf90d6039a457cb2b012112ae0cc88aa82d722bc46088bf095606e48d0853702d6161c067859d06da2e7466a82d902e65a54b118cc31a0e12c424348ddad4e260a460c3b9095720e40b5836d095622fc68c8b0b173a2b3c66a48bf86f605ac63b44ab915e12ac59680cf0366247494f816b06da33545348cfc915f20e40b58d18895705ac4188d1a8833547432742619012202c3dc87c10eee34920b5c83102d6098420c859d019e20f42c388050a6e06e445796270766121e3bf8127307a22ac1a284ab2dea0634ae48e4702f2121a457c199115e05ac41e880504c206e445583b2915f20e40b591a1115e13041bd841703720372457c419107a5d3a255c05f208263aa243c5710e9e5b5a20cc16b06f6021a176c12309a6041c28d879312f109861dc816b9072098420c88af02d62be4560992305b22c1a0b5c8af107a20e4130841907120db43dc9807019e01bc45f8b23066a121c08b817331924d949228d432c265fcc0b582d109d61dcc3ba887911a232fc1768c08890f033c03787b906da2c8c19a832d300e14d42c3859d17122e645af877f136a26cc16c975f0b724b9447081f70d963c8c8208ae3239a2e44255845b090d22fe29a836d14e23342457c83904c210641b689bd1a2d0bb60fb86cb027e0d6c076826b0cee0bb416788c1117e237445786d904e61224ad84261937e033c2c381b3123a4f84b13929f06da0984bb183ab156509863dc8260937f06cc2c380cf123a4f84b13841906da2c244df8a8f153526fe50f8d7c883326fc41c8b2d06f60db420c4b2f8dfa54c2596c1b3019e24741bd841701b92cae02e806123bd247648e8021328d2476ca3891d0022007c02d869c96474cbc1de933b2475121e9ea8486963b648407344878546121a2cbc1730b2d))) (q (ReplayFast.packedGroup 6 0x51408b946b066a37dc79b831b0a3631ac2108c6c828b2fc4579966f028a4b3a1edc19f07b62bac5788af32e862bba1edc3db18fa31fccca8c7a87b7045c03b87b90b320cc491e8bed2bd24ecc3bb899b038e152c43c818f1e9631bc2918143109e01e41ed8058828331c4926814110b22ddc5748c710b0e476c03b87d72ca631c403b80fb0f720e8463997d918c521660a08c7101ba105c03b80fb0f72161c067859d118e06742b48175157e14d4c03885923462de2463c14118e2037420b807701f61ee4067859d118e2afc29a98071c2e21645bc93af0efe4732463cc7101ba105c48e80cf10b22ba20a0c08718e103ee63b8c71317e2ba407d8c6718e205040d983a700ee18ac5bb967318c918ae19883ad18c505062c3984681f7246463840598f72148c2658331118e26bc0a092a9275a016431580fb01fa05c4b7f95a692ef0dbcc6449378af20dbc49b48d78ea61f6c9c1430d8a4e51fc08d833128c20c3499483c102860dd446b978490ab01ec567957a8f1318ec23e95f08c070b443018f0489cb417c0ca8fcc87ab0434b1041ff83fe1e24298876907a9080e7a8820f218107fe1cf85df03fe080c29881272dae13941888a1284070d143c48127040507fe2ef83410f12049c0ff832b073e5b5c95c48338e0a45c23e2d87d22f11e76c41917d0e0e45fa101c20306551c5e8868717221d180e384917287ab0d145ea410f8a62043cb9c427f8af21ee455987de8307060c13f90748727283c36889670e190e3600a802b01e217221c1d32109510d1e32c9804867f61ec96182f68603340cb978cee85bf0d1c1cc839307362464301876905be289c4eb8a4714be290c05c83492bd50b7e19f834710660e0c16f838d0726180cc3d839b073224643b48b6d0ece1d842c983b515a6187c1ff83d50f3a0c04359985486031f5c05c84c7137645c488a91312296457c890822d0bf20ddc46c813b114249641809179059242f21eac33f068e20cc1ff877d07aa0e4c1c683830c0661ec48c81b7031e1f5c1da89d9331e1ecc04b80b90c66001c26383771e9a42f47e191312242215446a460387aa06dc1a3859310660e0c19f8399071a0e4c1cd87d7076a1eb43fd87fd29421acc35e87c505ee180c3d78b9f0ee2275c52f89ab26ca28ba301c52f0a7262244dd91212296457c8bd874506ee180c4bb4b9fa6021eb43d78b590ee2296c4d48a2b26ca274a5b6ca5b148a290451595bf13a52d662b3856129c64cd2593c6d71da12b4e99a9536959b1504af443d5868e0e0c19f83d4958b47acbee46d38a6e1b4c8de4ac3826a082403c97de953b163405a818f270129ce05a971289df52d4b4944918eea12449e04347872624641cc8347197a0d1c2778b89264e0e3465844ef868e0e6c661438181fa03ec423434787320d1c1c08b97071a5f8a1c0c347073634521a3c39907020d1c5cd4381868e0e6c1c683810732149c2bc8bca87030e64277838d0af20d1c1c081b7136e2b121c0c7b90eee15e41c092bf13364a3456089d313ae55d48cc8b8f172a28265db924889df0d1c1cd8b9d2a362c2a1a3c4ef068e0e6cbf48d1a89df0d1c1cd838d2fd2647c66a4347868e0e341cd8a72868f0e3416f839b09de15e429e834725222b0c6874347867e06dc05a962b068e28245d8985f15392b0ea3d8cd4953b4a446064a73b14e346a504d0bf021a5ec421e816493db4224898820d2179250634b89412a9d0d1e05c834693cf166cc67928693b31964c0849c9aaaa1eca4d2cebd1d36135c703483b87be0f7422346d38102583a314c6290ed65ada312cec52575124631284fc87ff1df429c980087972ebcc9a43c784363f7219fc399067d0d2e8788353219d0d262bb97d6867f0d2c1e387d707020e341cd833f0692246441980b90796124426a852f0ed2561495c934d0da61fecaab804d07fe2c344f689a51392279c8fa89d889232e5c41d849114122e242938ac717d215d45b64a09958a2b2c5668ac30aee147c5634491975a2b4c5fb8b7487970d2405c83c71066246419f839b06960e041c6832d079614bc3b4958525724d343fd83dd2aae01341ff80f9161a291424893271412271453991f515392c36353919d255a5ca2248c4911f1a4abc499918f183a30dc68f43cb8796333c5828d092352301a1e5c3cb264e0f2c5868117164e305c60d8d40964f149c94a888923d24abc49799812a9e312a586c17316a6545456143cb89220f2cbf48c0e879730941e58d2689232c345908491164d20ee5b1883b15890f1e1cc83c687972c9c6b8811b18350f1e5ac838d065a0cfc1a58919078e0f2a277cbeb16090f1e1e3891906960cfc1c680b909de2b045cb8b8923ea2e4241dcbb5173e47d45d944ef907624641a5833f065a0e6c6118b05022e333c3de8173250e22244478cf7197a3454957899d0afe13bc3bb92d1101a340467686cb0cca4bdc25998bc984715e4a2f8beb8af22fac3de817324d22c2a5f5c579164e4a445864bb7821a52d461143c7871a0cfc1a58349078e2edc6058bfb15aa2fe448c8c070af2149c2d5839d125e496c9948c0c976f0f1c5acc38d0692302c1a48919180e0d2c1a48ad517f6647c5af43c7873224641a5833f071a0cb41e38cbf16b22c1c68885791872517c5db4b5997d637345ac97eb330130e6c8f8b9887970e6c1e580b91872) (q (ReplayFast.packedGroup 6 0x5432065ca4700e202e418385270b5e24bc065833d1475032e92d91e907ba00640158027004256142c980cb14fa4a1c4f5990f291e581c53387b7247a2aa219ec33d33562a9a19ec9b90a4e16bc49a896b127621b44988f23060e09bc1ee869706922a2416c87150e221904365950d017a0394416833c869306242cf83dd07c245b43a987df0f6e1ef4a55817b145d0c1e038826f028a0c1c0de80b9003200ac2f798891646248a19eca93050a2a8a183c1450032008429c80910a5e01c41838a9300f63b8c05c84c6860f051400c80210a72024418387530f321e84b738eeb203e2a5409c8964860f0514297980b028a0064010853901220f7441e87a7060e079c7644307860e135ccb89014860f5b6c80e42df8f724ce2142c285232109be16f8070836f0e1c0384145828a063605c8070828b06340c4859f2bf20514a8680bd036e62fc4408a2714be275c6f88a56836f06340a2950d017a0f7485f81890b3e57e413781b7074e0c1c4f78a6b156237c4557430781ba24bc8f4925b060e60bcbc48a74860f006401580270042276cb1892bf13f106de0c683dd217e06242cf95f9036d09be1ee90bf0312167cafc80cb036f289c52189d7148e51ec517418d803200ac2f78b2309f105160a289230bd606242cf95f900560be43788027003202ec16f83dd217e179c2ec8021031a0deca6082790d7e0adc15287f7134e131c0dc83dd148628ec5198a4f146e0b64c24418d83121bfc013801901760b7c2cf95f9076505160c486ff0d960f7485f849f2342291c5218a5f1942275a06ec3490b5901de23f858280e301c406e818d07722ddc0a28c6300ee0dfcbf08c6528f631ba03bc0dd00ee31dc1cd83a70711063619e80dd00ee31dc57481b7076a0e24315818c836f2ba419e8c6701ba0e1463a8c6500ee31dc038991f04dd0636410859301ba0db403885a10f861deca0c926518de13343b492b92b0a14bc55a928b022206343d587f108ea4fec33286aa81bb03740db83b915d106de06e8ae916ee0c1c0a281b706f20cf4632437980e20d441bc8c6f0b1a0a9cb158c752ca61d4c2bc88dc86f301c4a3d8c62860f521c0db4145875a06da06ec07718ee05141d180dc828b03740a28c67072e06da0a2c07718ee319406e814523810a9e3e188211069051606e80710a4e04d408b896d323e3c3c0a28c7523d224bc1a1919926360a9a06ec0dd036e318c183833d18ce0cc4038852706f22dec4e689cf313631d42c986a124c62e0a1bcc331023601c429397eb12da050c1e080db2ab90cf61d381b6860f0ec40db42e98386071c18340dd836e0374137c39d16ed037603b8c7701ba318c1378c6f01ba01c41748c6484df01c48cc892f23d24a5403b826e85d3647c63a8769104d09be1cd8c8a836f01dc63b40dda8ee01de0db82e900ee31bc06e826f11ee0cf41c58c7484df03740db826f00ee31bc4028ae918c60de493740dd85d201c4bf481b700ee31bc63188f718ea15e406e41b785d201dc0388c6708425fa463181b70ea64c6c63a91cf073e594a0dbcc67036e0ba40388aa108420514bf48c6300ee31bc297858d22da4a6419383e301f20c6c634442195d206de17481b700ee31bc2c680712c560434bf0875318ea608c8e7816d29750f6e55083bc836f09bc5bb81b718ea09bc03b8c6f100a01c42d297e1037a23dcc01926f18c50e2e0388579290506de1ed8c67036e01c42bc9473100a2ba4632852707162eea1edc0710fae09bc03b8c6f0b4a0ed4c1181bd0a9e42fcb1583e30ea6473cb2986a518d64fb41c7d60523290ba65bb826f873209bc0ba85a300ee31bc2c683a515d214c4b15810d07aa11dc3f7838884df0e64174807718de09bc63a8c650ed256140ba85a30b1a1334a098e4f0f9220bc240426f98ce01c429387d70f7254f4497925b257e09bc3a98a1f2ca60e84631426f80e2149ca9e893b11d21f5c03b8c6f026a20142d2838f2bc20e84137438f80e2149ca9e892f24b64afc63142e98f8201c4a3182e88637243cabd407780ee0e9418d8b7680ef01dc18d8b7700e2147c2ba85ab125e496c99482e98756318a03bc071063601dc6338b7b071e2bb417483ab18f10e3e18d83b916f50c6e038857528e63194038851f0aea550c1cf8c6285d3147c2ba85ab127623a449992af125e496c96f8777061a202a137cbf118ce2bb419a966f078105165f8966f26160f020a0c5a503790376a3980dc81f723ac49d409b8a3e15d44a0407780e215d404d947300ee03761c58c64813701dc1ca8b7680ef318c038851f0aea550c03b8b76810f235c3ef4077871e01c403b8c79264e0e645bc407780ee01c4a4b839916f501de3bb80710a3e15d4976407198e22dfc638831b00e246845744071863631c407d8141028a0ed403b87d700e206e42dc8af507b60694c918af3095a1b14578869722360ba415a82af05520adc1048f932186438c8c180c329125312038c31b18e203ec0a083db00ee648c06e8417028a1f5c2c380cf010e2bd457681a502f62bcc0ce84ad008a1b149d28af101765a7c34b809b1fea3b9c802826f00e201f415782b7115a3f9cbaa904487b731c407d8141028a0b640438af4863731c407d8141028a49dc03b87b932464ce4631839f18c9051629a85870b3a12ec41c91db13464e6425a91e107b61dfc6528bf1012e) (ReplayFast.packedGroup 6 0xe2e8f4839f07850e2640287b9052e045c95d8cef073e33441b789772ce64d949fb82d1065a13ac604813f03ee19acbcf4189826634442c380cf0712345c0c48cd102f6067407c834919c20e2c58398471a321ee41cf82979a3232fc5e4833126724eb443c94fc831304cc68882970fae06ec1c5836f160e0ef4c64832d05a206221c5c019026634442c398470a6a0ed40cf80cf0b3a292c03880af071633441d9836f11561dfc56d8e1731d646f21c5c019026634440678587015e611c68c87b90a6a16f42ce8a4b02f602e4ba0924919f203e48de8d0b133e04941c584b1082233bca1583e52996386cbc5854c871704cc6888d030982031c04193ad15b632fa1c4c1332326344219ec1250f161e6cc758168860f1ae403841bb867a238c95788df23d204cc68880cf0b0e0de45cc8389160e4a1c99e97dd022e33440b680bd033a06ec67080c71a060e2c8d88cef060e4b421c5c1331a220cf41bc8b9911be47a41c48b07250e33441c581331a22161c19e80cf11be47a41bc8b9907122c1c99e816d033a16e4bee80c71a0602f42a888e311fa496cc0e88070d9613ac27b91d731aa33bc7a58cf91932342a1c4c1331a220de45cc8b5b317e05ec68c8d4319a10de62c380cf0366542a19ec1331a220a5c07c88df0266344419e8b0707720434083810b317e06e45cc8d0b1a3260743658019026634442c388e10ca6237c52593791a065a44b1398d519de532c67c433d81f2237c92d833d06f22e641bdc3b1074a0eac68c8a6919a10de647192af11be496c8f48117250e4cf4bee8cd10aa2036c1d3813f24d6346219ec0f911ca21a447192af11be496c8f4833d066232fc1bc8b99022e4a1c99e97dd19a215441d18d19303a201c36584eb027e02f40998d1100f6031c67791b51a050de60998d11036605d4097885303590cf607c833d19a20e2c668837b17320e841bc437b91c64abc46f925b23d24cf49db931086f3201446f925b0266344465f8bc9257e2e64c698d16867b04cc68888e510d2237c92d91e9250e2e640d980e3017a476409783b1197e4ca468c4133826634641bd8b99067a2c1c1bc8cd10f82518c4f14379826634641bd83a5173104ce09983b1173104ce19e8b0714960de408b8cd11e1e47a4c8f892f1a2e466468583ad257214bc099433d87722e641bd8d19075a32fc1dc8b9906f233440b992952a2a47a4685892f27da55ec19e437b86f24c9c668437986f20d261da834886f30dec1bc8d0a86f70dec68b838907170e9c68c43898af24a444fe437b99c216341bf97e12b0a0a9c3b48b071a32393c08b85272fd20a84bf58cbf064e5f1c60443798a3e0de468b953d125e0e9c1cf8bc886f30064525837910424a9ca6187610ece1bca1bccd19292e27f21a4c26f19c10cf6677975919f1062668b818902f60cf47fd83a7073e346465f87b92fd24eccc0393ad1a2221e41b68587033a03e4a7e433d83120c1e19889fc831300645258cd102e64a1c44388d10312345c1b787bd06b20bacb3983350662302465f877f03ee01c4539832a8313334494391e9125e464c688918f031a33e20a2cdef2dae1d3c4004133803250643bd88210f864a2437d8751251655fc93c402b86f601c2013c0190ff622f42c285353175008608b83310c5e5e2200cc019148e009c065818880330cf413785a5028a00640108027069202440158133060e1b940de96e713c90c1e0158527060e0cf4a9e8133127621b401383490dca06241f083df2de602f44f2807b01bd0cf6183833d004e0d24015818907c20f7c54c957d125e47a41bc96f3017a1b94bee89f886f309bc19e802706922a6401585a5028a0064010809107125b9a19ec3070af216940a280190042009c1a48091005609bc0c485eb0bde176441495f50dc21f3ca8680bd060a463449791e92fba0cf4b7389e514f20ebcc4d8a62860f0c1c2d2802706f2051400c802106920244015818907ba0e2cac2986d105e57dca228a988717051400c8021004e0d24048802b04de17ac2f785d915762a5c41486e12dce0c14a86437983120f741ef858f290a2aea183c145003200840138349012206241ee83070b1e12bc501937124666672183d9ab14760c1c01383790dca27aa1bcc02b0b4a051400c8021004e0d24048826f07ba0de403d83e51dc20e2637281bc86f3009c51b834983120f74bcd433d8dca2782183c02b0267149cbf6919f13362024365950d017a52a42d740cb8b0e635a015c1451355009e0a289ab028a00ac01080cb0b0e04cc06585870312167c013817531a60e94827402784de28cc52780cb060e01c40a2802683cf1ee475b402787ba0624b9185e70bb20b64013939701721afc1a48004804f0b641ee81892e46179c2ec84ad03ce20c42dc86bf004e0cf41a4c07b1402280c54882dd13650cf60c483e107be3b6456280bd2c2d009e00c802b004e00844f289e913be58c20f3c2d90bc217640f389e500f63c8416e866d301e272a0f3c2d9067a543405e81e715890cf651b82d900f60adc79041338ef6611ccbc81b3075a04ca183c535028a062400c8021011e0244258866b1075032e527807104de02e406582d91465032e52380cb0a4616bc49d886d01ce291c06585230aea0c1c3658bbd0c8216bc49d886d07ba01bcc47885312450c1e52380cb0a4616bc49d886d10a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x961378a31004a02e4515827f14b60a9c4e9817328e6608c2ba8a53148206ecbf089a8837706ec05c8a2b04fe296c01282a713a62a840b9982314a60a5c19694730aea29049b28771105e4d7a153c0b9145609fc1534297839a07241de83c106da0b44a78807084ff09fc1d889d284ff02e451581bb004a07242f1827f14a60b74648893713520b441968829308a60f450c89fa84ff4cac0dd40b981720e9c52d40b9804a0164529829713a615e40dd81cd03922a84c11854f005601c405c8a3906021a3c13f875306924fb449889052e590d2616887290e5a51941e04301837607340e482e105490a5e02c8a53004a0ea41dc837f14b506ee0128301037628ac1a4836d052e296c1bd89d307720dfe1d089a924aa288a1bdc30114560d241b6829714b606ec0388189004a15e405c95c11472153ca6f434983120c0451581bb004a0d2452d8ae3031a28e21a4c02b052d0c0601281bb0af20dbc099caab026506ee0dd8a5285bb0094c8f8a52837706fc16e81bb004a296c99389d285bb06fc0dd82a794b60a9c1d58a22854f0ee44d487c128c600920dfc059145506ee41087c3004a0ec41d68741074e01c40df8593070e0a9c16c81ba837f06fc1c39106837f073c0e6834b145506ee4f88cbf14fe51ec552405986fe06ea012ca4500b2009413781c90396033c2c398bf052e0b7441287c324e206fc34789a91456274c08b92871112222c957896b0ef614d4c359419054e5ba43658a41036a148cc9482d913f61c3c320937d065a050c037873304c90b76012882b004a033c14b98bf00b226a452981bf13a628acc3582dd05a225da16eca53019e17a40e681c90bb60a9423f8a390d7e5c9c25a8a3c852f1f3cbd441bf8052005c1bc81b321ed00961378025146101661378a30804b00945228a5b00b2274c16882dd052e60f44d481bf272e294c4bb8348837f60f44d4826f05ba06d408b82d1034a28f42588a35260a0cd40df42dd8b0e268c0659399097612f451c8a3d1352665451a4297944601644e982d104de06d464a89a91102294c95f899d11d2288c98e81bf93f602ee16e807080b30b441dc89a90756288c99c87b931a6294a012ca45017609bc0e681c9019e161c1528025052e063c0dc81b3037e016451841bf8bda17a42ed876f30ce1e6c24182a1132612f435f4059865a09bc0df96a51342296c52989d3148226a4b398a2b073e288c1a7820900b10a5e2c3853505390096012818f232500968c98379019e07340e7818720ea20c40e481cd019e0a9400b802529b209bc0e681cf14b628c44e98a2b036a5fcc16c834a817707340e48297148a033c15280bb0602072c0e7858706f60a74b638a2286f709bc0dc81b31352274c5118a3114a659cc1a4c39f14550c0605d8a45019e07240e682a5052e09bc00b81cb039e007c5118a310b0e5b1c14e81b913520cd44fd973704c619ac048429d8bd2176c2de85bf08fe100205dca45019e07240e682a5052e005c01281cb039e288c52d96c7053a02ec4188076853b072c0e796c704de28c42c281c9039a033c152868f002e007ca7881b505b241a451e88310efe60f4b9787b301220a72152c2a500e10a5e52280cf04de161c17f89291462296c4d085e9039a07240df85db039e01c415280b90d1e28e414b8a2b20ea5ea452986bf0f6e4afc2bf8995133a3c8c47487df0ea6665c0dc81b3031e59344d489d32d4a01645204297819e09bc2c382ff125228c452d8029002e0d443e083b306f206cc1dc90f7297e26a431d93390e560b640da41bb8f925ea20c4c18917320e640dac01903122e6452581331a220de402281b3036a0424591869d015f02bc03841b5836a2c1c685852319c206245cc81331a220de407c81b5160e0eac1bd8cbf098a265a0dac18907722e620c4c1331a2206d458381b9031106d60da834919c204d40dd8296836b0d246708117026634442c38389033e06d468b8301071633bcb9783971a0613a406393792fba01c443c88892f8e2314604994f197e0ecca60833125b50e2e18081331a2214d408b8529071633e4aac86c71a050e2e03d81b51a2e04cc6888117019e292c1c588871112194c47e92af21164b44685832d25c61d4c013438b836a345c09a819f07864cf4953941330b2150c2a787531a161a3c1f2939125c50c060da8d170266344429a8135033e0e2468c877109d613dc3bb8397197e33bc0b58d032ab233e41c5807b11f221e464c908b1a1506d61a48ce10266344429a83891a321ee4180877109d613dc2788777197e0e5c677807b02d6340caac839f19f233442bf961306de350c4f38f2326ba23e40da4397822e04cc68885872e5e46bc681966b19f10c061c48d19069233840998d110b0e4e249b2899b19a222541cf97dd197e031c5058300871304cc688882b0a6a62fc48c98cb160e33845cc80190266344452583a7075a334465f83312ce6345c37d8b44837704cc68888c101f206ec00c83b50712201468b87b9026634440c4807103722c1c0cf8a4b19a20ecc1b796730efe234c9fb832d05d630245398e4683770e2468b87b9100a04cc6888189037601c40dc8b07149a292405c839f19f232fc5e4857f2bd2593402c89030a9e5c6c6854389826620c468842978266344414b88311a2d0a5e0998d1111822c1c670819f100a1ee414b838910f2) (ReplayFast.packedGroup 6 0x6dc1b683ad1982047ca5b87f516120cbc605984513a70b640c449cb836e04bc099836d139605cc6488c852d2a346c4e7c3ad19810f2619683c8939706dc4e58cd3025e04cc1b683bf15420e9c68d49cb86da0efc99688e68e7b03dc016435b831a3322050c7bd02e615e428f919928f65f0c39e892f23d2233cb0e8f0f06b20d6c050811d314a494cae746558222133423b869d00ce1a7a0c8c52f0f62137c226412f8762067c13083b903222c2c0158af9025e15e41d589b715ed0646097819109aa00ac1b6946107562894510952919610646097802b19aa626c1d58cc2825f067c0978d1b03320982097c19f04c204bc1dc8191075619520c8c025257206440848111139504be1dc812f036e19524e6c3ab196d272e59191d887330e644dc83991396338c0ccc1992571272e1cc83b915f6149ca9e892f24b60eac659932900563312130c133005609821c2c26f15f509861c2826104de26e61d88ce49357329c1cac18d19b10e1613089b9199a33741c283951cca26ac65d49b984c226e44ddc3ab135126e62ba8261135626ce1378cc493570ee438b8ac6935309bc659426187721c5c2ca836d076a0eac4d489ab28c228946588a2119761f04265857523324994555892f126224cc19681b7036a496c79188fd0caa098440384f52f861cf4248877109ee1dcc338897f1cb6326465a49ab93520eac4d589b30762330a4dac18d196d26ce1b6833124c926ae1d88d0e93530eac1dc8af715f22c0c2ba8717158e269e1d88b0a8e2f147c2938b028cab0db45849461198104ce1378b8d0e2e2e7409980cf172e06dc5cd85790caa0db429e83451dea3954555875305a606d4951866716bd1c5e1d686548267195409983ad17391a0e0c68b90826709bc5c680cf172e06dc5cd857906da04cc0678b971582149c0db8b9b04de2e341b6802b17161cf4be185fd0f7a1c0cbed893311fa24c4791892f24b619543bf857913aa2744a9489dd31b220243aa832d066a13dc3ba867112fe4e7c72d9313171d19565c480cf172e0db41378b8d036e00ac5cd8b8b0af2626c560865517221a0c5ce8717126224ec79188e92a461d4c0678b9731362b0429e877b0af20db4974832d0f5e20a40994717819e2e5c38b8b952eb255ec5c74717819e46645cb4683819e2e5c2bc836d257e46fc4cd8753251a58ac8cc8b948cab06dc5cd8b8908c61c5c32a892f26d62e7232ac0cf172e2e442bb8b89004a0db41378b8d036e00ac5cd8b8b31362b0438b89311e46548ca7d8753036a1dec414853d0f561a0cc3486ed0ca91c5e06793ed172d074e01981d28b5f1c54ab585ae835b1aac0d646038e2e180c3858f0493431ba438e49878cce1cea4a0c0cf079a337a491c7790efa0f7c1c48800895714f416e92a3280106ee0ca84aa830720c40dd4071830601c23fbc7f700e1247654e80708c5318a4038431f863e01c235ac6b500e1243ea81807091ef506c03847298e5201c2354c6a900e123aeb0f80708e231c4403848ddae2a01c2463d70900e1197632e80708dc31b8403848c3b22601c2460d72d00e122e6ba080708bdf17bc03848b596ce01c2256c4ad00e11f9ea6080708d7b570c0384389871201c2353c6a700e107760ee807085470a8c038437d86fa01c2145c28b00e10a4e149807085370a6c0384291852201c205ac0b500e10a1e143807084fb09f4038427b84f601c2351c6a300e10b9e173807085c30b8403841df83be01c2331c66300e11abe357807089c31af403841bb9326160429580cf25721da4ac2934d116a06ec3fd804d0f8e11eca2987e709c11fbe3f78070916b033caab876d1df922ce06787692b0a555c72548a98f82279a44ec47724052256591869c911b230ca874859911a3c3a399cdeb05f2175c2ef87790cda0b7205bc0b70e65214e01283dc8f13033cb1590bf021a20743c4988a909f1ba43d8483b95ae01f458f48358b262002172d23905c920b626b9154904f066cb64407f82720894aef807e8da7149457e401980321b4a277c01909dd207600c8a088fef006453947f180322d623f7c01915a51f9e00c8b0c8c53006431447d180325a42069c01901a51e6600c89b488b7006422d431f80320c7a1f6c01907d91dbe00c881c8e67006445a45c98032172234fc0190d3d1a7600c869c8e5b0064b6e47298032466a354c0190d511c4600c88b28df7006491a46f380322cfa374c0192559144600c85108dcb006450a46e180325a22363c019214d1b1600c98348d730064c8b46b3803249ea355c01927151a8600c93c48d070064969462f80324b1a315c019318d17c600c98dc8bdf0064c2a45ed80325f322f5c0193131179e00c98308bc30064b7d45d980321f422c7c0193011153600c92cc89e3006437444c580321a82256c0192da9120600c936088ef0064b2d44758032261a210c0190d05100600c87e687c3006437d43df80324cd21eec01923790f0e00c889c8753006445443a3803222e21d0c01925b90e7600c92a0873700648e14397803247421c5c01923a50e2600c919c870f00642f8402d803200b21bfc37f044e4e721bfd053043641b213cc27900e10dee65f8d310d2e34a21a4c4170cd90c0630893bc85bb14f43d842a7a1ce3eac26b90da81eb05e407a42978bca57fc3b7427f9c6a38dc2b841bb819e4a1205cc6b300e1)) (q (ReplayFast.packedGroup 6 0x20141da8535025e23dc1d94487834e20e42c391e12b22268c08f84870a3a13a42dd84b509fa15245a3966b169d15265058dad321636ba27ec5871072121c28e85bb096a4784ac889a3116613a408f84fd0a92148467a966b1695152659b966b167113f6a278a0b0a4623dc6b14487a89e047c41c858723c2564424384fd0196152450588f7198d15262a49685163d15262038b0089fb047c24381a71072161c8f09591019613f459e8407169d13f65058cf0890f121c2a585492bd1121e2cc877709fa51d20d0c1a11072564456a81a11072161c8f09591090e01f457e448785a620e4ac8858723c2025c1708f20834314fc0d08b5f107256442c391e1012e244a0d0c0cb090e031cbee91e911be068419a97468343032c24388390b0e478429a81a117fd121e17088392b22161c8f0809712a6300a0d3c8390b0e4784ac880cf0196069c4bc862905c2121c325807b1416240404b89531e7e304c1b7839f183d240641c858723c2069c314864b141625e424380cb195632e2325c8390b0e47840d389790c52121c0659591160118a641c853f2b222b0441c858723c2069c29a80cb0a7e56444d58629174a0cc495f811b1946265a314c8392b2214fc2c391e10a6a26ac0d3852900f60b844bc857f0f721f5c20389af0cce0094314832d0c961b2c39c868f12021ca4bdf87de920314a403d8983131a262492d80b3120238fc95f813d19320f8c07c95fb174d192e203845527de4d4427d8c9e8c5356442c391e10a6a009433382e10f5a663c31489c903be192a4d7c09712a637d44d78b6093570b84652809712a62d7a4bcc587107247840d3853501961ee4ac889a3019e272c4bc89ab168202f49bc93ad10c62c44a458ca515b9272e29f89a3172126ae3dc89791682031c7c293ad06de2c441cf8b2092f3282c0d08d3b194a025c622891385c2254a0d0c529022e05ac20380c70ee206820d3c53f134620e4ac880cb171e2bf408b8ce9018e069c445888f12262674673937b09ee4e224a9c2d300f23c823c4c1b90f112506012817531ee53cc34e48d185821a72411c27905491fd6036802c8fc3309c3f047e59e7e3d5c3ed8f528eb70f94c9e92e28d6b40047b280db1dc51a16a2b81d88b2b129c25285032931144e137970f186514060518065005912466ef8ddd0ae10f6e24b8684879747a4497888b1226553c274937a87931d3c3ea4399841229dc4a78155069d0db610f8f1c86b314f4089432b8a7a25e20dbce5d036e08a483142fb82160f74c7586b884c33aec3848eb083fb167cba541638a02144c0b141bb86320d3a0dbc22f1cb906d60848894814305e429e920105f60284c34419986320b3a048c58d012104be4178ca481430b742eb83ca812314bc1d492028057033c0508199065a07f40488b050a7a09bc0978b97036e32f408f81bb036a507468a802b2fc507f606780a104de337c0978199172e06dc65e949f023e199c0c481bb8056033c050826f19be0b640978b9706da625466741b78142033c04881bb1609066605080cf025e2e5c1378cdf06da00ac667817303325c1465e41998142033c0158ccf025e2e5c1378cdf06da0eb46f68d148123033c050826f026a02444a08cdf025e2e5c1b6802b033102463bf81350142033c0978b9704de337c1b6826105a200ac667928725ea05cc443888f065a0cd44688f23133a301c0db8d130f7a0d6417581fd03ee0cacb6383ad1a2a20243658091031220fc54d98f4812307dc06780a104de337c0db8d130efe199ca3882670f6201043a980912e6a1ad467b42618142033c0978b9704de337c1b698c90056333a0ccd2f5199d06564a9856b2be904be050826f077204bc1d58940825f0284067812f02670eac65e412f819e02840158ccf036e344c3de83b10142033c1378cdf06da488c68a40a180560284097813304de06541308cdd014233940cc95c519c509862ba80a104de0654672813328e604ba0cac26f025e02841b68195105220840c48ce304c2337428f89aa84c302841b6826115f6149c4d542618af20db4b1587532866548a0cac19504de04cc05082613082609466d42a38a4e4d9a130c261031209bc0508ce3031a0a8c9aa8cd884c30094377862b05c20a8c39c4133814204cc1cc8260864f0ee48c68afa825f26cc050c1b70142272c193802b19a615e4168812f0266274c669802506da0eb43778829196218ac39c811f0d1e1abc1e48822864f02840db83270056334a193c0a1025e04cc1b68327125e5f6c8cc802b15f23354666967b239d0c9e3fa8551025e04cc1b683db0a4e287c2bc97ed131a1f942fe811712da0ef419a97db126623f43a994b70a96496c05089cb0b2a00ac5148a2d19aa32c45fd875b303a4e2424883270eaa19c438384f7198e396c9cf931287b71fd42a8925b0af206dc05089cb025e04cc1da80cf06da00ac5148a2d15f2335429e83db239e2accc0e8bcf26124e2419687530fca19c4a1492a3126613ac27b87750ee658ac383883f0c82199447e8e5b199a4c4c66349d785ba2bda3fac579014204bc09995c115c90286097813306da05cc3fa8579323e570405089d71616343c547962a93af0eb409781330fea647c4eb98c11ba9275e3fa812f026624dc19689cb004a274c362c6ef0d891fd60db812f02661fd49938d1a8feb04bc09981731396) (q (ReplayFast.packedGroup 6 0x2e54c1293ad2d1633fa097c0b90196399409785d70baa06542d5892f126224cc49d91e9120a194c79192af11d21abc1d1830f0ea61e6cc0c84bb061a343c1788021173a06341dc8cfd161647d4198811b181a050c173806f0b1d12ee05c80cb1cca00ac660927319620b8441143a387c602e40658e65032a16ac49889050746330c66084bb1712608c0c6854f232a32da25dc18d196e0f8ca1591bb236632e21d1c0cb1cca06542d5893b11d224cc95789310ca6241449791e9061a343c26d8021173a0ee4585818d0662046c199885519fa050c6068cf300de14e433491bb1a0d008652e8a590042465cbc483a3095f063467e430d8b5624ec4748933255e24bc92d92df061a550c95f83b917350c3e05c80cb1cca16ac357893b11d224cc957892f24b6196c30e81df061e3304b268c0a861f065418792bf2c9a3032187c19519862fe43dc82d3271213d41e087712f8e0cb44eb412f8d5e196c06583b50b4a04bc187858d27a61dac2c487ad069e0b9cb47865c861f04bc32d80cb0172399438b85ab125e24cc49d92df24b64abc474830f061a2bdc66087b9101213d436597c70e720b9c5fc430d8eee51fc405830d16110c3e05c80cb1cca065409787170b5624cc957865b0056330c6878b0b0662046c1998803181a01bc17381df04ca1ce415f82a4825f196c0658195077205ac09782e1173a343c39c94c3305105ae3b5962a825f0ee432d80cb0172399417087390d9616b4497925b303a12ba05cc025005602e2065c0cb025e2e5c0ca8d150056009417080b91a261ee40b584bb197a513c9d993ad2bd2333c48180bd018e05b42a1854f031a09e46808cf70de20b3c0f581fb061e230417581df071512ee0b5866705c20d0ca388025005602e436a804103ee1dfc0ca80cb1a2a344c0978b97073e333c1b788d305d602bc2e441a1815e11da0b5c19501963454012802b0172344c0978b97180e0b4cc918ccf02660e7c65e4133a766237cb26412f8196065468a802b004a04bc0998d130173164c41780b90ff61ffc3b387610f8e1bec2f74133980e0b4c1dc8b050f724ce4099412f81960ee458281951a2a00ac01283ab197a04bc68987b9300e0dbc1d28cce825f20bc05c81a10ff5032e29f8195025e2e742c384bb0a6a032c9cc88391616341c25e8cf327ce05ac198877f198513b6056952b054912be5c492bf17350f2e02d9946832b06540158025105212bc1e58d132b22161c2e0853f2e1613b45848d05173633c419693e6895f065401284af065a13b427d8667075a527a27dc4af004a0cb427688290ef6065418483ad079913b6414877b0b0e14d49cc85f10f6512be1d68195095e0ee4c5f8b97197a22141d38cce895f1f5c4148195076a00941d886ef074e5fd4315855b0f9612bc4d185352e16489ca0e834f05c61ce432697fe895f2c145cb9673199d06561d8819489430cc496b41958b4a06521f3d4cb271e4a3a1d1c54f02de0e8c1f391948747376443742378d2e19c434c89270db108d62c987c310420f843fe4195804a4cac11a84a1304a0e9c0ca8ccb323e24dc580832d0d89065601288290ef649d43e583a30f9a065411b84af0dda0b84ab386af0dc2103c37a82c707d913662c683a889434cac11a88292656009401586ef2fea0e9c1d6862b0ab61f2c5c598ff171240b4c4d8ac10d8a6114350815916be0d7c99843cb8b26131211acb9b046a34143768025032a285c6788cd30a4a08dc2578cfb2a9e24bc1d691e9252a330211bd5f50ad620a43768737094225543b74235846a33ec3778025105218ac4874235818e0f2cbc489ce810f0cb404342339056505a07ed53d261213b49cd400d826a01bc1da83350782237c47188e724b64abc946813d01f21b7c27684fb100e4e242a085ab001a03f4689937502330e940de40fd8f82333a006c71b066a0f0446f925b11c6229c03792af027a03e447089050dbe13b427d811b0232201c2a086f3082e1efc4058675271223944348653041204d4a8086cf0d7a03f411a84d9046e1d641198973001a217406480e4846f18142fb823684671d640fa8973046607042e842358cea0f6411a87050bf207d411981c1286a173211ac3d9046e08d430381f5990e07d2379c209026a025a36fc06f066a04f407c8209028613ac40393890f821b7c379871b825e0622379c5270a461c6c95c8d79074a2f9a36fc4eb100e1f0440593890a4e148c09a95010d7a1b7c2938523026a025c3798437078a1c6e5ef83a51ae91bce04b86cb122e475a36fcdbd2572371235ec6cb012e1af42c38379272e025c5f08bdd30e65ad48eb46bd886e12c4af88dbf31a62f6a356c11707824b9c46f88e30aa2496c9579949100d176601285d88c97085c6544629831a24722ccc025109d009e4188026852f175414b438d80460e322a5c71b2b6d152613786bc8a0300ecbae437d83961402038c37d00e10f562c683d48a3b091c43e44fd839e1d2c1c344e98aea1ab2243c1970dbd0da610b8368863f02d418f41a784be1d7a0d0c2e30de504be24388390b0e478429f8b8f090e20e4ac8853f1582069c24381a109d214fc29a812f171113a603d852902360cc40a18879250222d20d3c1a7090e14fc5cd448789d2121c0d081a71072161c8f095911346032c6558b191a8e34dccca8d3e89d3068441c85870a7e) (ReplayFast.packedGroup 6 0x2b421ebc07d15cd0e8e91380251056179c3a08021244e197c32b802510561cb4161866b0a6a2d148d795cb019e0e8c15243cba1960d4c87543bf86de1b221dec36f1e7d0e8e9219241244d0e56015902c86e7016c01643338ad2205c1cd4327a3e20dd218dc5670aae18648f3879b0ffd0c56737870b1d410c3e266818d281d0c36116837285e702bc01641c7838e0b4c16b8d9c838f30b416c8c548387070c0e281c721290bc63d4851b062a2542173c23107ad0b8ebab967e85c3205c047429fa24e086c858412f825e41cc10890a8846f143428484d30fe90656281850700d904be10d822720b21c1482d40fd88861e441b340b9807a01140b0402184de00841ca8021017203f441c8cde81fb00849f6892f24b603f45c6812f19660e946629329137104be01080fd07562e3207ec577004204bc65980fd198a51cc1d68ce4825f00849f6892f23d215dc948929519ca0e9c66240fd80424fb449783a7073e60dc67240b9804202e466f89a30a7e161cac88cd9171a478457d8cd700f603f4cca8cda81fb161c8f09591096a1bc400283cb0b2902e6010802501722e3407e8ce5074e0eb46628cb3252a47a4c12892f19b64fb422d8cd881fb008405c8b8d01fa338c2bc802128e633141cf983881fb008401580250b26131467280b9171a4bfc66e94970aea32cca39839f198902e601080b919c60a7c11b8579064e24c479183b90b4a03f434787270fbe1d4c3d6832d025e56cc39380250a721ca43d5412f80422bec1d591b3196612ec66b40fd804202e46718579064e24cc957892f24b60ee40ca8afb0a4e0ec467280fd0e72199c09740fd804203f214fc0210f7226e211bc0210172338c2bc8327125e496c1dc819515f600841d88ce5046e1cfc07ec6cb27821ddc07e42378042199c3328ac317f9065649992af00422bec29382e3025f2ff419980fd875632ca065c475264600b2010c0b9025e03f4341812f032a03f45ce80cb27da24bc498925b1e46008424482e717361ee42bc89d113aa63fcbfe938910121dcc3ba82368043032c9f6893b11d224c4791892f025e03f45cd8463032a2e743dc857900421dfc2d28b9326a21b2c170839f31fe0ef41df97fd065a0b4c347897f16be12fc4c340fd832a03f468d80cb032a063467e829f12623c8c49788cf23d2008417f82f105ce3352178d91f126e3244787817306de5cd43de8a8a85cf0e7c010429fa7da55ec8cc97db19fa33cc6879759161503f6010877f01960094c1280fd1a0a167c14f93ed2af6466467d8cf10bc2343214fc0fd004224bc6a1839f19a503f6065857928e66094010829f27da55ec07e80bd073e46da14fc0cb3046153c2bc947315661ee4010892f1262496cc17981d120a4e2405e87730eea0e7c6658a2d14520634b148cc9198e08dc3ef84690ea60f8c1f2916d199904fe682836f199504be1d5802082330f0446f88e724b64a34a73923c8043032c0ca802b017204bc08c8021198628845128cbb19821ee428f919912623c8c0c68cb7027e122437882e1053e4d7450f868f0eaa0b9c1fd8cb507ca44e48a0913f0e6208dc310913a85cf1994b43429f827e032c05c8119004233040c68cb7197646644988653120a1bc4170875b196a14e4332923109663d241ae873a827f032c0ca80b9023200846608cbb198632e4c128b89027e0dbc1d28cb0827f32e43dc851f143e1d4cc128b8907722bdc8cc8933255e24bc92d938909ea4fdc932877109d22fe419682f3196900860c68195019602e408c8e6500421c5c09f830d1a3504fe05c80cb023239940ca80210e2e16ac49d88e912664abc497925b257e343c58583a319fa0cc408d83330a7219944018c0d00de19a468383c100de24c4482892f121a036c9f84021832a032c08c83b9027e343c67e8b9d0636147c8cc811f12da24bc49889332c9a47a448292af181a0084b9e9796827f02e417841198172032c0ca852f061e0b9c09f852501f225f414f87530232150468d8b0919a61f04a314541aa821504585973315f11506293989b061a335208cc0b901960c3c09f852501f216942c683b5005605ec08c819c8a4b032c0ca85251a362c24a31852729a21504a674525819606542788b0b257e266c94693ed09f7063457f44f18a4e65ecbed413f832a032c05c852f061e0b9c26a812f198628845128cc115ee15e4bed9529126232c448284f101f204fa278c17b0b1a032c01295fd053e0f8c65b91bb232a32e422984b30dc613c209fc0b91982032c1878af72fb624cc9578a2509aa28840ca8cc32a5232c4293852f05ce162409f97c700de2fe43348cb9304a0e945c442e789aa00ac1d182e7144228946608cb515ee1494abd807b2a5224cc65892af02f613ec07c813f0b130e94a7f44fb8b1a18a40ce42e785ce33c458483310977046c9e543a39986346c6798b0b0af20cc4a74430f861e0634b16430f877204bc0658195017200ac0129759103a0c3c18d82f11712609465c431b973a6094683430f8cca14bc2cf840909663d24371814913410bc6065954107720bc49488b9a85e35f94065412f8196065405c812f0b1a4f4c3b5962b12fa45b407c83e305e20c3c1738cb506362bda187ccf306362c2a178ccf106362c22173c77728fe6364369412f8196065405c812f0a4a147c38b8ceb1a1e32ec68683b90f72)))) (q (q (ReplayFast.packedGroup 6 0x6d629a92c0832300ac0ce40b180ee00942c0852b0322551c01580af036a18ec010859d031a02c445c845b080e0eca058c52b0b0206440c6828b29aa0a4caa980b1004a551c01580af036a18ec01081890b3a042423b818b080e0ecc10294ab06d60f6ca638b8714c9081629585810526551caa984cd0b3a1edc2b587d307f21e6c3c587970ed65a7440b820504cd0fe6295858129aa0a4c31d802103123bf490d86e707e6589c5308599065a0fe45ce8d0705b250f21fcc02103120b6433741b5836a0de20c8c0210056124c238858102f606741cf80250f12554c31d852b0b3a20c4057818d04f211dcbbc82a5056a02ec15b834f03220daca63918b0e9a3bf437387b0832315ac3e98191097614543c586e909520fe225dc4cd2da106462b585170a32017425484c127a6064432b8396892700941bc8111021202bc44a4471831a0ecc012863b0a561604010859d0056101c0d0c1a108b70674a92839a880f1dfc09884712d9e1c72058c407171a14ac2c095250161101e2958581080e336ca92845a880f124c57d81170976338c2628cd9253e335c20393a900f614a4063891101f223f4ca095f0898b00840c493b100ee339222dc021004a060c2498afb0c7612c466b81170a565d44b6680f9257621ec79192af00f63364010818919c61a5c2bf807719ca1ee4a3a87df19661d4c3bf8efd115e514c77340b1804a0de408480b119b6034c057869c816300941bc863b0a5612ec671845b19b202c423e86550f163bf225dc025096b00840c1445b8042116c0c44493804a1e2222dd3b113711056aeb808e87ff1f44a9643d3832e48b41e9867887f71fa43ea43ed8efe14d43d943d788fa124a102c1cb040a15321d1c22904223c1a1cec18f1fb50c6e10e8fca85e3039c434893527d90bb6846905d043a3bea120c7ab099e1eb2119c21b04623bb209bd34b0452084478040779232161c03b802510561dec1198ab5073a08cc2c39847105614d409b83ff0c5104de09b8233004a1acc415802100ee564409b82ed04821e7c2c3984730d614d43bd831b031e52e2176c3ad069d08ce17881370466174cc624233846620ac29a98cb2b221dec1d683a707ae0cb41d1853519c633741768b8d198a336c265857d235e1ef40b9940519b10f5e4158077004a13741cec39d0e810e8e29a882b319608ccac8807705a204dc3a983a329fe0f0446f88e11e460f5c5cd8b8b2ea62e521ebd3792cc6332a119c82b30d614d4ac880772ab21bfc15a8233075a0c2e05d834e847709744de40778b0e033c03b823b06160f5a1f0c2d919c50f5e03b80cf04760a9441585350b7604dc0108805058256440c682330f3e661410481890f3a447488d883722310d7e01089d2863730c431f4233846615ac012802110561dec29a84dd0f661b1c3968631316108ee41585350b7601dc0a58137004a00843bd861907ae1ecc18d82330e5a1f2c3e6835f04760fb40c68c3086371bfc18d984707c2168440d848687c30c6c41585350b76168431e43d7826e186418d9847105614d42dd80770296009401085a107ae1964335872d0dce0f8431e84c087c3125c36143d7826e1864415802500ee052c067835f11ba177c161872c87a30494090977b00590c6e03b814b026e0c6c30591e6863701dc09b882b0ef614d406787b3063620ac2228077019e0c2a0a5c0cf029501de09b8025004220ac29a807707c2572a1dec0332b8d0e8e57c8b0915822bec4428af685db2e341768afa85e304dc01283e08297161472c4137a882489c5a28025004220ac3bd8535019e16841d181370296095432c866106861cb41df8401074e13443c082f505e2007420a82c32ab20ef21dfc6870cf60a921ded5cb0549052ec5f814a86170b0c152414bb30a510209bc3a328820cb49138b4510561dec29a80cf04b6052c2e9957f332204dc3a0855b317e0c2cc23809707a21f841d887e5178e144c59991a91b3d0c2e1d19441244e096c04b8137105614d43bd814b2afe2d14067855b0f9e611c18583d1184e1f946ae4137a44e510412d882b029614d43bd957f05a20e8c1968b45019e1d042ad87cf308e25d41d898bf026e0eb418583bd30ea4bc21dec7e51ace2ee4bb5930486172c9441d87e4826f0e8c41585350ef6052cabf92272882096c01087410ab60ec4c23897505a219045a280cf026e06340c483bd075a05cc18583bf06de2834b4a8b10877f0f5c59e430b8fca039cbb5978310c504de41585352882489c12d87410ab60e8cc23897502961decabf82d1065a2d1406783ad061604dc1df92871112222c957886901ce4b441fd43bf819e20ac5a285350ef6052cabf9441244e096c1d180210e82156cc2389750b7615ac0c684c1075a0c2c09b86ff056a12a4202832d0c820efc5e892d10a5201ec47f43bf90561deca20922704b614d43a0855b0746052cabf984712ea033c36b87e4826f046c08b81370fca2eaa185c82b2882489c12d87410ab6611c1d1818f12ea0c2c08b8b26861720ac0109441244e096c3a0855b308e14d42dd83a30ad6063426086ff004a0ad4254851708220c7c175818f075a25d4168832d168a2c9c1df8173250e53bc44484eb0a5223141858d3682975104913825b07460084415877b0a6a3d143c286310ab64c7cc23814b33090fee36b8079077e31021dec6d7077a) (q (ReplayFast.packedGroup 6 0x163e5d184c68a4300ac12191011f0641ec29090b100ae082cad2889f1126075c89e84372b3e025a290c02b007a090c15280a700363a24745805f2d024bf40168441085e0484b7b877f0a35090e0158f8320f63a24745858f1e7a00f414390d5129622b48fb88a1228a090c2ca90b128da5a0c124914d086e449c2fd913d044e00ec8c442438056082412185208b2b00ac7448e8b2b5608341089127014a45322c7c06f00563e0c83d8f3d228a0a1c86a894b115a47dc706914d0dce140489e458186a24802290d5ab216113de0c78fb889df00ac8134481804a0e1a239c02b2049118e385834c884b049440b8166884700ac41a4163899a50b498681630a62120428d44138a62549431742338466108a0dbc1b70825108eab6842327d63bc2211c22915010dce01e80a306e50f86129893c83eb07d48bf917d0e0e44621dac47307b50ea62878637075107d6c41911b0e0a1c2c88e419d9f8e3f243828fc48163176c2f486bf0035021e03b83b50032021c585819d16120eac560802113a61092043c08700ee067468d834d07562e743f1839f19a9021e0ce877f0a6a0eac1da834d004a021c10482d5066a01e43568b9b31b62e4c05780b103ea13bc31441f5876a0eac043820900f20cd41a682d50d5a06745cd98db172602c43bf801903ea12c4006800483eb01e4104853508c62b0c04b98fb0b7251547a140b18b0e0064b1380b1012e2e3cc288b94810f0d340ce83ab010e2d7c16c80bb073e63fc59a4087873e0d341f087e30afe1a5c3dc819d0efe14d42c3802105fe118c2ce8a2d17f60b640fb83430176410459a85892cd2021c8f4925b303a5f7499e93890d9e1b34061816d0ee607d42f9922e87c306743bf83ab069a009417f8463076a294452a8b9b181607dc1a183e1034a34141cf8cd3084602ec0578cf109de19ac33194b0884701ec294928726ca350c44780bb09ee1dd43b988f9133a162421196cb2442190c91f4425b2460e7c57c408791be259c4c180870781067603b83ab0b0e0ed400c834d004200944188183073e033c0ce8ad51616153457c8ac116065cbc6a18afd11f214841f28424833b009406780770042060c1a682d9033a2e745ca8b8b0a461f045af8079066a132e97d986f0781033e41880cf0b2906761a682d9004200940c188310efe14d406781170b0206746669663065a0cd43d9858f180906761a681a505b200840128183106214d42c383b50032118c06784cb19965cbcb728cc700f60f947a1819d2215132e291857b0996045c4188535019e584c6a196631152194c4b3832d0f66009c32087532dbe1c522c0c117069a0b640108025030620c403b80cf1a1e3354c949663181a0cb42c04595868616062c0858fa94205a22c4d09b214216e47ee45058a0a50e22c0c34307d915f648c80188a9b0d345858b01034a2b022a2c535139115068bb91710e164452210c60b084114fe5998bc71a62368cbf48daa8a6f2b645b28c35185e5fa460845258eca1db41c344f581461162279d1430e1643f2274d101229a1c248a944dd8ec625f2267c343240d12762cf849c8747559477c870507463f62119d56d044e08ca25dcf671ed61c147b4448f8a4e4aca209cf2f2b1e3bc2203c77f2b0a14bcc09923687334214382908686f74a442a18acc81a7034c34e43638c1a210a1a6c02103110cf6188836286031ee434b839285031fcc180423b8e76180c0c441ff8eda1d940ff838683c3130c81e41b9853661620cec23b012d05a62c28535019e276401387610fdd0516302860722c104be382812e810346b40a2401b83920734152401982d209e400c817b16b6051c0858587019e06e4ac88793068a00948ed91a10a6e1674057818d07ba006c040416980320d1424784f28103101c1b597fb0a35006e00c98bf068a24a45ad8147037256443cd87930f4a0d342c391db234214dc98f80af020e042c01283dd03c2104c203959f072e151423f861c803306e429b84bb02d2133c0408083003600645fe806f19ae161c0dc91db03120b5c3238715117e25ba00cc01b037214dc25d8169099e02042c391db1102062400c8c330d2e06346144019804a006c26e81b90a6e12ec0b484cf00be020c04080b9033a041c2c391db110206243c4859d05ae063400c873306f6398c40b98a11b1a361c6cf86473205006e0dc80cf09ba02e40ce8107004a133c00d88950a6e12ec0b4805b00be020c030808100de062cc5f858723b622040c495910b3a063400c873307660a041b587d32bae159c98f86e90d960cf43b887910be60e64a6a84e905b213d42928b691e9e6074a9c4525865e32dc34b8cc089eb40747ba90c721d243cc3ed921289d3033c813901b076e59a21ccc2a507321a3c6008c0b181a0b64b0044dda342009426781b90a6e12ec0b480832b3e02e40ce805b00c2062c2c391db2b22167414d8293031a130426e8817067a258c3c8861d0dd113762b29616899f06e405c819d098b041c01282f2897706e405c819d004a14dc2ce850d0a320bee05782fa833b00940dc8587019e067493681250735101e00e841103c21302050c793281500660dc88ab020e0d143bf8adb024e101c012858723b61674057839f003202843cc4493847a5742238c58d0022044422d4407824e0d14085926c87f31f44b4c802c840b58ac85f881d3115) (ReplayFast.packedGroup 6 0x47bc10347e9815e1cf21a7c26f09f20eac1a7424184de09023f2c2912c760b3a39ec39b0e791f8615f82a48fab05ec1c547d384de337a3e7c0af0366035c05a869c8f9b09bc1a74445822e4b421d0c5a1088a207c91683a08f970f7c3694675805e0b6c38286748f7f444c8b7870b22e900ae015894489e700ac27940b1805602c20d0c02b034111c601584708f5700acbcc401b8056006a09bc02b026d1e76015977e810300ac04043bf80560efa102c02b0409116e015845a8f3300acb4b46f980561be23c4c02b0fc913b601584ec8f0b00ac43843cf80560f3a3c0c02b12450dfe015837e804f00ac01347758056546219fc02b067d1dce01587ee87ab00ac1ea476f8056286a141c02b05050a5601582948edb00acb2041ed805607b23b2c02b2e310c0e01583028ec700ac999475f805623723adc02b118d1d6601594808e9700ac97f473980564eaa39bc02b30a51cce01598de8e5b00acbd4472980565eea38ec02b297d1c6e01596368e2f00acb1046fb805653322a4c02b0a911bd60158e7e8de700aca5046f1805649221c5c02b07151bbe01590528ddb00ac71846e38056390a36fc02b1d0d1b6601590ae8daf00ac8a446d580563a32369c02b0ff91b3e01591408d9b00ac87d46c980564082363c02b22711b160158e808d7b00ac40046b380561fea357c02b0ffd1a860158f7e8d3300ac8a346878056440a33bc02b229d19d601591588cdf00ac814466980563e82333c02b1c5d19960158fd28cc700ac7794661805641b2152c02b054919760158e048cb700ac7cd46598056394a327c02b1f5919360158e668c8700ac734463f80563a1231ec02b1d0518de0158fba8c6300ac7db462b8056385a314c02b1d2118560158e188c1700ac8a1460580563cea2fcc02b21fd17c601591248bdf00ac88245e7805640aa2f0c02b2131174601590648b9b00ac87e45c9805642b22e0c02b20ed16ae0158fe08b2b00ac851458f80563ff2290c02b1dbd13de015901289df00ac78c44e980563e0225fc02b1ee10dae015836a892700ac869443180563fba20ac02b2191103e0158f6287a300ac879436980563ca21a0c02b1eed0ca6015914a85b700ac8a842ab8056456a14fc02b220d09165b9807915a1090e29c865723e508f6090802c846b00ac8114215881e2cba003c02b000d082e0158025046902de01580b683d70ad409441a78bf608446f441998056557c87f820b20f1015e1ee964a805f063401581eb1f06069c88082150516435404e85ab01b63cf40cc9153005e45348138ba322ae1c841378e891d16130c263958b0912126c20b913d0bf208f48588057129a228c43080c9033e578c14f86233222251c327423d8c721854249877f0db90856015819922a6069c88081eb1f0616ac15280a7076a41ec81380db1e7a2e8c8ab872104de3a24745818d098e105c2218437030e065c0c780c1229a44f4c778fb9044620fc97c87e9105907ae015819922a62e8c2d5915703cb1c840c69506834f00ac0d38f3d0332454c15690d503ca42c4149907b041e0ae40ea8f82834f00ac0f290b100560a4c83d803d0332454c15690d51d123a2c15c8f8303d6075410881a7229907ae015907b224e08340ea41e5805606641599152833300ac8a2802b0556440411e8f3d01b63e0c290802b0556440411e8f3d03d60914121804701b63e0c277826f03921b2c1458199042a1c0c274825517460c141e8818f031a48520ccc02b047a3cf4155910101b63e0c27781ab2f0a227c905824305164354af383510cee0914137819905b2625c0f2880509120ecc5d080a30356018c1828341031e06348e284be848b00ac11e8f3d05564404277824521625e1444f88ef048613dc015804717e648dc921914d227a5fdc8aa4245805608f479e82ab2202036c1638f82847b00ac12182ab0d9608f412b84e9069908f60158415216208f402d82ab22020ca486a867704860104365824505b6105c21b914d09d244f42fc8368882b0b1c11ec02b05560ca486a8243008244040cc8f83013a5ecc858823d2d02217c20b8437229a44f42fc95af128e4844ada43298516090a155c29304850666121829300560824121910103323cf4117914d051623720ccc243008e08243658199051610520ccc243051600ac194912702be0824121804732be440415586cb1d123a2c218914d042e42c402f81992ded10c60158329224e090c0238e891d16069a194c02b0486011c88082091d123a2c116822b0426453479e90b10c2a574cb40853b024e10c4194851a855700ac1218209052644042c782ab2299163e01582170a430b1c85842aba482090e015907b048616ac15585211e7a016c01582091d123a2c16d914d0422089c2c790b08a4300ac110820f0a410aae015824305560b0415242ab805641ec1558f3d0b56090c15890b12b7a227c4498594855700ac121805b0b560aac8a6825d05b50aae015907b0bf6090c90e889100560ac415590b105ca43522d5c02b2289148688082b12161090e0158f830486440429080db1e7916560158e0d03ae4534373913c8a430084290458f8492449a290c02b228a00ac121910120f6148410485950496017c8a685fb031a2ea489e81d7113624b4ad784170b1d1656015852104123e0c83d90b100ae569444f88930056075c89e847d086e))) (q (ReplayFast.packedGroup 6 0x52407b872b085e38ec179831f09a609d4b7b40f780ca017c97e80fd0292056c01e96810a3a072c0cb818f030e18fc31e818d05e60c7cb7b80f703020f1414084aa81ef017c0e587b506ba5bdc91680f703fe5b4a07bc613004248ba032c0fd04a2065c0c781870542072c0f6802b0c7e18f40518065016a063454186eb0c2648b40168517081603dcb6942a1832e063c0c3847f0e5638ec15086eb08660b2ebbc87f32da50a8623f872b0b72623a128c01905420f3c015847f294d03f614d81e30b1e199407e82950506148411a803308fe1cac14884310cc611cc2fd93771122226c91c892b125a250c2d582cb0cde1c24ad782510d6d198e14d80fd046a02d423f8283052a078c332936d0d92198c20b843f085a4be43fdc6150c561e5c3c88765004a026428d86f981de0bca331c72b126e4a7207ec6150c5600f433180fd0469198e3318097046a15f423f95768cc7198c36481e30cca11cc2fd829b0b1e1fec20b818d015e4be40eb889b125a56bc337867b0e321be43b287f332591be638c86150c56062c0cd8235076a63bc41387eb2d8220e4b1391d48cc70a8421b82348cc3141c23a98b48507078c14187a50cc2198c27782250ba1198e115821f0cc519861b4866104420f42377c8c10d2e237236fc1eb11291b6637c879305c21b7c37182110ccd17c6116821b0bc116562f883d1042e16520ccc1990dde1b6249bc47f12c220c4b6047fb8cca088c23943cf8ff60f3a2b7c7070e0a17e22adc55b0ade0642015c44b00560062494c327127d249e15284ed0fd615c2491c41d003124760c8962f147e0e6a48cd67100311eee042801880b301641a64755804220e204dc7bb0eaa026a48bc839000d244e96b91909223102400c490fb232006234dc53300310166c6180588bfb17f43ed89570d35240626b883a91ff44b410690b6867b14cc223426f84de0cf229fc26f0a7d14de1378536838f09bc0e348f984de578a0ddc26f037523de137892891df09bc62f432584de0c92182c26f0609239e1378d648eb309bc3ac48dd84de2a32469c26f185d233e13789fe837b09bc0de48c784de34c2462c26f19b123061378a86917f09bc6c848b584de336a459c26f1b2922be1378d98915709bc61548a784de2efa451c26f1a5522861378d92911b09bc696488584de366a440c26f1b2d21f61378da690f709bc6d1487184de367a437c26f17f9217e1378b6490bb09bc619485584de30d2427c26f15b1210e1378c18907f09bc671483b84de337241cc26f107d20de1378bc2906b09bc5e2482f84de2f02416c26f178d20ae1378b8c876709bc1d9482984de3392411c26f1b5120861378d5a8ffb09bc69740f789fa03da18dd56504520c6a394c72922f5164629c98e08abb16340d042e384de16442c9858d0b0e15742ad829b03360a44375834d00425a8cbff82e3107a20fc3fe882106d60b641378cdf198a466449783b1075a47a4c1f8b8c904309bc2c380210b2620f441f83ad074e0bda171c26f0b1a0a6c2c985910042161c1a6855d0ab615646848cdd1a1a33d4c3f82d930c233fc80580bd05c61bfc41f430b84de64c418547bd80fa0062369c44b00311b062ac856b0d5d1a961e186d2811b023400c44a1a86e00621e7c3cf0e5600aa00cc0190699123e05784ec823312848c8401982320ec400c4119971e006408c807719d9046600c86a505b2123c08c86a5192233c2247d82519d2610400cc01919e50b5634b802e82330e9c6634059992205cc1b787bd126e0b54c8f929323d2233c3608f0e8033006408c8059232633b202cc48f23220164663892f0032164c012834d091e04643788d4319d202bc5c781750322011406b869c8de3281c92e9190891f123c57e83b9171d123e57e8059091e1bc402c8820891f5f8400c4059873e016465a882319da1a9408c801926ea03e4198811b091d0166411805915f9208e00c811923250066137882b00322bf44158cf10f721a940c688292672208c65a482b84de0084402883f02320634263903c82330464414c35f0d4905061b78006823305041cf811890471a940438ce6903f0cd403c86ac8283046440f814115f9207e137801900b105063528119196a32541d28b8e823305041d58141035e2bf435281190f824ce465a41198d4a05040d98ced035e2c7c29383ab023234720a0c6a502822e3c40f97e1198e648c678481f82822e3c137801919da207c410d3271ac5207e137801919da1bc6adf8cc682832e3c66386a53246513c6a188df078205043788cec804f009401346f18d4a009457e8cb519e20cd40678bfe828309bc0a041e783ce4a1a352c26f19ad016667680590d4a466449791e924b60e9440f839f19691a96676951b02f633b4675962d0de21a945c74059873e2084010818900b2164c676882309f20f5406680bd1a6654446744823904233b4bf08bcd06f634ca410cced0b2601640108189233224bc41184f9019a2082411c39f196a466449793b3171d208605e92eb19d1207e95f92d517a1033627c909d0e2e03341ee481d8662046c44642f3816a0bca405c1b332ed200e981834c82330cc408c474b804a1d2a400cf210b723b623ffc11b23f11ff68048a711f311fee392872706511bbe0cc85e104461bba1c5c4fd07151fd62fd9259128e252490888932b6a000c9bb47ef8626) (q (ReplayFast.packedGroup 6 0x1cf418f8035811e00d20dbc1b705ce39741b68ef685033084ad590a084ef40dc81c8707200109d60bd836a84db50c48ae42519422006211ec575271908761b78c0a83ff2dcc1b78b6283e31f4c1c282a310550406080802e83db3b1c7c4841d1f2107960fa834c83333e44c8890e08303442420e910c82cb14bc46d847682c31f140c4415b96e62af4278885e822715f408940a981520ed209bc6853145004e226801880030084000828b29aa00bc08080130bf2178420a86230ce617141a0818d166a541a009c0210002535401781010e16181406d847309d216e40f2400184ca000401782a50202004c3858605058a036c274401389de17e42f08055002504062b786870e1619da07bc34d05ae03da07ec1370a4100d601280af008a00b407880e908ee03f40f192412efa48dc14a8035026e036c7b48f5d1ec23d9c7b6867306a6040209bced70e723b947748ee70ce6040638585fc806b3b647af8fff200a3fac3ba900907b200d43ed884125b103f607482a50dd603f476c8f5f1ff23fac3ba8fcf006601aa07ec0fd01b63b8476b87391da600ec303826c81fb3b047ad8221069a03de16c886e818b00ec035c09d00d502e63bd875480cb217c42788d32cee2172031c0871801004e000802f031a02d40098063018a0194000802f002602d40c68063018a02e407c80f72fa603f410e82170be213bc20a85950ce60564b4e89752d6a48142f784170682503c1b086cd0ca222b207ec6230bea566c452892d32da0624a5384f281ef192c2e840c5ad5e0a4c27286ed0cca031409b837f02b225d429c86d8818b19cc31185c5056a12fa05cc0b9052619940c78668817300040178065031e193c385818880cb192c2c74063842212e4acd402b8c460844a894013802618ac0c7865d099a000401780b5031a58f436287970daa0c0c0e3864d0d1618f433385b92c66131a009c013016a063430a8001005e1e8c3d287970f22179c015806332b2196c4be82e10d921d942908cf51676105c0c4869711e5018e00080130f461e943cb87910056009427b80af031a185401780450316066c1708521017258f403286c90b7a018c00c87bd00f62b82031c0770a42185432b972329ca4754355866100c619bc2d58295081e19c431382192d5e171421840b9aa8a1b9c11a406580261e4400087a30f4a00ac30a804505c20094057818d005e58f436480652d5e1b7c34584310cca14044489211046a573c26184c7013a4d3c20787f729c101963d1818d0b1e0a540e38235098e10b43fd402b804a185405c82fb02c2059422182348027063c05a818d015e1e8c3d287970f220094cac80130afa00ac26184c7269e398411e402b8f4a00943c887a3005618fc212836717ca00b2015c7a5004a1e8c2f58121238a18fc5d74013831e06343cb9959015e02d4000802f24821e94012879712fa1e443d18013005616741bc85b900ee0b84b1f854d170223b409c86308057105c0de85a30d56539436b85c10c625bf43634013a94e025c36b88ed0c620314363400181fa061c0c7819700021c94009802b00ca1824392818d106248ba032c7250536133432686eb02b6071a015c0fd00021c940098609032e063c0c3829b03c600ac23f89610dce040420b83c5050601940e380b5015e03dc0adc797060503de392896108fe182491781810fd6539401286ab0c5e06f2032c64d0ba21b3491792f90fe61db2015c29b0b9a03f40008725002618240cb818f030e063431e8631245e1fccb5299570dae071c26b86c6802738ec31f40018002004c14886588027000407e81970042004c032802b031a23c4249402b88fe2584220842f11e200240154065800203f412882a10522124a009c02101fa065c0c7818705360de42db85b900ca09443c285052ce2004c27a40658afa4bf404b840d00260cf4b8b848301ed004e28484cd0dd6111a000c0fd0002004c0ad8539012d004e000829b00ca09ac00980972c7615f4b8089610c7e000401e80130126018404b857d01fa065c4b0863d0055004e000806f0536078c032819901fa065c0c780130e5616e421b842f1c760f14015864d0dc61b143338325038e0a244bd402b807a00ac0c0c1810ef620e20c0c7f3004a0c1c3c0401381fa065c0c78187004218fc00984092e2e111c24187b501ef655c3f9922e8027063414d81e3004218fc20b800104d603f40cb818701ee15f497e8013081a0cf4b8b87b5124e48ba07bc29b03c6019431f826b01fa065c0c380af0b9a18f430585c10b920f4c49381f110721c24407869880571b74170400181fa0944000802b01ee07b42278f49081a06acad040f78e5638ec07b402b83fe03f2000c0fd04a20a6c0f1806504d6190c32685f90ba2178429c8197030e48b4128841701ee1e140158f490146120c49382770e06000207bc197031e061c23f872b0b724ff416586ea80cb03f40cb818f030e0a6c03286430c9a17e491680f704a207fc0c085172a2e113c24186eb0c261cacc1096d283ff14e4128418181fa09440cb8187245a072c0c0840d089a146c30986e8830303f4128829b2dee06041d581bd2ce216e4ad087848303063c1a2816681ef078c14d85d101fa063c32780370c9a190c28e805f07a24bf4113813502b605249bb96f7112e0bfc466833880cb072c07e8065007a017cb4092fd02b6) (ReplayFast.packedGroup 6 0x621bec52d00310dce206801886db102c00c436b8a72006212fc0250bd901fe01b807e814b097c0524367804a1ae21b0d2a92766153c481846a86b339f473c83b70c510d063888798813f027c45642ed84f20daa165c2cb1e99080e17682030452242a19ec5092df10c8e3358018819f00940674243897a00620d0c4b70031060e18e87cc80c7018c437408180c20724027861b281e486cab48081246e215c3b492b90f02101c0d092890ea2052442b82430ed21d2c0e48183042a4a5a0a4c3df02910686027861b2ad2503c3b494d52e6105261c486bc812f13cc01740818102013c042d3d1246d02060e4861b281e013cab4921b0a5a1da43c087b080c30184021936f01061314030804326de164c0408159029a009448e408180c2164c021936f010600941cd819102920c7cab88081010a5ab472784aa810b5f84030408180c25f841ae4061864601844ae81a12ae2020420d834d01760a94161860281030c8c0218061248e185c21185671c9e164c3b183fd085610ec2eb879d004a06440578081010a00b441881bd26e61a7c3bf82f681030c8c0218061248e185c21187c30f6e15842b383fd08761e7403782e10ee203dc41880e710c621a492d8935100e037468a40618ed24ae42c583230d7a1f1c2b080af004a11dc02e80610102025c4ad89a08103162c19186bd015e009423b805f008604241b9818f0d3a02043e197312ae2133c1d943398732084485c870521750c5e18b9724864b23fc8414323b2aa10ac21b8043060e55a41ae95710ed20c940128339095a0c8c42280af08e90ce62969299004a0c1c35387cd010a0c8c37c89a0864b0c1c29686a706490686ab8861b281e486c29681a10d4e0f84192c7690b310c8e2af85610ac60becc3841a1a81e1da40d042fb8b4616740de41a1a436010c30d9569281e0c3c0e486bd2cfa15841ef818f0efa14b40e4881703410606225801903023c6a173ccb70e462312171c47b2f550b2e8b8841d22bd0a8623e9246850745f413fcf53083a459210cc27f20aa422410c87a520dd09fe112820f217a1e9485242218896248a0cac19510b61ec20f0c4b10031074e13e801c833714a431284da822703c408987b125465322089c52f06b1026629d801880cf185c8f34035a00240e481a8ff10fea3f5200ec5e9077e00740e982a50cfa575c17984d30cfe00d404c82cb0b4616841d9401d8bd217742f282a50d521b8435385d500ce062c0cd811303c2134c00e85a3245d07860f08067031e066c2f485dd0bca0a94354818b016a02bc370867d0cfe0efc1fc84c330e10786152867f0cfa019c0c7859d0afa1cdc41341138bca026401a80672ac6063c2f485dd054a1aa40c580b50dc219f433f83bf0a92209ca5584d30226567435a406780ce0a940cb82e280cf026401a806706f20a0a033c1e10bd217742f282a50d521b8404c86a7006a19f433f83bf0baa019cace8221037a168c1d880c110723aa2110c18704fe53b405a82a5035e18bc1d981670b420e8406087a500123a8c73789590fea3a7a033c2a50cfe19f40f0818729da02d405785e90bba179435486e101321a9c01a83bf0baa0c140d7862f02ce007417983f906fa014403384c304fe00141d9803310320e8472287a500563a7a00ec01d09a656842cf922e83c302d405785e90bba179415286a90dc21a9c33f83bf032215a42b1817702ea0fe415081e1098620e4002877b0d6a400481c8ff11faa116411087f50f4640d2150c099006a0a0e03b83b283a700f4aeb839a8133026415282e303a5078605a83f903c1074e2ee85e90bca02642ea87d5006a462c45c4099874e0a9435385e50bd2177434786e105ce17742f482a50cfe19f42ea87d5006a5fec0604035873e06341df85e9015e02d43fb8099059e08040fb832105e60e6c18f873d00ae00d204cc5e9054a02d433e867f077e0264aeb95052b2a0e6c06082e32459026614182a501321a9c1d682ff0cfa19fc1df81d30542007426980c10b46167cad042a1816a0df40c381970d1e001413f82a105cf167441c8df28543061c0cb94ed01825de47228ea30dd62cb43038e9683a70a9405a80990cfa19fc1df83ab05420df40028ff1200240e47ea8fe304420b9444881d28543007426981772b42167c15042838d460a9204cc2a50d460a9423f83bf1c760bec14182cf05ce035426184c10a661dfc04c42e79c7617a433e867f018202d41cd82a0850717a415280b5015e38ec23f867f077e07dc173828285f717a415280b5015e0bec23f83ad05fe19f433f83bf09a6133417983ab07f21bac10095d7098615f4191834d2bae0b64181834328dd0c8e2b485571c8238ac73b8e6b0922181c59643039086213c455885f161e215217dc2a508fe1a9c2f483ad0cfe0efc347820900420bec71d80af016a0b5c16988e705060b9c410887d10460eac3e0857f106a05cc18184d309921f44ac088b2860717a415280210fee02d40578e3b041219f433f83bf104e0c0c4a78a772bae0c4439e43038bba1754336877f29c90bee10482a508fe19fc1df85e91c7602bc05a87f705060b9c17d87e52bae4bf4a828373085e14ec1cd832300ad0bee10485dd0baa253c336877f29ca3904c3c8ddc85cf17a433e867f04020df41cd84d305970304150c2e30ae10a0e3fb80b5059e567410083210afa))))) (q (q (q (ReplayFast.packedGroup 6 0x78c7ea90350bf61f5c35387f3095a40ec1b6875d0e860e1a111c021053640dc0c490350e0a088615b903880070dd446c88d523ee48442288003316d087e024844f0472176c10241e38526078a109d0351dc6088481741e3a9aa400407b903703c6095caec834c83c7078c16686b483c7535413b834c82bf0b04143815e83631c141a6415f9eca010480086b501ee0a2c1488fd5206e5e844488893247222dc0d88fe32b56057a0d8c235048e092c80b90352bb20c320afc2c3207104ee2c3869b0b790106020820903621d7c10481e3027601043d282128277057c09d82231fbd06c614580410362087c3d2822382be4c3c7e8421f8516084e09d934883630a2c09d93490516057c09d8fdf0f4a01020afc13b02be3f7410f8fca82bf084c1068fce82af1f6c826413b808204ec1049240827708b40208fcf02763fec1128ed928da400209dc041045a383c7088319036103ce01e805f03960bcc1cd808f02aa592c0af814d06265bda035c5d70ba61fba020c22d027608242c7900300d651447ee82111f9e3c0c020900902ae494480287db05163fac079867306a20c9c1384157827601aca2890031fba08447e78f0320120824145858f1fd61dd40f1822a81e70c4448d406b80d60b24a6a809594ca0d32035c157200604ec59883191f323f3c01b805f1c1e384410495d12bb6177c803806b04460bf400a80f3012a0a62111cfcf06a209e47f58451042f23d4af3406b9f323f3c01b8ff901da085c1a882bb058e3fac0358f5e842f082415d822282af04ec1048157166205543e683190275055e18c96e10ba648dc14695d10f9a26c40ab80128277085c11690031ff608c409d8ed8842f08bc4df9019042e3f7a117d003078e3fea09dc22d30be08bc09d422ba00a24fc3ed832682770824020805f01263fac16382c91ebe401c4a588ad0276535480390030c424014532822a845f0a2cc2f422d85ae0d32090c12105e508ae2fa86488447110c2a4800f0eea088c39c822b045e08b47f9800903623fb2116c35309ee18ac0d884728447003cae982232f5e11ca111c00f045a088c2408fed06a613da240d5d30592003c24083530c56092411a44819f9a00247fb81e304921c2439d81888887003c3ba8e151c26110c76d95d3202208b480782492019110e70a8e13045608bc80681b12021105e240847709b90d6e1ef86a482e31dfc46d8b7081f70f440b8400f882e03ec00796ec85a70eac5fc40fb801e2fec20b89b305a60d6c66780fb23210d6e20b89b3066a0b4c1ad807717161ab466a435b86f203e4c95402985a60cd4489400f86b612ac221800f06860dac191862d0efe105c09a83ab03ee02eca3881bd04ce664c0ee87bb07360eb42ae87550b2611c4014871c801f003c65844ab882e01ec4d9834d05b2110c1788cce8887003c2558cb0801f008420b81891366110c03b800f05b20b7c66a400f801e2e2c4d9844300ee062420b98d303660b646c0937f138e1ac40f08d72801f003c22189b2801f062420b800f136511be2ac856d08dd12b62138061003112ae04389b281971e1c2d080ca8923010cac183b513265fe43c88b2a889f010c1fe441795f2105c2be8cce882f2be4227841700de063407b82f11991105e037808d2af624ec43689b30042062416c80e682c714c420b8162889f2be44d98491031e113a248c5a515f226cc22183bb196111ee05783dd0e2d11c62c9846f837a0642235c703122d10c63208430877714f41dd445b883a004a227c57d08864694658444d86e6146a225c40526b62442221c44308961134bf08cd2889b110c226844b2a36333a226cb8b199e334c666820b292e3352221c44b199e110c2bc834d07720b642d68b8b06f624bc4988935156e33548f48f2312d60cb43bd91970a7a154446b818d0fbe3324223c6970699110e221844707aa112e57c8119199d11260c682388233008408c4447999e2e2c01081891556150c6fe4443999a333c2ba844195560d3221fc18d19e910f626583c109d6607a21dc911084d0ba6169881e82e30db421340738c82109a007c2d906620f0446f91e92fba030c96f82e911ca21a447192af11c22414bb3817102de153c2a1816d0d62325421e93113256148c039800f031a10ea007c46f08d617fc1ec800e887b161c07c8191031a10eca4e846f08d6039c2ff869107b200e403c8847109a22b446c889904e246241ba8b29050e0a4c272443b80ee35c221bc911094d04660c482d9023110d61b58911003110ce84e885288630f8c369442fb3024ac48c8442d803258f420d442b9222128a10cc57f27b5074610c81d082c704340b1412f8d9604ba214c50f2f210f4e0c383d28667158c19941ff83fe217a18dc06f0635015e0bb805687f7163422d413f827e22d21a5c34b053d08f628f823c871b1d241fd402980520e32150c049054110863a48420828b17ec0a24417802e11c2049c41701250ff620b83fc8033113c00c4427888e006220dc44900310fd61fa8018882b12cc00c440f886a0062206c43700310fbe1f78018881710bc00c440988560062203c42900310fde21380188117022c00c43f387e600621f8c3f100310f861fb801887a3195c00c43cf8cbe00621e2c43f00310ede2168018876b10f400c43a1888600621ccc43300310dfe21d80188107020c00c40898112) (q (ReplayFast.packedGroup 6 0x28608982af0142044c0c7820900aa103c1fb840d073200c40db8e2d0e6e060a083ce731c5608a46ee40a1804206340c78055081e103401880a120865dcc77540a1821a130c2cf81e9009a0b8c0838055081e103405082dd028e0422089c18f00aa103c018840d01f90426026805507ee0e6428d931f0aae159435e80af031a20e426194eb0dfe176c1fc40fdaaca0c6c76a40d3843a21ba064c15b16dd02762b6817707f101560108055031a212202ac0550c26020202ac0550c2e0206024844880ab0154034c18d00920ff202ac18d004a01dc2959203009a08e42eb80550042093c9b68189021213342be859d07ae02bc0c782f301a610440348081001e02ecb2182b9010b018c1d9408184ea15ac15b83f880d3053c0894055804211f402483fd0a5608e430b9203031e554c0c584cd0dce161c0c4809d006211f402483fd0a5608e430b9203031e062c373859d00aa06242eb82a504f21a24a5580a914c9015600d84b4809f1c143374031804200c404080551072021414994d5009e205411d404f8062020402a88390ef616840428189015e0a4ca6a818d281e186c027823906fa2a7c1069237061e0724ac583f70426146c0de855d00d2099c3cd969b03160276c778a6480ab00c40428189052653540c681f50a82541c042818929aa063402a809d02ca562c8bb409d8e1645c47c8958b0123036c7a8405580620a4c14594d5031a083488d90cf1efa027488a95cf2b16130c4588f21091221847b780530192067c0de4031810a0624149828b29aa186c027818d0472503c54f820d010248dc104830f0392167403b82152b160fdc0f080fd16fa07d40be818f030e121c165967d2392024437296bb03f6477c30f934506a2070c166817105b2427c78f90cd1ef63ecc87785c5298a027401880ed0b9e01549ee42d99efa4284c7e90ce82e3059438590c121c263f47c841659f26036c7a940fd8c36013c0c68239061e48dc040820d153e503c0c48085042a07841fb958b0b3a0a4ca6a837d039216e42ae817114ca16e403b859d031202bc149828b29aa08240e483db03f2099c3cd87932d3605940c5990523aa187c07e8feb1ebe4014c7e8fdc81fb03f406d8f670e163da210ac0770b3a0a4c14594d506fa08240e4823b26fe16ec365818f030e59f48e480910a221d4c3cd83a91342187c31c90f50fee08543db82cd05ce0b64462883f10521a5c10c899510110b9e17396690b12432c7bc86910b89085610a8486810b013c0c68084841b186c027923703920634a078239021a023410642e58f5a482441c42cba39218d41c3415782ae0e5215cc64700fa3c9430283531e210a263d884070a3503be0778293004203bc14482871e190a260c482e51e620ae47998f2d0e0a3cbc1448f3506d21f6c77880ef05a237846f286e71e5614044488897061a484423c846708ca252c1ba80e106ae0d54434892485730adc077428985120b2c786428985ca3cc417e8ef10512185c15c88ad23ee24e476684df05423cb215cc2e51e6256ec76182b501dd0a261898f2b05ca0bf479880ef1e5a0a2439a8f3685133cbc77880ef03121c1479982b305723bfc11982891d850bf614980ee85cb0a6c0774081831a0202165c28701dd07be012877281df3c5c0f782fd1e663cb40778f310e0e0b2c0c440ef9e5a3cdc1728025064e07bc79687271e6e379c6f187a30f2211fc0228849076e146c077818f015e22541e343279e5a11fc1938ecd1e2e07bc796872703123cdc16b8849081e3cac21094d51de1108609b87971e690c9e1938f2c83df3cb40f794d51e2e3cbc2318f30864f0b9479b41ef9e5e3c5c77881b7064e3cc438581891e6e1c84799862103dd0f1e76e818f037a048490643279e2e379c6f1832703121c247998f3701523b7406085b9101e1fac41c43278e563cda18cc7d5001d0c4e3cb8f36861b0da444d885105363cc43ed88ba85fb3b74796871f03121b9c7958f1705b202a46f38de30182063c0128ecd2bfe10844808f3485cb16e476e42cb8e623cda164c18d0d7d0ac62e6860b0e121a6214cc38506de2c22125c2cb0da5054e89a91330e0a44da0a7c31705f104960a9814f07ba216c0924071804637ac03840898112092a146c45508d22604482840512d25eb400c4277874e003a138c8af2652228a125c083005908d613c800e846315642b586bc845f0b0c1524125824a1132112c3a5001d048609281208447117429242139092130c1b589110d3d0836a1781212821078e01096a882bf0db400c40f3a07a00d60f18e1d1c3e00d4104821302be405c10680f328190836117815f8446224490880350082057c0f18fd51fe208347f182b320720ac44a58f648447078c7ea82230a0240ba109c03503c63f541118ee304260894117c7a5202d088643580e2806b00d4800822103c63f54111902f02be075c4488ff105ca0abc7f1403583c6057c01082d1054a0d7c0c6937f045e20e4bc0803503a6641a117c1e31faa088c8178607007608d43eb921e8457120c1524223831a088c0af81e31faa55c4771803304560a9481b8601090a2244908815f1fe2573c04e82b51ec908ae14d8223200203dc02493d08447057c0f18fd5206a17ec111804120020a9407b86eb0c26120c02482392a3e487481e9039112e1c64ac38bf500c2552481e837d09aa) (ReplayFast.packedGroup 6 0x9495c80fd19020544bde4085831a00dc027808100aa655c266803103a603cc0de82fb1326043415287f3010904360c68279058210dc33c8811071904060c7818705f6655c3a498e880db00dc027806d0062074c15d822b054a0184042c0210d7d01b6018803700920aec03a804f045608e41be81d300da02bc02a9957010a18cc0af4085899a072c1c3808509fa1d1c1008549316502160e5847705e6081c09583210e7901b616380370062012402782bb045608e421b8075099a072c0e981f703f607e41c380af153e0e6c23b848f32ae1d2427e85490ae101560c780f2809f184c306823a806f0154207803704860624086806d0b72054c53282af0176054c01b806d0b7204e4057810d02020154121818903c20684207815b009e0de40f5804d004a2252027c2d1009e053c0a5808482b702ec1688153006e01b42dc85b1027204340808055048606240f081a1081e103401883a7074a22e40f48e4f056a0e7c25d8bf902b6411481f8ee71fb2411c7f385f70779056e0c48f4f16d2069456f88ab05be313a0a9c10d0062051e15b822e8273043402a840f081a00c409c8147056e253a0a3c2b30fc104e602a80370486062403685b9021a103c20680310746043401882af05760a92036c10d00aa00dc121840f081a00c40368139055e080a09cc18903ea0a9415f894e80db01b40868055006e090c0c481e10342167420783990062161c2df813903a607d415286790092063c0c38279028e01dc56491d4829f01dc0a7413980aa00dc1218189021a103c15b867501760e642c385bf034201240c78139001e051c069414f801e07fc0b98303305a0dbc6274147a5721e7209cc101021a02ec02a80370486062420782b702720e7c3e6413987da054c089cbf915aa0cc4437406d80aa00dc269850d021a090c0c4840f07ee10340188113003607d415282f3058a0afc0364113899a015420682af009202bc15085db056a08da086c055006e068409885870c260784121859d073200c43758291053602bc0899553003a0434752818b240504c626686ea824b4d14b0a41138dd6063c0c383d324061fb4bbc410d899a249cbbc410786de0b52027c473009e00ba080c57d006d03f609097c881bb344c41f8b0919f60bc409c891281ab02bc355406b8cf66212032c69f01a900de03282c1006203740328055081e103401b82bb04c900de23e80fd01ba01ac02a803700ca09e423e804905c6491c30b800f081e0fdc20a8189020e12a4080823101a5041e161806481bb0a1c03240c9824a06f2035c065050e01941608055081e00c41cc840d006e019413e827b04f20fcc1fa83ef00d60a440f281cd0042130c06e809d0b1a099426683f7019207a40c88107037a1e2c34f410780620154206840f01ba16341cc803700ca09f413d827907e60fbc03581cd0042130c1fb8265095215ac06481e905220794209879b02cd037615d806481ab04840de406b839a0ab415f83db04ca008400784c30dfa1bfc1c3806b07be034c48b406b8b3e133441384dc80cb0194018847d0042130c37e86f7092e167c02a839901aa13341f9858d056e0a94035802507be1494413929881ab00c403282b700e902863fb877f03f901d637582a480cb11f401b83e300ea0b4405d802100ca02f405080d501c621944348905126a03746238b6f18a65c442bd93ba81ab11f401084c300ca0354050805507ee46e42068399099a00942ae8477037a480c090849d0f1e059a032c02500aa0fdc23e80750042130c254856d0ad6156419e98852372167c05d840f081a0e64083806505420fd406481e90322043420989a0821b06f4374869e81934a64b15847700da04c43e6819480cb041c02a83f7006211f403a8021098612a42b6856b08a6156419e859f031200dc05d82d1081e10341cc83e30be6184c30b83e107e608c4086811310720e9c1d883ad1026003c5fc87b10a360cb408a862f037a064407c806501920dbc42c41138cea478c3ed8789211e3e4c86183bd2305043662c8c49071e0372083c2af00eb01d4c7282cf00620a94375861303a60154207840d015e041cb5c81fb082d041e01882a50dd6184c0e98055081e0e640838769021300841644107ac5606ec2cc4075804a00c423e805507320a9430986eb00922a7c03a80d501fb00842614075814613341cd855d08ee06ac90180d90b3e10543b4922e80d7184c2e1403780aa103c2068031006e253c15b8055081a00dc2078031129e0ad403a8055081e10340188037129e080c39a8dd704660fdc07e81bd00d60cf43c9815c80eb0154207840d006200dc07e803100aa103c2068037129e080c39a80a1056e01d2050c0d708fa130a03ac055081e10340188037129e080c39a8dd704660fdc1cc81a90f26063428d833d098500de157803680d706342614037804200c402a840d081e38b40db81cb07ee0e640c482d7020e00dc83581090f26048428d4037806201541cc83f7041210342078e2d036e062416b8107063a11f405080751e3a3b2c3228109006e121409a889710ea0414c4984d500d63c5203ac03100aa103420781b703120b5c11491190f3600c402a8399081a0fdc20780a103120b5c08382291f6201e403a82091c5a06dc18e847d222e480c19d889710ea624c876806bb09e01ac92341099c5a06dc18e82090f99))) (q (ReplayFast.packedGroup 6 0x634100834c878f165c1a643bd8fc60d321dac54706990ece9fa834c83ff0d340c681fe87534ec41a643a7acb20d321d2ca0d069907ee1a6818d03f50e8e6fe834c873f271c1a641f983f20d321ccc48d06990e5e20f834c871f0634cac438d831a655a0d2c1a506990e2e5c2834c83ef06340fb834c870f636c1a641d583aa0d321bfd88306990da60c6985c83870d340c681c286cb0634b5641bb83760d32042c18d010907ce1a6818d03e5078e0c681e286c70634b694195832a0d321aec18d29f10d46abc834c869f4e1c1a64349ac060d3219fc34d031a568a19cd44906990c9ea7d834c864b4bbc1a64321a5060d320f4c18d03d10c76384834c86371b441a643138d2a0d32187c69106990c36349834c8607063423042fd831a2f6217bc18d16850bd60c68db285db06346db42e7831a2312172c18d16210b8e0c68d3c82f705ec1a642dd8e1a0d3216dc70f06990b66323834c85af06346dd42d5831a3002166c18d16910b2e0c68aca8593063467b42bf8e260d3215cc71506990ace0c68bd6855b063467d42a1826a03cc1509397037a06344e642a1831a0a8469f83ab17ad0a860c680f3026a067c0de939719f50a260c68c95196d09f6379876107a21dca13dc5091bee3a6c22d8eae82ff134c1794123835e048c0bf843284d34ca41124239831a01241fe82390c2e4aaa131c26904c6017cbfc4161902a058213cd11f053e1f6c88d40ef866a01e407742758b3a16840b0426fac4a023c704881684cf0c8c132c3730025093e3818bd284871c0c39742338e060b92118c703109108be381824e80e31c0c261400f80e2003a115c2ed001d089e1c5800e843f1c0c1b140b18e0602c207ac35101e9071e38181c6837306e4007421d8e0610a210dc351079104fe1a8813e842b1c0ca4a42139172003a106c351067d081e1a8876e84070d444a842018e06572a0ffc7032ef105e61a8817883f71c0c91741f98e061d620fbc703320d07d6c2b800e83ab1c0c90741d18e5a003a0e5c5d9001d070e38196c083771c0cb6141b786a25b620d5c7e7001d06861a89040832b1c0c8ea418ba6ea003a0c4d2a7001d060e1cb800e82fb1f24007417b8e061c020bbc17b001d05c61a882f482cb0d4417b41618e0620e20aec39f001d054e1a883b282a31684b0c414fa3020b6a00fcf931f221c147ca4017803e005cbfc41398a3604ae1e786e8821b26a43e9882906f620aa080d10b1e42107488c40fb86a263fc41540cb86d603ea030c8172ff1013e02782b50041015e01b80f280430404027814f00ae00840a9829b02b9015e01b804f021a04040378021031202ec16883a7001e015c14d818d01ce018443183ad23d22fe494a957103fe1cca02bc037029e043402b80b7837a03ca02bc037020204ac01081890062015c32380b702a60c9205bc159031a087a02bc10106fe10240418139004a02bc1d380490aba02dc01680cb248e548402b413982020ed401b804f025600840c4803102b20c9414d8338821b00c401b804f01760124095814f0202008409c82a9076205440ae810d1072422485e8f8f03aa437a0aec189006e270c41c815b831a01820a8c101009e02ec0188037004204ac0a7804902720ec41a78189064a0ce4086883913d904e62d1860d076a560c1a49643099a048c21c4101829e04ac024804f004202ec01b815102b604e40ae83a50762003c07985a3006e06a4080860d0b2202bc0c68081031e08dc20399590f1a146a080c60d039e178c38d834906d61e4441c8797080e4c7c080415d806e03cc0de8025031a58f409097c90f3e58aa0adc29b009d0546027829b006e00840c4804902b62a7c0ae814f138603cc0c6818f248e0df400c851702c20ec40de815102cd058695c883882b70574095803702b601242ea85d70bb6185c1f880f3015e08dc1b580190a2e14542878373063e0a2433c831106ca0bda0aec03701e6063c04080690c2e25f20adc049006e056a0a7c049006e053c0adc4a7094a10dcbe285030822117c1fe82390bb6185c44e414f806e26140a74153831a55c20a7c04f01760b440a7815b1156054c42f414f829e056e0188037009e02ec024812b0b3a00840c4853503a200140ad815d0afa023c0b0817111fe3a7c0b24171844e084472290a502cb1e4c40b4161a10638d482a821b102e1e4c837415d876a560c3c88b2b0125056e4c99089217a45e42c19583042220cc1ae916a829f013c05d857d05a200dc0a7815b02a62af20adc04f017600840c482d1006e054c0ad88df170a01dc5ba415baebe0f041988bf9272e0e7c0ff4153a6f2031cb8e414f96d615f456f8077272e31446279923192a003c1cf8bf882971f0421e4139850e013a095c2af009d04362708060820355a435e40d1859e09ec13c8475076502b639f8160810b0084b51406d8a5614c40de404f80da00dc027803103a602142d183b1074a02bc08684cd07aa16340c6804901020df405698e5059e1a7421b86ab0522040433c823b0fe21a22056c1ab01a202b2042c085021b00dc0278049031a491a042c037009e00c40e9858d010a0634040957100c20df411d8021190102b6012855c810b1634266806d006e013c01881d3031a02041be805532ae02140798187021a08ec00d82a5080e048407e82c1094e591c056831f103209ba086c58d006e) (q (ReplayFast.packedGroup 6 0xb4400e406785ce00540fb867f0cfa1a04320859d0afa161c14c80f500ce03e4040813f072601dc41440818b3a0b9c38d803703c20a0403d88fb1075019e00a857d0532000c1968379255603ec41d91a90f520804069834302a500560fb86810c1202140e1802506320c4417c801510ae078c0e9405d83ee19fc33e80031d7a3afc060904c803f06140c981fa80175f547d740098c260cfc02740038f3e1e6c3d080090006019c13d40038122000c308833f0212013c14b40038f361e7c02e80910012002c53687a111920d9414380a7049615f403b8379003e000c1fe401f804a1b6c0bd80a101761f32001c19d01023efc001917d05062a148c186210bf6106422840039272224444c921110ee000c8bf90e112960ad400f400383623ae48b38f5521ca257c126857b088e11940018b09173622a468d4081a11a42440d8908e801700943cf879b0f421dacaff8049001611241fd8373006e0062005c76b030e00dc040815f04863ab426c400981220174012878f0f361e84004800b2bfe1634021833301520642005c79b00ba02440048a6d057a0964012878f0f3e1e6c3d080a90ab600f40058741066606442aa88170a36024c1b6840b122205ec12140a984b21e3c3d095e502b20fd2004cf03004a155c26684d10ad238f470397ff1d6a24e40c882871122541428e8009242237fcc568e48812301743cf879b0f4207a4054809109a61334b04827a815302a4af28e2481533ac474e850f08b637e2053c3030495024602e80bb0f421e6c3c7879f059e00fc40b8155011d017602e879b0f3e184419f80ad006e024430881090cfe19f48f38827052d02461308e7a80bb1e7c3cd805d006e10a202ec79f0f3610a43d0879b0f3e1e3c05482a503ca0efc04880a700ba04040bd807700e1040605a80250f1e1e843cd879f02020a9405381e50b3e126c0fe8817029a5fe40f080650397412480584632085040673c8eaf08c63ad202ec0250ba61b6c8f395ff031e11dc5be805d03fa01c2048c1e5058a092c13d81e52d7e061c0cb809100260acc488807704390246080828303da118c04840a980621e6c3cf8f0306b6092c1f487a103ca57f4c0d83df004a113c08084631d6202a40e5444f8f3e1e84009851706e60c7a1f4cb7d06050f7e3cd879f1e060d6c01287a122ee00dcafe82833036004c023851706e61fa21adcf030f361e7c167c1e904960b3c181c23105650b3e0c78b7c857b1844084423f83fe0214bff41cb8c3200c436141b583be00c4af8828b015e2df42ce81b50a8a1b0c14b986b047e0c0c0548499059d06d60ef80312be22df4c3585b513922df4a6a81df30d616d4145818706f2161c0e48077036a1ebc19185110dd208bc346815303950636c3594d516fa011c2c3857d0b3a07242da818d0d661abc30c8f030ace0f7c15e808f1106205c31a81e4857b53543598619039205a20c6cb7d0b6a00c4af8857d031a590c0ef825304ae27220c6cb7d0b6a535402381c903c20e840f280a9031a142c26982f30f7655ba0c6d4d503ca00c4af88b7d030e011c2c3857d0b3a03040c68817011e077c12989c88503554c1f494aa81571a9c2c9835a806741ac1528f7d223618047908033057630848c4889124720a04161911c814741ac0f0869b014602acc6580d9057a0b1402d90a1223a3c8461095bd113e224c7069119081e075c88540a3817a0a9434780a305720886110896e81471a6c0f0844d006e028c73c8e7b0c82004c28a98cb08b11136051805b31960362221c35f1ff243ac2dc90f0887315f42ce83f5902e4bf21d1c35f3246033a1a6c34d04fb09f41e783d10f950d360f780128377184c0dd833f09410bf61af833500f210f20f7d36306da1d9c3b081ee855b1a6c0f082ac85eb159424a83f485af0ec43aa42b380e200dc4888250855b244420e41ad922201c2022c1750b2602bc0c8804501c602f40d640cf855a033c15982d704161a0c1bd84ae85af04641dc84fa85670b2403b82f505660b5cc6982fc85670bd4067835f05661f0499c857d09f50ace1a6822505650bd62be84fb00ee033c1af83310d6232541e082d711be4e5c9bc81e105e9033e06783a309f610ce2be82c885cb0b8c2be82e487470e8c4da442d80e203ca1d1c0cf09f605741d683b90d064c9c25742a182e60e8a067c2a1019e08c41b580711222167c09a89b50efe10b40cf81bd004a04d439b87f70a3510b61d58682819f0a844da815d055a033c01b9585087e0d34c9482d4869b634c341416182c20d3213ac2750699007e00f834c849f093c1a6424393860d320c6c2430699041e083834c81bb063406e44298a820d32119c233069910860c696aa851b0a341a6441fa93a0d32118c18d04620d32117c34d031a08ba158c2b1069901c61a6818d00e110760c684ac812f025c1a64417831a10b220ac18d0dde0d3204dc09b0699018e0c6806288270634247400180020d32204c46b0699101e378834c87fb19d41a643f98f7e0d320cec19d0699087e10f834c81630d340c680b0838f071c1a6430186020d3218ac315069904be097834c843b08741a64205831a08121fbc18d09d90fd60c6952a84c309841a643f18b5e0d3210ac34d031a08521c9c39306990fbe587834c87db283c1a643e1831a267a1edc18d12b90f5e0c6848687930634477834c8403) (ReplayFast.packedGroup 6 0x24402b81f10137164c0c581770e3a03c40d540918b2605d40c880b52326015c4a080d70859015e02b958480b30164173406b8132105a02cc0cf00d60164112868280d701ac02c82c904ee12bc1bd80a080d715f427d806b00ee0b9c1af8059014901ae04d806a80b301640358091013706cc341409180d6024405681bd01360b9c1af83ab07620b8c16f82ec81370b9c1b7809a815b0164173836f00d60b2c0d982f7013715e4220409180b201ac0d7868280b30b9c1b7817300b204d42be835f05420e8cb4a82ed075a0b9202cc09105ce016417b807707460b32048c2e706be25da035c06b05921f5c035809b0eaa02b40488276813701ac17380f3006e40cc1af823120160a4c04d88ea815b01ac17387d707621d541ca80a986de089204dc30d28b23f6a035c07705ce026c035836f095e02a41bc80b506be250415a858e81530b9c1d1868280d701ac173835f00ee12bc3dc9339014305744da409b81520b9c295863b006e01ac1af80252be2554c05780770142026c052c15d014902a6173852b0c7600dc035835f004a57c4aa980af12ee0284341406b80d613ea050c6550f16019a035c06b0865024617380590d0501ae27d82e701e600dc85f843f0a3e1694118835f0fae000403580f90216259411e87530eae08cca2c864106462fcc33287db07e101ae012812124d901363d880b90f5900d603588bd021100563eb8001865a0054026803507c200043aa835f012209dc1b796670691024619682c90122200a000c0150f4a161c2be804d0f4e00d43c98275004a02d405081b306f2250406a85bd0e6e12741d5851b045e1f34185840b044a0b1c104836f00010286026835f00ee15f419680a109f62c2c56083c1010e237c9d98af6814301341af8077002a1e942be803507c2000c196809b01421f3405d8b352cca1f6405280a919865d9c1e0854f11c2241420f40a986be4ce40d286ad197201bc03d8918814b0a2425740a180ee0d0c043806305d212ba04dc35f0d062e743dc9339010e2e22048c36f04ed00d600a87a70006551401b858d253200540c78034809b0054001804d0eaa0cb417387d30afe028441d809b0a3e46644988933255e02a441580ad070a0294048945c815b0d144d4947b04ed02a6173857f0fa60cb41dc8385014a02440a1811b075e26a2048c2e700f60242052c2e7065a42ac537807913520d0c43740a185ce58ac4be838501f229bc60a89a9075e20aa048c905088e0864425846c809b005413a80030099023e01e8060809b01dc414804d105626ec01287b905ce15fc223877706721f3c45a404d80ee20a43dc82e70afe111c196804d13522fb495f89951e465ff43ef8745289e57a40b781db05dd01363c987a70686013441d857d070a148c1a1886f022e01dc414832d00f2050c43c80819a860572026c86f0afa0e14266916d12fa01341708079006e001200ac003002a0204050808f03c6053c8c2908f20921ca401b806722ca140444c88770122063c7e34091a2ca135c0ec82d904fe0964602408f81020054001808f230a09e4394835f006e019c0e591651076063c1c8408f8006005404080a101520244052806f065a0d7c116808f1d3a458c8b48e9b0d9e4204147915f112e226c173824908f224b4819846d216a0dc40d38159120e38fc14c408f8006005405080a9012202941af808f2112019c1ce909312023e92047c003002a020405080a901220294116835f052202d403781450076075c4488899113648e49088877125a034c1f584d5011e063c28e82a7015a6444c4e80df10da25c40d382dc811f0fac26a80db02aa4d4c0478247208637a47f440d3816a034c06d81552ff24d4c033903c81b70d8c41e883a81a7075c448803b052202d40ac8197031e1474bfc96a500a2016c056802b033102b686289011f4d02961969119223e442c835803b0a02402c4488897113221d443b8291031e14748678fb514f642840ec810502060844c8880eb1e11024600a80a90142000c0489119223e442c790943f20d608a409b900b031e3ed2048c0a900060d7c125809100ce02948b140a98c2600dc19f80ac81230d7c0e180030496019c0488f43014b0b9c41d936307ca0942048c24b063a08b406d8091014a5afc7b98f9703da3e240c781371eb102962a5849f00ee093a048c091230e459c848904b026e063c7e440a1800600540408293006207cc13c936301ee094c1418250812350fc18e99088103000c00a868f029e020423182790e5200dc04882410afa64c40ab88f9014d0246347814f08c602ec13c408186d61a3c39482310b6a055a033d5451dfa08c41be401580060054347844700ce09e41af82e680cf1a2c12d8003002a1a3c37d844702ae065c0c78729071e1ea4271843f134a02943c48067055618dc1b486ce80cf111c18687db212645a416a807d28b10056001801500ce02041438278810341248c28197031e0d7c7e3838f22ca139c4804067802a019c168875f04aa0a92033c0151d6a00bc00186fb004a09e412d80670afa1f3403187a930d6220c3c4807d00f20f441e783b705320c5c18c4067802a000c03382310e51019e00a800320923ad437d80250f2a1ea405780b50e520edc02ec0650a35005600381f70d02190402e87d9002a0dbc17380670fa64fb449a896b0572020412a80f68103)))) (q (q (ReplayFast.packedGroup 6 0x1ce41f801580b2003c40287d7088e15fc3dc80150eaa0dac191804d0f6600f63a98771295a1f7a00bc00f026a015c0de82fb100a20fc00b81a9044a1f0401e891106d6010c4cd928d23221f4a021c80710121dc43658382807b06f40ba82fb00e202ec0ad859306d60c8c213850903de087411d87eb07a5008e01184d301e21a7c4b187510efa1ba41c483c303be187200bc00f026a0c1402b400f8102003c02b8043007a16e41178017026a02d4bfc841100b601cc01a401780b200f409a80570102010c2dc8037045e590c00b8535001e161c2ce8187031e02d4afe97f90822016c04290571d6a21c40308963002a02ec3bc81b50802098a042c0590a6a00f409a80570102010c2dc8037031e57f4b218209001e111c18988710a260f940c686cf29b6420201ec059010204d402b80432c860824042859d001e14d42c385bb0142032c05681b3017600f404b806104c61e2c3bf803107f202e44d48efd105620ec3ee83e506c1032e02c800f1d3e3a8418a84470a2502863c88797007a018431e85c7107d021604081350086590c00b800f010a028412e840104ae074a050c0a100b202b405c87b90d1e010c29a800f0b0e167406587b10ee24d940bb82151322240c947883a819701643dc857f001e1a3c29a85870b3a1d4c3ef89831a8605dc11f40ad801e01ce00a883e808714d4040800f00ae161c0d9859d100a010c039832301161eec06d80cb015a109c21d8515017602c41cd81fb0c22033cab940db810201cc3dd808b0646010c00780570b0e06cc2ce85b903c2036c45e80cf802a033a06dc10909fe17a41cd81fa80e7003c02181c30d1e14d404080570b0e167440280730b720784206824f01b6037c45a80590f7215fc040806f00ae06cc18d838726a2459c11681c710f2260c42f85230fbe045c96240df810201bc0078057036620b442e8881045a0c6cc8040738172016400788050086032c03983cf067e07dc33f84a10c820c0445a40cb838606ec127804e80e714d402180ad00e60202056c5090262109a021c0b900b2015c05685b90a6a02042ce8135088e3a8402183230f221e5c24882e11dfa00fc7e0883a8087016402b80ad0b72111c75085350102010c365823b009e02ec039c4270a2a10e2021c0590086028408b8057015a16e42238ea10a6a020403785870b3a20140f3917302ee065410e80cb07c601cc22a88b480870164050811700ae111c05685b922d614d4040806f026a244421d83e30086037c36580730a9e114c95484a32d6a082400a8031225e421419b85fb08064872039c0590f7215fc223846900e6241c484880d255e262c3b884eb02865e4c3ef40df886e0ad411d40ad80b214d4040800f00ae161c0d9859d100a61ac0f083a1015a20b41e488a70afe1ee47598eb522fa115418d83a9070e122c1bf816d0db60652056c08130d60784037800f015a220418d93ff10c6519a056c057010261ac20681e1015a0fbc45a40ad80b2111c8b283d90a6a08d487181c5031e1134afe8fc71f26031c06180bf298a22fc1c088ac8103015c040807b30ee016429a8057010201ec00785870b3a16ec01b8f43015a0f942238f531076036eaff818503fd02b602c8f4307ca21c40c795fe8103016404080570b7202e401b844703c21a6c050800f0b0e167405680d50c820c8c1e788ab045a01e415c8df71ea6259c0fd8d4302ed035600993630006370205cc00f107d0206007808101722464191982710b902e600780b90141020602c800f0d360284223857f0f72035406d800500f222ac19180150da600641f185150f621d4c3ef83611306020445140db8d36244448c841b064606ec7a3807910dd0286050805681ab01642bf831b051a10c418040a1836620aa007c0570b0e167429a939710620094050817703ea05f40c483070d4e1d84374815d0456003cbfd958905ea0302069c06f00f60d32050c057036620ac9cb80372b0a20ec943888711120e6432992af0142078445a40a180b21114971832d0ea6009a039c059132a2664482896b08d20b741f1807280af028411280d30142015c09a80d50122035c03d91d90a0e035c8ec812d0a32143409480910b0e168c04782f3039e073414e84151e4e00bc1a98f1281ab015c45a80d5107d034e05083ab01a6028411287d300b215fc2938ac71351034e02c8057014221ec293954f01a624bc463925b04d1034e1d580a18142034c45a80d580b21ee42bf845507da240c20f40d380ae033e41680b9834a2202056c0590f7215fc223836b08aa0c041f686411206260c23487df07c61d4c9b18012814320ac02c859f00ae201408b80a1012224443aa80f306d602b403783a10172111c3dc9049019e00044028755006a1ecc05e877f1be21ff2067c0590afe111c293954f0b4e24c41968f2323ca013205cc0590eaa04d443d853f0aee169c3bf927c815b1d54775807901e6388c09a830307a20c8c1e788cf0a6e1fdc0ea40a18142029611880f28143045c2cf80570b0e65dc03d80a1014a03e495d887910fe350c9d9886902ee64cc16880b1015e00dc05684cd0a56554c033847703fe1e2c3cb88171dca118c77340ad82ba2232052c2392be220ea050c05900f6161c08b813509aa15ec1f2985103360f6c07c8e1b206606442d98177007a2874030409183c204ea02bc1352326) (q (ReplayFast.packedGroup 6 0x16400f844721c616e486e400b80b2003c00f844706be59a2000c00f0fae078c0f981d3021217cc15e81f70026000400f835f2212419c8868181222615f42c380b500761214015997711325fe40c7887700160faa009c7d700110006007801f00be0d7c000801305362ca2009c00f00be00041af8051006e1f5c1b7823503e6078c01a804d042e00f2000c01f0d36078402880370fae018411a81f303c600740fb82bd0122004c28a80010f61024600787d7003e161c0f181f3042608d4057835f01520244aeb80e901e203642218fff1fd63f3c0628f5e80c30164007801f06be078401b836f06920e944c6864110d6389c0304091803e161c3eb81e305220a74aeb82f280c3007c057869b0152099406c829b0529017e117800f00b2014401b835f00be01841f2809106de0a6c3664091801e0164028801f006e017c030835f088e024402c84472896007c2c380370fae084c0f185b914f5018600f857d160601640078061003e0d7c1de82771a1e021c64a8cba80c302a45ca405f815e007c2c3859d0fae14acaf88111004a02740ff405180b2003c01b87d70386007c05486cb067e19ec30886091dfa017c028806106be0d3c2be896f016614d40538b5317c611143ff832d25463532053c059001e0d7c1a7896724b65fc2030c6ff045d017e02c800f0d96007c0f0835f069e05ec13b89691e460d22028c059001e1b2c22383e506be0d3c4b4890508d900ae028805f0056426a026c01f223a16e4888403d803e00f42dc91090a02419a01ed10b0a0241aa01ad76f003f01643eb8447003e00bc02682d1006a00f40fb4035809a0b443eb8035003e0ac40b08328809b016401a8447003e00bc14d85cc806b003c02c801f0fae0d7c01a8641074a09dc2044035801e01643eb8001088e007c0178035021219fc19f808500e212a405e823106d60d7c181804d00de1d4c072943b074d00f60f981d2806b0164223801f005e182430887d704620dac000804c803f016400780a9088e1f5c1b7800104ee1d5400f80bb00c200d445e9177209208c401b81bd079e0adc15780a7046600f48be91830ff204bc606406180b2003c3eb836f04ee1d5400080a9088e1df40e19177209208c40de83d1061100d6007801f0fae0dbc13b875501720adc0308059001e01c4057859f0462021400f87d706de09dc3aa80010152111c15a82af006a0cf4254856b2092074406440b9801e007c3eb836f04ee1d5400082350152009418c82b7056a018404280710952621423786e909fa61a200fc059001e0d7c3eb836f04ee1d5400082350152111c37a80b101720d6488d9115037a070c45e8231006e14f485f8319003e04240e9981b0f5a4c041d081668173003c3eb800106de02e43d54081810a08c404040a980b2003c0548107044902a600780cf0fae06cc1af81e30152163a067c059001e0d7c067836f06925d844c740cf8fae02e4007814104490186007805906be4454223829b22ed003e02c80f7019e036c9f689311e460c9c007820b076203ec03083ad135103de007820b107d03d61188323060503aec19836681bf4fb402c409180b203e40c783e70121036e00780770fa5033e13b800e8197190413686d2817309dc3aa40ad90360f5a007c00f1051021611881ac81030264046801680c30164a3c93ec80af0e64710400f80c220142be8057001e06bc086405780c20214007857d00ae2014093877f012602b43aa932528520c8c05c890f002a3ab410f90bf0102032c45a40b9879e479a056c059100a015c0078061010a024c3bf8127004a02642c997e1010215ec06580b90b3e24443c1931f015a00643b940cb80b201842be800f035e015c1e38073106d02e6030857d001e06bc02b88a128e6229a056c0590b26201402b800f00c20214049877f024e009404c857d0f824c7c00c80a1121e005420e864103f21a3c1c988b481431dfc093834509a613441c481490b02068472382bb055e1d6a049c77f024e009404c857d06da0f449928755083a0c0c00a808302f20c7a042c061010a049c1a280930b1a42fc087809782d61122049c059001e018404083e50afa08c44028069010a457c3aa87d70afa08c474b86c71d320d14895877f05fe14f40c780b507761094049820906ee232c19b4085900a018400781af02a6015a007c00f070a02140128204810b02042be87d300ae4c9c0399199125e496c415880500ae13e41d580d704e102062be8057110a4c9c039882f328622fa039c0590aee11541a84061801e0e1202bc00f00ae15f41c2403d80b21ee42bf8447014e05643d6803d0611015e112815d100a043200cc3070ece108a00ac231121e01c2007c00f026a015c0de83ab00b2003c00a823100f614a409a805705f606f400c87c1010a020403985772a9e2b1c49988fd2592035c04b86cb067a129c25285030a2a112c2ac806123ba223204bc059002a14a400c87c100e6553c497925b1011021602c800f063615cc1da87fc8103016400788a1114615dc5634019801e04d402b82250379005602c800f026a015c0de8015003201cc2bb808117f226dc112408180b201cc116807905e1010e0d4804280e7003c3e94019801e04d402b83ab0379005e00c803700250056191836b002a005c007813500ae06f40ba880500e6164c18186d3083a10d4284821d009d) (ReplayFast.packedGroup 6 0x46a3409f88ce016204ec31300b1025e0008c4e812300046e240838002352a040c001198101f60008dd080eb00045ae406d80023722035c001140901a60008c0a80cb0004630406180022b9a02fc001169d01760008ad080ab0004584405180022d52026c0011a0901260008ab8808f0f04007403d80022f82019c00117cd00ae0008b72803f00045ee401d80022eaa006c00117dd001e007800700160d7c0f08911001a007400f8755060601bc01c80e710c647a4007836b06be244413b86ff02e65c4405e81a3067a04540a8401f80b2003c000835f201606f40408099002e01bc47c82f121f2316419793251a9d0076005800703c2035c1d883ab044a13e400e80590002003c1af82f116aa353c6e883310295003602c8001001e002c006800706be0784488859f0176007c04c80250242005c037808300720bc40bf8c590a3605443bf8dd10266353a00fc059001e000400581e1000e003414980bb016a0d7c2cf81bd003e00e41788b5518b20dac181826f05d21dec6e8401f80160784003801d80de0c0a006c0070016078418180590002003c037819f00160d7c0f083b1326202ec1788b551ba2003462c40078066002c0f083a10056001c1e2801f007a0072019c00f0162007c0ba800b078a0e841af81e11222035c1d887551cf25afc0cb896303ee00cc02380af02561a7a01ec1231cad00d60008d128057007c00581e105ad007e01580bb0002003c0158293015e02d400f800b078a0e8432081e11222167c01e8be7155a316401a833d095262142ac856b0256146c032862f0cc22d54bc687a501dd00f6007805900160f14320835f1222167c2bb85ad30c20bc449a896b0642159422e8049009a009401e404d80b20004007800b0c820d7c0f0986112220bc42bb85ad126a25ac190845d0ada15ac2b28559125e47a40158287037a064402681d105462702026c3cf07a2002c1e2840f1222167c095851b022a1fdc78794f5044e019c9a94049801e0164000835f05e227d4024402b801e0164000800b078a19041af81e11222167c058802b17ce00e42bb85ad30c224d44b583210aca11741918049848a00f609081388057190401a8323005500d602c800f0002002c1af81e10d960afc4b3896f303a4a349f686ff1ba100ae02c80b1015e02d400f800b078a0784488859f067a621401585770b5a24bc8f4812b0a3604543308f0f04ee0342015c001016202bc05a8c5902560174020401f801e0164000800b06be078405e80e330c2218c5f391e92f12610c0ae8d4e8017000400f800b1736007c01a802a803f035c05a801f0856117c02a845d0ad6159421b8985006a0094355803d02c20064374890e807b003c000835f222a3f0c14d86c101b900d6005801f1222026401a841b3286003c02c857d00de0d7c1788b968073003c000805906be00e201ac00f0002016400f80990afa24441af800b006a0124210806b083a01bcca1803985e22f9a01ac00f00020164b1583d50afa0d7c005803513ea2f9c00182f100de03f201ac0af003e0fccb1584cd013224442cf841d02b600940b18121030e538c3f882232955007e00f80b5006a025c0344035801e016400f83b90afa0d7c00590bf004a2e5c5ca812105e25094037807d01f250445af402f835e03ca00fc01f0b2600ac405801f005600bc1128b0507562bdc0099841161500be00f802b0756003c02c807b06be1ac41788cbc80574e5c05b40298176590a00fc00100162e6c007835f01ae0ec44c287550652445400ec225001e000414c8d13017600a46054013a0e20162005c0f3031e00740058293001e0164000835f0b9a39b48878faf006244241ec846508ce00e414590cb125207142cd817306ae004c48f80c3017e221cae78f0f115a0474423401da9aa002a009c59b02e6610c1ab970c8017002c14d80128017006c0054013801603cc0cf80130037051c02740138522003c309835f0b3e01d42c6806d031e061c1c681ff0fe64452005c001001e0164079835f0b36002c2e6910920ce0f6430381c10076004c14890cb031e3ebc2808891112e2264908887508f221dc1ba817306ae5c4405f8dd904e6047422b8f0f110e222cb1a886907d664cc08240138002003c1af800b2212419c01d81c107b21734079910f003602d40c78faf1272224444b847906ea05ccb8881471bb203a41ff400b856a0a6c02c800b0d8e1704350802f017e0c3c1438493013e09ca005c0f3001641fc7c3915d017e0164187818f050e3ef4ac990d88017004c000837511b223548fb92110a02002a009c00f06be05ccb88801d001e421401d81c107b214044488dd9023a3c3c445896b10d248441af80e7050e01bc00980cb12960b6a00ec2a900b2119c23280bf02e603cc2cd818f0026573c1ab88ad23ee21cc2808e331f46154c4f38039111e03fc08e8f0e802703cc0c780b507b241847d481c1007614044488dd901d203b486881cf028e54b2005c8c3050e24fc830400180b2003c000800b05a2041c11a8293006a007c01e8013003a00aa01ec059001e000400582d1006a007c1498107046a111c7ec8ff5003b140447a801c803f0164223801f22ba45942dc9030806b016422383e3009e11b4365890512d20d3a015c059003e111c84785b92109007600780590002002c16881072bce5314110834e8027))) (q (ReplayFast.packedGroup 6 0x6f4000800501e6000c03880372b0a610461d809a800b000c5828001000e0bfc08f800d0172001400b801918b603a405f88df01ba4b7c0d586bb001100660038005021a301a00bc01711be03a462d81a51899005e9bc93b31b8d001600680170016001200bc231011a03d2006c20b0001001e000820b000a002c05780071979002600580010356009409097fb0029001e0008231010a14f4012859302ba049c3bf8345002a4c7c26985650032022412f80930141001668081a51a29000e03b80b90002000c3478585106200140fa40038002000c003815d035600040be81bf0d3616142ce883100325fec0fa818904fa07bc05581253021001e000857d02e6001c6a1805712ce0ae432082ad1601001e000869b0afa16144e293971062078401b8b51069a032c06396b32e3d000e0018005810e15f457b944f1615000e000857d0b0a16740df817d02ee05740d582eb2ff615c42298003272e12d44188037162a03440dc910a800700042be811f0006011c06c905111c2150c48284b5015203445a94003800215f42c2832d017e044c0138535106200643b089d90ee5000600080070afa0152000c0070002000c002818f04710016001800100f6001c2be800d002e02ecb2180050b723d0c0688008802f003400180b9000e000400480d12ed100360018007031e57c2001c00100f6001c2be858732ee00dc0068009099a14acaa995450006005c05d964301de01a200bc0070b0e65dc05c857d0b3a0004400878b011d0036003858732ee00dc05c857d0002034407680291ffd002605c80070002040c0438082800f001c000803501720a12003c0010012014400380330462002c04880e3034a031c48a807d111e610c13b4009800208c4005804d000208c407980c90b5224bc48680cb01c603ec9d080e5017a1b2c00481af007a008485f4009819200042d4892f121a036c11880f3037a0ec403a4007800215f40d780a48003000400480b9000e06cc1bc8225006202bc01f80b1112a23440788774800f002403b8017001a005c0048007003e00e407e80870039005e01c80090172001c00d801700da042c04380a6802f00e4000806f0172031c5624001802e02ec01880390056000400480b9018603bc03c8003000a00dc2dc80e710ce4abc09e8f4301ee3d5a000c017006202ec01c80010057002400380970056069403b8064807300242be800700ba017c0d2807700e9000600b829b001204ec01b8001017201e408380c31dce3b4c77080e70006219c77492af2dfa04f2018c0bb001215f40d9822503d602bc05a88950762012403580c50f82003a00bc00100121a6c05881d3015e00ec00b81f7054a02d401881b311a100c601c800103a6002434d803b002e07dc1528235016a00c40038413015e02c405c859d2cc202740a982c105860aec40882370b1203044138f991f9e010480389f71ebd00ee01c800103a6001c1b6803b02f6013c01883730a2e02c400480b90b0e1674179835d009608d40c182a5079e1844b3286d30b723f3c7ff8ed901f2400a025c007001216742c381d301620bcc1ae80b5015e06dc10d8109063e0a94468815280770dcc0188001000e074c05880090b0e1674408835d05e500c600080090d36161c2dd80370b7e02e4790910b20d6028c3038f7d031e014cb2e803100fe599400190f8806300ec342833a8003002434d80310526000403b80d50c1e00e4004869b319602e42c3859d02a623dc11a829f1cf2433c05981fb11aa62e4b344039810e0022000c29300620724004869b0b0e001c03b80010f4a1b4c00b82650b72142405a94d50736087404a4001800e0024149803900ee00c405c80010b72060488487972cca2fcc07b804b1f5d000600480b90afa001c0208ed9012e018403281a501fa0b4c000403980ee00c40e4869b0b0e16740ee83470646099c3698017073616e428494d5032a025200dc0770013002405682b7009d0026004836b0eaa001c038801b013e00e4369841b064650541d6803500d2015421780808073001c038801b013e00e405b82d7001100e603780090eaa02b41688007065609dc02c8039012205ccc16409f80121d543bd836b04ea001c03880ad0f4a1b4c21382590a120fd40ac80f28037063c08b40098012027c056829300350026004809f815a0a6c0038071015a0a4c844915f00760ca47558ea705a245dc067809f050e437c2808891112e48e4908847901660d5c1aa892110c6259c08c806f055e0384c5790bc82330b447a686d30c820abc15f90bd041e6272056c0ad022f001c21640ad815a001c05c8071222a1d547378e7110220f4a056c007017201c473891151cde1d5405780ad07ee204406040ad831e3ebc7378e7100624424056823b0f2e03dc889400f85fa003a077c0ef001d01661788058822b04640074111887a003a087c81d001d00060008244810f003c0438058821b04cc007410b992a003a083c9f3001d04161d9805882071ac40074101879a003a07fd339001d03f61cf800e81f70e5c02c40f98002172a07bc00111e503b6c28805881d3593400740e59c160162071d44d00b10376b31800e81b70c9402c40d9a5ce003a068c3e500b1033e23280588197115402c40c98aee0162062c0011381030e19a800e817f0cbc00740b986be003a059c00106e902a62348058814f) (q (ReplayFast.packedGroup 4 0x1bc088810100224c9c5c440118006000400a8013000e1f040078bf9001608c407a87bb004a01c4057808b005a0c8c1b58085006e00442c9817501ae1aac011873c8017000c003800b197a101c65c4011800200142c98007040e05e40b2817104060bec2f2874d0e9e00441ae4015800a00040038177044a06ac23880b7037a531c01b80670135004e0018001017203fc08787c105d606aa008c0150015001e1d58005016e06f43bf80250e6e1fdc00a4005826a000e0018007000a2b02004c08702a5001e00098d3000e002c0428231002208941d583b100260dac0044013800a26b400989c48013000406485ad127621b4497925b01ae0ec411280b90b46011400487c1008500460028b04801300145854007844a001400380090026269a004c22507560014589807307622c6a003c071000a2d3400082250756001458b80cb01720ec45ab81050f820c6c1c5877706d64fbc4b38405057e190420e400580060004003857d0b2600940048017002200141b9801900020264bf08416800b15f4118802f0009006603880cd172d005e01280070afa2e5c000859308f5002600080250b26001427c8717015e016c1ee4005800e15f45cb4003800a000c003c0b90a7a009406f893b11d2011c19680b9016a02bc090805900de03aa001c003033e) (ReplayFast.packedGroup 3 0x6001cc6980008007000400481bf000a001c0018001001600240df80b9008e2c7403d869b272e20c400740098002001c004800d004a00440438006802300040058153056e0d02006c00b0002001c008800d000e0004004c8250011004600380b9004a004c13580110011004e00380b9166a0d2c3ba85b90795001619680048023001c000800b104a0d0416190ce801f00dc069400d810e0832002c001000a001c00180c31062009c3b3816900c6044a005c0070b0a0002003c003001a002c00381151a29001e003800d1985002e0018005002a02e400380130f82003c5fc800b01ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40315 : (runProg 6 (evenMask 217) (s40315,get4 s40315 0) p40315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h40 h64 h70 h78 h87 h90 h95 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R (R Z7337 u16 16) u40 40),(R u1 Z3 1)⟩,⟨(R u87 Z979 87),Z4280,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1781,(R (R Z5344 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z6168 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z175,Z3437,(R Z7473 u64 64),Z175⟩,⟨(R u87 Z1082 87),Z4540,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1986,(R Z5448 u22 22),Z1986,Z1986⟩,⟨(R u113 Z2714 113),Z6574,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3658,Z7656,(R Z481 u14 14)⟩,⟨Z1362,(R (R Z4984 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2227 107),(R (R Z5633 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2834,Z6797,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z663 109),Z3868,(R Z7848 u64 64),(R u109 Z663 109)⟩,⟨(R u78 Z1559 78),(R Z5217 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2356 109),Z5752,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3037 107),Z7140,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3291 124),(R Z7363 u16 16),(R u65 Z27 65)⟩,⟨Z1001,(R (R Z4421 u26 26) u90 90),Z1001,Z1001⟩,⟨(R Z1859 u40 40),Z5368,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2576 49),(R Z6274 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3501,(R Z7511 u64 64),(R u1 Z213 1)⟩,⟨(R u70 Z1140 70),Z4666,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2043,(R Z5490 u22 22),Z2043,Z2043⟩,⟨Z2762,(R Z6658 u40 40),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z542 107),Z3722,(R (R Z7722 u40 40) u64 64),(R u107 Z542 107)⟩,⟨(R u95 Z1397 95),Z5004,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2244 43),Z5657,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2874,(R Z6828 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z3923 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1610 95),Z5248,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5779,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3094 124),Z7193,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R Z7389 u16 16),(R u65 Z64 65)⟩,⟨Z1020,(R (R Z4446 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1881,Z5388,Z1881,Z1881⟩,⟨Z2628,Z6354,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z304 8),Z3561,(R Z7560 u64 64),(R u8 Z304 8)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (R Z4924 u26 26) u90 90),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R Z2098 u72 72),(R (R Z5596 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2782,(R Z6732 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R Z588 u16 16),Z3769,(R Z7781 u64 64),(R Z588 u16 16)⟩,⟨Z1447,Z5029,Z1447,Z1447⟩,⟨(R u45 Z2300 45),Z5686,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2892,(R Z6863 u40 40),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4114,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5271,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2485,Z5842,Z2485,Z2485⟩,⟨(R u45 Z3121 45),(R Z7279 u40 40),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R Z7417 u40 40),(R u65 Z118 65)⟩,⟨Z1036,Z4472,Z1036,Z1036⟩,⟨Z1939,Z5417,Z1939,Z1939⟩,⟨(R u124 Z2669 124),(R Z6446 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),Z3615,(R Z7626 u64 64),(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,⟨(R u87 Z1231 87),Z4946,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2202,(R (R Z5613 u26 26) u90 90),Z2202,Z2202⟩,⟨Z2815,(R Z6772 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z612,Z3821,Z7825,Z612⟩,⟨Z1497,Z5196,Z1497,Z1497⟩,⟨(R u109 Z2320 109),Z5717,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z2973 124),(R Z7057 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4216,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5301,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z5989,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),(R Z7311 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3235 u31 31) u64 64),(R Z7341 u16 16),(R u1 Z9 1)⟩,⟨Z989,Z4310,Z989,Z989⟩,⟨(R u107 Z1815 107),(R (R Z5348 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6234 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3463,(R (R Z7478 u40 40) u64 64),Z182⟩,⟨Z1125,Z4568,Z1125,Z1125⟩,⟨Z1996,(R Z5460 u22 22),Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z6586,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3675,(R Z7667 u40 40),(R u78 Z492 78)⟩,⟨(R Z1382 u31 31),(R (R Z4989 u26 26) u90 90),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2232 107),(R (R Z5638 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2847,Z6803,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z700 78),Z3876,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1567 u90 90),(R (R Z5235 u26 26) u90 90),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u109 Z2360 109),Z5763,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3045 107),(R Z7157 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3295 124),(R Z7367 u16 16),(R u65 Z31 65)⟩,⟨Z1005,(R (R Z4425 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1866,Z5374,Z1866,Z1866⟩,⟨(R u49 Z2590 49),Z6298,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3517,Z7527,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u95 (R u87 Z1176 87) 95),Z4690,(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z2048,(R Z5499 u22 22),Z2048,Z2048⟩,⟨Z2770,(R (R Z6670 u40 40) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z551 107),Z3738,(R Z7740 u64 64),(R u107 Z551 107)⟩,⟨(R u95 Z1404 95),Z5012,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2251 43),Z5664,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2879,Z6839,Z2879,Z2879⟩⟩,⟨⟨(R u95 Z756 95),(R (R Z4070 u26 26) u90 90),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R u95 Z1614 95),Z5253,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5785,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 Z3098 124),(R Z7221 u40 40),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3322,(R (R Z7394 u16 16) u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1024,(R (R Z4453 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1885,Z5395,Z1885,Z1885⟩,⟨(R Z2649 u60 60),(R Z6398 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z326 u23 23),Z3581,Z7569,(R Z326 u23 23)⟩,⟨(R u95 (R u87 Z1192 87) 95),Z4928,(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2102,(R (R Z5600 u26 26) u90 90),Z2102,Z2102⟩,⟨Z2786,(R Z6748 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z596,Z3794,(R Z7785 u40 40),Z596⟩,⟨(R u124 Z1457 124),Z5035,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2307 45),Z5693,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u113 Z2924 113),(R Z6871 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4190,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1657 95),Z5276,(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u49 Z2495 49),Z5852,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3141 109),(R Z7291 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,Z7429,(R u65 Z128 65)⟩,⟨Z1041,Z4493,Z1041,Z1041⟩,⟨(R Z1964 u40 40),(R (R (R Z5434 u22 22) u26 26) u90 90),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2673,Z6460,Z2673,Z2673⟩⟩,⟨⟨Z406,Z3619,Z7633,Z406⟩,⟨(R Z1253 u72 72),(R (R (R Z4953 u22 22) u26 26) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2212 43),(R (R Z5618 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2819,(R Z6777 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z616,Z3827,(R Z7832 u64 64),Z616⟩,⟨(R u95 Z1507 95),Z5200,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2324 109),Z5725,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z2984 124),(R Z7064 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4224,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,Z5306,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6005 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3185,(R (R Z7319 u16 16) u64 64),Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u95 Z3241 95),(R Z7348 u16 16),(R u65 Z19 65)⟩,⟨Z993,(R (R (R Z4320 u22 22) u26 26) u90 90),Z993,Z993⟩,⟨(R u107 Z1828 107),Z5353,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R Z6248 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3488,(R Z7487 u64 64),(R Z189 u72 72)⟩,⟨(R u70 Z1131 70),Z4592,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2021 u40 40),(R Z5475 u22 22),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2737,(R Z6598 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z503 78),Z3683,(R Z7675 u40 40),(R u78 Z503 78)⟩,⟨(R u95 Z1387 95),Z4994,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u107 Z2236 107),(R (R Z5643 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6813,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z709 78),Z3880,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u95 Z1602 95),(R (R Z5239 u26 26) u90 90),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5768,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3083 124),(R Z7166 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3302 124),(R Z7379 u16 16),(R u1 Z37 1)⟩,⟨Z1009,(R (R Z4430 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1873,Z5378,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6316,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3524,Z7535,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1180 87),Z4708,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2080,(R (R Z5587 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2774,(R Z6688 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z558 107),Z3759,(R (R Z7758 u40 40) u64 64),(R u107 Z558 107)⟩,⟨Z1419,Z5017,Z1419,Z1419⟩,⟨(R u107 Z2272 107),Z5670,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2883,Z6844,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z806 78),Z4080,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u95 (R u87 Z1618 87) 95),Z5259,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨Z2475,Z5810,Z2475,Z2475⟩,⟨(R u124 Z3102 124),Z7233,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z7401,Z88⟩,⟨Z1028,(R (R Z4461 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1889,Z5402,Z1889,Z1889⟩,⟨(R Z2653 u60 60),Z6414,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3591,(R Z7582 u40 40),(R u87 Z343 87)⟩,⟨Z1201,Z4935,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5604 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2795,(R Z6763 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z603,Z3810,(R Z7790 u64 64),Z603⟩,⟨Z1466,Z5041,Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z5701,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2942,(R Z6877 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z883,(R (R Z4201 u26 26) u90 90),Z883,Z883⟩,⟨Z1668,Z5283,Z1668,Z1668⟩,⟨(R u49 Z2505 49),Z5868,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3150 109),(R Z7297 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3413,Z7448,(R u8 Z148 8)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4508,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R (R Z1969 u6 6) u40 40),(R (R (R Z5438 u22 22) u26 26) u90 90),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R u49 Z2682 49),(R Z6472 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3635,(R Z7642 u64 64),(R u65 Z440 65)⟩,⟨Z1292,(R Z4958 u22 22),Z1292,Z1292⟩,⟨(R u43 Z2217 43),(R (R Z5623 u26 26) u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u87 Z2823 87),Z6783,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z633 45),Z3832,(R (R Z7836 u40 40) u64 64),(R u45 Z633 45)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5204,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2328 109),Z5731,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2999,Z7073,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u23 23),Z4238,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1769,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6010,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3193,(R (R Z7326 u16 16) u40 40),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u95 Z3250 95),(R Z7357 u16 16),(R u65 Z23 65)⟩,⟨Z997,(R Z4354 u22 22),Z997,Z997⟩,⟨Z1840,Z5363,Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R Z6260 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3495,Z7503,(R Z193 u72 72)⟩,⟨Z1136,Z4620,Z1136,Z1136⟩,⟨Z2026,(R Z5481 u22 22),Z2026,Z2026⟩,⟨Z2751,(R Z6632 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R u43 Z521 43),Z3708,(R Z7681 u64 64),(R u43 Z521 43)⟩,⟨(R u95 Z1391 95),Z5000,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u107 Z2240 107),(R (R Z5649 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2868,Z6820,Z2868,Z2868⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3884,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R (R Z5243 u26 26) u90 90),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5773,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3090 124),(R Z7176 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3307 124),(R (R Z7385 u16 16) u40 40),(R u1 Z44 1)⟩,⟨Z1016,(R (R Z4438 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1877,Z5383,Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6330,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3553,(R Z7553 u40 40),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1184 87),Z4730,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2087,(R (R Z5591 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2778,(R Z6705 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z579,Z3763,(R Z7776 u40 40),Z579⟩,⟨(R (R Z1437 u26 26) u60 60),Z5022,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5679,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2888,(R Z6850 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z816 78),Z4100,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1646 u16 16) u31 31),Z5266,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨Z2481,Z5834,Z2481,Z2481⟩,⟨(R u45 Z3108 45),Z7261,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3353,Z7407,(R u1 Z104 1)⟩,⟨Z1032,(R (R Z4465 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u45 Z1899 45),Z5410,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2663 124),Z6430,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z348 u72 72),Z3601,(R Z7612 u40 40),(R Z348 u72 72)⟩,⟨(R u8 Z1221 8),Z4942,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2176,(R (R Z5609 u26 26) u90 90),Z2176,Z2176⟩,⟨(R Z2810 u23 23),(R Z6767 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z608,Z3816,(R Z7795 u64 64),Z608⟩,⟨(R Z1489 u31 31),Z5052,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u109 Z2315 109),Z5712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7052 u64 64),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z907 u26 26),Z4206,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5291,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z5976,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3165,(R Z7303 u16 16),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3432,Z7456,(R u8 Z158 8)⟩,⟨(R u87 Z1070 87),Z4520,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u70 Z1979 70),(R Z5443 u22 22),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2700 49),(R Z6490 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z459,Z3652,(R Z7651 u64 64),Z459⟩,⟨(R Z1304 u90 90),(R (R Z4980 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2223 43),(R (R Z5628 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2830,Z6790,Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3847,(R (R Z7841 u40 40) u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1548 78),(R Z5210 u22 22),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2332 45),Z5745,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7112 u40 40),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u87 Z968 87),Z4252,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1774,(R (R Z5340 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R Z6028 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3205,(R Z7332 u16 16),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3210,(R Z7338 u16 16),(R u1 Z4 1)⟩,⟨(R u87 Z980 87),Z4284,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1782,(R (R Z5345 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,Z3439,(R Z7474 u40 40),Z176⟩,⟨Z1093,Z4548,Z1093,Z1093⟩,⟨(R u70 Z1988 70),(R Z5450 u22 22),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2718 113),(R Z6578 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3671,Z7657,(R (R Z484 u14 14) u26 26)⟩,⟨Z1368,(R (R Z4985 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2228 107),(R (R Z5634 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2840,(R Z6800 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z664 109),Z3873,(R Z7850 u64 64),(R u109 Z664 109)⟩,⟨Z1560,(R Z5218 u22 22),Z1560,Z1560⟩,⟨(R u109 Z2357 109),Z5756,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3041 107),Z7141,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3292,(R (R Z7364 u16 16) u40 40),(R u65 Z28 65)⟩,⟨Z1002,(R (R Z4422 u26 26) u90 90),Z1002,Z1002⟩,⟨(R Z1862 u40 40),Z5369,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2579 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3505,Z7522,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1141 70),Z4676,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2044,(R Z5492 u22 22),Z2044,Z2044⟩,⟨Z2764,(R Z6662 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z545 107),Z3733,(R Z7735 u40 40),(R u107 Z545 107)⟩,⟨(R u95 Z1398 95),Z5008,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u43 Z2246 43),Z5658,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2876,(R Z6833 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z3926,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1611 95),Z5250,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5781,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3095 124),(R Z7196 u40 40),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R (R Z7391 u16 16) u64 64),(R u65 Z65 65)⟩,⟨Z1021,(R (R Z4448 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1882,Z5389,Z1882,Z1882⟩,⟨Z2640,Z6366,Z2640,Z2640⟩⟩,⟨⟨(R u8 Z305 8),Z3572,(R Z7563 u64 64),(R u8 Z305 8)⟩,⟨(R u95 (R u87 Z1189 87) 95),Z4925,(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨(R Z2099 u72 72),(R (R Z5597 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2783,Z6738,Z2783,Z2783⟩⟩,⟨⟨(R Z590 u16 16),Z3773,(R Z7782 u40 40),(R Z590 u16 16)⟩,⟨(R u124 Z1448 124),Z5031,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2301 45),Z5687,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2893,(R Z6868 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4116,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5272,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z5843,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3134 109),(R (R Z7282 u40 40) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,Z7424,(R u65 Z125 65)⟩,⟨Z1037,Z4480,Z1037,Z1037⟩,⟨Z1943,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1943,Z1943⟩,⟨Z2670,Z6450,Z2670,Z2670⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),Z3616,(R Z7629 u64 64),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨(R u87 Z1234 87),Z4947,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2203,(R (R Z5615 u26 26) u90 90),Z2203,Z2203⟩,⟨Z2816,(R (R Z6773 u16 16) u40 40),Z2816,Z2816⟩⟩,⟨⟨Z613,Z3823,(R Z7826 u64 64),Z613⟩,⟨(R u95 Z1503 95),Z5197,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2321 109),Z5719,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z2975 124),(R Z7059 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4218,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1731,Z5302,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z5990,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3181 u64 64),(R (R Z7314 u16 16) u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3236 u31 31) u64 64),(R (R Z7342 u16 16) u64 64),(R u1 Z12 1)⟩,⟨Z990,(R (R (R Z4317 u22 22) u26 26) u90 90),Z990,Z990⟩,⟨(R u107 Z1818 107),(R (R Z5350 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z6238 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,Z3464,Z7480,Z183⟩,⟨(R u70 Z1127 70),Z4574,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2017 u40 40),(R Z5463 u22 22),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u113 Z2726 113),Z6588,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3677,(R Z7672 u64 64),(R u78 Z496 78)⟩,⟨(R Z1383 u31 31),(R (R Z4990 u26 26) u90 90),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2233 107),(R (R Z5639 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2853,(R Z6805 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3877,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1599 95),(R (R Z5236 u26 26) u90 90),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2361 109),Z5764,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3079 124),(R Z7159 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3296 124),(R Z7368 u16 16),(R u65 Z32 65)⟩,⟨Z1006,(R (R Z4426 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1867,Z5375,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z6302,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R Z7530 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1177 87),Z4692,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2076,(R Z5504 u22 22),Z2076,Z2076⟩,⟨Z2771,(R (R Z6671 u40 40) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z554 107),Z3741,(R Z7748 u40 40),(R u107 Z554 107)⟩,⟨Z1410,Z5013,Z1410,Z1410⟩,⟨(R u107 Z2269 107),Z5665,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2880,Z6841,Z2880,Z2880⟩⟩,⟨⟨(R u95 Z758 95),(R (R Z4072 u26 26) u90 90),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 (R u87 Z1615 87) 95),Z5256,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5788,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3099 124),(R Z7226 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R (R Z7396 u16 16) u64 64),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z4454 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1886,Z5396,Z1886,Z1886⟩,⟨(R Z2650 u60 60),Z6402,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3582,(R Z7572 u40 40),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),Z4929,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5601 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2787,Z6752,Z2787,Z2787⟩⟩,⟨⟨Z597,Z3795,(R (R Z7786 u40 40) u64 64),Z597⟩,⟨(R u124 Z1458 124),Z5036,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z5696,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u113 Z2928 113),(R Z6872 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4192,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1658 95),Z5277,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u49 Z2496 49),Z5856,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3143 109),(R Z7293 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,(R Z7433 u64 64),(R u65 Z130 65)⟩,⟨Z1042,Z4496,Z1042,Z1042⟩,⟨(R (R Z1965 u6 6) u40 40),(R (R (R Z5435 u22 22) u26 26) u90 90),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨(R u124 Z2674 124),Z6466,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,(R Z7637 u40 40),(R u1 Z408 1)⟩,⟨Z1254,(R Z4954 u22 22),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R (R Z5619 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u87 Z2820 87),(R (R Z6778 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z617,Z3829,(R Z7833 u40 40),Z617⟩,⟨Z1517,Z5201,Z1517,Z1517⟩,⟨(R u109 Z2325 109),Z5727,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z2986 124),(R Z7065 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z936,Z4232,Z936,Z936⟩,⟨Z1755,Z5308,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z6006 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3186,(R Z7320 u16 16),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u95 Z3244 95),(R Z7353 u16 16),(R u65 Z20 65)⟩,⟨Z994,(R Z4322 u22 22),Z994,Z994⟩,⟨(R u107 Z1830 107),Z5356,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R Z6250 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3489,(R Z7488 u64 64),(R Z190 u72 72)⟩,⟨(R u70 Z1133 70),Z4600,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2022,(R Z5477 u22 22),Z2022,Z2022⟩,⟨Z2745,(R Z6599 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R Z509 u90 90),Z3684,(R Z7676 u40 40),(R Z509 u90 90)⟩,⟨Z1388,Z4995,Z1388,Z1388⟩,⟨(R u107 Z2237 107),(R (R Z5645 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6814,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z710 78),Z3881,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u95 (R u87 Z1603 87) 95),(R (R Z5240 u26 26) u90 90),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5769,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3085 124),(R Z7169 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3303 124),(R (R Z7382 u16 16) u64 64),(R u1 Z38 1)⟩,⟨Z1010,(R (R Z4432 u26 26) u90 90),Z1010,Z1010⟩,⟨Z1874,Z5380,Z1874,Z1874⟩,⟨(R u113 Z2605 113),(R Z6325 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3525,(R Z7538 u64 64),(R u70 Z283 70)⟩,⟨(R u87 Z1181 87),Z4714,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2081,(R (R Z5588 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2775,(R Z6697 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z559,Z3760,(R Z7762 u64 64),Z559⟩,⟨Z1421,Z5019,Z1421,Z1421⟩,⟨(R u107 Z2273 107),Z5674,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2885,Z6845,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z807 78),Z4082,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u95 Z1621 95),Z5260,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨Z2478,Z5822,Z2478,Z2478⟩,⟨(R u124 Z3103 124),Z7234,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,Z7402,(R u1 Z89 1)⟩,⟨Z1029,(R (R Z4462 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1890,Z5403,Z1890,Z1890⟩,⟨(R Z2654 u60 60),Z6416,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z344,Z3595,(R Z7599 u40 40),Z344⟩,⟨(R u8 Z1218 8),Z4936,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5606 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2801,(R Z6764 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z604,Z3811,Z7791,Z604⟩,⟨Z1471,Z5046,Z1471,Z1471⟩,⟨(R u45 Z2312 45),Z5707,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2946,(R Z6880 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4202 u26 26) u90 90),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1669,Z5287,Z1669,Z1669⟩,⟨(R u113 Z2506 113),Z5871,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3151 109),(R Z7298 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3415,Z7449,(R u8 Z152 8)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4510,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u70 Z1973 70),(R (R (R Z5439 u22 22) u26 26) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2688 49),Z6474,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3637,Z7643,(R u65 Z446 65)⟩,⟨Z1299,(R Z4959 u22 22),Z1299,Z1299⟩,⟨(R u43 Z2218 43),(R (R Z5624 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2827,Z6784,Z2827,Z2827⟩⟩,⟨⟨(R u45 Z634 45),Z3842,(R Z7837 u40 40),(R u45 Z634 45)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5206,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨Z2329,Z5736,Z2329,Z2329⟩,⟨(R u43 Z3011 43),(R Z7081 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z960,Z4240,Z960,Z960⟩,⟨Z1771,(R Z5317 u22 22),Z1771,Z1771⟩,⟨Z2522,Z6012,Z2522,Z2522⟩,⟨Z3195,(R Z7327 u16 16),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z3252 95),(R Z7358 u16 16),(R u65 Z24 65)⟩,⟨Z998,(R Z4356 u22 22),Z998,Z998⟩,⟨Z1852,Z5364,Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z6266 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3496,(R Z7506 u40 40),Z194⟩,⟨(R u70 Z1137 70),Z4636,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2028,(R Z5483 u22 22),Z2028,Z2028⟩,⟨(R Z2756 u22 22),(R Z6650 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z522 43),Z3710,(R Z7684 u64 64),(R u43 Z522 43)⟩,⟨(R u95 Z1392 95),Z5001,(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u107 Z2241 107),(R (R Z5652 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2869,(R Z6823 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3885,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 (R u87 Z1607 87) 95),(R (R Z5245 u26 26) u90 90),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5774,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3091 124),(R Z7179 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3308 124),(R (R Z7386 u16 16) u40 40),(R u1 Z45 1)⟩,⟨Z1017,(R (R Z4440 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1878,Z5384,Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z6332,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3555,(R Z7554 u40 40),(R (R u70 Z296 70) u72 72)⟩,⟨(R u95 (R u87 Z1185 87) 95),Z4732,(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2089,(R (R Z5592 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2779,(R Z6708 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z581,Z3764,Z7777,Z581⟩,⟨(R (R Z1439 u26 26) u60 60),Z5023,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2277 107),Z5680,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2889,Z6851,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z819 78),Z4104,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1647 u31 31) u64 64),Z5268,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨Z2482,Z5837,Z2482,Z2482⟩,⟨(R u45 Z3111 45),(R Z7264 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z7408,(R u65 Z115 65)⟩,⟨Z1033,(R (R Z4466 u26 26) u90 90),Z1033,Z1033⟩,⟨(R u109 Z1918 109),Z5411,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2665 124),Z6434,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3602,(R Z7617 u64 64),(R u8 Z359 8)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4943,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2177,(R (R Z5610 u26 26) u90 90),Z2177,Z2177⟩,⟨(R Z2811 u23 23),(R Z6768 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z609,Z3817,(R Z7796 u64 64),Z609⟩,⟨(R Z1490 u31 31),Z5053,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u109 Z2316 109),Z5713,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7053 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4208,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5292,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z5978,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3176,(R (R Z7306 u16 16) u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3433,Z7457,(R u8 Z159 8)⟩,⟨(R u87 Z1071 87),Z4524,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1981,(R Z5445 u22 22),Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R Z6492 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z463,Z3653,Z7653,Z463⟩,⟨(R Z1305 u90 90),(R (R Z4981 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2224 43),(R (R Z5630 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u87 Z2831 87),(R Z6792 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3854,(R (R Z7842 u40 40) u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1553 78),(R Z5211 u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2334 45),Z5746,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7114,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4262 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1778,(R (R Z5341 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3206,(R Z7333 u16 16),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3211,(R Z7339 u16 16),(R u1 Z7 1)⟩,⟨(R u87 Z981 87),Z4306,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1784,(R (R Z5346 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6198,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z177,Z3460,(R Z7475 u40 40),Z177⟩,⟨Z1122,Z4552,Z1122,Z1122⟩,⟨(R u70 Z1989 70),(R Z5452 u22 22),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2719 113),(R Z6580 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3672,Z7658,(R (R Z485 u14 14) u26 26)⟩,⟨Z1369,(R (R Z4986 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2229 107),(R (R Z5636 u26 26) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2841,Z6801,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z698 78),Z3874,(R Z7851 u64 64),(R u78 Z698 78)⟩,⟨(R u78 Z1561 78),(R Z5220 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2358 109),Z5757,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3042 107),(R Z7144 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3293,(R Z7365 u16 16),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4423 u26 26) u90 90),Z1003,Z1003⟩,⟨(R Z1863 u40 40),Z5372,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2587 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3506,(R Z7525 u40 40),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1143,Z4678,Z1143,Z1143⟩,⟨Z2046,(R Z5493 u22 22),Z2046,Z2046⟩,⟨Z2768,(R Z6666 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z547 107),Z3735,Z7736,(R u107 Z547 107)⟩,⟨(R u95 Z1399 95),Z5010,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2247 43),Z5661,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2877,Z6834,Z2877,Z2877⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4054,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1612 87) 95),Z5251,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨Z2435,Z5782,Z2435,Z2435⟩,⟨(R u124 Z3096 124),(R Z7201 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R Z7392 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1022,(R (R Z4450 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1883,Z5390,Z1883,Z1883⟩,⟨Z2641,(R Z6378 u40 40),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z307 8),Z3575,(R Z7566 u64 64),(R u8 Z307 8)⟩,⟨(R u87 Z1190 87),Z4926,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2100 u72 72),(R (R Z5598 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2784,(R Z6742 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R Z591 u16 16),Z3774,(R Z7783 u40 40),(R Z591 u16 16)⟩,⟨(R u124 Z1449 124),Z5032,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2304 45),Z5688,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u49 Z2902 49),(R Z6869 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4118,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1653 95),Z5273,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u49 Z2491 49),Z5845,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3137 109),(R Z7286 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,Z7425,(R u65 Z126 65)⟩,⟨Z1038,Z4484,Z1038,Z1038⟩,⟨Z1949,(R (R (R Z5432 u22 22) u26 26) u90 90),Z1949,Z1949⟩,⟨(R u124 Z2671 124),Z6454,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3617,(R Z7631 u64 64),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u87 Z1236 87),Z4948,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2204,(R (R Z5616 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u87 Z2817 87),(R Z6774 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z614,Z3825,(R Z7829 u64 64),Z614⟩,⟨(R u95 Z1505 95),Z5198,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2322 109),Z5721,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2978,(R (R Z7062 u16 16) u40 40),Z2978,Z2978⟩⟩,⟨⟨Z932,Z4220,Z932,Z932⟩,⟨Z1742,Z5303,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z5991,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),(R Z7315 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3237 u31 31),(R Z7343 u16 16),(R u1 Z14 1)⟩,⟨Z991,(R (R (R Z4318 u22 22) u26 26) u90 90),Z991,Z991⟩,⟨(R u107 Z1819 107),(R (R Z5351 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z6242 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,Z3465,(R Z7482 u64 64),Z187⟩,⟨Z1128,Z4582,Z1128,Z1128⟩,⟨(R Z2018 u40 40),(R Z5473 u22 22),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z498 78),Z3680,(R Z7673 u40 40),(R u78 Z498 78)⟩,⟨(R Z1385 u31 31),Z4991,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2234 107),(R (R Z5641 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6808,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z3878,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u95 (R u87 Z1600 87) 95),(R (R Z5237 u26 26) u90 90),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5766,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3080 124),(R Z7160 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3298,(R (R Z7369 u16 16) u64 64),(R u65 Z34 65)⟩,⟨Z1007,(R (R Z4427 u26 26) u90 90),Z1007,Z1007⟩,⟨Z1869,Z5376,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6304,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,(R Z7533 u40 40),(R u65 Z239 65)⟩,⟨(R u87 Z1178 87),Z4702,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2077,(R Z5505 u22 22),Z2077,Z2077⟩,⟨Z2772,(R (R Z6672 u40 40) u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z556 107),Z3756,(R Z7754 u40 40),(R u107 Z556 107)⟩,⟨Z1413,Z5014,Z1413,Z1413⟩,⟨(R u107 Z2270 107),Z5666,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2881,(R Z6842 u40 40),Z2881,Z2881⟩⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,⟨(R u95 (R u87 Z1616 87) 95),Z5257,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5794,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3100 124),Z7229,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R (R Z7397 u16 16) u64 64),(R u65 Z70 65)⟩,⟨Z1026,(R (R Z4455 u26 26) u90 90),Z1026,Z1026⟩,⟨Z1887,Z5398,Z1887,Z1887⟩,⟨Z2651,Z6406,Z2651,Z2651⟩⟩,⟨⟨Z341,Z3585,Z7574,Z341⟩,⟨(R u95 (R u87 Z1194 87) 95),Z4931,(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5602 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2789,Z6754,Z2789,Z2789⟩⟩,⟨⟨Z599,Z3799,Z7787,Z599⟩,⟨(R u124 Z1459 124),Z5037,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2309 45),Z5697,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2934 113),(R (R Z6873 u40 40) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4194 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1659 95),Z5279,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u49 Z2499 49),Z5864,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3145 109),(R Z7294 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z139,Z3399,Z7444,Z139⟩,⟨Z1062,Z4498,Z1062,Z1062⟩,⟨(R (R Z1966 u6 6) u40 40),(R (R (R Z5436 u22 22) u26 26) u90 90),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2677,(R Z6469 u40 40),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z414 1),Z3632,Z7638,(R u1 Z414 1)⟩,⟨(R Z1278 u26 26),(R Z4955 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2214 43),(R (R Z5620 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2821,Z6779,Z2821,Z2821⟩⟩,⟨⟨Z618,Z3830,(R Z7834 u40 40),Z618⟩,⟨Z1519,Z5202,Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z5728,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2989,(R Z7066 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R Z957 u23 23),Z4234,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1756,Z5309,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6007 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3189,(R Z7322 u16 16),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u95 Z3246 95),(R Z7355 u16 16),(R u65 Z21 65)⟩,⟨Z995,(R Z4324 u22 22),Z995,Z995⟩,⟨Z1833,Z5358,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6252 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,Z3491,Z7490,Z191⟩,⟨Z1134,Z4604,Z1134,Z1134⟩,⟨Z2023,(R Z5479 u22 22),Z2023,Z2023⟩,⟨Z2746,(R Z6600 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z512,Z3688,(R (R Z7677 u40 40) u64 64),Z512⟩,⟨Z1389,Z4996,Z1389,Z1389⟩,⟨(R u107 Z2238 107),(R (R Z5646 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6818,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z3882,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u95 Z1604 95),(R (R Z5241 u26 26) u90 90),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5770,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3087 124),(R Z7171 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3304,(R (R Z7383 u16 16) u40 40),(R u1 Z39 1)⟩,⟨Z1014,(R (R Z4434 u26 26) u90 90),Z1014,Z1014⟩,⟨Z1875,Z5381,Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R Z6326 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3545,(R Z7551 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u95 (R u87 Z1182 87) 95),Z4716,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z2083,(R (R Z5589 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2776,(R Z6698 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z565,Z3761,(R Z7765 u64 64),Z565⟩,⟨Z1430,Z5020,Z1430,Z1430⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5675,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2886,Z6846,Z2886,Z2886⟩⟩,⟨⟨Z810,Z4084,Z810,Z810⟩,⟨Z1625,Z5263,Z1625,Z1625⟩,⟨Z2479,Z5828,Z2479,Z2479⟩,⟨(R u124 Z3104 124),(R Z7237 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R Z7405 u40 40),(R u1 Z91 1)⟩,⟨Z1030,(R (R Z4463 u26 26) u90 90),Z1030,Z1030⟩,⟨(R u45 Z1892 45),Z5404,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2659 124),Z6422,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3598,Z7601,(R u87 Z345 87)⟩,⟨Z1219,(R (R Z4939 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2155,(R (R Z5607 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2804,(R Z6765 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z605,Z3813,Z7792,Z605⟩,⟨Z1474,Z5049,Z1474,Z1474⟩,⟨(R u109 Z2313 109),Z5709,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2952,(R Z6882 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4203 u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1677,Z5288,Z1677,Z1677⟩,⟨(R u113 Z2507 113),Z5970,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3153,(R (R Z7301 u16 16) u40 40),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3417,(R Z7452 u64 64),(R u8 Z153 8)⟩,⟨(R Z1067 u22 22),Z4512,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1975,(R (R (R Z5441 u22 22) u26 26) u90 90),Z1975,Z1975⟩,⟨(R u49 Z2692 49),Z6476,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3639,(R Z7646 u40 40),(R u65 Z449 65)⟩,⟨(R Z1301 u90 90),(R Z4962 u22 22),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2221 43),(R (R Z5626 u26 26) u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u87 Z2828 87),(R Z6787 u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3843,(R Z7838 u40 40),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5207,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2330 45),Z5738,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3016 43),Z7108,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z962 u23 23),Z4246,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1772,(R Z5323 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6025 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,(R Z7328 u16 16),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z3255 95),(R Z7360 u16 16),(R u65 Z25 65)⟩,⟨Z999,(R Z4364 u22 22),Z999,Z999⟩,⟨Z1853,Z5365,Z1853,Z1853⟩,⟨Z2574,(R (R Z6270 u16 16) u40 40),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3498,Z7507,(R u1 Z206 1)⟩,⟨(R u70 Z1138 70),Z4646,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2029,(R Z5484 u22 22),Z2029,Z2029⟩,⟨(R Z2757 u22 22),(R Z6652 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u43 Z525 43),Z3712,(R Z7686 u64 64),(R u43 Z525 43)⟩,⟨Z1394,Z5002,Z1394,Z1394⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨Z2870,Z6824,Z2870,Z2870⟩⟩,⟨⟨(R u78 Z720 78),Z3886,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u95 Z1608 95),(R (R Z5246 u26 26) u90 90),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5775,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3092 124),(R Z7184 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u124 Z3309 124),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1018,(R (R Z4442 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1879,Z5385,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z6346 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3557,(R (R Z7556 u40 40) u64 64),Z300⟩,⟨(R u87 Z1186 87),Z4921,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2092,(R (R Z5593 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2780,(R Z6710 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z586 u16 16),Z3765,Z7778,(R Z586 u16 16)⟩,⟨Z1445,Z5027,Z1445,Z1445⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5682,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2890,Z6852,Z2890,Z2890⟩⟩,⟨⟨(R Z828 u72 72),Z4106,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z5269,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨Z2483,Z5838,Z2483,Z2483⟩,⟨(R u45 Z3115 45),(R Z7272 u40 40),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,(R Z7410 u64 64),(R u65 Z116 65)⟩,⟨Z1034,(R (R Z4467 u26 26) u90 90),Z1034,Z1034⟩,⟨(R u109 Z1930 109),Z5413,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2667,Z6438,Z2667,Z2667⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3613,(R Z7619 u40 40),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u87 Z1228 87),Z4944,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2178,(R (R Z5611 u26 26) u90 90),Z2178,Z2178⟩,⟨(R Z2812 u23 23),(R Z6769 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z610,Z3818,(R Z7819 u40 40),Z610⟩,⟨(R u95 Z1493 95),Z5056,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u109 Z2317 109),Z5715,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2971 u26 26),(R Z7055 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z921,Z4212,Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5296,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z5982,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3177,(R Z7308 u16 16),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3434,(R Z7460 u64 64),(R u8 Z160 8)⟩,⟨(R u87 Z1072 87),Z4532,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u70 Z1982 70),(R Z5446 u22 22),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2712 113),(R Z6566 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z474,Z3654,(R Z7654 u40 40),Z474⟩,⟨Z1306,(R (R Z4982 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(R (R Z5631 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u87 Z2832 87),Z6794,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z657 109),Z3861,(R Z7845 u64 64),(R u109 Z657 109)⟩,⟨Z1554,(R Z5213 u22 22),Z1554,Z1554⟩,⟨(R u45 Z2335 45),Z5748,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7117 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z970,Z4272,Z970,Z970⟩,⟨Z1779,(R (R Z5342 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R Z6148 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3207,(R Z7334 u16 16),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3234 u31 31) u64 64),(R Z7340 u16 16),(R u1 Z8 1)⟩,⟨Z986,Z4308,Z986,Z986⟩,⟨(R u43 Z1789 43),(R (R Z5347 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6230 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,Z3462,(R Z7476 u40 40),Z181⟩,⟨(R u70 Z1124 70),Z4558,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1990,(R Z5457 u22 22),Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z6582,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3674,(R Z7659 u64 64),(R u78 Z486 78)⟩,⟨(R Z1381 u31 31),(R (R Z4987 u26 26) u90 90),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2230 107),(R (R Z5637 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2844,Z6802,Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z3875,(R Z7852 u64 64),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u78 Z1565 78),(R Z5221 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5759,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3044 107),(R Z7152 u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3294,(R Z7366 u16 16),(R u65 Z30 65)⟩,⟨Z1004,(R (R Z4424 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1864,Z5373,Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z6296,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3510,Z7526,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1175 87),Z4688,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2047,(R Z5498 u22 22),Z2047,Z2047⟩,⟨Z2769,(R (R Z6669 u40 40) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z548 107),Z3737,Z7737,(R u107 Z548 107)⟩,⟨Z1401,Z5011,Z1401,Z1401⟩,⟨(R u43 Z2249 43),Z5662,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2878,Z6835,Z2878,Z2878⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4056,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1613 87) 95),Z5252,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5784,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u124 Z3097 124),(R Z7214 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R Z7393 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1023,(R (R Z4452 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1884,Z5392,Z1884,Z1884⟩,⟨Z2647,Z6384,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z309 8),Z3578,Z7568,(R u8 Z309 8)⟩,⟨(R u95 (R u87 Z1191 87) 95),Z4927,(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R Z2101 u72 72),(R (R Z5599 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2785,(R Z6747 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z594,Z3793,(R Z7784 u40 40),Z594⟩,⟨Z1456,Z5034,Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z5691,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2921 113),(R Z6870 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4120,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1656 95),Z5275,(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u49 Z2492 49),Z5846,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3139 109),(R Z7289 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3394,(R Z7428 u40 40),(R u65 Z127 65)⟩,⟨Z1040,Z4492,Z1040,Z1040⟩,⟨Z1960,(R (R (R Z5433 u22 22) u26 26) u90 90),Z1960,Z1960⟩,⟨(R u124 Z2672 124),Z6458,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),Z3618,(R Z7632 u64 64),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1240,Z4950,Z1240,Z1240⟩,⟨Z2206,(R (R Z5617 u26 26) u90 90),Z2206,Z2206⟩,⟨Z2818,(R Z6775 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z615,Z3826,(R Z7831 u64 64),Z615⟩,⟨(R u95 Z1506 95),Z5199,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2323 109),Z5723,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z2983 124),(R Z7063 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4222,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1749,Z5305,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5992,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3184 u64 64),(R Z7316 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3239,(R (R Z7347 u16 16) u40 40),(R u1 Z18 1)⟩,⟨Z992,(R (R (R Z4319 u22 22) u26 26) u90 90),Z992,Z992⟩,⟨(R u107 Z1827 107),Z5352,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R Z6246 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3467,(R Z7485 u64 64),(R Z188 u72 72)⟩,⟨Z1130,Z4584,Z1130,Z1130⟩,⟨(R Z2020 u40 40),(R Z5474 u22 22),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2734,(R Z6597 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z500,Z3682,(R Z7674 u40 40),Z500⟩,⟨(R Z1386 u31 31),Z4992,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u107 Z2235 107),(R (R Z5642 u26 26) u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2863 u40 40),(R Z6812 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3879,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u95 Z1601 95),(R (R Z5238 u26 26) u90 90),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2363 109),Z5767,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3082 124),(R (R Z7162 u40 40) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3301 124),(R (R Z7377 u16 16) u40 40),Z35⟩,⟨Z1008,(R (R Z4428 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1870,Z5377,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6314,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3522,Z7534,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u95 (R u87 Z1179 87) 95),Z4704,(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2078,(R Z5508 u22 22),Z2078,Z2078⟩,⟨Z2773,(R Z6686 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z557 107),Z3758,(R Z7755 u40 40),(R u107 Z557 107)⟩,⟨Z1418,Z5016,Z1418,Z1418⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5667,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2882,Z6843,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z804 78),Z4076,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u95 Z1617 95),Z5258,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5800,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3101 124),(R Z7232 u40 40),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z7399,(R u65 Z71 65)⟩,⟨Z1027,(R (R Z4456 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1888,Z5401,Z1888,Z1888⟩,⟨(R Z2652 u60 60),Z6410,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z342 87),Z3589,(R Z7577 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1197 87),Z4933,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5603 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2792,(R Z6758 u40 40),Z2792,Z2792⟩⟩,⟨⟨Z602,Z3800,Z7788,Z602⟩,⟨(R Z1460 u90 90),Z5040,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2310 45),Z5700,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u113 Z2937 113),Z6875,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4196 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1661 95),Z5281,(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u49 Z2500 49),Z5865,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 Z3147 109),(R Z7295 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z141,Z3412,(R Z7447 u40 40),Z141⟩,⟨(R (R Z1063 u22 22) u23 23),Z4500,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R (R Z1967 u6 6) u40 40),(R (R (R Z5437 u22 22) u26 26) u90 90),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2681,(R Z6470 u40 40),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7639,(R u65 Z434 65)⟩,⟨(R Z1279 u26 26),(R Z4957 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2216 43),(R (R Z5621 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u87 Z2822 87),Z6781,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u45 Z631 45),Z3831,(R Z7835 u40 40),(R u45 Z631 45)⟩,⟨Z1523,Z5203,Z1523,Z1523⟩,⟨(R u109 Z2327 109),Z5730,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z2997 u90 90),(R (R Z7067 u16 16) u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z958 u23 23),Z4236,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1768,Z5312,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z6008 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3191,(R Z7323 u16 16),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3248,(R (R Z7356 u16 16) u40 40),(R u65 Z22 65)⟩,⟨Z996,(R Z4340 u22 22),Z996,Z996⟩,⟨Z1837,Z5362,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6258 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3493,Z7502,(R Z192 u72 72)⟩,⟨(R u70 Z1135 70),Z4616,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2025,(R Z5480 u22 22),Z2025,Z2025⟩,⟨Z2748,(R Z6630 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u43 Z519 43),Z3707,Z7680,(R u43 Z519 43)⟩,⟨Z1390,Z4997,Z1390,Z1390⟩,⟨(R u107 Z2239 107),(R (R Z5648 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2867,Z6819,Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3883,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u95 Z1605 95),(R (R Z5242 u26 26) u90 90),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5772,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3089 124),(R Z7172 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3305,(R (R Z7384 u16 16) u40 40),(R u1 Z43 1)⟩,⟨Z1015,(R (R Z4436 u26 26) u90 90),Z1015,Z1015⟩,⟨Z1876,Z5382,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R Z6328 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3546,(R Z7552 u40 40),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u95 (R u87 Z1183 87) 95),Z4720,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2086,(R (R Z5590 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2777,(R Z6700 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z567,Z3762,(R Z7767 u64 64),Z567⟩,⟨(R (R Z1435 u26 26) u60 60),Z5021,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2275 107),Z5678,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2887,(R Z6847 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z815 78),Z4092,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1636,Z5264,Z1636,Z1636⟩,⟨Z2480,Z5831,Z2480,Z2480⟩,⟨Z3105,(R Z7259 u40 40),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z7406,(R u1 Z100 1)⟩,⟨Z1031,(R (R Z4464 u26 26) u90 90),Z1031,Z1031⟩,⟨(R u45 Z1898 45),Z5408,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2662 124),(R Z6426 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3599,(R Z7604 u64 64),(R u87 Z346 87)⟩,⟨(R u8 Z1220 8),Z4941,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2175,(R (R Z5608 u26 26) u90 90),Z2175,Z2175⟩,⟨(R Z2809 u23 23),(R Z6766 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z607,Z3814,(R Z7793 u64 64),Z607⟩,⟨Z1475,Z5050,Z1475,Z1475⟩,⟨(R u109 Z2314 109),Z5710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2963,(R Z6883 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4204 u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1678,Z5290,Z1678,Z1678⟩,⟨(R u113 Z2508 113),Z5972,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z7302 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z156,Z3418,(R Z7455 u40 40),Z156⟩,⟨(R Z1068 u23 23),Z4516,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u70 Z1976 70),(R (R (R Z5442 u22 22) u26 26) u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2694 49),Z6482,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z3641,Z7647,Z455⟩,⟨(R Z1302 u90 90),(R (R Z4979 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2222 43),(R (R Z5627 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u87 Z2829 87),Z6788,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3845,(R (R Z7839 u40 40) u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z5209 u22 22) u26 26) u90 90),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2331 45),Z5743,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3018 43),Z7109,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z967 87),Z4248,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1773,(R Z5325 u22 22),Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R Z6026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3204,(R Z7329 u16 16),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3258,(R (R Z7361 u16 16) u64 64),(R u65 Z26 65)⟩,⟨Z1000,(R Z4368 u22 22),Z1000,Z1000⟩,⟨(R Z1858 u40 40),Z5366,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2575,(R (R Z6272 u16 16) u40 40),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z211 1),Z3500,Z7508,(R u1 Z211 1)⟩,⟨Z1139,Z4648,Z1139,Z1139⟩,⟨Z2032,(R Z5487 u22 22),Z2032,Z2032⟩,⟨(R Z2759 u22 22),(R Z6654 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 Z531 43),Z3719,(R Z7687 u64 64),(R u43 Z531 43)⟩,⟨Z1395,Z5003,Z1395,Z1395⟩,⟨(R u43 Z2243 43),Z5655,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2872,Z6825,Z2872,Z2872⟩⟩,⟨⟨Z724,Z3906,Z724,Z724⟩,⟨(R u95 (R u87 Z1609 87) 95),Z5247,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5777,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3093 124),(R (R Z7187 u16 16) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3314,(R Z7388 u16 16),(R u65 Z63 65)⟩,⟨Z1019,(R (R Z4444 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1880,Z5386,Z1880,Z1880⟩,⟨Z2626,Z6350,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z302 8),Z3559,Z7558,(R u8 Z302 8)⟩,⟨(R u87 Z1187 87),(R Z4922 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2097 u72 72),(R (R Z5594 u26 26) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2781,(R Z6712 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R Z587 u16 16),Z3767,Z7779,(R Z587 u16 16)⟩,⟨(R u124 Z1446 124),Z5028,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z5685,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2891,(R Z6855 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z830,Z4108,Z830,Z830⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z5270,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨Z2484,Z5841,Z2484,Z2484⟩,⟨(R u45 Z3117 45),(R Z7277 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,Z7414,(R u65 Z117 65)⟩,⟨Z1035,(R (R Z4468 u26 26) u90 90),Z1035,Z1035⟩,⟨(R u109 Z1931 109),Z5414,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),Z6442,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3614,(R (R Z7622 u40 40) u64 64),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨(R u87 Z1229 87),Z4945,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2201,(R (R Z5612 u26 26) u90 90),Z2201,Z2201⟩,⟨(R Z2813 u23 23),(R Z6770 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z611,Z3820,(R (R Z7822 u40 40) u64 64),Z611⟩,⟨(R u95 Z1496 95),(R (R Z5195 u26 26) u90 90),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u109 Z2319 109),Z5716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7056 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z922,Z4214,Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z5984,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),(R Z7310 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3436,(R Z7468 u40 40),Z165⟩,⟨Z1076,Z4538,Z1076,Z1076⟩,⟨(R u70 Z1985 70),(R Z5447 u22 22),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3656,Z7655,(R (R Z480 u14 14) u26 26)⟩,⟨Z1360,(R (R Z4983 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R (R Z5632 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u87 Z2833 87),Z6796,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z659 109),Z3866,(R Z7847 u64 64),(R u109 Z659 109)⟩,⟨(R u78 Z1555 78),(R Z5214 u22 22),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2337 45),Z5749,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7139 u40 40),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z971,Z4274,Z971,Z971⟩,⟨Z1780,(R (R Z5343 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z6166 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3208,(R Z7336 u16 16),Z3208,Z3208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40315 ok40315)
